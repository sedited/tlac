import os, re, random, copy, argparse

INT, BOOL, STR, MV = ('int',), ('bool',), ('str',), ('mv',)
BASE = [INT, BOOL, STR]
FDOM = {
    'i01': (INT, '0..1', ['0', '1']),
    'i12': (INT, '1..2', ['1', '2']),
    'ab': (STR, '{"a", "b"}', ['"a"', '"b"']),
    'bool': (BOOL, 'BOOLEAN', ['TRUE', 'FALSE']),
    'M': (MV, 'M', None),
    'ti01': (('tup', (INT, INT)), '(0..1) \\X (0..1)', ['<<0, 0>>', '<<0, 1>>', '<<1, 0>>', '<<1, 1>>']),
    'tis': (('tup', (INT, STR)), '(0..1) \\X {"a", "b"}', ['<<0, "a">>', '<<0, "b">>', '<<1, "a">>', '<<1, "b">>']),
}
BIG = ['2147483647', '2147483646', '65536', '46341', '1073741824', '(-2147483647 - 1)', '(-2147483647)']
BIG64_INT = ['(0..64)', '(0..65)', '(1..65)', '(0..70)', '(-33..33)', '(0..80)']
BIG64_STR = '{' + ', '.join('"s%d"' % i for i in range(66)) + '}'
BIG64_STR_LITS = ['"s0"', '"s1"', '"s31"', '"s63"', '"s64"', '"s65"']
PROFILES = ('all', 'base', 'big64', 'tupfcn', 'act', 'symcon', 'liveness', 'errprec', 'struct')
MIX = {
    'im': ('{0, 3, MX}', ['0', '3', 'MX']),
    'sm': ('{"a", "b", MX}', ['"a"', '"b"', 'MX']),
    'bm': ('{TRUE, MX}', ['TRUE', 'MX']),
    'iw': ('{0, 2147483647, MX}', ['0', '2147483647', 'MX']),
    'ism': ('{0, "a", MX}', ['0', '"a"', 'MX']),
}
SUBR = {INT: ['(0..2)', '{0, 1, 3}', '(-1..2)'], STR: ['{"a", "b", "c"}']}
INNER = '''---- MODULE FzI ----
CONSTANT K
VARIABLE a
Get == a
Pair(v) == <<a, v>>
IsK(v) == v = K
Keep == UNCHANGED a
Set(v) == a' = v
====
'''
LIB = '''---- MODULE FzL ----
EXTENDS Naturals
LibK == 2
LibS == {"a", "b"}
LibF(q) == <<q, q>>
====
'''
FEATS = {
    'view': (0.12, 0.4), 'inst': (0.15, 0.5), 'lib': (0.1, 0.35), 'recact': (0.12, 0.4), 'mixed': (0.12, 0.4),
    'tprime': (0.1, 0.35), 'subr': (0.1, 0.35), 'any': (0.1, 0.3), 'sortseq': (0.1, 0.3), 'lazy': (0.12, 0.35),
    'printt': (0.1, 0.3), 'actfn': (0.12, 0.4), 'initop': (0.1, 0.35), 'recdom': (0.12, 0.4), 'symlive': (0.06, 0.12),
}


class N:
    __slots__ = ('op', 't', 'k', 'd')

    def __init__(s, op, t, k=(), d=None):
        s.op, s.t, s.k, s.d = op, t, list(k), d


def L(t, text):
    return N('lit', t, (), text)


class Def:
    def __init__(s, name, params, rt, body, level, kind='op', pre=''):
        s.name, s.params, s.rt, s.body, s.level, s.kind, s.pre = name, params, rt, body, level, kind, pre


class Spec:
    pass


def bound(n, i):
    o = n.op
    if o in ('ex', 'all', 'choose', 'filter', 'map', 'fcn'): return {n.d} if i == 1 else set()
    if o in ('tupfcn', 'tupex', 'tupall', 'tupchoose', 'tupfilter', 'tupmap'): return set(n.d) if i == 1 else set()
    if o == 'multifcn': return set(n.d) if i == 2 else set()
    if o == 'let': return set(n.d[1]) if i == 0 else {n.d[0]}
    if o == 'except' and i in rhs(n): return {'@'}
    return set()


def rhs(n):
    out, i = set(), 1
    for path in n.d:
        i += sum(1 for p in path if not p[0].startswith('.'))
        out.add(i)
        i += 1
    return out


def fv(n):
    out = {n.d} if n.op in ('ref', 'call') else set()
    for i, c in enumerate(n.k):
        out |= fv(c) - bound(n, i)
    return out


def R(n):
    o, k, d = n.op, n.k, n.d
    if o == 'lit': return d
    if o == 'ref': return d
    if o == 'call': return d + ('(' + ', '.join(R(c) for c in k) + ')' if k else '')
    if o == 'bin': return '(' + R(k[0]) + ' ' + d + ' ' + R(k[1]) + ')'
    if o == 'un': return '(' + d + R(k[0]) + ')'
    if o == 'fn': return d + '(' + ', '.join(R(c) for c in k) + ')'
    if o == 'if': return '(IF ' + R(k[0]) + ' THEN ' + R(k[1]) + ' ELSE ' + R(k[2]) + ')'
    if o == 'case':
        arms = [R(k[i]) + ' -> ' + R(k[i + 1]) for i in range(0, len(k) - 1, 2)]
        if len(k) % 2: arms.append('OTHER -> ' + R(k[-1]))
        return '(CASE ' + ' [] '.join(arms) + ')'
    if o == 'let':
        nm, ps = d
        return '(LET ' + nm + ('(' + ', '.join(ps) + ')' if ps else '') + ' == ' + R(k[0]) + ' IN ' + R(k[1]) + ')'
    if o in ('ex', 'all'): return '(' + ('\\E ' if o == 'ex' else '\\A ') + d + ' \\in ' + R(k[0]) + ' : ' + R(k[1]) + ')'
    if o in ('tupex', 'tupall'): return '(' + ('\\E ' if o == 'tupex' else '\\A ') + '<<' + ', '.join(d) + '>> \\in ' + R(k[0]) + ' : ' + R(k[1]) + ')'
    if o == 'choose': return '(CHOOSE ' + d + ' \\in ' + R(k[0]) + ' : ' + R(k[1]) + ')'
    if o == 'tupchoose': return '(CHOOSE <<' + ', '.join(d) + '>> \\in ' + R(k[0]) + ' : ' + R(k[1]) + ')'
    if o == 'filter': return '{' + d + ' \\in ' + R(k[0]) + ' : ' + R(k[1]) + '}'
    if o == 'tupfilter': return '{<<' + ', '.join(d) + '>> \\in ' + R(k[0]) + ' : ' + R(k[1]) + '}'
    if o == 'map': return '{' + R(k[1]) + ' : ' + d + ' \\in ' + R(k[0]) + '}'
    if o == 'tupmap': return '{' + R(k[1]) + ' : <<' + ', '.join(d) + '>> \\in ' + R(k[0]) + '}'
    if o == 'fcn': return '[' + d + ' \\in ' + R(k[0]) + ' |-> ' + R(k[1]) + ']'
    if o == 'tupfcn': return '[<<' + ', '.join(d) + '>> \\in ' + R(k[0]) + ' |-> ' + R(k[1]) + ']'
    if o == 'multifcn': return '[' + d[0] + ' \\in ' + R(k[0]) + ', ' + d[1] + ' \\in ' + R(k[1]) + ' |-> ' + R(k[2]) + ']'
    if o == 'setlit': return '{' + ', '.join(R(c) for c in k) + '}'
    if o == 'tup': return '<<' + ', '.join(R(c) for c in k) + '>>'
    if o == 'rec': return '[' + ', '.join(f + ' |-> ' + R(c) for f, c in zip(d, k)) + ']'
    if o == 'recset': return '[' + ', '.join(f + ' : ' + R(c) for f, c in zip(d, k)) + ']'
    if o == 'app': return R(k[0]) + '[' + R(k[1]) + ']'
    if o == 'app2': return R(k[0]) + '[' + R(k[1]) + ', ' + R(k[2]) + ']'
    if o == 'dot': return R(k[0]) + '.' + d
    if o == 'angle': return '(<<' + R(k[0]) + '>>_' + R(k[1]) + ')'
    if o == 'square': return '([' + R(k[0]) + ']_' + R(k[1]) + ')'
    if o == 'enabled': return '(ENABLED ' + R(k[0]) + ')'
    if o == 'except':
        parts, i = [], 1
        for path in d:
            s = '!'
            for p in path:
                if p[0].startswith('.'): s += p[0]
                else: s += '[' + R(k[i]) + ']'; i += 1
            parts.append(s + ' = ' + R(k[i])); i += 1
        return '[' + R(k[0]) + ' EXCEPT ' + ', '.join(parts) + ']'
    if o == 'conj': return '(' + ' /\\ '.join(R(c) for c in k) + ')' if k else 'TRUE'
    if o == 'disj': return '(' + ' \\/ '.join(R(c) for c in k) + ')' if k else 'FALSE'
    raise Exception(o)


def sz(t):
    if t[0] == 'mix': return len(MIX[t[1]][1])
    if t == INT: return 3
    if t in (BOOL, STR): return 2
    if t == MV: return 3
    if t[0] == 'set': return 2 ** sz(t[1]) if sz(t[1]) <= 4 else 99
    if t[0] == 'fcn': return sz(t[2]) ** len(FDOM[t[1]][2] or 'xxx')
    if t[0] == 'rec': return sz(t[1][0][1]) * sz(t[1][1][1])
    if t[0] == 'tup': return sz(t[1][0]) * sz(t[1][1])
    if t[0] == 'seq': return 1 + sz(t[1]) + sz(t[1]) ** 2
    return 99


class Gen:
    def __init__(s, seed, profile='all'):
        s.r = random.Random(seed)
        s.seed = seed
        s.profile = profile
        s.n = 0
        s.sp_vars = []

    def p(s, x): return s.r.random() < x
    def ch(s, xs): return s.r.choice(xs)

    def feat(s, name, base_p, boost_p):
        if s.profile == 'base': return 0.0
        if s.profile == name: return boost_p
        return base_p

    def on(s, name):
        if s.profile == 'base': return False
        bp, xp = FEATS[name]
        return s.p(xp if s.profile == 'struct' else bp)

    def fresh(s, b='v'):
        s.n += 1
        return b + str(s.n)

    def rtype(s, d=1, mv=True):
        bs = BASE + ([MV] if mv and s.hasM else [])
        if d <= 0 or s.p(0.5): return s.ch(bs)
        c = s.r.randrange(5)
        if c == 0: return ('set', s.ch(bs) if s.p(0.75) else ('tup', (INT, STR)))
        if c == 1:
            ks = [k for k in FDOM if (k != 'M' or s.hasM) and (s.profile != 'base' or k not in ('ti01', 'tis'))]
            if s.p(s.feat('tupfcn', 0.25, 0.7)):
                ks = ['ti01', 'tis']
            return ('fcn', s.ch(ks), s.ch(bs))
        if c == 2: return ('rec', (('a', s.ch(bs)), ('b', s.ch(bs))))
        if c == 3: return ('tup', (s.ch(bs), s.ch(bs)))
        return ('seq', s.ch([INT, STR]))

    def dom(s, t):
        if t[0] == 'mix': return L(('set', t), MIX[t[1]][0])
        if t == INT: return L(('set', t), s.ch(['(0..2)', '(0..1)', '{0, 1, 3}', '(-1..1)']))
        if t == BOOL: return L(('set', t), 'BOOLEAN')
        if t == STR: return L(('set', t), s.ch(['{"a", "b"}', '{"a", "b", "c"}']))
        if t == MV: return L(('set', t), 'M')
        if t[0] == 'set': return N('fn', ('set', t), [s.dom(t[1])], 'SUBSET ')
        if t[0] == 'fcn': return L(('set', t), '[' + FDOM[t[1]][1] + ' -> ' + R(s.dom(t[2])) + ']')
        if t[0] == 'rec': return N('recset', ('set', t), [s.dom(t[1][0][1]), s.dom(t[1][1][1])], ['a', 'b'])
        if t[0] == 'tup': return N('bin', ('set', t), [s.dom(t[1][0]), s.dom(t[1][1])], '\\X')
        if t[0] == 'seq': return L(('set', t), 'UNION {[1..n -> ' + R(s.dom(t[1])) + '] : n \\in 0..2}')

    def lit(s, t):
        if t[0] == 'mix': return L(t, s.ch(MIX[t[1]][1]))
        if t == INT:
            if s.p(s.feat('big64', 0.08, 0.35)):
                return L(t, s.ch(['0', '1', '32', '63', '64', '65', '70', '(-33)']))
            return L(t, s.ch(['0', '0', '1', '1', '2', '3', '(-1)']) if not s.p(0.04) else s.ch(BIG))
        if t == BOOL: return L(t, s.ch(['TRUE', 'FALSE']))
        if t == STR:
            if s.p(s.feat('big64', 0.06, 0.3)):
                return L(t, s.ch(BIG64_STR_LITS))
            return L(t, s.ch(['"a"', '"b"', '"c"', '""']))
        if t == MV: return N('choose', t, [L(('set', MV), 'M'), L(BOOL, 'TRUE')], s.fresh())
        if t[0] == 'set':
            return N('setlit', t, [s.lit(t[1]) for _ in range(s.r.randrange(0, 3))])
        if t[0] == 'fcn':
            dt, dtext, ks = FDOM[t[1]]
            if dt[0] == 'tup' and s.p(0.65):
                v1, v2 = s.fresh(), s.fresh()
                return N('tupfcn', t, [L(('set', dt), dtext), s.lit(t[2])], (v1, v2))
            v = s.fresh()
            return N('fcn', t, [L(('set', dt), dtext), s.lit(t[2])], v)
        if t[0] == 'rec': return N('rec', t, [s.lit(t[1][0][1]), s.lit(t[1][1][1])], ['a', 'b'])
        if t[0] == 'tup': return N('tup', t, [s.lit(t[1][0]), s.lit(t[1][1])])
        if t[0] == 'seq': return N('tup', t, [s.lit(t[1]) for _ in range(s.r.randrange(0, 3))])

    def leaf(s, t, env):
        refs = [n for n, tt in env['b'] + env['v'] if tt == t]
        if refs and s.p(0.7): return N('ref', t, (), s.ch(refs))
        if s.f_lib and t == INT and s.p(0.15): return N('call', INT, (), 'LibK')
        ins = [i for i in s.insts if i['vt'] == t]
        if ins and not env['c'] and s.p(0.25): return N('call', t, (), s.ch(ins)['ref'] + '!Get')
        consts = [d for d in s.defs if d.rt == t and not d.params and (d.level == 'const' or not env['c'])]
        if consts and s.p(0.3): return N('call', t, (), s.ch(consts).name)
        if t == INT and s.consts and s.p(0.2): return N('ref', t, (), s.ch(s.consts))
        return s.lit(t)

    def small(s, env):
        c = s.r.randrange(6)
        refs = [n for n, tt in env['b'] + env['v'] if tt == INT]
        if c == 0 and refs: return N('bin', INT, [N('ref', INT, (), s.ch(refs)), L(INT, '3')], '%')
        if c == 1 and s.consts: return N('ref', INT, (), s.ch(s.consts))
        if c == 2: return N('fn', INT, [s.sset(INT, env, 0, allow_big=False)], 'Cardinality')
        return L(INT, str(s.ch([0, 1, 2, 3])))

    def sset(s, t, env, d, allow_big=True):
        if allow_big and s.p(s.feat('big64', 0.08, 0.45)):
            if t == INT: return L(('set', INT), s.ch(BIG64_INT))
            if t == STR: return L(('set', STR), BIG64_STR)
        if d <= 0 or s.p(0.3):
            refs = [n for n, tt in env['b'] + env['v'] if tt == ('set', t)]
            if refs and s.p(0.5): return N('ref', ('set', t), (), s.ch(refs))
            if t == INT and s.p(0.5): return N('bin', ('set', t), [s.small(env), s.small(env)], '..')
            if t == BOOL and s.p(0.4): return L(('set', t), 'BOOLEAN')
            if t == MV and s.p(0.7): return L(('set', t), 'M')
            if s.p(0.3): return s.dom(t) if sz(t) <= 9 else N('setlit', ('set', t), [])
            return N('setlit', ('set', t), [s.g(t, env, 0) for _ in range(s.r.randrange(0, 4))])
        st = ('set', t)
        c = s.r.randrange(9)
        if c == 0: return N('bin', st, [s.sset(t, env, d - 1, allow_big), s.sset(t, env, d - 1, allow_big)], s.ch(['\\cup', '\\cap', '\\']))
        if c == 1:
            if t[0] == 'tup' and s.p(s.feat('tupfcn', 0.4, 0.8)):
                v1, v2 = s.fresh(), s.fresh()
                return N('tupfilter', st, [s.sset(t, env, d - 1, False), s.g(BOOL, s.bind2(env, v1, t[1][0], v2, t[1][1]), d - 1)], (v1, v2))
            v = s.fresh()
            return N('filter', st, [s.sset(t, env, d - 1, allow_big), s.g(BOOL, s.bind(env, v, t), d - 1)], v)
        if c == 2:
            if s.p(s.feat('tupfcn', 0.25, 0.65)):
                tu = ('tup', (INT, s.ch([INT, STR])))
                v1, v2 = s.fresh(), s.fresh()
                return N('tupmap', st, [s.sset(tu, env, 0, False), s.g(t, s.bind2(env, v1, tu[1][0], v2, tu[1][1]), d - 1)], (v1, v2))
            u = s.ch(BASE + ([MV] if s.hasM else []))
            v = s.fresh()
            return N('map', st, [s.sset(u, env, d - 1, allow_big), s.g(t, s.bind(env, v, u), d - 1)], v)
        if c == 3 and t[0] == 'set' and sz(t[1]) <= 3: return N('fn', st, [s.sset(t[1], env, 0, False)], 'SUBSET ')
        if c == 4: return N('fn', st, [s.sset(st, env, d - 1, False)], 'UNION ')
        if c == 5 and t[0] == 'tup': return N('bin', st, [s.sset(t[1][0], env, 0, False), s.sset(t[1][1], env, 0, False)], '\\X')
        if c == 6:
            fs = [k for k in FDOM if FDOM[k][0] == t and (k != 'M' or s.hasM) and (s.profile != 'base' or k not in ('ti01', 'tis'))]
            if fs: return N('fn', st, [s.g(('fcn', s.ch(fs), s.ch(BASE)), env, d - 1)], 'DOMAIN ')
        if c == 7: return N('if', st, [s.g(BOOL, env, d - 1), s.sset(t, env, d - 1, allow_big), s.sset(t, env, d - 1, allow_big)])
        return N('setlit', st, [s.g(t, env, d - 1) for _ in range(s.r.randrange(1, 4))])

    def bind(s, env, v, t):
        e = dict(env)
        e['b'] = env['b'] + [(v, t)]
        return e

    def bind2(s, env, v1, t1, v2, t2):
        e = dict(env)
        e['b'] = env['b'] + [(v1, t1), (v2, t2)]
        return e

    def no_en(s, env):
        e = dict(env)
        e['en'] = False
        return e

    def key(s, dk, env, d):
        dt, dtext, ks = FDOM[dk]
        if s.p(0.06): return s.g(dt, env, d)
        if ks: return L(dt, s.ch(ks))
        return s.leaf(MV, env)

    def poison(s, t):
        c = s.r.randrange(7)
        if t == INT and c == 0: return L(t, '(1 \\div 0)')
        if t == INT and c == 1: return L(t, '(2147483647 + 1)')
        if t == INT and c == 2: return L(t, '(1 % 0)')
        if c == 3:
            v = s.fresh()
            return N('app', t, [N('fcn', ('fcn', 'i01', t), [L(('set', INT), '(0..1)'), s.lit(t)], v), L(INT, '9')])
        if c == 4:
            return N('app', t, [N('tup', ('seq', t), [s.lit(t)]), L(INT, '2')])
        if c == 5:
            return N('app', t, [N('rec', ('rec', (('a', t),)), [s.lit(t)], ['a']), L(STR, '"z"')])
        if c == 6:
            return N('case', t, [L(BOOL, 'FALSE'), s.lit(t)])
        return N('choose', t, [N('setlit', ('set', t), []), L(BOOL, 'TRUE')], s.fresh())

    def shortcircuit(s, t, env, d):
        c = s.r.randrange(6)
        if c == 0:
            return N('if', t, [L(BOOL, 'TRUE'), s.g(t, env, d - 1), s.poison(t)])
        if c == 1:
            return N('if', t, [L(BOOL, 'FALSE'), s.poison(t), s.g(t, env, d - 1)])
        if c == 2:
            nm = s.fresh('L')
            return N('let', t, [s.poison(t), s.g(t, env, d - 1)], (nm, []))
        if c == 3:
            return N('case', t, [L(BOOL, 'TRUE'), s.g(t, env, d - 1), L(BOOL, 'FALSE'), s.poison(t)])
        if t == BOOL and c == 4:
            if s.p(0.5): return N('conj', BOOL, [L(BOOL, 'FALSE'), s.poison(BOOL)])
            return N('disj', BOOL, [L(BOOL, 'TRUE'), s.poison(BOOL)])
        if t == BOOL:
            return N('bin', BOOL, [L(BOOL, 'FALSE'), s.poison(BOOL)], '=>')
        cond = s.g(BOOL, env, max(0, d - 1))
        return N('if', t, [cond, s.g(t, env, d - 1), s.g(t, env, d - 1)])

    def subact(s, env):
        ne = s.no_en(env)
        conj = []
        if s.p(0.5): conj.append(s.g(BOOL, ne, 1))
        for n, t, dm in s.sp_vars:
            ref = N('ref', t, (), n + "'")
            c = s.r.randrange(3)
            if c == 0:
                conj.append(N('bin', BOOL, [ref, s.g(t, ne, 1)], '='))
                conj.append(N('bin', BOOL, [ref, dm], '\\in'))
            elif c == 1:
                conj.append(L(BOOL, 'UNCHANGED ' + n))
            else:
                conj.append(N('bin', BOOL, [ref, dm], '\\in'))
        body = N('conj', BOOL, conj)
        if s.p(0.35):
            vn = s.ch([n for n, _, _ in s.sp_vars] + ['vars'])
            body = N('angle', BOOL, [body, L(BOOL, vn)])
        return body

    def calldef(s, t, env, d):
        ds = [x for x in s.defs if x.rt == t and (x.level == 'const' or not env['c'])]
        if not ds: return None
        x = s.ch(ds)
        args = []
        for i, (pn, pt) in enumerate(x.params):
            if x.kind == 'lazy' and i > 0 and s.p(0.35): args.append(s.poison(pt))
            elif pt == BOOL and env.get('en') and s.sp_vars and s.p(s.feat('act', 0.12, 0.45)):
                args.append(N('enabled', BOOL, [s.subact(env)]))
            elif x.kind == 'rec': args.append(s.recarg(x, pt, env))
            else: args.append(s.g(pt, env, d - 1))
        if x.kind == 'recfn': return N('app', t, [N('ref', ('fcn',), (), x.name), s.recarg(x, x.params[0][1], env)])
        return N('call', t, args, x.name)

    def recarg(s, x, pt, env):
        if pt == INT: return N('bin', INT, [s.g(INT, env, 1), L(INT, '6')], '%')
        if pt == ('set', INT): return N('bin', pt, [s.sset(INT, env, 1, False), L(pt, '(0..2)')], '\\cap')
        return s.g(pt, env, 1)

    def g(s, t, env, d):
        if d <= 0 or s.p(0.15): return s.leaf(t, env)
        if s.p(s.feat('errprec', 0.04, 0.25)): return s.shortcircuit(t, env, d)
        if s.p(s.feat('errprec', 0.008, 0.06)): return s.poison(t)
        if s.p(0.12):
            r = s.calldef(t, env, d)
            if r: return r
        if s.p(0.06): return N('if', t, [s.g(BOOL, env, d - 1), s.g(t, env, d - 1), s.g(t, env, d - 1)])
        if s.p(0.03):
            k = []
            for _ in range(s.r.randrange(1, 3)): k += [s.g(BOOL, env, d - 1), s.g(t, env, d - 1)]
            if s.p(0.8): k.append(s.g(t, env, d - 1))
            return N('case', t, k)
        if s.p(0.06): return s.glet(t, env, d)
        if s.p(0.04) and sz(t) <= 30 and t[0] != 'seq':
            if t[0] == 'tup' and s.p(s.feat('tupfcn', 0.4, 0.8)):
                v1, v2 = s.fresh(), s.fresh()
                return N('tupchoose', t, [s.sset(t, env, d - 1, False) if s.p(0.7) else s.dom(t), s.g(BOOL, s.bind2(env, v1, t[1][0], v2, t[1][1]), d - 1) if s.p(0.5) else L(BOOL, 'TRUE')], (v1, v2))
            v = s.fresh()
            return N('choose', t, [s.sset(t, env, d - 1) if s.p(0.7) else s.dom(t), s.g(BOOL, s.bind(env, v, t), d - 1) if s.p(0.5) else L(BOOL, 'TRUE')], v)
        if s.p(0.06):
            src = s.rtype(1)
            return s.project(t, s.g(src, env, d - 1), src, env, d)
        return getattr(s, 'g_' + t[0])(t, env, d)

    def project(s, t, e, src, env, d):
        if src[0] == 'rec':
            for f, ft in src[1]:
                if ft == t: return N('dot', t, [e], f)
        if src[0] == 'fcn' and src[2] == t:
            dt = FDOM[src[1]][0]
            if dt[0] == 'tup' and s.p(0.5):
                k1 = L(dt[1][0], s.ch(['0', '1']))
                k2 = L(dt[1][1], s.ch(['0', '1']) if dt[1][1] == INT else s.ch(['"a"', '"b"']))
                return N('app2', t, [e, k1, k2])
            return N('app', t, [e, s.key(src[1], env, d - 1)])
        if src[0] == 'tup':
            for i, ft in enumerate(src[1]):
                if ft == t: return N('app', t, [e, L(INT, str(i + 1))])
        if src[0] == 'seq' and src[1] == t:
            return N('if', t, [N('bin', BOOL, [N('fn', INT, [e], 'Len'), L(INT, '0')], '>'), N('fn', t, [e], 'Head'), s.lit(t)])
        return s.leaf(t, env)

    def glet(s, t, env, d):
        nm = s.fresh('L')
        if env.get('en') and s.sp_vars and s.p(s.feat('act', 0.18, 0.55)):
            if s.p(0.5):
                body = N('enabled', BOOL, [s.subact(env)])
                e2 = s.bind(env, nm, BOOL)
                inn = s.g(t, e2, d - 1)
                if t == BOOL: inn = N('conj', BOOL, [N('ref', BOOL, (), nm), inn])
                return N('let', t, [body, inn], (nm, []))
            pn = s.fresh('p')
            body = N('if', t, [N('ref', BOOL, (), pn), s.g(t, env, d - 1), s.g(t, env, d - 1)])
            inn = N('call', t, [N('enabled', BOOL, [s.subact(env)])], nm)
            return N('let', t, [body, inn], (nm, [pn]))
        if s.p(0.3):
            pn = s.fresh('p')
            pt = s.ch(BASE)
            body = s.g(t, s.bind(env, pn, pt), d - 1)
            inn = N('call', t, [s.g(pt, env, d - 1)], nm)
            if s.p(0.5): inn = N('if', t, [s.g(BOOL, env, d - 1), inn, N('call', t, [s.g(pt, env, d - 1)], nm)])
            return N('let', t, [body, inn], (nm, [pn]))
        if s.p(0.35):
            bt = BOOL if t == BOOL or s.p(0.5) else t
            body = s.bigexp(bt, env, d)
        else:
            bt = s.rtype(1)
            body = s.g(bt, env, d - 1)
        e2 = s.bind(env, nm, bt)
        inn = s.g(t, e2, d - 1)
        if bt == t and s.p(0.5): inn = N('ref', t, (), nm)
        if bt == BOOL and t == BOOL: inn = N('conj', BOOL, [N('ref', BOOL, (), nm), inn])
        return N('let', t, [body, inn], (nm, []))

    def bigexp(s, t, env, d):
        ks = []
        while sum(len(R(k)) for k in ks) < 420:
            ks.append(s.g(t, env, max(d, 3)))
        if t == BOOL: return N(s.ch(['conj', 'disj']), BOOL, ks)
        e = ks[0]
        for k in ks[1:]: e = N('if', t, [s.g(BOOL, env, 1), e, k])
        return e

    def g_int(s, t, env, d):
        if s.f_lazy and s.p(0.12):
            v = s.fresh()
            dmn = s.ch(['Nat', 'Int'])
            f = N('fcn', ('fcn', dmn, INT), [L(('set', INT), dmn), s.g(INT, s.bind(env, v, INT), d - 1)], v)
            return N('app', INT, [f, L(INT, s.ch(['0', '1', '3']) if dmn == 'Nat' else s.ch(['0', '(-2)', '5']))])
        rfs = [x for x in s.defs if x.kind == 'recfn']
        if rfs and s.f_recdom and s.p(0.15):
            return N('fn', INT, [N('fn', ('set', rfs[0].params[0][1]), [N('ref', ('fcn',), (), s.ch(rfs).name)], 'DOMAIN ')], 'Cardinality')
        if s.p(s.feat('big64', 0.08, 0.3)):
            v = s.fresh()
            f = N('fcn', ('fcn', 'i01', INT), [L(('set', INT), s.ch(BIG64_INT)), N('bin', INT, [N('ref', INT, (), v), L(INT, '7')], '%')], v)
            return N('app', INT, [f, L(INT, s.ch(['1', '32', '64', '65']))])
        if s.p(s.feat('tupfcn', 0.08, 0.3)):
            v1, v2 = s.fresh(), s.fresh()
            f = N('tupfcn', ('fcn', 'ti01', INT), [L(('set', ('tup', (INT, INT))), '(0..1) \\X (0..1)'), s.g(INT, s.bind2(env, v1, INT, v2, INT), d - 1)], (v1, v2))
            if s.p(0.5): return N('app2', INT, [f, L(INT, s.ch(['0', '1'])), L(INT, s.ch(['0', '1']))])
            return N('app', INT, [f, L(('tup', (INT, INT)), s.ch(['<<0, 0>>', '<<0, 1>>', '<<1, 0>>', '<<1, 1>>']))])
        c = s.r.randrange(14)
        if c <= 3:
            op = s.ch(['+', '-', '*', '+', '-'])
            a, b = s.g(INT, env, d - 1), s.g(INT, env, d - 1)
            if s.p(0.08): b = L(INT, s.ch(BIG))
            return N('bin', INT, [a, b], op)
        if c == 4:
            dv = L(INT, s.ch(['1', '2', '3', '(-2)', '(-1)', '0'])) if s.p(0.6) else s.g(INT, env, d - 1)
            return N('bin', INT, [s.g(INT, env, d - 1), dv], s.ch(['\\div', '%']))
        if c == 5: return N('un', INT, [s.g(INT, env, d - 1)], '-')
        if c == 6: return N('fn', INT, [s.sset(s.rtype(1), env, d - 1)], 'Cardinality')
        if c == 7:
            if s.p(0.5):
                v = s.fresh()
                return N('fn', INT, [N('filter', ('set', INT), [s.sset(INT, env, d - 1), s.g(BOOL, s.bind(env, v, INT), d - 1)], v)], 'Cardinality')
            return N('fn', INT, [s.g(('seq', s.ch([INT, STR])), env, d - 1)], 'Len')
        if c == 8: return s.small(env)
        return s.leaf(INT, env)

    def g_bool(s, t, env, d):
        if s.f_sortseq and s.p(0.12):
            st = ('seq', s.ch([INT, STR]))
            q = s.g(st, env, d - 1)
            cmp = 'a < b' if st[1] == INT else 'Len(a) <= Len(b)'
            return N('bin', BOOL, [N('fn', st, [q, L(BOOL, 'LAMBDA a, b : ' + cmp)], 'SortSeq'), s.g(st, env, d - 1)], s.ch(['=', '#']))
        if s.f_any and s.p(0.1):
            u = s.rtype(1)
            c = s.r.randrange(4)
            if c == 0: return N('bin', BOOL, [s.g(u, env, d - 1), L(('set', u), 'Any')], s.ch(['\\in', '\\notin']))
            if c == 1: return L(BOOL, s.ch(['(Any = Any)', '(Any # Any)', '({Any} = {Any})']))
            if c == 2: return N('bin', BOOL, [N('setlit', ('set', u), [s.g(u, env, d - 1)]), L(('set', u), 'Any')], '\\subseteq')
            return N('bin', BOOL, [L(('set', u), 'Any'), s.g(u, env, d - 1)], s.ch(['=', '#']))
        ins = [i for i in s.insts if not env['c']]
        if ins and s.p(0.12):
            i = s.ch(ins)
            return N('call', BOOL, [s.g(i['kt'], env, d - 1)], i['ref'] + '!IsK')
        if s.f_lazy and s.p(0.06):
            v = s.fresh()
            return N('bin', BOOL, [s.g(INT, env, d - 1), N('fn', ('set', INT), [N('fcn', ('fcn', 'Nat', INT), [L(('set', INT), 'Nat'), N('ref', INT, (), v)], v)], 'DOMAIN ')], s.ch(['\\in', '\\notin']))
        rfs = [x for x in s.defs if x.kind == 'recfn']
        if rfs and s.f_recdom and s.p(0.08):
            x = s.ch(rfs)
            return N('bin', BOOL, [s.g(x.params[0][1], env, d - 1), N('fn', ('set', x.params[0][1]), [N('ref', ('fcn',), (), x.name)], 'DOMAIN ')], '\\in')
        if s.f_printt and s.p(0.08):
            u = s.rtype(1)
            while len(u) == 1: u = s.rtype(1)
            return N('bin', BOOL, [N('fn', STR, [s.g(u, env, d - 1)], 'ToString'), s.g(STR, env, d - 1)], s.ch(['=', '#']))
        if env.get('en') and s.sp_vars and s.p(s.feat('act', 0.08, 0.28)):
            return N('enabled', BOOL, [s.subact(env)])
        if s.p(s.feat('act', 0.05, 0.2)):
            u = s.rtype(1)
            return N('bin', BOOL, [N('fn', STR, [s.g(u, env, d - 1)], 'ToString'), N('fn', STR, [s.g(u, env, d - 1)], 'ToString')], s.ch(['=', '#']))
        c = s.r.randrange(16)
        if c <= 2:
            u = s.rtype(1)
            return N('bin', BOOL, [s.g(u, env, d - 1), s.g(u, env, d - 1)], s.ch(['=', '#', '=']))
        if c == 3: return N('bin', BOOL, [s.g(INT, env, d - 1), s.g(INT, env, d - 1)], s.ch(['<', '<=', '>', '>=']))
        if c == 4:
            u = s.rtype(1)
            return N('bin', BOOL, [s.g(u, env, d - 1), s.sset(u, env, d - 1)], s.ch(['\\in', '\\notin', '\\in']))
        if c == 5:
            u = s.rtype(0)
            return N('bin', BOOL, [s.sset(u, env, d - 1), s.sset(u, env, d - 1)], '\\subseteq')
        if c == 6: return N(s.ch(['conj', 'disj']), BOOL, [s.g(BOOL, env, d - 1) for _ in range(s.r.randrange(2, 4))])
        if c == 7: return N('un', BOOL, [s.g(BOOL, env, d - 1)], '~')
        if c == 8: return N('bin', BOOL, [s.g(BOOL, env, d - 1), s.g(BOOL, env, d - 1)], s.ch(['=>', '<=>']))
        if c in (9, 10):
            if s.p(s.feat('tupfcn', 0.25, 0.65)):
                tu = ('tup', (INT, s.ch([INT, STR])))
                v1, v2 = s.fresh(), s.fresh()
                dm = s.sset(tu, env, 0, False)
                return N(s.ch(['tupex', 'tupall']), BOOL, [dm, s.g(BOOL, s.bind2(env, v1, tu[1][0], v2, tu[1][1]), d - 1)], (v1, v2))
            u = s.rtype(1)
            v = s.fresh()
            dm = s.sset(u, env, d - 1)
            if s.p(0.15) and sz(u) <= 9: dm = s.dom(u)
            return N(s.ch(['ex', 'all']), BOOL, [dm, s.g(BOOL, s.bind(env, v, u), d - 1)], v)
        if c == 11:
            u = s.rtype(0)
            v = s.fresh()
            f = N('filter', ('set', u), [s.sset(u, env, d - 1), s.g(BOOL, s.bind(env, v, u), d - 1)], v)
            return N('bin', BOOL, [f, N('setlit', ('set', u), [])], s.ch(['#', '=']))
        if c == 12 and s.p(0.4): return s.mixed(env, d)
        if c == 12:
            u = s.ch([INT, STR, BOOL])
            return N('bin', BOOL, [s.g(u, env, d - 1), N('setlit', ('set', u), [s.lit(u) for _ in range(s.r.randrange(1, 4))])], s.ch(['\\in', '\\notin']))
        if c == 13 and s.seqpos:
            st = ('seq', s.ch([INT, STR]))
            return N('bin', BOOL, [s.g(st, env, d - 1), L(('set', st), 'Seq(' + R(s.dom(st[1])) + ')')], '\\in')
        if c == 13 and s.nonev: return N('bin', BOOL, [s.g(s.rtype(1), env, d - 1), N('ref', MV, (), 'NoVal')], s.ch(['=', '#']))
        return s.leaf(BOOL, env)

    def mixed(s, env, d):
        a, b = s.r.sample([INT, STR, BOOL, ('tup', (INT, INT)), ('set', INT), ('rec', (('a', INT), ('b', INT))), ('seq', STR)] + ([MV] if s.hasM else []), 2)
        if s.p(0.5): return N('bin', BOOL, [s.g(a, env, d - 1), s.g(b, env, d - 1)], s.ch(['=', '#']))
        return N('bin', BOOL, [s.g(a, env, d - 1), N('setlit', ('set', b), [s.lit(b), s.lit(a)] if s.p(0.5) else [s.lit(b)])], s.ch(['\\in', '\\notin']))

    def g_str(s, t, env, d):
        if s.p(s.feat('act', 0.25, 0.55)):
            return N('fn', STR, [s.g(s.rtype(1), env, d - 1)], 'ToString')
        return s.leaf(t, env)

    def g_mv(s, t, env, d): return s.leaf(t, env)

    def g_mix(s, t, env, d): return s.leaf(t, env)

    def g_set(s, t, env, d): return s.sset(t[1], env, d)

    def g_fcn(s, t, env, d):
        c = s.r.randrange(5)
        dt, dtext, ks = FDOM[t[1]]
        if c <= 1:
            if dt[0] == 'tup':
                v1, v2 = s.fresh(), s.fresh()
                if s.p(0.65):
                    return N('tupfcn', t, [L(('set', dt), dtext), s.g(t[2], s.bind2(env, v1, dt[1][0], v2, dt[1][1]), d - 1)], (v1, v2))
                d1, d2 = dtext.split(' \\X ')
                return N('multifcn', t, [L(('set', dt[1][0]), d1), L(('set', dt[1][1]), d2), s.g(t[2], s.bind2(env, v1, dt[1][0], v2, dt[1][1]), d - 1)], (v1, v2))
            v = s.fresh()
            return N('fcn', t, [L(('set', dt), dtext), s.g(t[2], s.bind(env, v, dt), d - 1)], v)
        if c <= 3: return s.gexcept(t, s.g(t, env, d - 1), env, d)
        if s.p(0.5): return N('bin', t, [N('bin', t, [s.key(t[1], env, d - 1), s.g(t[2], env, d - 1)], ':>'), s.g(t, env, d - 1)], '@@')
        return s.leaf(t, env)

    def gexcept(s, t, base, env, d):
        paths, kids = [], [base]
        kenv = dict(env)
        kenv['b'] = [b for b in env['b'] if b[0] != '@']
        for _ in range(1 if s.p(0.7) else 2):
            path, ct = [], t
            while True:
                if ct[0] == 'fcn':
                    path.append(('[',))
                    kids.append(s.key(ct[1], kenv, d - 1))
                    ct = ct[2]
                elif ct[0] == 'rec':
                    f, ft = s.ch(ct[1])
                    path.append(('.' + f,))
                    ct = ft
                else: break
                if ct[0] not in ('fcn', 'rec') or s.p(0.5): break
            paths.append(path)
            kids.append(s.g(ct, s.bind(env, '@', ct), d - 1))
        return N('except', t, kids, paths)

    def g_rec(s, t, env, d):
        if s.p(0.5): return N('rec', t, [s.g(ft, env, d - 1) for _, ft in t[1]], [f for f, _ in t[1]])
        if s.p(0.7): return s.gexcept(t, s.g(t, env, d - 1), env, d)
        return s.leaf(t, env)

    def g_tup(s, t, env, d):
        if s.p(0.7): return N('tup', t, [s.g(ft, env, d - 1) for ft in t[1]])
        return s.leaf(t, env)

    def g_seq(s, t, env, d):
        if s.f_sortseq and s.p(0.2):
            cmp = s.ch(['a < b', 'a <= b', 'a > b']) if t[1] == INT else s.ch(['a < b', 'Len(a) < Len(b)', 'Len(a) <= Len(b)', 'a # b'])
            return N('fn', t, [s.g(t, env, d - 1), L(BOOL, 'LAMBDA a, b : ' + cmp)], 'SortSeq')
        c = s.r.randrange(7)
        if c == 0: return N('tup', t, [s.g(t[1], env, d - 1) for _ in range(s.r.randrange(0, 3))])
        if c == 1: return N('fn', t, [s.g(t, env, d - 1), s.g(t[1], env, d - 1)], 'Append')
        if c == 2:
            q = s.g(t, env, d - 1)
            if s.p(0.85): return N('if', t, [N('bin', BOOL, [q, N('tup', t, [])], '='), N('tup', t, []), N('fn', t, [q], 'Tail')])
            return N('fn', t, [q], 'Tail')
        if c == 3: return N('bin', t, [s.g(t, env, d - 1), s.g(t, env, d - 1)], '\\o')
        if c == 4:
            q = s.g(t, env, d - 1)
            m, n = s.small(env), s.small(env)
            if s.p(0.8): return N('if', t, [N('bin', BOOL, [n, N('fn', INT, [q], 'Len')], '<='), N('fn', t, [q, L(INT, '1'), n], 'SubSeq'), q])
            return N('fn', t, [q, m, n], 'SubSeq')
        return s.leaf(t, env)

    def vtype(s):
        if s.f_mixed and s.p(0.45):
            k = s.ch(list(MIX)) if s.p(0.85) else 'ism'
            return ('mix', k), MIX[k][0], False
        if s.f_subr and s.p(0.4):
            rt = s.ch([INT, INT, STR])
            k = s.ch(['ab', 'i01', 'bool'])
            return ('fcn', k, ('set', rt)), '[' + FDOM[k][1] + ' -> SUBSET ' + s.ch(SUBR[rt]) + ']', False
        if s.profile == 'symcon' and s.hasM and s.p(0.45):
            k = s.r.randrange(3)
            if k == 0: return MV, 'M', False
            if k == 1: return ('set', MV), None, False
            return ('fcn', 'M', BOOL), None, False
        if s.p(s.feat('big64', 0.1, 0.5)):
            if s.p(0.65): return INT, s.ch(['0..65', '0..70', '-33..33']), True
            return STR, BIG64_STR, True
        if s.p(s.feat('tupfcn', 0.1, 0.4)):
            return ('fcn', s.ch(['ti01', 'tis']), BOOL), None, False
        c = s.r.randrange(12)
        if c <= 2: return INT, s.ch(['0..2', '0..3', '-1..1', '0..1', '{0, 2147483647}', '{-2147483647 - 1, 0}', '{0, 255, 256}', '{0, 65535, 65536}']), False
        if c == 3: return BOOL, 'BOOLEAN', False
        if c == 4: return STR, '{"a", "b", "c"}', False
        if c == 5 and s.hasM: return MV, 'M', False
        t = s.rtype(1)
        while len(t) == 1 or sz(t) > 16 or sz(t) < 3: t = s.rtype(1)
        return t, None, False

    def small_dom(s, t, dm, is_big):
        if not is_big: return dm
        if t == INT: return L(('set', INT), s.ch(['{0, 1, 64, 65}', '{0, 32, 65}', '{-33, 0, 33}']))
        return L(('set', STR), '{"s0", "s31", "s64", "s65"}')

    def build(s):
        sp = Spec()
        s.defs, s.consts = [], []
        s.insts = []
        for f in FEATS: setattr(s, 'f_' + f, s.on(f))
        s.hasM = s.f_symlive or s.p(0.85 if s.profile == 'symcon' else 0.4)
        s.seqpos = s.p(0.5)
        s.nonev = s.p(0.08)
        sp.hasM, sp.nonev = s.hasM, s.nonev
        sp.nonev_override = s.p(0.8)
        sp.cfgconst = []
        sp.consts = []
        if s.p(0.3):
            sp.consts.append('N')
            sp.cfgconst.append('N = ' + s.ch(['1', '2', '3']))
            s.consts.append('N')
        if s.p(0.15):
            sp.consts.append('K')
            v = s.ch(['0', '1', '2'])
            s.defs.append(Def('KDef', [], INT, L(INT, v), 'const'))
            sp.cfgconst.append('K <- KDef')
            s.consts.append('K')
        nv = s.ch([1, 1, 2, 2, 2, 3])
        sp.vars = []
        big_flags = []
        for i in range(nv):
            t, dt, is_big = (MV, 'M', False) if i == 0 and s.f_symlive else s.vtype()
            sp.vars.append(('x' + str(i + 1), t, L(('set', t), dt) if dt else s.dom(t)))
            big_flags.append(is_big)
        s.sp_vars = sp.vars
        sp.mx = any(t[0] == 'mix' for _, t, _ in sp.vars)
        sp.lib = s.f_lib
        sp.insts = []
        if s.f_inst:
            for i, (n, t, dm) in enumerate(sp.vars):
                if i > 0 and s.p(0.5): continue
                kt = s.ch([INT, STR, BOOL])
                par = s.p(0.4)
                nm = ('P' if par else 'I') + str(i + 1)
                kx = R(s.lit(kt))
                ref = nm + '(' + kx + ')' if par else nm
                sp.insts.append({'name': nm, 'var': n, 'kt': kt, 'k': kx, 'par': par})
                s.insts.append({'ref': ref, 'vt': t, 'kt': kt, 'var': n})
        venv = {'b': [], 'v': [(n, t) for n, t, _ in sp.vars], 'c': False, 'en': True}
        ienv = {'b': [], 'v': [(n, t) for n, t, _ in sp.vars], 'c': False, 'en': False}
        cenv = {'b': [], 'v': [], 'c': True, 'en': False}
        for _ in range(s.r.randrange(0, 5)):
            s.mkdef(ienv, cenv)
        if s.f_recdom: s.mkdef(ienv, cenv, rec=s.ch([3, 4]))
        if s.p(0.15):
            s.defs.append(Def('Bound', [], INT, L(INT, '3'), 'const'))
            s.defs.append(Def('MCBound', [], INT, L(INT, s.ch(['1', '2'])), 'const'))
            sp.cfgconst.append('Bound <- MCBound')
        sp.init, sp.initchk = [], []
        for (n, t, dm), is_big in zip(sp.vars, big_flags):
            sdm = s.small_dom(t, dm, is_big)
            if is_big:
                sp.init.append(N('bin', BOOL, [N('ref', t, (), n), sdm], '\\in'))
                sp.initchk.append(N('bin', BOOL, [N('ref', t, (), n), dm], '\\in'))
            elif s.p(0.45):
                v = s.fresh()
                sp.init.append(N('bin', BOOL, [N('ref', t, (), n), N('choose', t, [dm, L(BOOL, 'TRUE')], v)], '='))
            elif s.p(0.65): sp.init.append(N('bin', BOOL, [N('ref', t, (), n), dm], '\\in'))
            elif s.p(0.4):
                sp.init.append(N('bin', BOOL, [N('ref', t, (), n), s.g(t, cenv, 2)], '='))
                if s.p(0.5): sp.initchk.append(N('bin', BOOL, [N('ref', t, (), n), dm], '\\in'))
            else:
                v = s.fresh()
                e2 = s.bind(cenv, v, t)
                sp.init.append(N('bin', BOOL, [N('ref', t, (), n), N('filter', ('set', t), [dm, N('disj', BOOL, [s.g(BOOL, e2, 2), s.g(BOOL, e2, 2)])], v)], '\\in'))
        sp.init += sp.initchk
        if s.p(0.1): sp.init.append(s.g(BOOL, ienv, 2))
        sp.initop = None
        if s.f_initop:
            k = min(len(sp.vars), s.ch([1, 2]))
            ps = ['q' + str(j + 1) for j in range(k)]
            body = ' /\\ '.join([sp.vars[j][0] + ' = ' + ps[j] for j in range(k)] + [R(x) for x in sp.init[k:]] or ['TRUE'])
            sp.initop = ('InitOp(' + ', '.join(ps) + ') == ' + body,
                         '\\E ' + ', '.join(ps[j] + ' \\in ' + R(sp.vars[j][2]) for j in range(k)) + ' : InitOp(' + ', '.join(ps) + ')')
        sp.actions = [s.action(sp, venv, big_flags) for _ in range(s.r.randrange(1, 5))]
        sp.extra_defs = []
        if s.f_actfn:
            k = min(len(sp.vars), s.ch([1, 2, 2, 3]))
            ps = ['p' + str(j + 1) for j in range(k)]
            body = ' /\\ '.join([sp.vars[j][0] + "' = " + ps[j] for j in range(k)] + ['UNCHANGED ' + n for n, _, _ in sp.vars[k:]])
            nm = 'Move' + str(len(sp.extra_defs) + 1)
            sp.extra_defs.append(nm + '(' + ', '.join(ps) + ') == ' + body)
            sp.actions.append(L(BOOL, '(\\E ' + ', '.join(ps[j] + ' \\in ' + R(sp.vars[j][2]) for j in range(k)) + ' : ' + nm + '(' + ', '.join(ps) + '))'))
        if s.f_recact:
            def alt():
                return R(s.action(sp, venv, big_flags))
            nm = 'RA' + str(len(sp.extra_defs) + 1)
            if s.p(0.5):
                sp.extra_defs.append('RECURSIVE ' + nm + '(_)\n' + nm + '(rn) == IF rn <= 0 THEN ' + alt() + ' ELSE (' + alt() + ' \\/ ' + nm + '(rn - 1))')
            else:
                nb = nm + 'b'
                sp.extra_defs.append('RECURSIVE ' + nm + '(_), ' + nb + '(_)\n' + nm + '(rn) == IF rn <= 0 THEN ' + alt() + ' ELSE (' + alt() + ' \\/ ' + nb + '(rn - 1))\n'
                                     + nb + '(rn) == IF rn <= 0 THEN ' + alt() + ' ELSE ' + nm + '(rn - 1)')
            sp.actions.append(L(BOOL, nm + '(' + s.ch(['1', '2', '3']) + ')'))
        sp.tprime = s.f_tprime
        sp.view = None
        D = 3
        sp.invs = []
        probe = s.p(0.5)
        for _ in range(s.r.randrange(0, 4)):
            c = 0 if probe else s.r.randrange(10)
            if c < 4:
                ps = [N('bin', BOOL, [N('ref', t, (), n), s.lit(t) if s.p(0.5) else s.g(t, venv, 1)], '=') for n, t, _ in s.r.sample(sp.vars, s.r.randrange(1, len(sp.vars) + 1))]
                sp.invs.append(N('un', BOOL, [N('conj', BOOL, ps)], '~'))
            elif c < 7: sp.invs.append(N('disj', BOOL, [s.stateexp(venv, D) for _ in range(3)]))
            elif c < 8: sp.invs.append(N('bin', BOOL, [s.stateexp(venv, 2), s.stateexp(venv, D)], '=>'))
            else: sp.invs.append(s.stateexp(venv, D))
        sp.typeok = s.p(0.5)
        penv = dict(ienv)
        penv['v'] = ienv['v'] + [(n + "'", t) for n, t, _ in sp.vars]
        sp.actprop = s.stateexp(penv, 2) if s.p(0.15) else None
        sp.constraint = s.stateexp(venv, 2) if s.p(0.55 if s.profile == 'symcon' else 0.14) else None
        sp.actcon = s.stateexp(penv, 2) if s.p(0.45 if s.profile == 'symcon' else 0.10) else None
        sp.deadlock = s.p(0.4)
        sp.sym = s.hasM and (s.f_symlive or s.p(0.8 if s.profile == 'symcon' else 0.5)) and any('mv' in repr(t) for _, t, _ in sp.vars)
        sp.live = None
        if (not sp.sym or s.f_symlive) and s.p(0.85 if s.profile == 'liveness' or s.f_symlive else 0.3):
            fair = []
            for i in range(len(sp.actions)):
                if s.p(0.4): fair.append((s.ch(['WF', 'SF']), 'A' + str(i + 1)))
            if len(sp.actions) >= 2 and s.p(s.feat('liveness', 0.2, 0.45)):
                fair.append((s.ch(['WF', 'SF']), 'A1 \\/ A2'))
            if not fair or s.p(0.3): fair.append(('WF', 'Next'))
            P, Q = s.stateexp(venv, 2), s.stateexp(venv, 2)
            form = s.r.randrange(5 if s.profile == 'base' else 9)
            sp.live = (fair, form, P, Q)
        if s.f_view and not sp.live and not sp.sym:
            ks = s.r.sample(sp.vars, s.r.randrange(1, len(sp.vars) + 1))
            parts = [N('ref', t, (), n) for n, t, _ in ks]
            if s.p(0.3): parts.append(s.stateexp(venv, 1))
            sp.view = N('tup', ('tup', tuple(x.t for x in parts)), parts)
        sp.spec = sp.live is not None or s.p(0.15)
        sp.defs = s.defs
        return sp

    def stateexp(s, venv, d):
        names = {n for n, _ in venv['v']}
        for _ in range(8):
            e = s.g(BOOL, venv, d)
            if fv(e) & names: return e
        n, t = s.ch(venv['v'])
        return N('conj', BOOL, [e, N('bin', BOOL, [N('ref', t, (), n), s.lit(t)], '#')])

    def mkdef(s, venv, cenv, rec=None):
        i = len(s.defs) + 1
        c = 9 if rec is not None else s.r.randrange(10)
        lvl = 'const' if s.p(0.4) else 'state'
        env = cenv if lvl == 'const' else venv
        if c <= 2:
            t = s.rtype(1)
            if t == INT and s.p(0.6) and lvl == 'state':
                vs = [n for n, tt in venv['v'] if tt == INT]
                body = N('bin', INT, [s.g(INT, env, 2), s.g(INT, env, 1) if not vs else N('ref', INT, (), s.ch(vs))], '*')
            else: body = s.g(t, env, 3)
            s.defs.append(Def('D' + str(i), [], t, body, lvl))
        elif c <= 5:
            ps = [(s.fresh('a'), s.rtype(1)) for _ in range(s.r.randrange(1, 3))]
            t = s.rtype(1)
            e2 = dict(env)
            e2['b'] = env['b'] + ps
            s.defs.append(Def('Op' + str(i), ps, t, s.g(t, e2, 3), lvl))
        elif c == 6:
            t = s.rtype(1)
            ps = [(s.fresh('a'), BOOL), (s.fresh('a'), t), (s.fresh('a'), t)]
            body = N('if', t, [N('ref', BOOL, (), ps[0][0]), N('ref', t, (), ps[1][0]), N('ref', t, (), ps[2][0])])
            if s.p(0.4): body = N('case', t, [N('ref', BOOL, (), ps[0][0]), N('ref', t, (), ps[1][0]), N('ref', t, (), ps[2][0])])
            s.defs.append(Def('Sel' + str(i), ps, t, body, 'const', 'lazy'))
        else:
            k = s.r.randrange(5) if rec is None else rec
            nm = 'R' + str(i)
            if k == 0:
                txt = f'RECURSIVE {nm}(_)\n{nm}(S) == IF S = {{}} THEN 0 ELSE LET e == CHOOSE e \\in S : TRUE IN e + {nm}(S \\ {{e}})'
                s.defs.append(Def(nm, [('S', ('set', INT))], INT, None, 'const', 'rec', txt))
            elif k == 1:
                txt = f'RECURSIVE {nm}(_, _)\n{nm}(q, v) == IF q = <<>> THEN 0 ELSE (IF Head(q) = v THEN 1 ELSE 0) + {nm}(Tail(q), v)'
                s.defs.append(Def(nm, [('q', ('seq', INT)), ('v', INT)], INT, None, 'const', 'rec', txt))
            elif k == 2:
                txt = f'RECURSIVE {nm}(_)\n{nm}(n) == IF n <= 0 THEN 1 ELSE n * {nm}(n - 1)'
                s.defs.append(Def(nm, [('n', INT)], INT, None, 'const', 'rec', txt))
            elif k == 3:
                txt = f'{nm}[n \\in 0..6] == IF n = 0 THEN 1 ELSE n * {nm}[n - 1]'
                s.defs.append(Def(nm, [('n', INT)], INT, None, 'const', 'recfn', txt))
            else:
                txt = f'{nm}[S \\in SUBSET (0..2)] == IF S = {{}} THEN 0 ELSE 1 + {nm}[S \\ {{CHOOSE e \\in S : TRUE}}]'
                s.defs.append(Def(nm, [('S', ('set', INT))], INT, None, 'const', 'recfn', txt))

    def action(s, sp, venv, big_flags):
        env = venv
        ex = None
        if s.p(0.3):
            u = s.rtype(0)
            v = s.fresh()
            ex = (v, s.sset(u, venv, 1, allow_big=False))
            env = s.bind(venv, v, u)
        conj = []
        if s.p(0.45): conj.append(s.g(BOOL, env, 2))
        checks = []
        for (n, t, dm), is_big in zip(sp.vars, big_flags):
            c = s.r.randrange(10)
            ref = N('ref', t, (), n + "'")
            sdm = s.small_dom(t, dm, is_big)
            if is_big:
                if c <= 4:
                    conj.append(N('bin', BOOL, [ref, sdm], '\\in'))
                    checks.append(N('bin', BOOL, [ref, dm], '\\in'))
                elif c <= 7:
                    conj.append(N('bin', BOOL, [ref, s.g(t, env, 2)], '='))
                    checks.append(N('bin', BOOL, [ref, dm], '\\in'))
                else:
                    conj.append(L(BOOL, 'UNCHANGED ' + n))
                continue
            if c <= 1: c = 7
            if c <= 4:
                conj.append(N('bin', BOOL, [ref, s.g(t, env, 3)], '='))
                checks.append(N('bin', BOOL, [ref, dm], '\\in'))
            elif c == 5:
                v = s.fresh()
                conj.append(N('bin', BOOL, [ref, N('filter', ('set', t), [dm, s.g(BOOL, s.bind(env, v, t), 2)], v)], '\\in'))
            elif c == 6:
                conj.append(N('if', BOOL, [s.g(BOOL, env, 2), N('bin', BOOL, [ref, s.g(t, env, 2)], '='), N('bin', BOOL, [ref, s.g(t, env, 2)], '=')]))
                checks.append(N('bin', BOOL, [ref, dm], '\\in'))
            elif c == 7:
                conj.append(N('bin', BOOL, [ref, dm], '\\in'))
            else:
                conj.append(L(BOOL, 'UNCHANGED ' + n))
        conj += checks
        if s.f_printt and s.p(0.3):
            u = s.rtype(1)
            conj.insert(0, N('fn', BOOL, [N('tup', ('tup', (STR, u)), [L(STR, '"P"'), s.g(u, env, 2)])], 'PrintT'))
        for i in s.insts:
            un = L(BOOL, 'UNCHANGED ' + i['var'])
            for j, c in enumerate(conj):
                if c.op == 'lit' and c.d == un.d and s.p(0.6): conj[j] = L(BOOL, i['ref'] + '!Keep')
                elif c.op == 'bin' and c.d == '=' and c.k[0].op == 'ref' and c.k[0].d == i['var'] + "'" and s.p(0.4):
                    conj[j] = N('call', BOOL, [c.k[1]], i['ref'] + '!Set')
        if s.p(0.15):
            penv = dict(s.no_en(env))
            penv['v'] = env['v'] + [(n + "'", t) for n, t, _ in sp.vars]
            conj.append(s.g(BOOL, penv, 2))
        body = N('conj', BOOL, conj)
        if s.p(s.feat('act', 0.12, 0.45)):
            sub = s.ch([n for n, _, _ in sp.vars] + ['vars'])
            body = N(s.ch(['angle', 'angle', 'square']), BOOL, [body, L(BOOL, sub)])
        if ex: body = N('ex', BOOL, [ex[1], body], ex[0])
        return body


FEATURE_RE = [
    ('view', r'^VIEW View$'), ('instance', r'== INSTANCE FzI'), ('instance_param', r'\(k\) == INSTANCE FzI'),
    ('library', r'EXTENDS .*FzL'), ('recursive_action', r'^RECURSIVE RA\d+\(_\)$'),
    ('mutual_action', r'^RECURSIVE RA\d+\(_\), RA\d+b'), ('recfn_domain', r'DOMAIN \(R\d+\)'),
    ('symmetry_liveness', r'^SYMMETRY Sym$(?=(?:.|\n)*^PROPERTY Live$)|^PROPERTY Live$(?=(?:.|\n)*^SYMMETRY Sym$)'), ('mixed_universe', r'\bMX\b'),
    ('int_string_mv', r'\{0, "a", MX\}'), ('typeok_prime', r"TypeOK'"), ('fcn_to_subset', r'-> SUBSET '),
    ('any', r'\bAny\b'), ('sortseq', r'SortSeq\('), ('tostring', r'ToString\('), ('printt', r'PrintT\('),
    ('lazy_fcn', r'\\in (Nat|Int) \|->'), ('action_fn', r'^Move\d+\('), ('action_fn_multi', r'^Move\d+\(p1, p2'),
    ('init_op', r'^InitOp\('),
]


def features(sp):
    t, c = render(sp)
    txt = t + c
    return [k for k, rx in FEATURE_RE if re.search(rx, txt, re.M)]


def files(sp):
    t, c = render(sp)
    fs = {'Fz.tla': t, 'Fz.cfg': c}
    if getattr(sp, 'insts', None): fs['FzI.tla'] = INNER
    if getattr(sp, 'lib', False): fs[os.path.join('lib', 'FzL.tla')] = LIB
    return fs


def write(sp, d):
    for k, v in files(sp).items():
        os.makedirs(os.path.dirname(os.path.join(d, k)), exist_ok=True)
        open(os.path.join(d, k), 'w').write(v)


def render(sp, name='Fz'):
    ext = 'EXTENDS Naturals, Integers, Sequences, FiniteSets, TLC' + (', FzL' if getattr(sp, 'lib', False) else '')
    out = ['---- MODULE ' + name + ' ----', ext]
    cs = list(sp.consts) + (['M'] if sp.hasM else []) + (['MX'] if getattr(sp, 'mx', False) else [])
    if cs: out.append('CONSTANTS ' + ', '.join(cs))
    vs = [n for n, _, _ in sp.vars]
    out.append('VARIABLES ' + ', '.join(vs))
    out.append('vars == <<' + ', '.join(vs) + '>>')
    for i in getattr(sp, 'insts', []):
        if i['par']: out.append(i['name'] + '(k) == INSTANCE FzI WITH K <- k, a <- ' + i['var'])
        else: out.append(i['name'] + ' == INSTANCE FzI WITH K <- ' + i['k'] + ', a <- ' + i['var'])
    if sp.nonev: out.append('NoVal == CHOOSE v : v \\notin {"a", "b"}')
    for d in sp.defs:
        if d.pre: out.append(d.pre)
        else: out.append(d.name + ('(' + ', '.join(p for p, _ in d.params) + ')' if d.params else '') + ' == ' + R(d.body))
    out.append('TypeOK == ' + ' /\\ '.join(n + ' \\in ' + R(dm) for n, _, dm in sp.vars))
    io = getattr(sp, 'initop', None)
    if io:
        out.append(io[0])
        out.append('Init == ' + io[1])
    else: out.append('Init == ' + R(N('conj', BOOL, sp.init)))
    out += getattr(sp, 'extra_defs', [])
    for i, a in enumerate(sp.actions): out.append('A' + str(i + 1) + ' == ' + R(a))
    nx = ' \\/ '.join('A' + str(i + 1) for i in range(len(sp.actions))) if sp.actions else 'FALSE'
    if getattr(sp, 'tprime', False): nx = '(' + nx + ") /\\ TypeOK'"
    out.append('Next == ' + nx)
    if getattr(sp, 'view', None) is not None: out.append('View == ' + R(sp.view))
    for i, e in enumerate(sp.invs): out.append('Inv' + str(i + 1) + ' == ' + R(e))
    if sp.actprop: out.append('ActProp == [][' + R(sp.actprop) + ']_vars')
    if sp.constraint: out.append('Constr == ' + R(sp.constraint))
    if sp.actcon: out.append('ActConstr == ' + R(sp.actcon))
    if sp.sym: out.append('Sym == Permutations(M)')
    fair = ''
    if sp.live:
        fl, form, P, Q = sp.live
        na = len(sp.actions)
        fparts = []
        for k, a in fl:
            if a == 'Next': fparts.append(' /\\ ' + k + '_vars(Next)')
            elif a == 'A1 \\/ A2':
                if na >= 2: fparts.append(' /\\ ' + k + '_vars(A1 \\/ A2)')
            elif a.startswith('A') and int(a[1:]) <= na:
                fparts.append(' /\\ ' + k + '_vars(' + a + ')')
        fair = ''.join(fparts)
        p, q = R(P), R(Q)
        a1 = 'A1' if na >= 1 else 'Next'
        forms = [
            '<>' + p,
            '[]<>' + p,
            p + ' ~> ' + q,
            '<>[]' + p,
            '[](' + p + ' => <>' + q + ')',
            '<><<' + a1 + '>>_vars',
            '[]<><<Next>>_vars',
            '([]<>(ENABLED ' + a1 + ') \\/ <>[]' + p + ')',
            '((' + p + ' ~> ' + q + ') /\\ []<>' + p + ')',
        ]
        out.append('Live == ' + forms[form % len(forms)])
    out.append('Spec == Init /\\ [][Next]_vars' + fair)
    out.append('====')
    cfg = []
    for c in sp.cfgconst: cfg.append('CONSTANT ' + c)
    if sp.hasM: cfg.append('CONSTANT M = {m1, m2, m3}')
    if getattr(sp, 'mx', False): cfg.append('CONSTANT MX = MX')
    if sp.nonev and sp.nonev_override: cfg.append('CONSTANT NoVal = NoVal')
    if sp.spec: cfg.append('SPECIFICATION Spec')
    else: cfg += ['INIT Init', 'NEXT Next']
    if sp.typeok: cfg.append('INVARIANT TypeOK')
    for i in range(len(sp.invs)): cfg.append('INVARIANT Inv' + str(i + 1))
    if sp.actprop: cfg.append('PROPERTY ActProp')
    if sp.live: cfg.append('PROPERTY Live')
    if sp.constraint: cfg.append('CONSTRAINT Constr')
    if sp.actcon: cfg.append('ACTION_CONSTRAINT ActConstr')
    if sp.sym: cfg.append('SYMMETRY Sym')
    if getattr(sp, 'view', None) is not None: cfg.append('VIEW View')
    if not sp.deadlock: cfg.append('CHECK_DEADLOCK FALSE')
    return '\n'.join(out) + '\n', '\n'.join(cfg) + '\n'


def generate(seed, profile='all'):
    return Gen(seed, profile).build()


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('--seed', type=int, default=1)
    ap.add_argument('--profile', choices=PROFILES, default='all')
    ap.add_argument('--cfg', action='store_true')
    a = ap.parse_args()
    t, c = render(generate(a.seed, a.profile))
    print(c if a.cfg else t, end='')
