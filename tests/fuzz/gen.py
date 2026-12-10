import random, copy

INT, BOOL, STR, MV = ('int',), ('bool',), ('str',), ('mv',)
BASE = [INT, BOOL, STR]
FDOM = {'i01': (INT, '0..1', ['0', '1']), 'i12': (INT, '1..2', ['1', '2']), 'ab': (STR, '{"a", "b"}', ['"a"', '"b"']),
        'bool': (BOOL, 'BOOLEAN', ['TRUE', 'FALSE']), 'M': (MV, 'M', None)}
BIG = ['2147483647', '2147483646', '65536', '46341', '1073741824', '(-2147483647 - 1)', '(-2147483647)']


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
    if o == 'choose': return '(CHOOSE ' + d + ' \\in ' + R(k[0]) + ' : ' + R(k[1]) + ')'
    if o == 'filter': return '{' + d + ' \\in ' + R(k[0]) + ' : ' + R(k[1]) + '}'
    if o == 'map': return '{' + R(k[1]) + ' : ' + d + ' \\in ' + R(k[0]) + '}'
    if o == 'fcn': return '[' + d + ' \\in ' + R(k[0]) + ' |-> ' + R(k[1]) + ']'
    if o == 'setlit': return '{' + ', '.join(R(c) for c in k) + '}'
    if o == 'tup': return '<<' + ', '.join(R(c) for c in k) + '>>'
    if o == 'rec': return '[' + ', '.join(f + ' |-> ' + R(c) for f, c in zip(d, k)) + ']'
    if o == 'recset': return '[' + ', '.join(f + ' : ' + R(c) for f, c in zip(d, k)) + ']'
    if o == 'app': return R(k[0]) + '[' + R(k[1]) + ']'
    if o == 'dot': return R(k[0]) + '.' + d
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
    def __init__(s, seed):
        s.r = random.Random(seed)
        s.seed = seed
        s.n = 0

    def p(s, x): return s.r.random() < x
    def ch(s, xs): return s.r.choice(xs)

    def fresh(s, b='v'):
        s.n += 1
        return b + str(s.n)

    def rtype(s, d=1, mv=True):
        bs = BASE + ([MV] if mv and s.hasM else [])
        if d <= 0 or s.p(0.5): return s.ch(bs)
        c = s.r.randrange(5)
        if c == 0: return ('set', s.ch(bs) if s.p(0.8) else ('tup', (INT, STR)))
        if c == 1: return ('fcn', s.ch([k for k in FDOM if k != 'M' or s.hasM]), s.ch(bs))
        if c == 2: return ('rec', (('a', s.ch(bs)), ('b', s.ch(bs))))
        if c == 3: return ('tup', (s.ch(bs), s.ch(bs)))
        return ('seq', s.ch([INT, STR]))

    def dom(s, t):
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
        if t == INT: return L(t, s.ch(['0', '0', '1', '1', '2', '3', '(-1)']) if not s.p(0.04) else s.ch(BIG))
        if t == BOOL: return L(t, s.ch(['TRUE', 'FALSE']))
        if t == STR: return L(t, s.ch(['"a"', '"b"', '"c"', '""']))
        if t == MV: return N('choose', t, [L(('set', MV), 'M'), L(BOOL, 'TRUE')], s.fresh())
        if t[0] == 'set':
            return N('setlit', t, [s.lit(t[1]) for _ in range(s.r.randrange(0, 3))])
        if t[0] == 'fcn':
            dt, dtext, ks = FDOM[t[1]]
            v = s.fresh()
            return N('fcn', t, [L(('set', dt), dtext), s.lit(t[2])], v)
        if t[0] == 'rec': return N('rec', t, [s.lit(t[1][0][1]), s.lit(t[1][1][1])], ['a', 'b'])
        if t[0] == 'tup': return N('tup', t, [s.lit(t[1][0]), s.lit(t[1][1])])
        if t[0] == 'seq': return N('tup', t, [s.lit(t[1]) for _ in range(s.r.randrange(0, 3))])

    def leaf(s, t, env):
        refs = [n for n, tt in env['b'] + env['v'] if tt == t]
        if refs and s.p(0.7): return N('ref', t, (), s.ch(refs))
        consts = [d for d in s.defs if d.rt == t and not d.params and (d.level == 'const' or not env['c'])]
        if consts and s.p(0.3): return N('call', t, (), s.ch(consts).name)
        if t == INT and s.consts and s.p(0.2): return N('ref', t, (), s.ch(s.consts))
        return s.lit(t)

    def small(s, env):
        c = s.r.randrange(6)
        refs = [n for n, tt in env['b'] + env['v'] if tt == INT]
        if c == 0 and refs: return N('bin', INT, [N('ref', INT, (), s.ch(refs)), L(INT, '3')], '%')
        if c == 1 and s.consts: return N('ref', INT, (), s.ch(s.consts))
        if c == 2: return N('fn', INT, [s.sset(INT, env, 0)], 'Cardinality')
        return L(INT, str(s.ch([0, 1, 2, 3])))

    def sset(s, t, env, d):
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
        if c == 0: return N('bin', st, [s.sset(t, env, d - 1), s.sset(t, env, d - 1)], s.ch(['\\cup', '\\cap', '\\']))
        if c == 1:
            v = s.fresh()
            return N('filter', st, [s.sset(t, env, d - 1), s.g(BOOL, s.bind(env, v, t), d - 1)], v)
        if c == 2:
            u = s.ch(BASE + ([MV] if s.hasM else []))
            v = s.fresh()
            return N('map', st, [s.sset(u, env, d - 1), s.g(t, s.bind(env, v, u), d - 1)], v)
        if c == 3 and t[0] == 'set' and sz(t[1]) <= 3: return N('fn', st, [s.sset(t[1], env, 0)], 'SUBSET ')
        if c == 4: return N('fn', st, [s.sset(st, env, d - 1)], 'UNION ')
        if c == 5 and t[0] == 'tup': return N('bin', st, [s.sset(t[1][0], env, 0), s.sset(t[1][1], env, 0)], '\\X')
        if c == 6:
            fs = [k for k in FDOM if FDOM[k][0] == t and (k != 'M' or s.hasM)]
            if fs: return N('fn', st, [s.g(('fcn', s.ch(fs), s.ch(BASE)), env, d - 1)], 'DOMAIN ')
        if c == 7: return N('if', st, [s.g(BOOL, env, d - 1), s.sset(t, env, d - 1), s.sset(t, env, d - 1)])
        return N('setlit', st, [s.g(t, env, d - 1) for _ in range(s.r.randrange(1, 4))])

    def bind(s, env, v, t):
        e = dict(env)
        e['b'] = env['b'] + [(v, t)]
        return e

    def key(s, dk, env, d):
        dt, dtext, ks = FDOM[dk]
        if s.p(0.06): return s.g(dt, env, d)
        if ks: return L(dt, s.ch(ks))
        return s.leaf(MV, env)

    def poison(s, t):
        c = s.r.randrange(3)
        if t == INT and c == 0: return L(t, '(1 \\div 0)')
        if t == INT and c == 1: return L(t, '(2147483647 + 1)')
        return N('choose', t, [N('setlit', ('set', t), []), L(BOOL, 'TRUE')], s.fresh())

    def calldef(s, t, env, d):
        ds = [x for x in s.defs if x.rt == t and (x.level == 'const' or not env['c'])]
        if not ds: return None
        x = s.ch(ds)
        args = []
        for i, (pn, pt) in enumerate(x.params):
            if x.kind == 'lazy' and i > 0 and s.p(0.3): args.append(s.poison(pt))
            elif x.kind == 'rec': args.append(s.recarg(x, pt, env))
            else: args.append(s.g(pt, env, d - 1))
        if x.kind == 'recfn': return N('app', t, [N('ref', ('fcn',), (), x.name), s.recarg(x, x.params[0][1], env)])
        return N('call', t, args, x.name)

    def recarg(s, x, pt, env):
        if pt == INT: return N('bin', INT, [s.g(INT, env, 1), L(INT, '6')], '%')
        if pt == ('set', INT): return N('bin', pt, [s.sset(INT, env, 1), L(pt, '(0..2)')], '\\cap')
        return s.g(pt, env, 1)

    def g(s, t, env, d):
        if d <= 0 or s.p(0.15): return s.leaf(t, env)
        if s.p(0.12):
            r = s.calldef(t, env, d)
            if r: return r
        if s.p(0.06): return N('if', t, [s.g(BOOL, env, d - 1), s.g(t, env, d - 1), s.g(t, env, d - 1)])
        if s.p(0.03):
            k = []
            for _ in range(s.r.randrange(1, 3)): k += [s.g(BOOL, env, d - 1), s.g(t, env, d - 1)]
            if s.p(0.8): k.append(s.g(t, env, d - 1))
            return N('case', t, k)
        if s.p(0.05): return s.glet(t, env, d)
        if s.p(0.04) and sz(t) <= 30 and t[0] != 'seq':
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
        if src[0] == 'fcn' and src[2] == t: return N('app', t, [e, s.key(src[1], env, d - 1)])
        if src[0] == 'tup':
            for i, ft in enumerate(src[1]):
                if ft == t: return N('app', t, [e, L(INT, str(i + 1))])
        if src[0] == 'seq' and src[1] == t:
            return N('if', t, [N('bin', BOOL, [N('fn', INT, [e], 'Len'), L(INT, '0')], '>'), N('fn', t, [e], 'Head'), s.lit(t)])
        return s.leaf(t, env)

    def glet(s, t, env, d):
        nm = s.fresh('L')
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

    def g_str(s, t, env, d): return s.leaf(t, env)
    def g_mv(s, t, env, d): return s.leaf(t, env)

    def g_set(s, t, env, d): return s.sset(t[1], env, d)

    def g_fcn(s, t, env, d):
        c = s.r.randrange(5)
        dt, dtext, ks = FDOM[t[1]]
        if c <= 1:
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
        c = s.r.randrange(12)
        if c <= 2: return INT, s.ch(['0..2', '0..3', '-1..1', '0..1', '{0, 2147483647}', '{-2147483647 - 1, 0}', '{0, 255, 256}', '{0, 65535, 65536}'])
        if c == 3: return BOOL, 'BOOLEAN'
        if c == 4: return STR, '{"a", "b", "c"}'
        if c == 5 and s.hasM: return MV, 'M'
        t = s.rtype(1)
        while len(t) == 1 or sz(t) > 16 or sz(t) < 3: t = s.rtype(1)
        return t, None

    def build(s):
        sp = Spec()
        s.defs, s.consts = [], []
        s.hasM = s.p(0.4)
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
        for i in range(nv):
            t, dt = s.vtype()
            sp.vars.append(('x' + str(i + 1), t, L(('set', t), dt) if dt else s.dom(t)))
        venv = {'b': [], 'v': [(n, t) for n, t, _ in sp.vars], 'c': False}
        cenv = {'b': [], 'v': [], 'c': True}
        for _ in range(s.r.randrange(0, 5)):
            s.mkdef(venv, cenv)
        if s.p(0.15):
            s.defs.append(Def('Bound', [], INT, L(INT, '3'), 'const'))
            s.defs.append(Def('MCBound', [], INT, L(INT, s.ch(['1', '2'])), 'const'))
            sp.cfgconst.append('Bound <- MCBound')
        sp.init, sp.initchk = [], []
        for n, t, dm in sp.vars:
            if s.p(0.45):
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
        if s.p(0.1): sp.init.append(s.g(BOOL, venv, 2))
        sp.actions = [s.action(sp, venv) for _ in range(s.r.randrange(1, 5))]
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
        penv = dict(venv)
        penv['v'] = venv['v'] + [(n + "'", t) for n, t, _ in sp.vars]
        sp.actprop = s.stateexp(penv, 2) if s.p(0.15) else None
        sp.constraint = s.stateexp(venv, 2) if s.p(0.12) else None
        sp.actcon = s.stateexp(penv, 2) if s.p(0.08) else None
        sp.deadlock = s.p(0.4)
        sp.sym = s.hasM and s.p(0.5) and any('mv' in repr(t) for _, t, _ in sp.vars)
        sp.live = None
        if not sp.sym and s.p(0.3):
            fair = []
            for i in range(len(sp.actions)):
                if s.p(0.4): fair.append((s.ch(['WF', 'SF']), 'A' + str(i + 1)))
            if not fair or s.p(0.3): fair.append(('WF', 'Next'))
            P, Q = s.stateexp(venv, 2), s.stateexp(venv, 2)
            form = s.r.randrange(5)
            sp.live = (fair, form, P, Q)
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

    def mkdef(s, venv, cenv):
        i = len(s.defs) + 1
        c = s.r.randrange(10)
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
            k = s.r.randrange(5)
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

    def action(s, sp, venv):
        env = venv
        ex = None
        if s.p(0.3):
            u = s.rtype(0)
            v = s.fresh()
            ex = (v, s.sset(u, venv, 1))
            env = s.bind(venv, v, u)
        conj = []
        if s.p(0.45): conj.append(s.g(BOOL, env, 2))
        checks = []
        for n, t, dm in sp.vars:
            c = s.r.randrange(10)
            ref = N('ref', t, (), n + "'")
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
        if s.p(0.15):
            penv = dict(env)
            penv['v'] = env['v'] + [(n + "'", t) for n, t, _ in sp.vars]
            conj.append(s.g(BOOL, penv, 2))
        body = N('conj', BOOL, conj)
        if ex: body = N('ex', BOOL, [ex[1], body], ex[0])
        return body


def render(sp, name='Fz'):
    ext = 'EXTENDS Naturals, Integers, Sequences, FiniteSets, TLC'
    out = ['---- MODULE ' + name + ' ----', ext]
    cs = list(sp.consts) + (['M'] if sp.hasM else [])
    if cs: out.append('CONSTANTS ' + ', '.join(cs))
    vs = [n for n, _, _ in sp.vars]
    out.append('VARIABLES ' + ', '.join(vs))
    out.append('vars == <<' + ', '.join(vs) + '>>')
    if sp.nonev: out.append('NoVal == CHOOSE v : v \\notin {"a", "b"}')
    for d in sp.defs:
        if d.pre: out.append(d.pre)
        else: out.append(d.name + ('(' + ', '.join(p for p, _ in d.params) + ')' if d.params else '') + ' == ' + R(d.body))
    out.append('TypeOK == ' + ' /\\ '.join(n + ' \\in ' + R(dm) for n, _, dm in sp.vars))
    out.append('Init == ' + R(N('conj', BOOL, sp.init)))
    for i, a in enumerate(sp.actions): out.append('A' + str(i + 1) + ' == ' + R(a))
    out.append('Next == ' + (' \\/ '.join('A' + str(i + 1) for i in range(len(sp.actions))) if sp.actions else 'FALSE'))
    for i, e in enumerate(sp.invs): out.append('Inv' + str(i + 1) + ' == ' + R(e))
    if sp.actprop: out.append('ActProp == [][' + R(sp.actprop) + ']_vars')
    if sp.constraint: out.append('Constr == ' + R(sp.constraint))
    if sp.actcon: out.append('ActConstr == ' + R(sp.actcon))
    if sp.sym: out.append('Sym == Permutations(M)')
    fair = ''
    if sp.live:
        fl, form, P, Q = sp.live
        fair = ''.join(' /\\ ' + k + '_vars(' + a + ')' for k, a in fl if a == 'Next' or int(a[1:]) <= len(sp.actions))
        p, q = R(P), R(Q)
        out.append('Live == ' + ['<>' + p, '[]<>' + p, p + ' ~> ' + q, '<>[]' + p, '[](' + p + ' => <>' + q + ')'][form])
    out.append('Spec == Init /\\ [][Next]_vars' + fair)
    out.append('====')
    cfg = []
    for c in sp.cfgconst: cfg.append('CONSTANT ' + c)
    if sp.hasM: cfg.append('CONSTANT M = {m1, m2, m3}')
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
    if not sp.deadlock: cfg.append('CHECK_DEADLOCK FALSE')
    return '\n'.join(out) + '\n', '\n'.join(cfg) + '\n'


def generate(seed):
    return Gen(seed).build()
