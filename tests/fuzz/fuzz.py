import os, sys, re, json, copy, time, shutil, signal, subprocess, argparse, tempfile, pickle
from concurrent.futures import ProcessPoolExecutor, ThreadPoolExecutor, as_completed
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gen
from gen import N, L, R, INT, BOOL, STR, MV

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), '..', '..'))
JAR = os.environ.get('TLA2TOOLS') or os.path.join(ROOT, 'tla2tools.jar')
CAP = int(os.environ.get('FUZZ_CAP', '60'))
VRE = re.compile(r'Model checking completed. No error has been found|Invariant [A-Za-z0-9_]+ is violated|Action property [A-Za-z0-9_]+ is violated|Temporal properties were violated|Deadlock reached|Error: .*')
BOUND = re.compile(r'^(v|L|p|a)\d+$|^@$')


def run(cmd, cwd=None, env=None, cap=CAP):
    p = subprocess.Popen(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, start_new_session=True)
    try:
        out, _ = p.communicate(timeout=cap)
        return p.returncode, out.decode(errors='replace')
    except subprocess.TimeoutExpired:
        os.killpg(p.pid, signal.SIGKILL)
        p.communicate()
        return 'timeout', ''


def parse(out):
    r = {}
    if re.search(r'\*\*\* Errors:|Semantic errors|Parse Error|Lexical error|Could not parse|not found in the configuration|level of the', out):
        r['cls'] = 'parse'
    m = VRE.search(out)
    v = m.group(0) if m else ''
    if 'cls' not in r:
        if v.startswith('Model checking completed'): r['cls'] = 'pass'
        elif 'Invariant ' in v: r['cls'], r['prop'] = 'invariant', v.split()[1]
        elif 'Action property' in v: r['cls'], r['prop'] = 'property', v.split()[2]
        elif 'Temporal' in v: r['cls'] = 'temporal'
        elif 'Deadlock' in v: r['cls'] = 'deadlock'
        elif v.startswith('Error:'): r['cls'] = 'error'
        else: r['cls'] = 'none'
    r['msg'] = v[:200]
    ds = re.findall(r'([0-9,]+) distinct states found', out)
    r['distinct'] = int(ds[-1].replace(',', '')) if ds else None
    states, cur = [], None
    for line in out.splitlines():
        if re.match(r'^State \d+:', line):
            cur = []
            states.append(cur)
        elif cur is not None:
            if line.strip() == '' or re.match(r'^\d+ states generated|^Back to state|^Finished|^Error', line): cur = None
            else: cur.append(re.sub(r'^/\\ ', '', line).replace('<< >>', '<<>>'))
        elif 'by the initial state:' in line and not states and not re.search(r'^State 1:', out, re.M):
            cur = []
            states.append(cur)
    r['trace'] = ['\n'.join(s) for s in states]
    return r


def tlc(d, work):
    md = tempfile.mkdtemp(dir=work)
    rc, out = run(['java', '-Djava.io.tmpdir=' + md, '-XX:+UseSerialGC', '-Xmx1g', '-XX:TieredStopAtLevel=1', '-Xshare:auto', '-XX:SharedArchiveFile=' + os.environ.get('FUZZ_JSA', ''),
                   '-cp', JAR, 'tlc2.TLC', '-workers', '1', '-metadir', md, '-config', 'Fz.cfg', 'Fz'], cwd=d)
    shutil.rmtree(md, ignore_errors=True)
    if rc == 'timeout': return {'cls': 'timeout'}
    return parse(out)


def tlac(d, work, threads):
    env = dict(os.environ, TLA_OUT=work, TLAC_BUILD_ONLY='1', TLA2TOOLS=JAR)
    rc, out = run([os.path.join(ROOT, 'tlac.sh'), d, 'Fz', 'Fz'], env=env)
    if rc == 4: return [{'cls': 'refused', 'msg': out.split('|')[2].strip() if out.count('|') > 2 else out[:200]}] * len(threads)
    if rc != 0: return [{'cls': 'compile', 'msg': out[:300]}] * len(threads)
    model = out.split('|')[2].strip()
    res = []
    for t in threads:
        e = dict(os.environ)
        e.pop('TLAC_THREADS', None)
        if t: e['TLAC_THREADS'] = str(t)
        rc, o = run([model], env=e)
        if rc == 'timeout': res.append({'cls': 'timeout'}); continue
        r = parse(o)
        if r['cls'] == 'none': r['cls'], r['msg'] = 'crash', 'exit %s: %s' % (rc, o[-300:])
        r['rc'] = rc
        res.append(r)
    return res


def compare(a, b, single):
    if a['cls'] in ('parse', 'timeout', 'none') or b['cls'] == 'refused': return None
    if b['cls'] in ('timeout', 'compile', 'crash'): return b['cls']
    if a['cls'] != b['cls'] or a.get('prop') != b.get('prop'): return 'verdict'
    if a['cls'] == 'pass' and a['distinct'] != b['distinct']: return 'distinct'
    if a['cls'] in ('invariant', 'property', 'deadlock', 'temporal') and len(b['trace']) > len(a['trace']): return 'tracelen'
    if single and a['cls'] in ('invariant', 'property', 'deadlock') and a['trace'] != b['trace']: return 'trace'
    return None


THREADS = [1, None]


def check(sp, work, threads=THREADS):
    d = tempfile.mkdtemp(dir=work, prefix='c')
    t, c = gen.render(sp)
    open(os.path.join(d, 'Fz.tla'), 'w').write(t)
    open(os.path.join(d, 'Fz.cfg'), 'w').write(c)
    with ThreadPoolExecutor(1) as ex:
        fa = ex.submit(tlc, d, work)
        bs = tlac(d, work, threads)
        a = fa.result()
    shutil.rmtree(d, ignore_errors=True)
    shutil.rmtree(os.path.join(work, 'tlac', os.path.basename(d)), ignore_errors=True)
    return a, bs, [compare(a, b, th == 1) for b, th in zip(bs, threads)]


def head(r):
    if r['cls'] not in ('error', 'crash', 'compile'): return ''
    m = re.sub(r'"[^"]*"|<<.*>>|\{.*\}|\[.*\]|-?\d+', '', r.get('msg') or '')
    return '-' + '_'.join(re.findall(r'[A-Za-z]+', m)[1:5])


def sig(kind, a, b, th):
    return '%s-%s%s-%s%s-t%s' % (kind, a['cls'], head(a), b['cls'], head(b), th or 'n')


def walk(n, scope, out):
    out.append((n, scope))
    for i, c in enumerate(n.k):
        walk(c, scope | gen.bound(n, i), out)


def roots(sp):
    rs = []
    for d in sp.defs:
        if d.body is not None: rs.append((d.body, frozenset(p for p, _ in d.params)))
    for x in sp.init + sp.actions + sp.invs + [sp.actprop, sp.constraint, sp.actcon] + (list(sp.live[2:]) if sp.live else []):
        if x is not None: rs.append((x, frozenset()))
    return rs


def nodes(sp):
    out = []
    for r, sc in roots(sp): walk(r, sc, out)
    return out


def minimal(t):
    if t == INT: return [L(t, '0')]
    if t == BOOL: return [L(t, 'TRUE'), L(t, 'FALSE')]
    if t == STR: return [L(t, '"a"')]
    if t == MV: return [N('choose', t, [L(('set', MV), 'M'), L(BOOL, 'TRUE')], 'v0')]
    if len(t) < 2: return []
    if t[0] == 'set': return [N('setlit', t, [])]
    if t[0] == 'seq': return [N('tup', t, [])]
    if t[0] == 'tup':
        m = [minimal(x) for x in t[1]]
        return [N('tup', t, [x[0] for x in m])] if all(m) else []
    if t[0] == 'rec':
        m = [minimal(x) for _, x in t[1]]
        return [N('rec', t, [x[0] for x in m], [f for f, _ in t[1]])] if all(m) else []
    if t[0] == 'fcn':
        m = minimal(t[2])
        dt, dtext, _ = gen.FDOM[t[1]]
        return [N('fcn', t, [L(('set', dt), dtext), m[0]], 'v0')] if m else []
    return []


def size(n): return 1 + sum(size(c) for c in n.k)


def cands_spec(sp):
    for i in range(len(sp.invs)):
        yield lambda s, i=i: s.invs.pop(i)
    for i in range(len(sp.actions)):
        if len(sp.actions) > 1: yield lambda s, i=i: s.actions.pop(i)
    for f in ('actprop', 'constraint', 'actcon'):
        if getattr(sp, f) is not None: yield lambda s, f=f: setattr(s, f, None)
    if sp.typeok: yield lambda s: setattr(s, 'typeok', False)
    if sp.sym: yield lambda s: setattr(s, 'sym', False)
    if sp.live:
        yield lambda s: (setattr(s, 'live', None), setattr(s, 'spec', False))
        for i in range(len(sp.live[0])):
            if len(sp.live[0]) > 1: yield lambda s, i=i: s.live[0].pop(i)
    elif sp.spec: yield lambda s: setattr(s, 'spec', False)
    if not sp.deadlock: yield lambda s: setattr(s, 'deadlock', True)
    for i in range(len(sp.cfgconst)):
        yield lambda s, i=i: dropconst(s, i)
    if sp.nonev: yield lambda s: setattr(s, 'nonev', False)
    for i in range(len(sp.defs) - 1, -1, -1):
        yield lambda s, i=i: s.defs.pop(i)
    for i in range(len(sp.init) - 1, len(sp.vars) - 1, -1):
        yield lambda s, i=i: s.init.pop(i)
    for vi in range(len(sp.vars)):
        if len(sp.vars) > 1: yield lambda s, vi=vi: dropvar(s, vi)


def dropconst(s, i):
    c = s.cfgconst.pop(i).split()
    if c[0] in s.consts:
        s.consts.remove(c[0])
        if c[1] == '<-': s.defs = [d for d in s.defs if d.name != c[2]]


def dropvar(s, vi):
    n = s.vars[vi][0]
    s.vars.pop(vi)
    s.init.pop(vi)
    for a in s.actions:
        c = a if a.op == 'conj' else a.k[1]
        c.k = [x for x in c.k if not (fv(x) & {n, n + "'"}) and R(x) != 'UNCHANGED ' + n]


def fv(n): return gen.fv(n)


def cands_nodes(sp):
    ns = nodes(sp)
    for idx, (n, scope) in enumerate(ns):
        if n.op in ('conj', 'disj', 'setlit') or (n.op == 'tup' and len(n.t) > 1 and n.t[0] == 'seq'):
            for j in range(len(n.k)):
                yield idx, ('drop', j)
        reps = []
        for c, _ in sorted(nodes_of(n), key=lambda x: -size(x[0])):
            if c is not n and c.t == n.t and all(not BOUND.match(x) or x in scope for x in fv(c)):
                reps.append(c)
        for m in minimal(n.t):
            if not (n.op == 'lit' and n.d == m.d): reps.insert(0, m)
        seen = set()
        for r in reps:
            key = R(r)
            if key in seen or key == R(n): continue
            seen.add(key)
            yield idx, ('rep', r)


def nodes_of(n):
    out = []
    walk(n, frozenset(), out)
    return out


def apply_node(sp, idx, act, orig):
    s = copy.deepcopy(sp)
    n = nodes(s)[idx][0]
    if act[0] == 'drop':
        n.k.pop(act[1])
    else:
        r = copy.deepcopy(act[1])
        n.op, n.t, n.k, n.d = r.op, r.t, r.k, r.d
    return s


def shrink(sp, kind, th, cls, work, budget):
    tests = [0]

    def ok(s):
        if tests[0] >= budget: return False
        tests[0] += 1
        try:
            gen.render(s)
        except Exception:
            return False
        a, bs, ks = check(s, work, [th])
        return ks[0] == kind and a['cls'] == cls[0] and bs[0]['cls'] == cls[1]

    changed = ok(sp)
    while changed and tests[0] < budget:
        changed = False
        for f in list(cands_spec(sp)):
            s = copy.deepcopy(sp)
            try:
                f(s)
            except Exception:
                continue
            if ok(s):
                sp, changed = s, True
                break
        if changed: continue
        tried = set()
        progress = True
        while progress and tests[0] < budget:
            progress = False
            base = gen.render(sp)
            for idx, act in cands_nodes(sp):
                s = apply_node(sp, idx, act, None)
                t = gen.render(s)
                if t == base or t in tried: continue
                tried.add(t)
                if ok(s):
                    sp, progress, changed = s, True, True
                    break
    return sp, tests[0]


def one(seed, out, threads):
    work = os.path.join(out, 'work', str(os.getpid()))
    os.makedirs(work, exist_ok=True)
    sp = gen.generate(seed)
    t0 = time.time()
    a, bs, ks = check(sp, work, threads)
    rec = {'seed': seed, 'tlc': {k: a.get(k) for k in ('cls', 'prop', 'distinct', 'msg')}, 'time': round(time.time() - t0, 2),
           'tlac': [{k: b.get(k) for k in ('cls', 'prop', 'distinct', 'msg')} for b in bs], 'kinds': ks,
           'tlctrace': len(a.get('trace', [])), 'tlactrace': [len(b.get('trace', [])) for b in bs]}
    if any(ks):
        os.makedirs(os.path.join(out, 'divs'), exist_ok=True)
        with open(os.path.join(out, 'divs', '%d.pkl' % seed), 'wb') as f: pickle.dump(sp, f)
    return rec


def save(d, sp, info):
    os.makedirs(d, exist_ok=True)
    t, c = gen.render(sp)
    open(os.path.join(d, 'Fz.tla'), 'w').write(t)
    open(os.path.join(d, 'Fz.cfg'), 'w').write(c)
    open(os.path.join(d, 'info.json'), 'w').write(json.dumps(info, indent=1) + '\n')


def doshrink(seed, kind, th, cls, sg, out, budget):
    work = os.path.join(out, 'work', 's' + str(os.getpid()))
    os.makedirs(work, exist_ok=True)
    with open(os.path.join(out, 'divs', '%d.pkl' % seed), 'rb') as f: sp = pickle.load(f)
    sm, n = shrink(sp, kind, th, cls, work, budget)
    a, bs, ks = check(sm, work, [th])
    info = {'seed': seed, 'kind': kind, 'threads': th, 'tests': n, 'tlc': {k: a.get(k) for k in ('cls', 'prop', 'distinct', 'msg', 'trace')},
            'tlac': {k: bs[0].get(k) for k in ('cls', 'prop', 'distinct', 'msg', 'trace')}, 'still': ks[0] == kind}
    d = os.path.join(out, 'findings', '%s-%d' % (sg, seed))
    save(os.path.join(d, 'orig'), sp, {})
    save(d, sm, info)
    return d, info


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('n', nargs='?', type=int, default=100)
    ap.add_argument('seed', nargs='?', type=int, default=1)
    ap.add_argument('--jobs', type=int, default=max(1, (os.cpu_count() or 2) * 3 // 4))
    ap.add_argument('--out', default=os.path.join(ROOT, 'out', 'fuzz'))
    ap.add_argument('--per-sig', type=int, default=2)
    ap.add_argument('--budget', type=int, default=300)
    ap.add_argument('--no-shrink', action='store_true')
    ap.add_argument('--emit', metavar='DIR')
    ap.add_argument('--reshrink', action='store_true')
    a = ap.parse_args()
    if a.emit:
        save(a.emit, gen.generate(a.seed), {'seed': a.seed})
        return
    if not os.path.isfile(JAR): sys.exit('no tla2tools.jar: run fetch-tlc.sh or set TLA2TOOLS')
    out = os.path.abspath(a.out)
    os.makedirs(out, exist_ok=True)
    jsa = os.environ['FUZZ_JSA'] = os.path.join(out, 'tlc.jsa')
    if not os.path.exists(jsa):
        d = os.path.join(out, 'jsa')
        os.makedirs(d, exist_ok=True)
        t, c = gen.render(gen.generate(0))
        open(os.path.join(d, 'Fz.tla'), 'w').write(t)
        open(os.path.join(d, 'Fz.cfg'), 'w').write(c)
        run(['java', '-XX:+UseSerialGC', '-Xmx1g', '-XX:TieredStopAtLevel=1', '-XX:ArchiveClassesAtExit=' + jsa, '-cp', JAR, 'tlc2.TLC', '-workers', '1',
             '-metadir', os.path.join(d, 'md'), '-config', 'Fz.cfg', 'Fz'], cwd=d)
        shutil.rmtree(d, ignore_errors=True)
    t0 = time.time()
    recs = []
    if a.reshrink: recs = [json.loads(l) for l in open(os.path.join(out, 'results.jsonl'))]
    else:
        with ProcessPoolExecutor(a.jobs) as ex, open(os.path.join(out, 'results.jsonl'), 'a') as rf:
            fs = [ex.submit(one, s, out, THREADS) for s in range(a.seed, a.seed + a.n)]
            for f in as_completed(fs):
                r = f.result()
                recs.append(r)
                rf.write(json.dumps(r) + '\n')
                rf.flush()
    divs = {}
    for r in sorted(recs, key=lambda r: r['seed']):
        for k, b, th in zip(r['kinds'], r['tlac'], THREADS):
            if k: divs.setdefault(sig(k, r['tlc'], b, th), []).append((r['seed'], k, th, (r['tlc']['cls'], b['cls']), sig(k, r['tlc'], b, th)))
    cnt = {}
    for r in recs:
        cnt['tlc ' + r['tlc']['cls']] = cnt.get('tlc ' + r['tlc']['cls'], 0) + 1
        for b in r['tlac'][:1]:
            if b['cls'] == 'refused': cnt['refused'] = cnt.get('refused', 0) + 1
    print('specs %d  %.0fs  %s' % (len(recs), time.time() - t0, ' '.join('%s=%d' % kv for kv in sorted(cnt.items()))))
    for s, v in sorted(divs.items()): print('divergence %s: %d (seeds %s)' % (s, len(v), ' '.join(str(x[0]) for x in v[:12])))
    if not a.no_shrink and divs:
        with ProcessPoolExecutor(a.jobs) as ex:
            t1 = {x[0] for v in divs.values() for x in v if x[2] == 1}
            fs = [ex.submit(doshrink, x[0], x[1], x[2], x[3], x[4], out, a.budget) for v in divs.values() for x in [y for y in v if y[2] == 1 or y[0] not in t1][:a.per_sig]]
            for f in as_completed(fs):
                d, info = f.result()
                print('shrunk %s (%d tests%s)' % (d, info['tests'], '' if info['still'] else ', NOT reproduced'))
    shutil.rmtree(os.path.join(out, 'work'), ignore_errors=True)
    sys.exit(1 if divs else 0)


if __name__ == '__main__':
    main()
