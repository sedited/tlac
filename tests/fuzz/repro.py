import os, sys, re, shutil, tempfile, subprocess
from concurrent.futures import ProcessPoolExecutor
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import fuzz

D = os.path.dirname(os.path.abspath(__file__))
SAN = fuzz.SAN_FLAGS.split()


def first_line(out):
    m = re.search(r'^(Error: .*|Model checking completed.*)$', out, re.M)
    return m.group(1) if m else ''


def summary(rc, out):
    r = fuzz.parse(out)
    return ['exit %s' % rc, first_line(out), str(r['distinct'] if r['distinct'] is not None else '-'), str(len(r['trace']))]


def model_run(d, work, env, build_env=None):
    model, err = fuzz.build_tlac(d, work, build_env)
    if err: return None, [err['cls'], err.get('msg', '')]
    e = dict(os.environ)
    for k in ('TLAC_THREADS', 'TLAC_DISK', 'TLAC_DISK_MEM', 'TLAC_ORACLE', 'TLAC_ORACLE_CMD', 'TLAC_DUMP_DOT', 'TLAC_OBS_VARS'):
        e.pop(k, None)
    e.update(env)
    rc, out = fuzz.run([model], env=e)
    return rc, out


def check(name, mode, exp, work):
    d = os.path.join(work, name)
    shutil.copytree(os.path.join(D, 'repro', name), d)
    got = []
    if mode in ('base', 'stats'):
        for th in ('1', '4'):
            rc, out = model_run(d, os.path.join(work, 'o' + mode), {'TLAC_THREADS': th}, {'TLAC_STATS': '1'} if mode == 'stats' else None)
            if rc is None: return [out] if out != exp else []
            s = summary(rc, out)
            if th == '4' and s[0] != 'exit 0' and len(exp) > 2: s[2] = exp[2]
            if mode == 'stats':
                s.append(' | '.join(l for l in out.splitlines() if l.startswith('Action coverage') or l.startswith('Dead actions')))
            got.append(s)
    elif mode == 'disk':
        dk = tempfile.mkdtemp(dir=work)
        rc, out = model_run(d, os.path.join(work, 'od'), {'TLAC_THREADS': '4', 'TLAC_DISK': dk, 'TLAC_DISK_MEM': '0.001'})
        if rc is None: return [out] if out != exp else []
        got.append(summary(rc, out))
    elif mode == 'oracle':
        env = dict(os.environ, TLA_OUT=os.path.join(work, 'oo'), TLAC_ORACLE='200', TLAC_THREADS='2', TLA2TOOLS=fuzz.JAR)
        env.setdefault('TLAC_CC_JOBS', '1')
        rc, o = fuzz.run([os.path.join(fuzz.ROOT, 'tlac.sh'), d, 'Fz', 'Fz', '60'], env=env)
        of = os.path.join(work, 'oo', 'tlac', name, 'Fz', 'Fz.out')
        if not os.path.isfile(of):
            got = ['refused', o.split('|')[2].strip()] if rc == 4 and o.count('|') > 2 else ['exit %s' % rc, o.strip()[:200]]
            return [got] if got != exp else []
        out = open(of).read()
        s = summary(rc, out)
        s.append('no mismatch' if re.search(r'^Oracle: .*no mismatch', out, re.M) else 'oracle: ' + (re.findall(r'^Oracle: .*', out, re.M) or ['missing'])[0])
        got.append(s)
    elif mode == 'fuzz_rt':
        cc = os.environ.get('CC') or ('clang' if shutil.which('clang') else 'cc')
        fw = os.path.join(work, 'of')
        env = dict(os.environ, TLA_OUT=fw, TLAC_FUZZ_LIB='1', TLAC_FUZZ_CFLAGS=fuzz.SAN_FLAGS, TLA2TOOLS=fuzz.JAR, CC=cc)
        env.setdefault('TLAC_CC_JOBS', '1')
        rc, out = fuzz.run([os.path.join(fuzz.ROOT, 'tlac.sh'), d, 'Fz', 'Fz'], env=env)
        if rc != 0: return [['build exit %s: %s' % (rc, out[:200])]]
        lib = out.split('|')[2].strip()
        drv = os.path.join(work, name + '.drv')
        rc, out = fuzz.run([cc] + SAN + ['-I' + os.path.join(fuzz.ROOT, 'rt'), fuzz.DRIVER_SRC, lib, '-pthread', '-o', drv])
        if rc != 0: return [['link exit %s: %s' % (rc, out[:200])]]
        outs = []
        for jobs in ('1', '4'):
            rc, out = fuzz.run([drv, '10000', '50000', '4', '50', '1'], env=dict(os.environ, TLAC_BFS_JOBS=jobs))
            dr = fuzz.parse_fuzz_drv(out)
            b = dr['bfs']
            ini = '%d %s' % dr['init'] if dr['init'] else 'none'
            outs.append(out)
            got.append(['exit %s' % rc, 'init ' + ini, 'bfs ' + ('%d %s %d %d %d' % (b['rc'], b['prop'] or '-', b['states'], b['edges'], b['truncated']) if b else '-'),
                        'walk ' + ('%d %s' % (dr['walk']['rc'], dr['walk']['prop'] or '-') if dr['walk'] else '-')])
        if outs[0] != outs[1]: got.append(['jobs 1 and 4 print different graphs'])
    return [g for g in got if g != exp]


def _run_row(item):
    idx, name, mode, exp, base_work = item
    rwork = os.path.join(base_work, 'r%d_%s_%s' % (idx, name, mode))
    os.makedirs(rwork, exist_ok=True)
    return idx, name, mode, exp, check(name, mode, exp, rwork)


def main():
    rows = [l.rstrip('\n').split('\t') for l in open(os.path.join(D, 'repro.tsv'))][1:]
    names = set(os.listdir(os.path.join(D, 'repro')))
    work = tempfile.mkdtemp(prefix='repro-')
    p = f = 0
    try:
        items = [(i, r[0], r[1], r[2:], work) for i, r in enumerate(rows)]
        for r in rows:
            names.discard(r[0])
        workers = min(len(items), max(1, os.cpu_count() or 4))
        with ProcessPoolExecutor(max_workers=workers) as ex:
            results = list(ex.map(_run_row, items))
        for _, name, mode, exp, bad in results:
            if bad:
                f += 1
                print('FAIL %s (%s) | expected %s' % (name, mode, ' | '.join(exp)))
                for b in bad: print('     got %s' % ' | '.join(b))
            else:
                p += 1
                print('ok   %s (%s)' % (name, mode))
        for n in sorted(names):
            f += 1
            print('FAIL %s: reproducer without a repro.tsv row' % n)
    finally:
        shutil.rmtree(work, ignore_errors=True)
    print('%d passed, %d failed' % (p, f))
    sys.exit(1 if f else 0)


if __name__ == '__main__':
    main()
