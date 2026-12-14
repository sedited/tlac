import concurrent.futures
import hashlib
import os
import shutil
import signal
import subprocess
import sys
import tempfile
import threading

MICRO = ['st_ok', 'fn_ok', 'sq_ok', 'tm_ok', 'op_ok']


def repo_fingerprint(root):
    h = hashlib.sha256()
    paths = [
        fn for fn in sorted(os.listdir(root))
        if fn.endswith('.java') and os.path.isfile(os.path.join(root, fn))
    ] + [
        'tests/expect.tsv',
        'tests/errors.tsv',
        'tests/error-tolerated.tsv',
        'tests/trace-tolerated.tsv',
        'tests/run.sh',
        'tests/nofast.sh',
        'tests/mutation/muts.py',
        'tests/mutation/subset.py',
    ]
    rt_dir = os.path.join(root, 'rt')
    for fn in sorted(os.listdir(rt_dir)):
        p = os.path.join(rt_dir, fn)
        if os.path.isfile(p):
            paths.append(os.path.join('rt', fn))
    traces_dir = os.path.join(root, 'tests', 'traces')
    if os.path.isdir(traces_dir):
        for fn in sorted(os.listdir(traces_dir)):
            if fn.endswith('.txt'):
                paths.append(os.path.join('tests', 'traces', fn))
    specs_dir = os.path.join(root, 'tests', 'specs')
    spec_files = []
    for dp, dns, fns in os.walk(specs_dir):
        dns.sort()
        for fn in sorted(fns):
            if fn.endswith('.tla') or fn.endswith('.cfg'):
                spec_files.append(os.path.relpath(os.path.join(dp, fn), root))
    paths.extend(sorted(spec_files))
    for rel in paths:
        full = os.path.join(root, rel)
        if not os.path.isfile(full):
            continue
        data = open(full, 'rb').read()
        h.update(rel.encode('utf-8'))
        h.update(b'\0')
        h.update(str(len(data)).encode('ascii'))
        h.update(b'\0')
        h.update(data)
    return h.hexdigest()


def load_expect(root):
    rows = [l for l in open(os.path.join(root, 'tests', 'expect.tsv')).read().splitlines() if l]
    hdr = rows[0]
    by_cfg = {}
    dist = {}
    order = []
    for r in rows[1:]:
        f = r.split('\t')
        if len(f) < 6 or f[5] == 'refused':
            continue
        c = f[0]
        by_cfg[c] = r
        dist[c] = int(f[3]) if f[3].isdigit() else 999999999
        order.append(c)
    return hdr, by_cfg, dist, order


def load_subsets(sub_path):
    fp = None
    micro = None
    mapping = {}
    if not os.path.isfile(sub_path):
        return fp, micro, mapping
    for l in open(sub_path):
        s = l.rstrip('\n')
        if not s:
            continue
        f = s.split('\t')
        k = f[0]
        v = f[1].split() if len(f) > 1 and f[1] else []
        if k == 'sha256':
            fp = f[1].strip() if len(f) > 1 else ''
        elif k == 'micro':
            micro = v
        else:
            mapping[k] = v
    return fp, micro, mapping


def list_mutants(root):
    out = subprocess.check_output(
        [sys.executable, '-I', os.path.join(root, 'tests', 'mutation', 'muts.py'), 'list'],
        text=True,
    )
    return [l.strip() for l in out.splitlines() if l.strip()]


def run_bounded(cmd, env, timeout_s):
    p = subprocess.Popen(
        cmd,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
        env=env,
        start_new_session=True,
    )
    try:
        out, _ = p.communicate(timeout=timeout_s)
        return p.returncode, out
    except subprocess.TimeoutExpired:
        try:
            os.killpg(p.pid, signal.SIGKILL)
        except OSError:
            pass
        out, _ = p.communicate()
        return 124, out


def parse_catches(mutant, out, cfgs):
    want = set(cfgs)
    hit = set()
    lines = out.splitlines()
    if mutant.startswith('n'):
        for l in lines:
            if l.startswith('DIFF '):
                c = l.split()[1]
                if c in want:
                    hit.add(c)
    else:
        for i, l in enumerate(lines):
            if l.startswith('FAIL '):
                c = l.split()[1]
                nxt = lines[i + 1] if i + 1 < len(lines) else ''
                if '| exit 124 |' in nxt:
                    continue
                if c in want:
                    hit.add(c)
    return [c for c in cfgs if c in hit]


def find_subset_for_mutant(root, mutant, prev_cfgs, micro, hdr, by_cfg, dist, base_pool, all_ordered, get_build_jobs, on_done, env_base):
    if mutant == 'm00_control':
        on_done()
        return []
    work = tempfile.mkdtemp(prefix='mutsub_')
    try:
        tdir = os.path.join(work, 't')
        os.makedirs(tdir)
        root_files = [fn for fn in sorted(os.listdir(root)) if fn.endswith(('.java', '.c')) and os.path.isfile(os.path.join(root, fn))]
        for item in (*root_files, 'tlac.sh', 'rt'):
            src = os.path.join(root, item)
            dst = os.path.join(tdir, item)
            if os.path.isdir(src):
                shutil.copytree(src, dst, symlinks=True)
            else:
                shutil.copy2(src, dst)
        tests_src = os.path.join(root, 'tests')
        tests_dst = os.path.join(tdir, 'tests')
        os.makedirs(tests_dst)
        for fn in os.listdir(tests_src):
            s = os.path.join(tests_src, fn)
            d = os.path.join(tests_dst, fn)
            if fn in ('specs', 'traces', 'errbody', 'stdout'):
                os.symlink(s, d)
            elif os.path.isdir(s):
                shutil.copytree(s, d, symlinks=True)
            else:
                shutil.copy2(s, d)
        r = subprocess.run(
            [sys.executable, '-I', os.path.join(root, 'tests', 'mutation', 'muts.py'), mutant, tdir],
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
        )
        if r.returncode != 0:
            sys.stderr.write(f'warning: {mutant} does not apply\n')
            return []
        km_path = os.path.join(tdir, 'tests', 'known-mismatch.tsv')
        km_hdr = open(km_path).readline().rstrip('\n')
        open(km_path, 'w').write(km_hdr + '\n')
        exp_path = os.path.join(tdir, 'tests', 'expect.tsv')
        out_dir = os.path.join(work, 'out')

        def probe(cfgs):
            if not cfgs:
                return []
            open(exp_path, 'w').write('\n'.join([hdr] + [by_cfg[c] for c in cfgs]) + '\n')
            env = env_base.copy()
            env['TLAC_BUILD_JOBS'] = str(get_build_jobs())
            env['TLAC_CC_JOBS'] = '1'
            env.setdefault('TLAC_CACHE_GRACE_SEC', '3600')
            env['CAP'] = '15' if mutant.startswith('n') else '10'
            env['TLAC_THREADS'] = '1'
            env['TLAC_NO_DAEMON'] = '1'
            if mutant.startswith('n'):
                env['NOFAST_NO_MICRO'] = '1'
                cmd = [os.path.join(tdir, 'tests', 'nofast.sh')]
            else:
                env['TLA_OUT'] = out_dir
                cmd = [os.path.join(tdir, 'tests', 'run.sh')]
            timeout_s = max(60, 20 + len(cfgs) * 2)
            _, out = run_bounded(cmd, env, timeout_s)
            return parse_catches(mutant, out, cfgs)

        tested = set()
        found = []
        valid_prev = [c for c in prev_cfgs if c in by_cfg]
        if valid_prev:
            tested.update(valid_prev)
            caught = probe(valid_prev)
            if len(caught) == len(valid_prev):
                return caught
            found.extend(caught)

        w0 = [c for c in base_pool if c not in tested and dist[c] <= 500]
        if w0:
            tested.update(w0)
            for c in probe(w0):
                if c not in found:
                    found.append(c)
            if found:
                return found[:2]

        if found:
            return found[:2]

        waves = []
        w1 = [c for c in base_pool if c not in tested]
        if w1:
            waves.append(w1)
            tested.update(w1)
        rem = [c for c in all_ordered if c not in tested]
        pos = 0
        sz = 32
        while pos < len(rem):
            waves.append(rem[pos:pos + sz])
            pos += sz
            sz = min(sz * 2, 512)

        for w in waves:
            hits = probe(w)
            for c in hits:
                if c not in found:
                    found.append(c)
            if found:
                break
        return found[:2]
    finally:
        on_done()
        shutil.rmtree(work, ignore_errors=True)


def write_subsets_atomic(sub_path, fp, micro, muts, res_map):
    lines = [
        f'sha256\t{fp}',
        f'micro\t{" ".join(micro)}',
    ]
    for m in muts:
        lines.append(f'{m}\t{" ".join(res_map.get(m, []))}')
    payload = '\n'.join(lines) + '\n'
    d = os.path.dirname(os.path.abspath(sub_path))
    tmp = os.path.join(d, f'.subsets.tsv.tmp.{os.getpid()}')
    try:
        with open(tmp, 'w', encoding='utf-8') as f:
            f.write(payload)
            f.flush()
            os.fsync(f.fileno())
        os.replace(tmp, sub_path)
    finally:
        if os.path.exists(tmp):
            try:
                os.unlink(tmp)
            except OSError:
                pass


def sync_subsets(sub_path, root, force):
    root = os.path.abspath(root)
    fp = repo_fingerprint(root)
    hdr, by_cfg, dist, _ = load_expect(root)
    muts = list_mutants(root)
    micro = [c for c in MICRO if c in by_cfg]
    cur_fp, cur_micro, cur_map = load_subsets(sub_path)
    valid = (
        not force
        and cur_fp == fp
        and cur_micro == micro
        and list(cur_map.keys()) == muts
        and all(c in by_cfg for vs in cur_map.values() for c in vs)
    )
    if valid:
        return 0
    sys.stderr.write(f'regenerating {os.path.relpath(sub_path, root)} ...\n')
    env_base = os.environ.copy()
    if not env_base.get('TLA2TOOLS'):
        for cand in (os.path.join(root, 'tla2tools.jar'), os.path.join(root, '..', 'tla2tools.jar')):
            if os.path.isfile(cand):
                env_base['TLA2TOOLS'] = os.path.abspath(cand)
                break
    prev_union = set(micro)
    for vs in cur_map.values():
        for c in vs:
            if c in by_cfg:
                prev_union.add(c)
    base_pool = sorted(prev_union, key=lambda c: (dist[c], c))
    all_ordered = sorted(by_cfg.keys(), key=lambda c: (dist[c], c))
    ncpu = os.cpu_count() or 4
    workers = min(len(muts), max(1, ncpu // 2))
    lock = threading.Lock()
    remaining = [len(muts)]

    def get_build_jobs():
        with lock:
            act = max(1, min(workers, remaining[0]))
        return max(1, min(48, ncpu // act))

    def on_done():
        with lock:
            remaining[0] = max(0, remaining[0] - 1)

    res_map = {}
    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as ex:
        futs = {
            ex.submit(
                find_subset_for_mutant,
                root,
                m,
                cur_map.get(m, []),
                micro,
                hdr,
                by_cfg,
                dist,
                base_pool,
                all_ordered,
                get_build_jobs,
                on_done,
                env_base,
            ): m
            for m in muts
        }
        for fut in concurrent.futures.as_completed(futs):
            m = futs[fut]
            res_map[m] = fut.result()
    write_subsets_atomic(sub_path, fp, micro, muts, res_map)
    return 0


def apply_subset(sub_path, m, tests_dir):
    want = None
    micro = []
    for l in open(sub_path):
        f = l.rstrip('\n').split('\t')
        if f[0] == 'micro':
            micro = f[1].split() if len(f) > 1 else []
        elif f[0] == m:
            want = f[1].split() if len(f) > 1 else []
    if want is None:
        return 1
    keep = set(want + micro)
    rows = open(os.path.join(tests_dir, 'expect.tsv')).read().split('\n')
    open(os.path.join(tests_dir, 'expect.tsv'), 'w').write(
        '\n'.join([rows[0]] + [r for r in rows[1:] if r.split('\t')[0] in keep]) + '\n'
    )
    km = open(os.path.join(tests_dir, 'known-mismatch.tsv')).read().split('\n')
    open(os.path.join(tests_dir, 'known-mismatch.tsv'), 'w').write(km[0] + '\n')
    return 0


def main():
    args = sys.argv[1:]
    if args and args[0] == '--sync':
        args = args[1:]
        force = False
        if args and args[0] == '--force':
            force = True
            args = args[1:]
        sub_path, root = args[0], args[1]
        sys.exit(sync_subsets(sub_path, root, force))
    sub_path, m, tests_dir = args[0], args[1], args[2]
    sys.exit(apply_subset(sub_path, m, tests_dir))


if __name__ == '__main__':
    main()
