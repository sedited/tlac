#!/usr/bin/env bash
D=$(cd "$(dirname "$0")" && pwd)
R=$(dirname "$D")
T=$R/tlac.sh
CAP=${CAP:-600}
REPS=${REPS:-3}
THREADS=${THREADS:-1 2 7 16}
J=${TLAC_BUILD_JOBS:-$(nproc)}
W=$(mktemp -d)
trap 'rm -rf "$W"' EXIT
TESTS="SymT a_sym k_symcanon r_sym_union R_F1_P1 R_F1_P4 R_Spec_P4 j_live j_live2 s_conslive_L2 s_conslive_bL2 V2_live_v1_no_retry V2_live_v1first
s_cons1 s_cons2 s_cons5 t_cons MC ACP_NB_WRONG_TLC m_flight_lt DieHard MCMajorityDeadlock MCChangRoberts Chameneos k_recintern c_short2 t_err"
sp() { case "$1" in */*) echo "$D/specs/${1%/*} ${1##*/}" ;; *) echo "$D/specs $1" ;; esac; }
{
  while IFS=$'\t' read -r DIR M C X; do echo "1 ${X:-1000000} - $R/bench/$DIR $M $C"; done < "$R/bench/configs.tsv"
  for C in $TESTS; do
    M=$(awk -F'\t' -v c="$C" '$1 == c {print $2}' "$D/expect.tsv")
    [ -n "$M" ] && echo "0 1000 - $(sp "$M") $C"
  done
  tail -n +2 "$D/max.tsv" | while IFS=$'\t' read -r C M X E; do [ "${E%% *}" = exit ] || echo "0 1000 $X $(sp "$M") $C"; done
} > "$W/list"
build() {
  if [ "$4" = - ]; then TLA_OUT=$W/$1 TLAC_CC_JOBS=${TLAC_CC_JOBS:-2} TLAC_BUILD_ONLY=1 "$T" "$5" "$6" "$7" > /dev/null 2>&1
  else TLA_OUT=$W/$1 TLAC_MAX=$4 TLAC_CC_JOBS=${TLAC_CC_JOBS:-2} TLAC_BUILD_ONLY=1 "$T" "$5" "$6" "$7" > /dev/null 2>&1; fi
}
export -f build
export W T
awk '{print NR, $0}' "$W/list" | xargs -P "$J" -L1 bash -c 'build "$@"' _
python3 - "$W" "$T" "$CAP" "$REPS" "$THREADS" <<'PY'
import glob, hashlib, os, re, signal, subprocess, sys, threading

W, T, CAP, REPS, THREADS_STR = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
THREADS = [int(x) for x in THREADS_STR.split()]
VRE = re.compile(
    r'Model checking completed\. No error has been found\.|'
    r'Invariant [A-Za-z0-9_]+ is violated|'
    r'Action property [A-Za-z0-9_]+ is violated|'
    r'Temporal properties were violated|'
    r'Deadlock reached|'
    r'Error: [^.]*|'
    r'TLAC_DISK: [^;]*'
)
REFRE = re.compile(r'refused: .*|TLAC_DISK refused: .*')
DSRE = re.compile(r'([0-9,]+) distinct states found')
STRE = re.compile(r'^State [0-9]+:', re.M)
NMRE = re.compile(r'(?:Invariant|property) ([A-Za-z0-9_]+)')

configs = []
with open(os.path.join(W, 'list')) as f:
    for idx, ln in enumerate(f, 1):
        ps = ln.strip().split()
        if not ps:
            continue
        is_b, est, mx, sd, mod, cfg = int(ps[0]), int(ps[1]), ps[2], ps[3], ps[4], ps[5]
        bins = glob.glob(os.path.join(W, str(idx), 'tlac', '*', cfg, 'model'))
        mbin = bins[0] if bins and os.access(bins[0], os.X_OK) else None
        configs.append((idx, is_b, est, mx, sd, mod, cfg, mbin))

tasks = []
for idx, is_b, est, mx, sd, mod, cfg, mbin in configs:
    tasks.append((idx, is_b, est, mx, sd, mod, cfg, mbin, 1, 0))
    for th in THREADS:
        if th == 1:
            continue
        for r in range(REPS):
            tasks.append((idx, is_b, est, mx, sd, mod, cfg, mbin, th, r))

tasks.sort(key=lambda t: (-t[1], -(t[2] / max(1, min(t[8], 8))), -t[8], t[0], t[9]))

max_cores = int(os.environ.get('TLAC_DET_CORES') or os.cpu_count() or 4)
max_bench = int(os.environ.get('TLAC_DET_BENCH') or 6)
cond = threading.Condition()
used_cores = 0
used_bench = 0
active = 0
results = {}


def parse_out(rc, out_path):
    try:
        text = open(out_path, errors='replace').read()
    except OSError:
        text = ''
    if rc == 4:
        rm = REFRE.search(text)
        a = 'refused'
        v = (rm.group(0)[:300] if rm else '') or '?'
        g = ''
        tr = '0'
    else:
        a = f'exit {rc}'
        vm = VRE.search(text)
        v = vm.group(0) if vm else ''
        if rc == 124:
            v = f'capped at {CAP}s' + (f', {v}' if v else '')
        v = v or '?'
        ds = DSRE.findall(text)
        g = ds[-1].replace(',', '') if ds else ''
        tr = str(len(STRE.findall(text)))
    lines = text.splitlines()
    mx = ''.join(ln + ';' for ln in lines if ln.startswith('Maximum of'))
    nm = NMRE.search(v)
    name = nm.group(1) if nm else ''
    p_on = False
    hl = []
    for ln in lines:
        if ln.startswith('Error'):
            p_on = True
        if 'states generated' in ln:
            p_on = False
        if p_on:
            hl.append(ln + '\n')
    h = hashlib.sha256(''.join(hl).encode()).hexdigest()[:16]
    return (a, v, g, tr, mx, name, h)


def run_task(task, need_c, need_b):
    global used_cores, used_bench, active
    idx, is_b, est, mx, sd, mod, cfg, mbin, th, r = task
    out_path = os.path.join(W, f'out_{idx}_{th}_{r}')
    try:
        env = dict(os.environ, TLAC_THREADS=str(th))
        if mbin:
            with open(out_path, 'wb') as of:
                p = subprocess.Popen([mbin], stdout=of, stderr=subprocess.STDOUT, env=env, start_new_session=True)
                try:
                    rc = p.wait(timeout=CAP)
                except subprocess.TimeoutExpired:
                    try:
                        os.killpg(p.pid, signal.SIGKILL)
                    except ProcessLookupError:
                        pass
                    p.wait()
                    rc = 124
            res = parse_out(rc, out_path)
        else:
            fb_out = os.path.join(W, f'fb_{idx}_{th}_{r}')
            env['TLA_OUT'] = fb_out
            env['TLAC_CC_JOBS'] = '1'
            if mx != '-':
                env['TLAC_MAX'] = mx
            p = subprocess.Popen([T, sd, mod, cfg, str(CAP)], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, env=env, start_new_session=True)
            out_b, _ = p.communicate()
            line = out_b.decode(errors='replace').splitlines()[-1] if out_b else ''
            parts = line.split('|')
            a = parts[1].strip() if len(parts) > 1 else ''
            v = parts[2].strip() if len(parts) > 2 else ''
            gs = parts[3] if len(parts) > 3 else ''
            gt = parts[4] if len(parts) > 4 else ''
            gm = re.search(r'[0-9,]+', gs)
            g = gm.group(0).replace(',', '') if gm else ''
            tm = re.search(r'[0-9]+', gt)
            tr = tm.group(0) if tm else ''
            nm = NMRE.search(v)
            name = nm.group(1) if nm else ''
            res = (a, v, g, tr, '', name, '')
        results[(idx, th, r)] = res
    finally:
        try:
            os.unlink(out_path)
        except OSError:
            pass
        with cond:
            used_cores -= need_c
            used_bench -= need_b
            active -= 1
            cond.notify_all()


pending = list(tasks)
with cond:
    while pending or active > 0:
        launched = False
        for i, task in enumerate(pending):
            need_c = min(task[8], max_cores)
            need_b = 1 if task[1] else 0
            if used_cores + need_c <= max_cores and used_bench + need_b <= max_bench:
                pending.pop(i)
                used_cores += need_c
                used_bench += need_b
                active += 1
                t = threading.Thread(target=run_task, args=(task, need_c, need_b), daemon=True)
                t.start()
                launched = True
                break
        if not launched:
            cond.wait()

P = 0
F = 0
for idx, is_b, est, mx, sd, mod, cfg, mbin in configs:
    bt = results[(idx, 1, 0)]
    ba, bv, bg, btr, bm, bn, bh = bt
    bstr = '|'.join(bt)
    if 'capped' in bv or bv == '':
        print(f'skip {cfg} | {bstr}')
        continue
    cfg_path = os.path.join(sd, cfg + '.cfg')
    cfg_txt = open(cfg_path, errors='replace').read() if os.path.isfile(cfg_path) else ''
    bad = ''
    for th in THREADS:
        if th == 1:
            continue
        for r in range(REPS):
            gt = results[(idx, th, r)]
            ga, gv, gg, gtr, gm, gn, gh = gt
            gstr = '|'.join(gt)
            if ga != ba:
                bad += f'; t{th}: {gstr}'
            elif ga == 'exit 0' and (gv, gg, gtr, gm) != (bv, bg, btr, bm):
                bad += f'; t{th}: {gstr}'
            elif ga != 'exit 0' and (
                gtr != btr
                or (gn != bn and not (gn and re.search(r'\b' + re.escape(gn) + r'\b', cfg_txt)))
                or (gn == bn and gv != bv)
                or gm != bm
            ):
                bad += f'; t{th}: {gstr}'
            elif ga != 'exit 0' and gh != bh:
                print(f'alt  {cfg} t{th} | {gstr}')
    if not bad:
        P += 1
        print(f'ok   {cfg} | {bstr}')
    else:
        F += 1
        print(f'DIFF {cfg} | t1: {bstr}{bad}')

print(f'{P} deterministic, {F} differ')
sys.exit(0 if F == 0 else 1)
PY
