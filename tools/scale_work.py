#!/usr/bin/env python3
import argparse
import json
import math
import os
import re
import subprocess
import sys
import tempfile

NUM_PAT = r'[+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?'
RE_CYCLE_UNBOUNDED = re.compile(r'^TLAC_WORK_CYCLE:\s+UNBOUNDED(?:\s+\((.*)\))?\s*$')
RE_CYCLE_ACYCLIC = re.compile(r'^TLAC_WORK_CYCLE:\s+ACYCLIC\b')
RE_CYCLE_BOUNDED = re.compile(
    rf'^TLAC_WORK_CYCLE:\s+({NUM_PAT})\s+\(w=({NUM_PAT}),\s*c=({NUM_PAT}),\s*len=(\d+)\)(?:\s+.*)?$'
)
RE_CYCLE_FALLBACK = re.compile(rf'^TLAC_WORK_CYCLE:\s+({NUM_PAT})\b')
RE_MACRO_UNBOUNDED = re.compile(r'^TLAC_WORK_MACRO:\s+UNBOUNDED(?:\s+\((.*)\))?\s*$')
RE_MACRO_BOUNDED = re.compile(rf'^TLAC_WORK_MACRO:\s+({NUM_PAT})\s+\(steps=(\d+)\)(?:\s+.*)?$')
RE_MACRO_FALLBACK = re.compile(rf'^TLAC_WORK_MACRO:\s+({NUM_PAT})\b')
RE_SUMMARY = re.compile(
    rf'^TLAC_WORK_SUMMARY:\s+max=({NUM_PAT})\s+mean=({NUM_PAT})\s+burst\((\d+)\)=({NUM_PAT})\s+states=(\d+)\s+edges=(\d+)\s*$'
)
RE_ACTION = re.compile(
    rf'^TLAC_WORK_ACTION\s+(.+?):\s+max=({NUM_PAT})\s+mean=({NUM_PAT})\s+count=(\d+)\s*$'
)
DEG_LABELS = ('O(1)', 'O(N)', 'O(N^2)', 'O(N^3)')


def parse_num(tok):
    val = float(tok)
    if val.is_integer() and '.' not in tok and 'e' not in tok.lower():
        return int(tok)
    return val


def parse_work_output(text):
    result = {
        'cycle': None,
        'macro': None,
        'summary': None,
        'actions': {},
    }
    for raw in text.splitlines():
        line = raw.strip()
        if not line.startswith('TLAC_WORK_'):
            continue
        m = RE_CYCLE_UNBOUNDED.match(line)
        if m:
            result['cycle'] = {'status': 'UNBOUNDED', 'value': math.inf, 'detail': m.group(1) or ''}
            continue
        if RE_CYCLE_ACYCLIC.match(line):
            result['cycle'] = {'status': 'ACYCLIC', 'value': None}
            continue
        m = RE_CYCLE_BOUNDED.match(line)
        if m:
            result['cycle'] = {
                'status': 'BOUNDED',
                'value': float(m.group(1)),
                'w': parse_num(m.group(2)),
                'c': parse_num(m.group(3)),
                'len': int(m.group(4)),
            }
            continue
        m = RE_CYCLE_FALLBACK.match(line)
        if m:
            result['cycle'] = {'status': 'BOUNDED', 'value': float(m.group(1))}
            continue
        m = RE_MACRO_UNBOUNDED.match(line)
        if m:
            result['macro'] = {'status': 'UNBOUNDED', 'value': math.inf, 'detail': m.group(1) or ''}
            continue
        m = RE_MACRO_BOUNDED.match(line)
        if m:
            result['macro'] = {
                'status': 'BOUNDED',
                'value': float(m.group(1)),
                'steps': int(m.group(2)),
            }
            continue
        m = RE_MACRO_FALLBACK.match(line)
        if m:
            result['macro'] = {'status': 'BOUNDED', 'value': float(m.group(1))}
            continue
        m = RE_SUMMARY.match(line)
        if m:
            result['summary'] = {
                'max': float(m.group(1)),
                'mean': float(m.group(2)),
                'burst_k': int(m.group(3)),
                'burst': float(m.group(4)),
                'states': int(m.group(5)),
                'edges': int(m.group(6)),
            }
            continue
        m = RE_ACTION.match(line)
        if m:
            result['actions'][m.group(1).strip()] = {
                'max': float(m.group(2)),
                'mean': float(m.group(3)),
                'count': int(m.group(4)),
            }
    return result


def qr_ols(xs, ys, deg):
    m = len(xs)
    p = deg + 1
    scale = max(abs(x) for x in xs) or 1.0
    a = [[(xs[i] / scale) ** j for j in range(p)] for i in range(m)]
    b = [float(y) for y in ys]
    for k in range(p):
        norm = math.sqrt(sum(a[i][k] * a[i][k] for i in range(k, m)))
        if norm == 0.0:
            continue
        sign = 1.0 if a[k][k] >= 0.0 else -1.0
        v = [a[i][k] for i in range(k, m)]
        v[0] += sign * norm
        v2 = sum(vi * vi for vi in v)
        if v2 == 0.0:
            continue
        beta = 2.0 / v2
        for j in range(k, p):
            dot = sum(v[i - k] * a[i][j] for i in range(k, m))
            for i in range(k, m):
                a[i][j] -= beta * dot * v[i - k]
        dot_b = sum(v[i - k] * b[i] for i in range(k, m))
        for i in range(k, m):
            b[i] -= beta * dot_b * v[i - k]
    c = [0.0] * p
    for k in range(p - 1, -1, -1):
        s = b[k] - sum(a[k][j] * c[j] for j in range(k + 1, p))
        c[k] = 0.0 if abs(a[k][k]) < 1e-15 else s / a[k][k]
    coeffs = [c[j] / (scale ** j) for j in range(p)]
    sse = 0.0
    for i in range(m):
        pred = sum(coeffs[j] * (xs[i] ** j) for j in range(p))
        diff = ys[i] - pred
        sse += diff * diff
    return coeffs, sse


def classify_scaling(ns, ys):
    pairs = sorted(zip(ns, ys), key=lambda kv: kv[0])
    if any(y is not None and math.isinf(y) for _, y in pairs):
        return {'class': 'UNBOUNDED', 'degree': None, 'coeffs': [], 'r2': None}
    finite = [(float(n), float(y)) for n, y in pairs if y is not None and not math.isnan(y)]
    m = len(finite)
    if m < 2:
        return {'class': 'INSUFFICIENT', 'degree': None, 'coeffs': [], 'r2': None}
    xs = [p[0] for p in finite]
    vs = [p[1] for p in finite]
    if any(xs[i] >= xs[i + 1] for i in range(m - 1)):
        raise ValueError('parameter sizes must be strictly distinct')
    y_min = min(vs)
    y_max = max(vs)
    y_span = y_max - y_min
    y_scale = max(abs(y_min), abs(y_max), 1.0)
    tail_slope = (vs[-1] - vs[-2]) / (xs[-1] - xs[-2])
    c0, sse0 = qr_ols(xs, vs, 0)
    if y_span <= 1e-9 * y_scale or tail_slope <= 1e-9 * y_scale:
        return {'class': 'O(1)', 'degree': 0, 'coeffs': c0, 'r2': 1.0}
    if m < 3:
        return {'class': 'INSUFFICIENT', 'degree': None, 'coeffs': [], 'r2': None}
    best_deg = 0
    best_coeffs = c0
    best_sse = sse0
    sse_eps = 1e-18 * y_scale * y_scale
    for deg in (1, 2, 3):
        if m < deg + 2:
            break
        if best_sse <= sse_eps:
            break
        coeffs, sse = qr_ols(xs, vs, deg)
        lead = coeffs[deg]
        if lead <= 0.0:
            continue
        if lead * (xs[-1] ** deg) <= 0.05 * y_span:
            continue
        dof = m - (deg + 1)
        delta_p = deg - best_deg
        if sse <= sse_eps:
            f_stat = math.inf
        elif sse >= best_sse:
            continue
        else:
            f_stat = ((best_sse - sse) / delta_p) / (sse / dof)
        if sse < 0.5 * best_sse and f_stat >= 6.0:
            best_deg = deg
            best_coeffs = coeffs
            best_sse = sse
    r2 = 1.0 if sse0 <= sse_eps else max(0.0, 1.0 - best_sse / sse0)
    return {
        'class': DEG_LABELS[best_deg],
        'degree': best_deg,
        'coeffs': best_coeffs,
        'r2': r2,
    }


def parse_sizes(spec):
    out = []
    for part in spec.split(','):
        tok = part.strip()
        if not tok:
            continue
        if '..' in tok:
            lo_s, hi_s = tok.split('..', 1)
            lo, hi = int(lo_s), int(hi_s)
            step = 1 if hi >= lo else -1
            out.extend(range(lo, hi + step, step))
        else:
            out.append(int(tok))
    if not out:
        raise ValueError('empty --sizes specification')
    return out


def rewrite_cfg(text, param, val_str):
    if '{N}' in text or '{VAL}' in text:
        return text.replace('{N}', val_str).replace('{VAL}', val_str)
    if not param:
        return text
    lines = text.splitlines(keepends=True)
    re_inline = re.compile(rf'^(\s*(?:CONSTANTS?\s+)?){re.escape(param)}(\s*=\s*).*$')
    replaced = False
    out = []
    for ln in lines:
        m = re_inline.match(ln)
        if m and not replaced:
            nl = '\n' if ln.endswith('\n') else ''
            out.append(f'{m.group(1)}{param}{m.group(2)}{val_str}{nl}')
            replaced = True
        else:
            out.append(ln)
    if not replaced:
        if out and not out[-1].endswith('\n'):
            out.append('\n')
        out.append(f'CONSTANT {param} = {val_str}\n')
    return ''.join(out)


def prepare_run_dir(spec_dir, cfg_name, param, val_str, tmp_root, n):
    run_dir = os.path.join(tmp_root, f'n_{n}')
    os.makedirs(run_dir, exist_ok=True)
    cfg_base = cfg_name[:-4] if cfg_name.endswith('.cfg') else cfg_name
    cfg_file = cfg_base + '.cfg'
    for entry in os.listdir(spec_dir):
        src = os.path.join(spec_dir, entry)
        dst = os.path.join(run_dir, entry)
        if entry == cfg_file:
            continue
        if os.path.isfile(src):
            os.symlink(os.path.abspath(src), dst)
    src_cfg = os.path.join(spec_dir, cfg_file)
    with open(src_cfg, 'r', encoding='utf-8') as f:
        cfg_text = f.read()
    new_cfg = rewrite_cfg(cfg_text, param, val_str)
    out_cfg_base = f'{cfg_base}_N{n}'
    with open(os.path.join(run_dir, out_cfg_base + '.cfg'), 'w', encoding='utf-8') as f:
        f.write(new_cfg)
    return run_dir, out_cfg_base


def find_tlac_out(out_dir, spec_dir, cfg):
    cfg_base = os.path.basename(cfg[:-4] if cfg.endswith('.cfg') else cfg)
    candidates = []
    if os.path.isdir(spec_dir):
        resolved = os.path.realpath(spec_dir)
        name = os.path.basename(os.path.dirname(resolved) if os.path.basename(resolved) == 'specs' else resolved)
        candidates.append(os.path.join(out_dir, 'tlac', name, cfg_base, cfg_base + '.out'))
    candidates.append(os.path.join(out_dir, 'tlac', spec_dir, cfg_base, cfg_base + '.out'))
    for path in candidates:
        if os.path.isfile(path):
            return path
    return None


def run_single(tlac_sh, spec_dir, module, cfg, cap, env_extra, out_dir):
    env = os.environ.copy()
    env['TLA_OUT'] = out_dir
    env.update(env_extra)
    cmd = [tlac_sh, spec_dir, module, cfg, str(cap)]
    proc = subprocess.run(cmd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    out = proc.stdout
    out_path = find_tlac_out(out_dir, spec_dir, cfg)
    if out_path is not None:
        with open(out_path, 'r', encoding='utf-8') as f:
            out = out + '\n' + f.read()
    return proc.returncode, out


def extract_series(rows):
    series = {}
    ns = [r['n'] for r in rows]

    def add_metric(name, vals, status_list=None):
        if status_list and all(s == 'ACYCLIC' for s in status_list if s is not None):
            series[name] = {'values': vals, 'fit': {'class': 'ACYCLIC', 'degree': None, 'coeffs': [], 'r2': None}}
            return
        if any(v is not None for v in vals):
            series[name] = {'values': vals, 'fit': classify_scaling(ns, vals)}

    cyc_vals = [r['parsed']['cycle']['value'] if r['parsed']['cycle'] else None for r in rows]
    cyc_st = [r['parsed']['cycle']['status'] if r['parsed']['cycle'] else None for r in rows]
    add_metric('cycle', cyc_vals, cyc_st)

    mac_vals = [r['parsed']['macro']['value'] if r['parsed']['macro'] else None for r in rows]
    add_metric('macro', mac_vals)

    for key in ('max', 'mean', 'burst'):
        vals = [r['parsed']['summary'][key] if r['parsed']['summary'] else None for r in rows]
        add_metric(f'summary.{key}', vals)

    act_names = sorted({a for r in rows for a in r['parsed']['actions'].keys()})
    for act in act_names:
        for key in ('max', 'mean'):
            vals = [
                r['parsed']['actions'][act][key] if act in r['parsed']['actions'] else None
                for r in rows
            ]
            add_metric(f'action.{act}.{key}', vals)
    return series


def fmt_val(v):
    if v is None:
        return '-'
    if math.isinf(v):
        return 'UNBOUNDED'
    if isinstance(v, float) and v.is_integer() and abs(v) < 1e12:
        return str(int(v))
    if isinstance(v, float):
        return f'{v:.4g}'
    return str(v)


def print_report(rows, series):
    header = ['N', 'states', 'edges', 'sum.max', 'sum.mean', 'sum.burst', 'macro', 'cycle']
    table = [header]
    for r in rows:
        p = r['parsed']
        sm = p['summary']
        mc = p['macro']
        cy = p['cycle']
        cy_s = '-' if not cy else (cy['status'] if cy['status'] != 'BOUNDED' else fmt_val(cy['value']))
        mc_s = '-' if not mc else (mc['status'] if mc['status'] != 'BOUNDED' else fmt_val(mc['value']))
        table.append([
            str(r['n']),
            str(sm['states']) if sm else '-',
            str(sm['edges']) if sm else '-',
            fmt_val(sm['max']) if sm else '-',
            fmt_val(sm['mean']) if sm else '-',
            fmt_val(sm['burst']) if sm else '-',
            mc_s,
            cy_s,
        ])
    widths = [max(len(row[c]) for row in table) for c in range(len(header))]
    for idx, row in enumerate(table):
        print('  '.join(row[c].rjust(widths[c]) for c in range(len(header))))
        if idx == 0:
            print('  '.join('-' * widths[c] for c in range(len(header))))
    print()
    print('Scaling classification:')
    for name, info in series.items():
        fit = info['fit']
        vals_s = ', '.join(fmt_val(v) for v in info['values'])
        if fit['degree'] is not None and fit['coeffs']:
            lead = fit['coeffs'][fit['degree']]
            r2 = fit['r2']
            print(f'  {name}: {fit["class"]} (lead={lead:.4g}, R2={r2:.4f}) [{vals_s}]')
        else:
            print(f'  {name}: {fit["class"]} [{vals_s}]')


def run_self_test():
    cases = [
        ([1, 2, 3, 4], [5, 5, 5, 5], 'O(1)'),
        ([1, 2, 3, 4], [0, 0, 0, 0], 'O(1)'),
        ([1, 2, 3, 4], [2.5, 4, 4, 4], 'O(1)'),
        ([2, 3, 4, 5], [2.5, 4, 4, 4], 'O(1)'),
        ([1, 2, 3, 4], [10, 8, 6, 4], 'O(1)'),
        ([1, 2, 3, 4, 5], [4.0, 4.1, 3.9, 4.05, 4.02], 'O(1)'),
        ([1, 2, 3, 4], [3, 5, 7, 9], 'O(N)'),
        ([2, 3, 4, 5, 6], [14, 16, 18, 20, 22], 'O(N)'),
        ([1, 2, 3, 4], [1, 3, 3, 4], 'O(N)'),
        ([1, 2, 3, 4, 5], [1, 3, 3, 4, 5], 'O(N)'),
        ([1, 2, 3, 4, 5], [1.1, 1.9, 3.2, 3.8, 5.1], 'O(N)'),
        ([1, 2, 3, 4], [1, 4, 9, 16], 'O(N^2)'),
        ([1, 2, 3, 4, 5], [2, 5, 10, 17, 26], 'O(N^2)'),
        ([2, 3, 4, 5, 6], [1, 3, 6, 10, 15], 'O(N^2)'),
        ([1, 2, 3, 4, 5], [1.2, 3.8, 9.3, 15.7, 25.2], 'O(N^2)'),
        ([1, 2, 3, 4], [1, 8, 27, 64], 'O(N^2)'),
        ([1, 2, 3, 4, 5], [1, 8, 27, 64, 125], 'O(N^3)'),
        ([1, 2, 3, 4, 5, 6], [n ** 3 + 2 * n ** 2 + n + 3 for n in range(1, 7)], 'O(N^3)'),
        ([1, 2, 3, 4, 5], [1.5, 7.5, 27.8, 63.2, 125.5], 'O(N^3)'),
        ([2, 4, 8, 16, 32], [n ** 3 for n in (2, 4, 8, 16, 32)], 'O(N^3)'),
        ([1, 2, 3], [1, 4, 9], 'O(N)'),
        ([1, 2], [1, 4], 'INSUFFICIENT'),
        ([1], [5], 'INSUFFICIENT'),
        ([1, 2, 3], [1, math.inf, math.inf], 'UNBOUNDED'),
    ]
    for ns, ys, expected in cases:
        got = classify_scaling(ns, ys)['class']
        if got != expected:
            raise AssertionError(f'classify_scaling({ns}, {ys}) = {got}, expected {expected}')

    sample_bounded = '\n'.join([
        'TLAC_WORK_CYCLE: 2.500 (w=5, c=2, len=3)',
        'TLAC_WORK_MACRO: 12 (steps=4)',
        'TLAC_WORK_SUMMARY: max=12 mean=3.50 burst(4)=10 states=100 edges=240',
        'TLAC_WORK_ACTION Push: max=6 mean=2.25 count=40',
        'TLAC_WORK_ACTION Pop: max=1 mean=1.00 count=35',
    ])
    p1 = parse_work_output(sample_bounded)
    assert p1['cycle'] == {'status': 'BOUNDED', 'value': 2.5, 'w': 5, 'c': 2, 'len': 3}
    assert p1['macro'] == {'status': 'BOUNDED', 'value': 12.0, 'steps': 4}
    assert p1['summary'] == {'max': 12.0, 'mean': 3.5, 'burst_k': 4, 'burst': 10.0, 'states': 100, 'edges': 240}
    assert p1['actions']['Push'] == {'max': 6.0, 'mean': 2.25, 'count': 40}
    assert p1['actions']['Pop'] == {'max': 1.0, 'mean': 1.0, 'count': 35}

    sample_unbounded = '\n'.join([
        'TLAC_WORK_CYCLE: UNBOUNDED (w=5, c=0, len=2)',
        'TLAC_WORK_MACRO: UNBOUNDED (cycle len=2)',
    ])
    p2 = parse_work_output(sample_unbounded)
    assert p2['cycle']['status'] == 'UNBOUNDED' and math.isinf(p2['cycle']['value'])
    assert p2['macro']['status'] == 'UNBOUNDED' and math.isinf(p2['macro']['value'])

    p3 = parse_work_output('TLAC_WORK_CYCLE: ACYCLIC\n')
    assert p3['cycle'] == {'status': 'ACYCLIC', 'value': None}

    print(f'scale_work self-test ok ({len(cases)} classifier cases + 3 parser cases)')
    return 0


def build_parser():
    p = argparse.ArgumentParser(prog='scale_work.py')
    p.add_argument('--self-test', action='store_true')
    p.add_argument('--spec-dir')
    p.add_argument('--module')
    p.add_argument('--cfg')
    p.add_argument('--param')
    p.add_argument('--value-fmt', default='{N}')
    p.add_argument('--sizes')
    p.add_argument('--work-action')
    p.add_argument('--work-macro')
    p.add_argument('--work-cycle')
    p.add_argument('--work-burst')
    p.add_argument('--cap', type=int, default=300)
    p.add_argument('--tlac')
    p.add_argument('--env', action='append', default=[])
    p.add_argument('--json', action='store_true')
    p.add_argument('--verbose', action='store_true')
    return p


def main(argv=None):
    args = build_parser().parse_args(argv)
    if args.self_test:
        return run_self_test()
    if not (args.spec_dir and args.module and args.cfg and args.sizes):
        sys.stderr.write('error: --spec-dir, --module, --cfg, and --sizes are required\n')
        return 2
    sizes = parse_sizes(args.sizes)
    tlac_sh = args.tlac or os.path.join(
        os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'tlac.sh'
    )
    env_extra = {}
    if args.work_action is not None:
        env_extra['TLAC_WORK_ACTION'] = args.work_action
    if args.work_macro is not None:
        env_extra['TLAC_WORK_MACRO'] = args.work_macro
    if args.work_cycle is not None:
        env_extra['TLAC_WORK_CYCLE'] = args.work_cycle
    for item in args.env:
        if '=' not in item:
            sys.stderr.write(f'error: invalid --env entry: {item}\n')
            return 2
        k, v = item.split('=', 1)
        env_extra[k] = v
    if args.work_burst is not None:
        wa = env_extra.get('TLAC_WORK_ACTION', os.environ.get('TLAC_WORK_ACTION'))
        if wa and ':' not in wa:
            env_extra['TLAC_WORK_ACTION'] = f'{wa}:{args.work_burst}'
    rows = []
    with tempfile.TemporaryDirectory(prefix='tlac_scale_work_') as tmp_root:
        out_dir = os.path.join(tmp_root, 'out')
        for n in sizes:
            val_str = args.value_fmt.format(N=n)
            mod_n = args.module.format(N=n)
            cfg_n = args.cfg.format(N=n)
            if args.param or '{N}' not in args.cfg:
                run_dir, run_cfg = prepare_run_dir(
                    args.spec_dir, cfg_n, args.param, val_str, tmp_root, n
                )
            else:
                run_dir, run_cfg = args.spec_dir, cfg_n
            rc, out = run_single(tlac_sh, run_dir, mod_n, run_cfg, args.cap, env_extra, out_dir)
            if args.verbose:
                sys.stderr.write(f'--- N={n} (rc={rc}) ---\n{out}\n')
            if rc != 0:
                sys.stderr.write(f'error: tlac.sh failed for N={n} (rc={rc})\n{out}\n')
                return rc
            rows.append({'n': n, 'rc': rc, 'parsed': parse_work_output(out)})
    series = extract_series(rows)
    if args.json:
        payload = {
            'rows': rows,
            'series': series,
        }
        print(json.dumps(payload, indent=2, allow_nan=True))
    else:
        print_report(rows, series)
    return 0


if __name__ == '__main__':
    sys.exit(main())
