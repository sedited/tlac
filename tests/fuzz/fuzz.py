import os, sys, re, json, copy, time, shutil, signal, random, subprocess, argparse, tempfile, pickle
from collections import Counter
from concurrent.futures import ProcessPoolExecutor, ThreadPoolExecutor, as_completed
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gen
from gen import N, L, R, INT, BOOL, STR, MV
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import validate_trace

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), '..', '..'))
JAR = os.environ.get('TLA2TOOLS') or os.path.join(ROOT, 'tla2tools.jar')
CAP = int(os.environ.get('FUZZ_CAP', '60'))
VRE = re.compile(r'Model checking completed. No error has been found|Invariant [A-Za-z0-9_]+ is violated|Action property [A-Za-z0-9_]+ is violated|Temporal properties were violated|Deadlock reached|Error: .*')
BOUND = re.compile(r'^(v|L|p|a)\d+$|^@$')
DOT_NODE_RE = re.compile(r'^(-?\d+)\s+\[label="((?:[^"\\]|\\.)*)"(.*)\];?\s*$')
DOT_EDGE_RE = re.compile(r'^(-?\d+)\s*->\s*(-?\d+)\s*\[label="((?:[^"\\]|\\.)*)"')
STATS_HDR_RE = re.compile(r'^Action coverage & permissiveness \((\d+) actions, (\d+) states expanded, (\d+) edges, (\d+) pairs, (\d+) det_pairs, [0-9.]+% det, max_branch=(\d+), max_out=(\d+)\):$')
STATS_ACT_RE = re.compile(r'^\s+action (\S+): hits=(\d+) edges=(\d+) pairs=(\d+) nondet=(\d+) max_branch=(\d+) det=[0-9.]+%$')
STATS_DEAD_RE = re.compile(r'^Dead actions \((\d+)\):(.*)$')
OBS_HDR_RE = re.compile(r'^Projected obs permissiveness \((\d+)/(\d+) vars, (\d+) obs states, (\d+) edges, (\d+) pairs, (\d+) det_pairs, [0-9.]+% det, max_branch=(\d+)\):$')
OBS_ACT_RE = re.compile(r'^\s+obs_action (\S+): edges=(\d+) pairs=(\d+) nondet=(\d+) max_branch=(\d+) det=[0-9.]+%$')
SAN_FLAGS = '-fsanitize=address,undefined -fno-sanitize-recover=all -g -O1'
UNION_EX = r'^(A\d+) == .*\\E v\d+ \\in UNION \('
DRIVER_SRC = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'fuzz_rt_driver.c')


def find_union_acts(src):
    ua = set(re.findall(UNION_EX, src, re.M))
    ras = set(re.findall(r'^(RA\d+b?)\([^)]*\) == .*\\E v\d+ \\in UNION \(', src, re.M))
    changed = True
    while changed:
        changed = False
        for m in re.finditer(r'^(RA\d+b?|A\d+|Next)(?:\([^)]*\))? == (.*)$', src, re.M):
            nm, body = m.group(1), m.group(2)
            if nm not in ras and nm not in ua and any(re.search(r'\b' + re.escape(r) + r'\b', body) for r in ras | ua):
                if nm.startswith('RA'): ras.add(nm)
                else: ua.add(nm)
                changed = True
    return ua | ras


def has_dump_dot():
    for rel in ('tlac.sh', os.path.join('rt', 'bfs.c')):
        p = os.path.join(ROOT, rel)
        if os.path.isfile(p) and 'TLAC_DUMP_DOT' in open(p).read():
            return True
    return False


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
        elif 'Invariant ' in v:
            im = re.search(r'Invariant ([A-Za-z0-9_]+) is violated', v)
            r['cls'], r['prop'] = 'invariant', im.group(1) if im else v.split()[1]
        elif 'Action property' in v:
            am = re.search(r'Action property ([A-Za-z0-9_]+) is violated', v)
            r['cls'], r['prop'] = 'property', am.group(1) if am else v.split()[2]
        elif 'Temporal properties' in v: r['cls'] = 'temporal'
        elif 'Deadlock' in v: r['cls'] = 'deadlock'
        elif v.startswith('Error:'): r['cls'] = 'error'
        else: r['cls'] = 'none'
    r['msg'] = v[:200]
    ds = re.findall(r'([0-9,]+) distinct states found', out)
    r['distinct'] = int(ds[-1].replace(',', '')) if ds else None
    states, raw_states, cur, rcur = [], [], None, None
    for line in out.splitlines():
        if re.match(r'^State \d+:', line):
            cur, rcur = [], []
            states.append(cur)
            raw_states.append(rcur)
        elif cur is not None:
            if line.strip() == '' or re.match(r'^\d+ states generated|^Back to state|^Finished|^Error', line): cur = rcur = None
            else:
                cur.append(re.sub(r'^/\\ ', '', line).replace('<< >>', '<<>>'))
                rcur.append(line.replace('<< >>', '<<>>'))
        elif 'by the initial state:' in line and not states and not re.search(r'^State 1:', out, re.M):
            cur, rcur = [], []
            states.append(cur)
            raw_states.append(rcur)
    r['trace'] = ['\n'.join(s) for s in states]
    r['ctrace'] = [canon_state_tuple(parse_state_label('\n'.join(s))) for s in raw_states]
    ep = out.find('Error:')
    r['err_lines'] = {int(m) for m in re.findall(r'(?:line|Line) (\d+), col', out[ep:] if ep >= 0 else '')}
    r['prints'] = sorted(set(re.findall(r'^<<"P", .*$', out, re.M)))
    return r


def unescape_dot(s):
    out, i, n = [], 0, len(s)
    while i < n:
        if s[i] == '\\' and i + 1 < n:
            c = s[i + 1]
            if c == 'n': out.append('\n')
            elif c == 't': out.append('\t')
            elif c == 'r': out.append('\r')
            elif c == '"': out.append('"')
            elif c == '\\': out.append('\\')
            else: out.append('\\' + c)
            i += 2
        else:
            out.append(s[i])
            i += 1
    return ''.join(out)


def split_top(s, sep):
    parts, cur, i, n = [], [], 0, len(s)
    depth_b = depth_p = depth_k = depth_a = 0
    in_str = False
    sl = len(sep)
    while i < n:
        c = s[i]
        if in_str:
            cur.append(c)
            if c == '\\' and i + 1 < n:
                cur.append(s[i + 1])
                i += 2
                continue
            if c == '"': in_str = False
            i += 1
            continue
        if c == '"':
            in_str = True
            cur.append(c)
            i += 1
            continue
        if s[i:i + 2] == '<<':
            depth_a += 1
            cur.append('<<')
            i += 2
            continue
        if s[i:i + 2] == '>>' and depth_a > 0:
            depth_a -= 1
            cur.append('>>')
            i += 2
            continue
        if c == '{': depth_b += 1
        elif c == '}': depth_b -= 1
        elif c == '(': depth_p += 1
        elif c == ')': depth_p -= 1
        elif c == '[': depth_k += 1
        elif c == ']': depth_k -= 1
        if depth_b == 0 and depth_p == 0 and depth_k == 0 and depth_a == 0 and s[i:i + sl] == sep:
            parts.append(''.join(cur))
            cur = []
            i += sl
            continue
        cur.append(c)
        i += 1
    parts.append(''.join(cur))
    return parts


def canon_tla_val(s):
    s = s.strip()
    if not s: return s
    if s.startswith('<<') and s.endswith('>>'):
        inner = s[2:-2].strip()
        if not inner: return '<<>>'
        parts = split_top(inner, ',')
        return '<<' + ', '.join(canon_tla_val(p) for p in parts) + '>>'
    if s.startswith('{') and s.endswith('}'):
        inner = s[1:-1].strip()
        if not inner: return '{}'
        parts = split_top(inner, ',')
        return '{' + ', '.join(sorted(canon_tla_val(p) for p in parts)) + '}'
    if s.startswith('[') and s.endswith(']'):
        inner = s[1:-1].strip()
        if not inner: return '[]'
        parts = split_top(inner, ',')
        kv = []
        for p in parts:
            lr = split_top(p, '|->')
            if len(lr) != 2: return s
            kv.append((lr[0].strip(), canon_tla_val(lr[1])))
        kv.sort(key=lambda x: x[0])
        return '[' + ', '.join(k + ' |-> ' + v for k, v in kv) + ']'
    if s.startswith('(') and s.endswith(')'):
        inner = s[1:-1].strip()
        parts = split_top(inner, '@@')
        if len(parts) > 1 or len(split_top(inner, ':>')) == 2:
            kv = []
            for p in parts:
                lr = split_top(p, ':>')
                if len(lr) != 2: return s
                kv.append((canon_tla_val(lr[0]), canon_tla_val(lr[1])))
            kv.sort()
            return '(' + ' @@ '.join(k + ' :> ' + v for k, v in kv) + ')'
    lr = split_top(s, ':>')
    if len(lr) == 2 and len(split_top(s, '@@')) == 1:
        return '(' + canon_tla_val(lr[0]) + ' :> ' + canon_tla_val(lr[1]) + ')'
    return s


def parse_state_label(lbl):
    txt = unescape_dot(lbl)
    lines = txt.splitlines()
    items = []
    for ln in lines:
        s = ln.strip()
        if s.startswith('/\\ '):
            items.append(s[3:])
        elif items and '=' not in s:
            items[-1] = items[-1] + ' ' + s
        elif s:
            items.append(s)
    st = {}
    for it in items:
        k, eq, v = it.partition('=')
        if eq:
            st[k.strip()] = canon_tla_val(v)
    return st


def canon_state_tuple(st):
    return tuple((k, st[k]) for k in sorted(st))


def parse_dot(path):
    nodes = {}
    inits = set()
    edges = []
    with open(path) as f:
        for line in f:
            m = DOT_EDGE_RE.match(line)
            if m:
                edges.append((m.group(1), unescape_dot(m.group(3)), m.group(2)))
                continue
            m = DOT_NODE_RE.match(line)
            if m:
                nid = m.group(1)
                nodes[nid] = parse_state_label(m.group(2))
                if 'filled' in m.group(3): inits.add(nid)
    return {'nodes': nodes, 'inits': inits, 'edges': edges}


def dot_ground_truth(dot, action_names, obs_vars=None):
    nodes = dot['nodes']
    edges = dot['edges']
    hits = {a: 0 for a in action_names}
    by_u = {a: {} for a in action_names}
    for u, act, v in edges:
        if act in hits:
            hits[act] += 1
            by_u[act].setdefault(u, set()).add(v)
    per_act = {}
    tot_edges = tot_pairs = tot_nondet = gmaxb = 0
    for a in action_names:
        ea = sum(len(vs) for vs in by_u[a].values())
        pa = len(by_u[a])
        nda = sum(1 for vs in by_u[a].values() if len(vs) > 1)
        mb = max((len(vs) for vs in by_u[a].values()), default=0)
        per_act[a] = {'hits': hits[a], 'edges': ea, 'pairs': pa, 'nondet': nda, 'det_pairs': pa - nda, 'max_branch': mb}
        tot_edges += ea
        tot_pairs += pa
        tot_nondet += nda
        if mb > gmaxb: gmaxb = mb
    max_out = 0
    for u in nodes:
        deg = sum(len(by_u[a].get(u, ())) for a in action_names)
        if deg > max_out: max_out = deg
    dead = sorted(a for a in action_names if hits[a] == 0)
    res = {
        'nactions': len(action_names),
        'expanded': len(nodes),
        'edges': tot_edges,
        'pairs': tot_pairs,
        'det_pairs': tot_pairs - tot_nondet,
        'max_branch': gmaxb,
        'max_out': max_out,
        'actions': per_act,
        'dead': dead,
        'obs': None,
    }
    if obs_vars:
        sv = sorted(obs_vars)
        all_vars = sorted(next(iter(nodes.values())).keys()) if nodes else []
        if 0 < len(sv) < len(all_vars):
            proj_cache = {}

            def proj(nid):
                p = proj_cache.get(nid)
                if p is None:
                    st = nodes[nid]
                    p = tuple((k, st.get(k, '')) for k in sv)
                    proj_cache[nid] = p
                return p

            obs_states = set()
            obs_by_u = {a: {} for a in action_names}
            for u, act, v in edges:
                if u not in nodes or v not in nodes: continue
                pu = proj(u)
                obs_states.add(pu)
                if act in obs_by_u:
                    pv = proj(v)
                    obs_states.add(pv)
                    obs_by_u[act].setdefault(pu, set()).add(pv)
            oper = {}
            ot_e = ot_p = ot_nd = ogmb = 0
            for a in action_names:
                ea = sum(len(vs) for vs in obs_by_u[a].values())
                pa = len(obs_by_u[a])
                nda = sum(1 for vs in obs_by_u[a].values() if len(vs) > 1)
                mb = max((len(vs) for vs in obs_by_u[a].values()), default=0)
                oper[a] = {'edges': ea, 'pairs': pa, 'nondet': nda, 'det_pairs': pa - nda, 'max_branch': mb}
                ot_e += ea
                ot_p += pa
                ot_nd += nda
                if mb > ogmb: ogmb = mb
            res['obs'] = {
                'obs_n': len(sv),
                'nvars': len(all_vars),
                'obs_states': len(obs_states),
                'edges': ot_e,
                'pairs': ot_p,
                'det_pairs': ot_p - ot_nd,
                'max_branch': ogmb,
                'actions': oper,
            }
    return res


def parse_tlac_stats(out):
    res = {'actions': {}, 'dead': None, 'obs': None}
    for line in out.splitlines():
        m = STATS_HDR_RE.match(line)
        if m:
            res['nactions'] = int(m.group(1))
            res['expanded'] = int(m.group(2))
            res['edges'] = int(m.group(3))
            res['pairs'] = int(m.group(4))
            res['det_pairs'] = int(m.group(5))
            res['max_branch'] = int(m.group(6))
            res['max_out'] = int(m.group(7))
            continue
        m = STATS_ACT_RE.match(line)
        if m:
            pa, nda = int(m.group(4)), int(m.group(5))
            res['actions'][m.group(1)] = {
                'hits': int(m.group(2)),
                'edges': int(m.group(3)),
                'pairs': pa,
                'nondet': nda,
                'det_pairs': pa - nda,
                'max_branch': int(m.group(6)),
            }
            continue
        m = STATS_DEAD_RE.match(line)
        if m:
            n = int(m.group(1))
            rest = m.group(2).strip()
            res['dead'] = [] if n == 0 else sorted(rest.split())
            continue
        m = OBS_HDR_RE.match(line)
        if m:
            res['obs'] = {
                'obs_n': int(m.group(1)),
                'nvars': int(m.group(2)),
                'obs_states': int(m.group(3)),
                'edges': int(m.group(4)),
                'pairs': int(m.group(5)),
                'det_pairs': int(m.group(6)),
                'max_branch': int(m.group(7)),
                'actions': {},
            }
            continue
        m = OBS_ACT_RE.match(line)
        if m and res['obs'] is not None:
            pa, nda = int(m.group(3)), int(m.group(4))
            res['obs']['actions'][m.group(1)] = {
                'edges': int(m.group(2)),
                'pairs': pa,
                'nondet': nda,
                'det_pairs': pa - nda,
                'max_branch': int(m.group(5)),
            }
    return res if 'expanded' in res else None


def compare_stats(gt, st, check_obs=True, union_acts=()):
    if st is None: return 'stats_missing'
    for k in ('nactions', 'expanded', 'edges', 'pairs', 'det_pairs', 'max_branch', 'max_out', 'dead'):
        if gt[k] != st.get(k):
            return 'stats_%s:%r!=%r' % (k, gt[k], st.get(k))
    if set(gt['actions']) != set(st['actions']):
        return 'stats_actset:%r!=%r' % (sorted(gt['actions']), sorted(st['actions']))
    for a, ga in gt['actions'].items():
        sa = st['actions'][a]
        for k in ('hits', 'edges', 'pairs', 'nondet', 'det_pairs', 'max_branch'):
            if k == 'hits' and a in union_acts:
                if (sa[k] > 0) != (ga[k] > 0) or sa[k] > ga[k]:
                    return 'stats_act_%s_%s:%d!=%d' % (a, k, ga[k], sa[k])
            elif ga[k] != sa[k]:
                return 'stats_act_%s_%s:%d!=%d' % (a, k, ga[k], sa[k])
    if check_obs:
        if (gt['obs'] is None) != (st['obs'] is None):
            return 'stats_obs_presence:%s!=%s' % (gt['obs'] is not None, st['obs'] is not None)
        if gt['obs'] is not None:
            go, so = gt['obs'], st['obs']
            for k in ('obs_n', 'nvars', 'obs_states', 'edges', 'pairs', 'det_pairs', 'max_branch'):
                if go[k] != so.get(k):
                    return 'obs_%s:%r!=%r' % (k, go[k], so.get(k))
            for a, ga in go['actions'].items():
                sa = so['actions'].get(a)
                if sa is None: return 'obs_act_missing:%s' % a
                for k in ('edges', 'pairs', 'nondet', 'det_pairs', 'max_branch'):
                    if ga[k] != sa[k]:
                        return 'obs_act_%s_%s:%d!=%d' % (a, k, ga[k], sa[k])
    return None


def compare_dot_iso(dot_a, dot_b, union_acts=()):
    sa = {k: canon_state_tuple(v) for k, v in dot_a['nodes'].items()}
    sb = {k: canon_state_tuple(v) for k, v in dot_b['nodes'].items()}
    if set(sa.values()) != set(sb.values()):
        return 'dot_nodes:%d!=%d' % (len(sa), len(sb))
    ia = {sa[k] for k in dot_a['inits'] if k in sa}
    ib = {sb[k] for k in dot_b['inits'] if k in sb}
    if ia != ib:
        return 'dot_inits:%d!=%d' % (len(ia), len(ib))
    ea = Counter((sa[u], act, sa[v]) for u, act, v in dot_a['edges'] if u in sa and v in sa)
    eb = Counter((sb[u], act, sb[v]) for u, act, v in dot_b['edges'] if u in sb and v in sb)
    if union_acts:
        if set(ea) != set(eb):
            return 'dot_edges:%d!=%d' % (len(ea), len(eb))
        for k, va in ea.items():
            vb = eb[k]
            if k[1] in union_acts:
                if vb > va: return 'dot_edges:%d!=%d' % (sum(ea.values()), sum(eb.values()))
            elif va != vb:
                return 'dot_edges:%d!=%d' % (sum(ea.values()), sum(eb.values()))
    elif ea != eb:
        return 'dot_edges:%d!=%d' % (sum(ea.values()), sum(eb.values()))
    return None


def libdir(d):
    p = os.path.join(d, 'lib')
    return p if os.path.isdir(p) else None


def libenv(d):
    return {'TLA_LIBRARY': libdir(d)} if libdir(d) else {}


def tlc(d, work, dump_dot=False, max_dot_bytes=20000000):
    md = tempfile.mkdtemp(dir=work)
    dot_path = os.path.join(md, 'graph.dot')
    cmd = ['java'] + (['-DTLA-Library=' + libdir(d)] if libdir(d) else []) + ['-Djava.io.tmpdir=' + md, '-XX:+UseSerialGC', '-Xmx1g', '-XX:TieredStopAtLevel=1', '-Xshare:auto',
           '-XX:SharedArchiveFile=' + os.environ.get('FUZZ_JSA', ''),
           '-cp', JAR, 'tlc2.TLC', '-workers', '1', '-metadir', md]
    if dump_dot:
        cmd += ['-dump', 'dot,actionlabels', dot_path]
    cmd += ['-config', 'Fz.cfg', 'Fz']
    rc, out = run(cmd, cwd=d)
    if rc == 'timeout':
        shutil.rmtree(md, ignore_errors=True)
        return {'cls': 'timeout'}
    r = parse(out)
    r['rc'] = rc
    r['dot'] = None
    if dump_dot and r['cls'] == 'pass' and os.path.isfile(dot_path):
        if os.path.getsize(dot_path) <= max_dot_bytes:
            r['dot'] = parse_dot(dot_path)
    shutil.rmtree(md, ignore_errors=True)
    return r


def front_crash(msg):
    return not msg.startswith(('refused:', 'failed:')) or msg.startswith('refused: front end error: java.')


def front_log(work, d):
    p = os.path.join(work, 'tlac', os.path.basename(d), 'Fz', 'front.log')
    return ' '.join(open(p).read().split('\n')[:2])[:200] if os.path.isfile(p) else ''


def build_tlac(d, work, extra_env=None):
    env = dict(os.environ, TLA_OUT=work, TLAC_BUILD_ONLY='1', TLA2TOOLS=JAR, **libenv(d))
    env.setdefault('TLAC_CC_JOBS', '1')
    if extra_env: env.update(extra_env)
    rc, out = run([os.path.join(ROOT, 'tlac.sh'), d, 'Fz', 'Fz'], env=env)
    if rc == 4:
        msg = out.split('|')[2].strip() if out.count('|') > 2 else out[:200]
        if front_crash(msg): return None, {'cls': 'frontcrash', 'msg': msg or front_log(work, d)}
        return None, {'cls': 'refused', 'msg': msg}
    if rc == 6: return None, {'cls': 'frontcrash', 'msg': out.split('|', 2)[-1].strip()[:300]}
    if rc != 0: return None, {'cls': 'compile', 'msg': out[:300]}
    return out.split('|')[2].strip(), None


def run_model(model, extra_env=None):
    e = dict(os.environ)
    e.pop('TLAC_THREADS', None)
    e.pop('TLAC_DISK', None)
    e.pop('TLAC_DISK_MEM', None)
    e.pop('TLAC_OBS_VARS', None)
    e.pop('TLAC_DUMP_DOT', None)
    e.pop('TLAC_ORACLE', None)
    e.pop('TLAC_ORACLE_CMD', None)
    if extra_env: e.update(extra_env)
    rc, o = run([model], env=e)
    if rc == 'timeout': return {'cls': 'timeout'}, ''
    r = parse(o)
    if rc == 6:
        r['cls'], r['msg'] = 'crash', 'exit 6: %s' % o[-300:]
    elif r['cls'] == 'none':
        if 'TLAC_DISK refused' in o: r['cls'], r['msg'] = 'disk_refused', o.strip()[:200]
        else: r['cls'], r['msg'] = 'crash', 'exit %s: %s' % (rc, o[-300:])
    r['rc'] = rc
    r['out'] = o
    return r, o


def tlac(d, work, threads):
    model, err = build_tlac(d, work)
    if err: return [err] * len(threads)
    res = []
    for t in threads:
        ex = {'TLAC_THREADS': str(t)} if t else {}
        r, _ = run_model(model, ex)
        res.append(r)
    return res


def compare(a, b, single, validate=None):
    if b['cls'] == 'frontcrash': return 'frontcrash'
    if a['cls'] in ('timeout', 'none') or b['cls'] == 'refused': return None
    if a['cls'] == 'parse': return None if b['cls'] == 'disk_refused' else 'parse_accepted'
    if b['cls'] in ('timeout', 'compile', 'crash', 'frontcrash'): return b['cls']
    if a['cls'] != b['cls']:
        if {a['cls'], b['cls']} <= {'invariant', 'property'} and len(a['trace']) == len(b['trace']) and validate and validate(b):
            return None
        return 'verdict'
    if a.get('rc') is not None and b.get('rc') is not None and a['rc'] != b['rc']: return 'exit'
    if a['cls'] == 'error' and a['msg'] != b['msg']: return 'errline'
    if a['cls'] == 'pass' and a['distinct'] != b['distinct']: return 'distinct'
    if single and a['cls'] == 'pass' and a.get('prints') != b.get('prints'): return 'printt'
    la, lb = len(a['trace']), len(b['trace'])
    if a['cls'] == 'temporal':
        if lb > la or (la > 0 and lb == 0): return 'tracelen'
    elif la != lb: return 'tracelen'
    if a.get('prop') != b.get('prop'):
        if a['cls'] in ('invariant', 'property') and validate and validate(b): return None
        return 'verdict'
    if a['cls'] in ('invariant', 'property', 'deadlock', 'error') and a['ctrace'] != b['ctrace']:
        if validate and not validate(b): return 'trace_invalid'
    return None


def validator(d, opts):
    vw = opts.get('val_work')
    if not vw: return None

    def v(b):
        r = validate_trace.validate_trace(d, 'Fz', 'Fz', b.get('out', ''), work_dir=vw, jar=JAR, cls_dir=opts['val_cls'], jsa=opts.get('val_jsa') or '', lib=libdir(d))
        return r['ok']
    return v


def parse_drv_state(rest):
    st = {}
    for part in rest.split('\t'):
        k, eq, v = part.partition('=')
        if eq: st[k] = canon_tla_val(unescape_dot(v))
    return canon_state_tuple(st)


def parse_fuzz_drv(out):
    res = {'states': {}, 'inits': set(), 'edges': set(), 'acts': {}, 'heap': None, 'bfs': None, 'walk': None, 'init': None}
    for line in out.splitlines():
        if line.startswith('INIT_STATUS '):
            ps = line.split()
            res['init'] = (int(ps[1]), None if ps[2] == '-' else ps[2])
        elif line.startswith('S '):
            head, _, rest = line[2:].partition('\t')
            res['states'][int(head)] = parse_drv_state(rest)
        elif line.startswith('I '):
            res['inits'].add(int(line[2:]))
        elif line.startswith('E '):
            ps = line[2:].split('\t')
            if len(ps) == 3:
                res['edges'].add((int(ps[0]), ps[1], int(ps[2])))
        elif line.startswith('BFS_STATUS '):
            ps = line.split()
            res['bfs'] = {
                'rc': int(ps[1]),
                'prop': None if ps[2] == '-' else ps[2],
                'states': int(ps[3]),
                'edges': int(ps[4]),
                'behaviours': int(ps[5]),
                'steps': int(ps[6]),
                'truncated': int(ps[7]),
            }
        elif line.startswith('ACT_STAT '):
            ps = line.split()
            pa, nda = int(ps[4]), int(ps[5])
            res['acts'][ps[1]] = {
                'hits': int(ps[2]),
                'edges': int(ps[3]),
                'pairs': pa,
                'nondet': nda,
                'det_pairs': pa - nda,
                'max_branch': int(ps[6]),
            }
        elif line.startswith('HEAP_CHECK '):
            ps = line.split()
            res['heap'] = (int(ps[1]), int(ps[2]))
        elif line.startswith('WALK_SUMMARY '):
            ps = line.split()
            res['walk'] = {
                'steps': int(ps[1]),
                'rc': int(ps[2]),
                'prop': None if ps[3] == '-' else ps[3],
                'new_states': int(ps[4]),
                'new_edges': int(ps[5]),
            }
    return res


FUZZ_CLS = {0: 'pass', 1: 'no_init', 2: 'deadlock', 3: 'invariant', 4: 'property', 5: 'property', 6: 'error', 7: 'range'}


def check_fuzz_rt(d, work, a, sp, drv_obj, use_san, seed):
    cc = os.environ.get('CC') or ('clang' if shutil.which('clang') else 'cc')
    fwork = os.path.join(work, 'frt')
    os.makedirs(fwork, exist_ok=True)
    env = dict(os.environ, TLA_OUT=fwork, TLAC_FUZZ_LIB='1', TLA2TOOLS=JAR, CC=cc, **libenv(d))
    env.setdefault('TLAC_CC_JOBS', '1')
    if use_san: env['TLAC_FUZZ_CFLAGS'] = SAN_FLAGS
    rc, out = run([os.path.join(ROOT, 'tlac.sh'), d, 'Fz', 'Fz'], env=env)
    if rc == 'timeout': return {'cls': 'timeout'}, 'fuzz_timeout'
    if rc == 4: return {'cls': 'refused'}, None
    if rc != 0: return {'cls': 'compile', 'msg': out[:300]}, 'fuzz_compile'
    lib = out.split('|')[2].strip()
    od = os.path.dirname(lib)
    binp = os.path.join(od, 'drv')
    ccmd = [cc] + (SAN_FLAGS.split() if use_san else ['-O1']) + [drv_obj, lib, '-pthread', '-o', binp]
    lrc, lout = run(ccmd)
    if lrc != 0: return {'cls': 'compile', 'msg': lout[:300]}, 'fuzz_link'
    renv = dict(os.environ)
    if use_san:
        renv['ASAN_OPTIONS'] = 'detect_leaks=1:halt_on_error=1'
        renv['UBSAN_OPTIONS'] = 'print_stacktrace=1:halt_on_error=1'
    rc, dout = run([binp, '10000', '50000', '12', '200', str(seed)], env=renv)
    if rc == 'timeout': return {'cls': 'timeout'}, 'fuzz_timeout'
    prc, pout = run([binp, '10000', '50000', '12', '200', str(seed)], env=dict(renv, TLAC_BFS_JOBS='4'))
    if prc != rc or pout != dout: return {'cls': 'crash', 'msg': 'TLAC_BFS_JOBS=4: exit %s: %s' % (prc, pout[-300:])}, 'fuzz_parallel'
    lsan_only = (rc != 0 and ('ERROR: LeakSanitizer' in dout or 'byte(s) leaked' in dout)
                 and 'ERROR: AddressSanitizer' not in dout and 'runtime error:' not in dout
                 and 'Assertion ' not in dout)
    if (rc != 0 and not lsan_only) or 'ERROR: AddressSanitizer' in dout or 'runtime error:' in dout:
        return {'cls': 'crash', 'msg': ('exit %s: %s' % (rc, dout[-300:]))}, 'fuzz_san'
    dr = parse_fuzz_drv(dout)
    if dr['init'] is None:
        return {'cls': 'crash', 'msg': dout[-300:]}, 'fuzz_parse'
    irc, iprop = dr['init']
    if irc == 8: return {'cls': 'refused'}, None
    if a['cls'] in ('parse', 'timeout', 'none'): return {'cls': 'skip'}, None
    lsan_tag = 'fuzz_lsan' if lsan_only else None
    tla_src = open(os.path.join(d, 'Fz.tla')).read()
    union_acts = find_union_acts(tla_src)
    lines = tla_src.splitlines()
    live_line = next((i + 1 for i, ln in enumerate(lines) if ln.startswith('Live ==')), None)
    noval_line = next((i + 1 for i, ln in enumerate(lines) if ln.startswith('NoVal ==')), None)
    live_lines = {live_line} if live_line else set()
    if live_line and noval_line and 'NoVal' in lines[live_line - 1]: live_lines.add(noval_line)
    live_err = bool(sp.live and a['cls'] == 'error' and (bool(live_lines & a.get('err_lines', set())) or not a.get('err_lines') or a.get('rc') == 0))
    if irc != 0:
        fcls = FUZZ_CLS.get(irc, 'error')
        if live_err:
            return {'cls': fcls, 'prop': iprop}, lsan_tag
        if fcls == 'no_init':
            if a['cls'] == 'pass' and a['distinct'] == 0: return {'cls': 'pass', 'distinct': 0}, lsan_tag
            return {'cls': fcls, 'prop': iprop}, 'fuzz_verdict'
        if a['cls'] != fcls or (fcls in ('invariant', 'property') and a.get('prop') != iprop):
            return {'cls': fcls, 'prop': iprop}, 'fuzz_verdict'
        return {'cls': fcls, 'prop': iprop}, lsan_tag
    bfs = dr['bfs']
    walk = dr['walk']
    if bfs is None or walk is None:
        return {'cls': 'crash', 'msg': dout[-300:]}, 'fuzz_parse'
    bcls = FUZZ_CLS.get(bfs['rc'], 'error')
    info = {'cls': bcls, 'prop': bfs['prop'], 'distinct': bfs['states'], 'edges': bfs['edges'],
            'trunc': bfs['truncated'], 'walk_steps': walk['steps'], 'walk_rc': walk['rc']}
    if lsan_only:
        m = re.search(r'in (\S+) \S+:\d+', dout)
        info['lsan'] = m.group(1) if m else 'leak'
    if a['cls'] == 'pass':
        if bfs['rc'] != 0 or walk['rc'] != 0:
            return info, 'fuzz_verdict'
        if dr['heap'] and dr['heap'][0] != dr['heap'][1]:
            return info, 'fuzz_heap_growth'
        if not bfs['truncated'] and (walk['new_states'] > 0 or walk['new_edges'] > 0):
            return info, 'fuzz_walk_outside_bfs'
        if sp.sym:
            if not bfs['truncated'] and a['distinct'] is not None and bfs['states'] < a['distinct']:
                return info, 'fuzz_sym_states'
            return info, lsan_tag
        if not bfs['truncated'] and a['distinct'] is not None and bfs['states'] != a['distinct']:
            return info, 'fuzz_distinct'
        if a.get('dot') is not None:
            dot = a['dot']
            tlc_nodes = {k: canon_state_tuple(v) for k, v in dot['nodes'].items()}
            tlc_states = set(tlc_nodes.values())
            tlc_inits = {tlc_nodes[k] for k in dot['inits'] if k in tlc_nodes}
            tlc_edges = {(tlc_nodes[u], act, tlc_nodes[v]) for u, act, v in dot['edges'] if u in tlc_nodes and v in tlc_nodes}
            drv_states = set(dr['states'].values())
            drv_inits = {dr['states'][i] for i in dr['inits'] if i in dr['states']}
            drv_edges = {(dr['states'][u], act, dr['states'][v]) for u, act, v in dr['edges'] if u in dr['states'] and v in dr['states']}
            if not bfs['truncated']:
                if drv_states != tlc_states: return info, 'fuzz_states_mismatch'
                if drv_inits != tlc_inits: return info, 'fuzz_inits_mismatch'
                if drv_edges != tlc_edges: return info, 'fuzz_edges_mismatch'
                anames = sorted(set(dr['acts']) | {act for _, act, _ in dot['edges']})
                gt = dot_ground_truth(dot, anames)
                for an, ga in gt['actions'].items():
                    sa = dr['acts'].get(an)
                    if sa is None: return info, 'fuzz_act_missing'
                    for k in ('hits', 'edges', 'pairs', 'nondet', 'det_pairs', 'max_branch'):
                        if k == 'hits' and an in union_acts:
                            if (sa[k] > 0) != (ga[k] > 0) or sa[k] > ga[k]: return info, 'fuzz_act_%s_%s' % (an, k)
                        elif ga[k] != sa[k]: return info, 'fuzz_act_%s_%s' % (an, k)
            else:
                if not drv_states.issubset(tlc_states): return info, 'fuzz_trunc_state'
                if not drv_edges.issubset(tlc_edges): return info, 'fuzz_trunc_edge'
        return info, lsan_tag
    if a['cls'] == 'temporal':
        if bfs['rc'] != 0 or walk['rc'] != 0: return info, 'fuzz_spurious_safety'
        return info, lsan_tag
    if a['cls'] in ('invariant', 'property', 'deadlock', 'error'):
        if bfs['truncated'] or live_err: return info, lsan_tag
        if bcls != a['cls']: return info, 'fuzz_verdict'
        if bcls in ('invariant', 'property') and a.get('prop') != bfs['prop']: return info, 'fuzz_prop'
        return info, lsan_tag
    return info, lsan_tag


def check_oracle(d, work, a, samples):
    if a['cls'] in ('parse', 'timeout', 'none'): return {'cls': 'skip'}, None
    env = dict(os.environ, TLA_OUT=work, TLAC_ORACLE=str(samples), TLAC_THREADS='2', TLA2TOOLS=JAR, **libenv(d))
    env.setdefault('TLAC_CC_JOBS', '1')
    rc, out = run([os.path.join(ROOT, 'tlac.sh'), d, 'Fz', 'Fz', str(CAP)], env=env)
    if rc == 'timeout': return {'cls': 'timeout'}, 'oracle_timeout'
    if rc == 4: return {'cls': 'refused'}, None
    out_file = os.path.join(work, 'tlac', os.path.basename(d), 'Fz', 'Fz.out')
    txt = open(out_file).read() if os.path.isfile(out_file) else out
    if rc == 7 or 'mismatch' in txt.lower() and 'no mismatch' not in txt.lower():
        return {'cls': 'mismatch', 'rc': rc, 'msg': txt[-300:]}, 'oracle_mismatch'
    if re.search(r'^Oracle: .*no mismatch', txt, re.M):
        m = re.search(r'^Oracle: .*', txt, re.M)
        return {'cls': 'pass', 'msg': m.group(0)[:120]}, None
    if a['cls'] == 'pass' and (a['distinct'] or 0) > 0:
        return {'cls': 'missing', 'rc': rc, 'msg': txt[-300:]}, 'oracle_missing'
    return {'cls': 'pass', 'rc': rc}, None


THREADS = [1, 4]


def check(sp, work, threads=THREADS, opts=None):
    opts = opts or {}
    parity = opts.get('parity', False)
    cross = opts.get('cross_mode', False)
    do_oracle = opts.get('oracle', False)
    need_dot = parity or cross
    d = tempfile.mkdtemp(dir=work, prefix='c')
    gen.write(sp, d)
    tlist = [1, 4] if cross else list(threads)
    extra = {}
    with ThreadPoolExecutor(1) as ex:
        fa = ex.submit(tlc, d, work, need_dot, opts.get('max_dot_bytes', 20000000))
        model, berr = build_tlac(d, work)
        bs = [berr] * len(tlist) if berr else []
        if not berr:
            for th in tlist:
                r, _ = run_model(model, {'TLAC_THREADS': str(th)} if th else {})
                bs.append(r)
        a = fa.result()
    val = validator(d, opts)
    ks = [compare(a, b, th == 1, val) for b, th in zip(bs, tlist)]

    if not berr and a['cls'] not in ('parse', 'timeout', 'none'):
        if cross:
            nf_work = os.path.join(work, 'nf')
            os.makedirs(nf_work, exist_ok=True)
            nf_m, nf_e = build_tlac(d, nf_work, {'TLAC_NOFAST': '1'})
            if nf_e:
                extra['nofast'] = (nf_e, None if nf_e['cls'] == 'refused' else nf_e['cls'])
            else:
                nf_r, _ = run_model(nf_m, {'TLAC_THREADS': '1'})
                extra['nofast'] = (nf_r, compare(a, nf_r, True, val))
            shutil.rmtree(os.path.join(nf_work, 'tlac', os.path.basename(d)), ignore_errors=True)

            dd = tempfile.mkdtemp(dir=work, prefix='dk')
            dk_r, _ = run_model(model, {'TLAC_DISK': dd, 'TLAC_DISK_MEM': '0.001', 'TLAC_THREADS': '4'})
            shutil.rmtree(dd, ignore_errors=True)
            if dk_r['cls'] == 'disk_refused':
                extra['disk'] = (dk_r, None if sp.live else 'disk_unexpected_refuse')
            else:
                extra['disk'] = (dk_r, compare(a, dk_r, False, val))

        if parity or cross:
            st_work = os.path.join(work, 'st')
            os.makedirs(st_work, exist_ok=True)
            st_build_env = {'TLAC_STATS': '1'}
            if opts.get('dump_dot'): st_build_env['TLAC_DUMP_DOT'] = '1'
            st_m, st_e = build_tlac(d, st_work, st_build_env)
            if st_e:
                extra['stats'] = (st_e, None if st_e['cls'] == 'refused' else st_e['cls'])
            else:
                vnames = [n for n, _, _ in sp.vars]
                anames = ['A' + str(i + 1) for i in range(len(sp.actions))]
                rng = random.Random(opts.get('seed', 0) ^ 0x51a75)
                non_mv = [n for n, vt, _ in sp.vars if 'mv' not in repr(vt)]
                if len(vnames) >= 2:
                    if sp.sym and non_mv:
                        k_sub = rng.randint(1, min(len(non_mv), len(vnames) - 1))
                        obs_sub = sorted(rng.sample(non_mv, k_sub))
                        obs_cmp_ok = True
                    else:
                        k_sub = rng.randint(1, len(vnames) - 1)
                        obs_sub = sorted(rng.sample(vnames, k_sub))
                        obs_cmp_ok = not sp.sym
                else:
                    obs_sub = []
                    obs_cmp_ok = True
                st_env = {'TLAC_THREADS': '4'}
                if obs_sub: st_env['TLAC_OBS_VARS'] = ','.join(obs_sub)
                dot_out = None
                if opts.get('dump_dot') and a.get('dot') is not None and not sp.sym:
                    dot_out = os.path.join(d, 'tlac.dot')
                    st_env['TLAC_DUMP_DOT'] = dot_out
                    st_env['TLAC_DUMP_ACTIONLABELS'] = '1'
                st_r, st_o = run_model(st_m, st_env)
                st_k = compare(a, st_r, False, val)
                tla_src = open(os.path.join(d, 'Fz.tla')).read()
                union_acts = find_union_acts(tla_src)
                if st_k is None and a['cls'] == 'pass' and (a['distinct'] or 0) > 0 and a.get('dot') is not None:
                    parsed_st = parse_tlac_stats(st_o)
                    anames = sorted(set(parsed_st['actions'] if parsed_st else ()) | {act for _, act, _ in a['dot']['edges']})
                    gt = dot_ground_truth(a['dot'], anames, obs_sub)
                    st_k = compare_stats(gt, parsed_st, check_obs=obs_cmp_ok, union_acts=union_acts)
                    if st_k is None and dot_out and os.path.isfile(dot_out):
                        tdot = parse_dot(dot_out)
                        st_k = compare_dot_iso(a['dot'], tdot, union_acts=union_acts)
                extra['stats'] = (st_r, st_k)
                if st_k is None and a['cls'] == 'pass' and (a['distinct'] or 0) > 0 and a.get('dot') is not None and len(vnames) >= 1:
                    st_r2, st_o2 = run_model(st_m, {'TLAC_THREADS': '1', 'TLAC_OBS_VARS': ','.join(vnames)})
                    st_k2 = compare(a, st_r2, True)
                    if st_k2 is None:
                        parsed_st2 = parse_tlac_stats(st_o2)
                        anames = sorted(set(parsed_st2['actions'] if parsed_st2 else ()) | {act for _, act, _ in a['dot']['edges']})
                        gt_full = dot_ground_truth(a['dot'], anames, vnames)
                        st_k2 = compare_stats(gt_full, parsed_st2, check_obs=True, union_acts=union_acts)
                    extra['stats_full'] = (st_r2, st_k2)
            shutil.rmtree(os.path.join(st_work, 'tlac', os.path.basename(d)), ignore_errors=True)

            drv_obj = opts.get('drv_obj')
            if drv_obj:
                fr_info, fr_k = check_fuzz_rt(d, work, a, sp, drv_obj, not opts.get('no_san', False), opts.get('seed', 1))
                extra['fuzz_rt'] = (fr_info, fr_k)
                shutil.rmtree(os.path.join(work, 'frt', 'tlac', os.path.basename(d)), ignore_errors=True)

        if do_oracle:
            or_info, or_k = check_oracle(d, work, a, opts.get('oracle_samples', 200))
            extra['oracle'] = (or_info, or_k)

    shutil.rmtree(d, ignore_errors=True)
    shutil.rmtree(os.path.join(work, 'tlac', os.path.basename(d)), ignore_errors=True)
    return a, bs, ks, extra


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
    for x in sp.init + sp.actions + sp.invs + [e for _, e in getattr(sp, 'assumes', [])] + [sp.actprop, sp.constraint, sp.actcon, getattr(sp, 'view', None)] + (list(sp.live[2:]) if sp.live else []):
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
    if t[0] == 'fcn' and t[1] in gen.FDOM:
        m = minimal(t[2])
        dt, dtext, _ = gen.FDOM[t[1]]
        return [N('fcn', t, [L(('set', dt), dtext), m[0]], 'v0')] if m else []
    return []


def size(n): return 1 + sum(size(c) for c in n.k)


def cands_spec(sp):
    for i in range(len(getattr(sp, 'assumes', []))):
        yield lambda s, i=i: s.assumes.pop(i)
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
    if vi < len(s.init): s.init.pop(vi)
    for a in s.actions:
        c = a
        while c.op in ('ex', 'angle', 'square'):
            if c.op in ('angle', 'square') and R(c.k[1]) == n: c.k[1] = L(BOOL, 'vars')
            c = c.k[1] if c.op == 'ex' else c.k[0]
        if c.op == 'conj':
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


def shrink(sp, kind, th, cls, work, budget, mode=None, opts=None):
    tests = [0]

    def ok(s):
        if tests[0] >= budget: return False
        tests[0] += 1
        try:
            gen.render(s)
        except Exception:
            return False
        if mode:
            sub_opts = dict(opts or {})
            sub_opts['parity'] = mode in ('stats', 'stats_full', 'fuzz_rt')
            sub_opts['cross_mode'] = mode in ('nofast', 'disk')
            sub_opts['oracle'] = mode == 'oracle'
            if mode != 'fuzz_rt': sub_opts['drv_obj'] = None
            a, _, _, ex = check(s, work, [1], sub_opts)
            if mode not in ex: return False
            return ex[mode][1] == kind and a['cls'] == cls[0]
        a, bs, ks, _ = check(s, work, [th])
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


def one(seed, out, threads, opts):
    work = os.path.join(out, 'work', str(os.getpid()))
    os.makedirs(work, exist_ok=True)
    sp = gen.generate(seed, opts.get('profile', 'all'))
    wopts = dict(opts, seed=seed)
    t0 = time.time()
    a, bs, ks, ex = check(sp, work, threads, wopts)
    ex_rec = {}
    ex_kinds = {}
    for mk, (mv, mkd) in ex.items():
        ex_rec[mk] = {k: mv.get(k) for k in ('cls', 'prop', 'distinct', 'msg', 'edges', 'trunc', 'walk_steps', 'walk_rc', 'lsan') if k in mv}
        if mkd: ex_kinds[mk] = mkd
    rec = {
        'seed': seed,
        'profile': opts.get('profile', 'all'),
        'tlc': {k: a.get(k) for k in ('cls', 'prop', 'distinct', 'msg')},
        'time': round(time.time() - t0, 2),
        'tlac': [{k: b.get(k) for k in ('cls', 'prop', 'distinct', 'msg')} for b in bs],
        'kinds': ks,
        'extra': ex_rec,
        'extra_kinds': ex_kinds,
        'tlctrace': len(a.get('trace', [])),
        'feats': gen.features(sp),
        'tlactrace': [len(b.get('trace', [])) for b in bs],
    }
    if any(ks) or ex_kinds:
        os.makedirs(os.path.join(out, 'divs'), exist_ok=True)
        with open(os.path.join(out, 'divs', '%d.pkl' % seed), 'wb') as f: pickle.dump(sp, f)
    return rec


def save(d, sp, info):
    os.makedirs(d, exist_ok=True)
    gen.write(sp, d)
    open(os.path.join(d, 'info.json'), 'w').write(json.dumps(info, indent=1, default=lambda o: sorted(o) if isinstance(o, set) else str(o)) + '\n')


def doshrink(seed, kind, th, cls, sg, out, budget, mode=None, opts=None):
    work = os.path.join(out, 'work', 's' + str(os.getpid()))
    os.makedirs(work, exist_ok=True)
    with open(os.path.join(out, 'divs', '%d.pkl' % seed), 'rb') as f: sp = pickle.load(f)
    sm, n = shrink(sp, kind, th, cls, work, budget, mode=mode, opts=opts)
    if mode:
        sub_opts = dict(opts or {}, seed=seed)
        sub_opts['parity'] = mode in ('stats', 'stats_full', 'fuzz_rt')
        sub_opts['cross_mode'] = mode in ('nofast', 'disk')
        sub_opts['oracle'] = mode == 'oracle'
        if mode != 'fuzz_rt': sub_opts['drv_obj'] = None
        a, _, _, ex = check(sm, work, [1], sub_opts)
        bv, bk = ex.get(mode, ({}, None))
        info = {'seed': seed, 'mode': mode, 'kind': kind, 'tests': n,
                'tlc': {k: a.get(k) for k in ('cls', 'prop', 'distinct', 'msg', 'trace')},
                'tlac': bv, 'still': bk == kind}
    else:
        a, bs, ks, _ = check(sm, work, [th])
        info = {'seed': seed, 'kind': kind, 'threads': th, 'tests': n,
                'tlc': {k: a.get(k) for k in ('cls', 'prop', 'distinct', 'msg', 'trace')},
                'tlac': {k: bs[0].get(k) for k in ('cls', 'prop', 'distinct', 'msg', 'trace')}, 'still': ks[0] == kind}
    d = os.path.join(out, 'findings', '%s-%d' % (re.sub(r'[^A-Za-z0-9_.-]', '_', sg)[:80], seed))
    save(os.path.join(d, 'orig'), sp, {})
    save(d, sm, info)
    return d, info


def warmup(out, opts):
    wd = os.path.join(out, 'warm')
    os.makedirs(wd, exist_ok=True)
    sp = gen.generate(0, 'base')
    gen.write(sp, wd)
    vw = os.path.join(out, 'val')
    os.makedirs(vw, exist_ok=True)
    opts['val_work'] = vw
    opts['val_cls'] = validate_trace.ensure_java_validator(vw, JAR)
    opts['val_jsa'] = validate_trace.ensure_cds_archive(vw, JAR)
    jsa = os.environ['FUZZ_JSA'] = os.path.join(out, 'tlc.jsa')
    if not os.path.exists(jsa):
        run(['java', '-Djava.io.tmpdir=' + wd, '-XX:+UseSerialGC', '-Xmx1g', '-XX:TieredStopAtLevel=1',
             '-XX:ArchiveClassesAtExit=' + jsa, '-cp', JAR, 'tlc2.TLC', '-workers', '1',
             '-metadir', os.path.join(wd, 'md'), '-config', 'Fz.cfg', 'Fz'], cwd=wd)
    wout = os.path.join(wd, 'out')
    os.makedirs(wout, exist_ok=True)
    build_tlac(wd, wout)
    if opts.get('cross_mode'):
        build_tlac(wd, os.path.join(wout, 'nf'), {'TLAC_NOFAST': '1'})
    if opts.get('parity') or opts.get('cross_mode'):
        st_wenv = {'TLAC_STATS': '1'}
        if opts.get('dump_dot'): st_wenv['TLAC_DUMP_DOT'] = '1'
        build_tlac(wd, os.path.join(wout, 'st'), st_wenv)
        cc = os.environ.get('CC') or ('clang' if shutil.which('clang') else 'cc')
        use_san = not opts.get('no_san', False)
        fenv = dict(os.environ, TLA_OUT=os.path.join(wout, 'frt'), TLAC_FUZZ_LIB='1', TLA2TOOLS=JAR, CC=cc)
        fenv.setdefault('TLAC_CC_JOBS', '1')
        if use_san: fenv['TLAC_FUZZ_CFLAGS'] = SAN_FLAGS
        run([os.path.join(ROOT, 'tlac.sh'), wd, 'Fz', 'Fz'], env=fenv)
        drv_obj = os.path.join(out, 'fuzz_rt_driver.o')
        ccmd = [cc] + (SAN_FLAGS.split() if use_san else ['-O1']) + ['-I' + os.path.join(ROOT, 'rt'), '-c', DRIVER_SRC, '-o', drv_obj]
        rc, cout = run(ccmd)
        if rc != 0: sys.exit('failed to compile fuzz_rt_driver.c: ' + cout)
        opts['drv_obj'] = drv_obj
    shutil.rmtree(wd, ignore_errors=True)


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
    ap.add_argument('--profile', choices=gen.PROFILES, default='all')
    ap.add_argument('--parity', action='store_true')
    ap.add_argument('--cross-mode', action='store_true')
    ap.add_argument('--oracle', action='store_true')
    ap.add_argument('--oracle-samples', type=int, default=200)
    ap.add_argument('--no-san', action='store_true')
    ap.add_argument('--max-dot-bytes', type=int, default=20000000)
    ap.add_argument('--expect', metavar='TSV')
    a = ap.parse_args()
    if a.emit:
        save(a.emit, gen.generate(a.seed, a.profile), {'seed': a.seed, 'profile': a.profile})
        return
    if not os.path.isfile(JAR): sys.exit('no tla2tools.jar: run fetch-tlc.sh or set TLA2TOOLS')
    out = os.path.abspath(a.out)
    os.makedirs(out, exist_ok=True)
    opts = {
        'profile': a.profile,
        'parity': a.parity,
        'cross_mode': a.cross_mode,
        'oracle': a.oracle,
        'oracle_samples': a.oracle_samples,
        'no_san': a.no_san,
        'max_dot_bytes': a.max_dot_bytes,
        'dump_dot': has_dump_dot(),
    }
    warmup(out, opts)
    tlist = [1, 4] if a.cross_mode else THREADS
    t0 = time.time()
    recs = []
    if a.reshrink: recs = [json.loads(l) for l in open(os.path.join(out, 'results.jsonl'))]
    else:
        with ProcessPoolExecutor(a.jobs) as ex, open(os.path.join(out, 'results.jsonl'), 'a') as rf:
            fs = [ex.submit(one, s, out, tlist, opts) for s in range(a.seed, a.seed + a.n)]
            for f in as_completed(fs):
                r = f.result()
                recs.append(r)
                rf.write(json.dumps(r) + '\n')
                rf.flush()
    exp = {}
    if a.expect:
        for l in open(a.expect).read().splitlines()[1:]:
            f = l.split('\t')
            if f[0] == a.profile: exp[(int(f[1]), f[2])] = (f[3], f[4] if len(f) > 4 else '')
    seen = set()
    ran = {r['seed'] for r in recs}
    divs = {}
    for r in sorted(recs, key=lambda r: r['seed']):
        for k, b, th in zip(r['kinds'], r['tlac'], tlist):
            where = 't%s' % (th or 'n')
            if k and exp.get((r['seed'], where), ('',))[0] == k.split(':')[0]:
                seen.add((r['seed'], where))
                print('expected %s %d %s: %s' % (where, r['seed'], k, exp[(r['seed'], where)][1]))
                continue
            if k:
                sg = sig(k, r['tlc'], b, th)
                divs.setdefault(sg, []).append((r['seed'], k, th, (r['tlc']['cls'], b['cls']), sg, None))
        for mk, mkd in r.get('extra_kinds', {}).items():
            mv = r.get('extra', {}).get(mk, {})
            if exp.get((r['seed'], mk), ('',))[0] == mkd.split(':')[0]:
                seen.add((r['seed'], mk))
                print('expected %s %d %s: %s' % (mk, r['seed'], mkd, exp[(r['seed'], mk)][1]))
                continue
            sg = '%s-%s-%s-%s' % (mk, mkd.split(':')[0], r['tlc']['cls'], mv.get('cls', '?'))
            divs.setdefault(sg, []).append((r['seed'], mkd, 1, (r['tlc']['cls'], mv.get('cls', '?')), sg, mk))
    cnt = {}
    mode_cnt = {}
    for r in recs:
        cnt['tlc ' + r['tlc']['cls']] = cnt.get('tlc ' + r['tlc']['cls'], 0) + 1
        for b in r['tlac'][:1]:
            if b['cls'] in ('refused', 'frontcrash'): cnt[b['cls']] = cnt.get(b['cls'], 0) + 1
        for mk, mv in r.get('extra', {}).items():
            st = 'fail' if mk in r.get('extra_kinds', {}) else mv.get('cls', 'ok')
            k = mk + '_' + st
            mode_cnt[k] = mode_cnt.get(k, 0) + 1
    print('specs %d  %.1fs  %s' % (len(recs), time.time() - t0, ' '.join('%s=%d' % kv for kv in sorted(cnt.items()))))
    fc = Counter(f for r in recs for f in r.get('feats', []))
    print('features  %s' % ' '.join('%s=%d' % (k, fc[k]) for k, _ in gen.FEATURE_RE))
    if mode_cnt:
        print('modes  %s' % ' '.join('%s=%d' % kv for kv in sorted(mode_cnt.items())))
    for s, v in sorted(divs.items()):
        print('divergence %s: %d (seeds %s)' % (s, len(v), ' '.join(str(x[0]) for x in v[:12])))
    if not a.no_shrink and divs:
        with ProcessPoolExecutor(a.jobs) as ex:
            t1 = {x[0] for v in divs.values() for x in v if x[5] is None and x[2] == 1}
            tasks = []
            for v in divs.values():
                picked = [y for y in v if y[5] is not None or y[2] == 1 or y[0] not in t1][:a.per_sig]
                for x in picked:
                    tasks.append(ex.submit(doshrink, x[0], x[1], x[2], x[3], x[4], out, a.budget, x[5], opts))
            for f in as_completed(tasks):
                d, info = f.result()
                print('shrunk %s (%d tests%s)' % (d, info['tests'], '' if info['still'] else ', NOT reproduced'))
    shutil.rmtree(os.path.join(out, 'work'), ignore_errors=True)
    fixed = sorted(k for k in exp if k[0] in ran and k not in seen)
    for k in fixed: print('fixed %s %d %s: remove it from %s' % (k[1], k[0], exp[k][0], a.expect))
    sys.exit(1 if divs or fixed else 0)


if __name__ == '__main__':
    main()
