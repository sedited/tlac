#!/usr/bin/env python3
import collections
import concurrent.futures
import os
import re
import shutil
import subprocess
import sys
import tempfile

TLAC_DIR = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TLAC_SH = os.path.join(TLAC_DIR, 'tlac.sh')
FM = os.environ.get('FM') or os.path.dirname(os.path.dirname(TLAC_DIR))

CASES = [
    ('addrman', 'MC_shared_buckets_core', 'shared_buckets_core', 'dot,actionlabels'),
    ('txrelay', 'MC_line_core', 'line_core', 'dot,actionlabels'),
    ('mempool', 'MCMempoolLink', 'six_reorg_core', 'dot,actionlabels'),
    ('reorgmempool', 'MC_reorg_reinsert_core', 'reorg_reinsert_core', 'dot,actionlabels'),
    ('netevict', 'MC_outbound_all_core', 'outbound_all_core', 'dot,actionlabels'),
    ('miningmempool', 'MC_template_short_run', 'template_short_run', 'dot,actionlabels'),
    ('cmpctreorg', 'MC_cmpct_reorg_core', 'cmpct_reorg_core', 'dot,actionlabels'),
    ('coinscache', 'CoinsCache', 'all_c1_o2', 'dot,actionlabels'),
    ('banman', 'MC_ip_expiry_core', 'ip_expiry_core', 'dot,actionlabels'),
    ('banman', 'MC_ip_expiry_core', 'ip_expiry_core', 'dot'),
    ('v2transport', 'V2Handshake', 'v2_responder_reset', 'dot,actionlabels'),
    ('assumeutxoprune', 'MC_snapshot_prune_restart', 'snapshot_prune_restart', 'dot,actionlabels'),
]

TOK_RE = re.compile(
    r'\s*(<<|>>|\|->|:>|@@|"((?:[^"\\]|\\.)*)"|-?\d+|[A-Za-z_][A-Za-z0-9_]*|[\[\]{}(),])'
)
NODE_RE = re.compile(r'^(-?\d+) \[label="((?:[^"\\]|\\.)*)"(.*?)\];?$')
EDGE_RE = re.compile(r'^(-?\d+) -> (-?\d+) \[label="([^"]*)",color="black",fontcolor="black"\];$')


def unescape_tla_str(raw):
    out = []
    i = 0
    n = len(raw)
    while i < n:
        c = raw[i]
        if c == '\\' and i + 1 < n:
            nx = raw[i + 1]
            if nx == 'n':
                out.append('\n')
            elif nx == 't':
                out.append('\t')
            elif nx == 'r':
                out.append('\r')
            else:
                out.append(nx)
            i += 2
        else:
            out.append(c)
            i += 1
    return ''.join(out)


def unescape_dot_label(raw):
    out = []
    i = 0
    n = len(raw)
    while i < n:
        c = raw[i]
        if c == '\\' and i + 1 < n:
            nx = raw[i + 1]
            if nx == 'n':
                out.append('\n')
            elif nx == '"':
                out.append('"')
            elif nx == '\\':
                out.append('\\')
            else:
                out.append('\\')
                out.append(nx)
            i += 2
        else:
            out.append(c)
            i += 1
    return ''.join(out)


class Parser:
    def __init__(self, s):
        self.toks = []
        pos = 0
        n = len(s)
        while pos < n:
            if s[pos].isspace():
                pos += 1
                continue
            m = TOK_RE.match(s, pos)
            if not m:
                raise ValueError(f'unexpected token at {pos}: {s[pos:pos + 40]!r}')
            self.toks.append((m.group(1), m.group(2)))
            pos = m.end()
        self.i = 0

    def peek(self):
        return self.toks[self.i][0] if self.i < len(self.toks) else None

    def eat(self, exp=None):
        t, sg = self.toks[self.i]
        if exp is not None and t != exp:
            raise ValueError(f'expected {exp!r}, got {t!r}')
        self.i += 1
        return t, sg

    def val(self):
        t = self.peek()
        if t == '<<':
            self.eat('<<')
            xs = []
            while self.peek() != '>>':
                xs.append(self.val())
                if self.peek() == ',':
                    self.eat(',')
            self.eat('>>')
            if not xs:
                return ('empty_fcn',)
            return ('seq', tuple(xs))
        if t == '{':
            self.eat('{')
            xs = []
            while self.peek() != '}':
                xs.append(self.val())
                if self.peek() == ',':
                    self.eat(',')
            self.eat('}')
            return ('set', tuple(sorted(xs, key=repr)))
        if t == '[':
            self.eat('[')
            items = []
            while self.peek() != ']':
                k, _ = self.eat()
                self.eat('|->')
                v = self.val()
                items.append((('str', k), v))
                if self.peek() == ',':
                    self.eat(',')
            self.eat(']')
            if not items:
                return ('empty_fcn',)
            return ('fcn', tuple(sorted(items, key=lambda kv: repr(kv[0]))))
        if t == '(':
            self.eat('(')
            k = self.val()
            if self.peek() == ':>':
                self.eat(':>')
                v = self.val()
                items = [(k, v)]
                while self.peek() == '@@':
                    self.eat('@@')
                    k2 = self.val()
                    self.eat(':>')
                    v2 = self.val()
                    items.append((k2, v2))
                self.eat(')')
                return ('fcn', tuple(sorted(items, key=lambda kv: repr(kv[0]))))
            self.eat(')')
            return k
        tok, sg = self.eat()
        if sg is not None:
            return ('str', unescape_tla_str(sg))
        if tok == 'TRUE':
            return ('bool', True)
        if tok == 'FALSE':
            return ('bool', False)
        if re.fullmatch(r'-?\d+', tok):
            return ('int', int(tok))
        return ('mv', tok)


def parse_state_label(raw):
    label = unescape_dot_label(raw)
    parts = re.split(r'\n(?=/\\ )', label) if label.startswith('/\\ ') else [label]
    vals = {}
    for p in parts:
        p = p.strip()
        if p.startswith('/\\'):
            p = p[2:].strip()
        k, v = p.split(' = ', 1)
        pr = Parser(v)
        pv = pr.val()
        if pr.i != len(pr.toks):
            raise ValueError(f'trailing tokens for {k}: {pr.toks[pr.i:]}')
        vals[k.strip()] = pv
    return tuple(sorted(vals.items()))


def load_dot(path, open_ok=False):
    nodes = {}
    inits = set()
    edges = []
    with open(path, encoding='utf-8') as f:
        lines = [l.rstrip('\n') for l in f]
    if not lines or lines[0] != 'strict digraph DiskGraph {':
        raise ValueError(f'bad header in {path}: {lines[:2]}')
    if lines[-2:] != ['}', '}'] and not (open_ok and lines[-1] == 'color="white";'):
        raise ValueError(f'bad footer in {path}: {lines[-3:]}')
    for line in lines:
        m = EDGE_RE.match(line)
        if m:
            edges.append((m.group(1), m.group(2), m.group(3)))
            continue
        m = NODE_RE.match(line)
        if m:
            nid = m.group(1)
            st = parse_state_label(m.group(2))
            if nid in nodes:
                raise ValueError(f'duplicate node id {nid} in {path}')
            nodes[nid] = st
            if ',style = filled' in m.group(3):
                inits.add(nid)
    state_set = set(nodes.values())
    if len(state_set) != len(nodes):
        raise ValueError(f'duplicate state values in {path}')
    init_set = {nodes[i] for i in inits}
    edge_ms = collections.Counter((nodes[u], nodes[v], act) for u, v, act in edges)
    return {
        'n_nodes': len(nodes),
        'n_inits': len(inits),
        'n_edges': len(edges),
        'states': state_set,
        'inits': init_set,
        'edges': edge_ms,
    }


def compare_graphs_msg(tag, g_tlc, g_tlac):
    errs = []
    if g_tlc['n_nodes'] != g_tlac['n_nodes']:
        errs.append(f"nodes {g_tlc['n_nodes']} vs {g_tlac['n_nodes']}")
    if g_tlc['n_inits'] != g_tlac['n_inits']:
        errs.append(f"inits {g_tlc['n_inits']} vs {g_tlac['n_inits']}")
    if g_tlc['n_edges'] != g_tlac['n_edges']:
        errs.append(f"edges {g_tlc['n_edges']} vs {g_tlac['n_edges']}")
    if g_tlc['states'] != g_tlac['states']:
        only_tlc = len(g_tlc['states'] - g_tlac['states'])
        only_tlac = len(g_tlac['states'] - g_tlc['states'])
        errs.append(f'state_set diff (only_tlc={only_tlc}, only_tlac={only_tlac})')
    if g_tlc['inits'] != g_tlac['inits']:
        errs.append('init_set diff')
    if g_tlc['edges'] != g_tlac['edges']:
        diff_a = g_tlc['edges'] - g_tlac['edges']
        diff_b = g_tlac['edges'] - g_tlc['edges']
        sample_a = list(diff_a.items())[:2]
        sample_b = list(diff_b.items())[:2]
        errs.append(f'edge_multiset diff (+tlc={sum(diff_a.values())} +tlac={sum(diff_b.values())}, ex_tlc={[x[0][2] for x in sample_a]}, ex_tlac={[x[0][2] for x in sample_b]})')
    if errs:
        return False, f'FAIL {tag} | ' + '; '.join(errs)
    return True, f"ok   {tag} | nodes={g_tlac['n_nodes']} inits={g_tlac['n_inits']} edges={g_tlac['n_edges']}"


def compare_graphs(tag, g_tlc, g_tlac):
    ok, msg = compare_graphs_msg(tag, g_tlc, g_tlac)
    print(msg)
    return ok


def find_jar():
    for j in (os.environ.get('TLA2TOOLS'), os.path.join(TLAC_DIR, 'tla2tools.jar'), os.path.join(TLAC_DIR, '..', 'tla2tools.jar')):
        if j and os.path.isfile(j):
            return j
    sys.exit('no tla2tools.jar: set TLA2TOOLS')


def run_model_case(work, model, mod, cfg, fmt):
    sd = os.path.join(FM, 'models', model, 'specs')
    cd = os.path.join(work, f'{model}_{cfg}_{fmt.replace(",", "_")}')
    os.makedirs(os.path.join(cd, 'jtmp'), exist_ok=True)
    tlc_base = os.path.join(cd, 'tlc')
    tlac_dot = os.path.join(cd, 'tlac.dot')
    tlc_cmd = ['java', '-XX:+UseParallelGC', '-Djava.io.tmpdir=' + os.path.join(cd, 'jtmp'), '-cp', find_jar(), 'tlc2.TLC',
               '-nowarning', '-workers', '4', '-dump', fmt, tlc_base, '-metadir', os.path.join(cd, 'meta'),
               '-config', cfg + '.cfg', mod + '.tla']
    env = os.environ.copy()
    env['TLA_OUT'] = os.path.join(cd, 'out')
    env['TLAC_THREADS'] = '4'
    env['TLAC_DUMP_DOT'] = tlac_dot
    env.setdefault('TLAC_CC_JOBS', '1')
    if 'actionlabels' in fmt:
        env['TLAC_DUMP_ACTIONLABELS'] = '1'
    else:
        env.pop('TLAC_DUMP_ACTIONLABELS', None)
    tlac_cmd = ['bash', TLAC_SH, sd, mod, cfg, '300']
    with concurrent.futures.ThreadPoolExecutor(max_workers=2) as ex:
        f1 = ex.submit(subprocess.run, tlc_cmd, cwd=sd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        f2 = ex.submit(subprocess.run, tlac_cmd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        r1 = f1.result()
        r2 = f2.result()
    if r1.returncode != 0:
        return f'tlc rc={r1.returncode}: {r1.stdout.strip()[-300:]}', None, None
    if r2.returncode != 0:
        return f'tlac rc={r2.returncode}: {r2.stdout.strip()}', None, None
    return None, load_dot(tlc_base + '.dot'), load_dot(tlac_dot)


def write_synth_specs(tmp_root):
    sp = os.path.join(tmp_root, 'synth_specs')
    os.makedirs(sp, exist_ok=True)
    with open(os.path.join(sp, 'OneVar.tla'), 'w', encoding='utf-8') as f:
        f.write(
            '---- MODULE OneVar ----\n'
            'EXTENDS Naturals\n'
            'VARIABLE x\n'
            'Init == x \\in {0, 1}\n'
            'Inc == x < 3 /\\ x\' = x + 1\n'
            'Reset == x = 3 /\\ x\' = 0\n'
            'Next == Inc \\/ Reset\n'
            '====\n'
        )
    with open(os.path.join(sp, 'OneVar.cfg'), 'w', encoding='utf-8') as f:
        f.write('INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n')

    with open(os.path.join(sp, 'RichVals.tla'), 'w', encoding='utf-8') as f:
        f.write(
            '---- MODULE RichVals ----\n'
            'EXTENDS Integers, Sequences\n'
            'VARIABLES s, m, rec, tup\n'
            'Init ==\n'
            '  /\\ s = "a\\"b\\\\c"\n'
            '  /\\ m = [k \\in {"0", "a-b"} |-> 0]\n'
            '  /\\ rec = [ok |-> TRUE, n |-> -1]\n'
            '  /\\ tup = <<>>\n'
            'Step1 ==\n'
            '  /\\ rec.n < 1\n'
            '  /\\ s\' = "plain"\n'
            '  /\\ m\' = [m EXCEPT !["0"] = rec.n + 2]\n'
            '  /\\ rec\' = [ok |-> FALSE, n |-> rec.n + 1]\n'
            '  /\\ tup\' = Append(tup, "x\\"y")\n'
            'Step2 ==\n'
            '  /\\ rec.n = 1\n'
            '  /\\ s\' = s\n'
            '  /\\ m\' = m\n'
            '  /\\ rec\' = [rec EXCEPT !.ok = TRUE]\n'
            '  /\\ tup\' = <<>>\n'
            'Next == Step1 \\/ Step2\n'
            '====\n'
        )
    with open(os.path.join(sp, 'RichVals.cfg'), 'w', encoding='utf-8') as f:
        f.write('INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n')

    with open(os.path.join(sp, 'Violate.tla'), 'w', encoding='utf-8') as f:
        f.write(
            '---- MODULE Violate ----\n'
            'EXTENDS Naturals\n'
            'VARIABLE x\n'
            'Init == x \\in {0, 1}\n'
            'Next == x\' \\in {x + 1, x + 2, x + 3}\n'
            'Inv == x < 4\n'
            'InvInit == x # 1\n'
            'Prop == [][x < 3]_x\n'
            '====\n'
        )
    for cfg, body in [('ViolateInv', 'INVARIANT Inv\n'), ('ViolateInit', 'INVARIANT InvInit\n'), ('ViolateAct', 'PROPERTY Prop\n')]:
        with open(os.path.join(sp, cfg + '.cfg'), 'w', encoding='utf-8') as f:
            f.write('INIT Init\nNEXT Next\n' + body)
    return sp


SYNTH_CASES = [
    ('OneVar', 'OneVar', 'dot,actionlabels', '2', 0),
    ('OneVar', 'OneVar', 'dot', '2', 0),
    ('RichVals', 'RichVals', 'dot,actionlabels', '2', 0),
    ('Violate', 'ViolateInv', 'dot,actionlabels', '1', 12),
    ('Violate', 'ViolateInit', 'dot', '1', 12),
    ('Violate', 'ViolateAct', 'dot', '1', 13),
]


def _run_task(task):
    kind = task[0]
    if kind == 'synth':
        _, tmp_root, sp, jar, mod, cfg, fmt, workers, rc = task
        od = os.path.join(tmp_root, f'synth_{cfg}_{fmt.replace(",", "_")}')
        os.makedirs(od, exist_ok=True)
        tlc_base = os.path.join(od, 'tlc')
        tlac_dot = os.path.join(od, 'tlac.dot')
        jtmp = os.path.join(od, 'jtmp')
        meta = os.path.join(od, 'meta')
        os.makedirs(jtmp, exist_ok=True)
        tlc_cmd = [
            'java', '-XX:+UseParallelGC', f'-Djava.io.tmpdir={jtmp}', '-cp', jar, 'tlc2.TLC',
            '-nowarning', '-workers', workers, '-dump', fmt, tlc_base, '-metadir', meta,
            '-config', f'{cfg}.cfg', f'{mod}.tla',
        ]
        env = os.environ.copy()
        env['TLA_OUT'] = od
        env['TLAC_SPECS'] = sp
        env['TLAC_THREADS'] = '4' if workers != '1' else '1'
        env['TLAC_DUMP_DOT'] = tlac_dot
        env.setdefault('TLAC_CC_JOBS', '1')
        if 'actionlabels' in fmt:
            env['TLAC_DUMP_ACTIONLABELS'] = '1'
        else:
            env.pop('TLAC_DUMP_ACTIONLABELS', None)
        tlac_cmd = ['bash', TLAC_SH, sp, mod, cfg, '60']
        with concurrent.futures.ThreadPoolExecutor(max_workers=2) as ex:
            f1 = ex.submit(subprocess.run, tlc_cmd, cwd=sp, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
            f2 = ex.submit(subprocess.run, tlac_cmd, env=env, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
            r1 = f1.result()
            r2 = f2.result()
        if r1.returncode != rc or r2.returncode != rc:
            return False, f'FAIL synth/{cfg} ({fmt}) | exit TLC {r1.returncode}, tlac {r2.returncode}, expected {rc}'
        g_tlc = load_dot(tlc_base + '.dot', rc != 0)
        g_tlac = load_dot(tlac_dot, rc != 0)
        return compare_graphs_msg(f'synth/{cfg} ({fmt})', g_tlc, g_tlac)
    _, work, model, mod, cfg, fmt = task
    tag = f'{model}/{cfg} ({fmt})'
    err, g_tlc, g_tlac = run_model_case(work, model, mod, cfg, fmt)
    if err:
        return False, f'FAIL {tag} | {err}'
    return compare_graphs_msg(tag, g_tlc, g_tlac)


def main():
    base_tmp = os.environ.get('TMPDIR') or tempfile.gettempdir()
    os.makedirs(base_tmp, exist_ok=True)
    work = tempfile.mkdtemp(prefix='tlac-dot-eq-', dir=base_tmp)
    passed = failed = skipped = 0
    try:
        jar = find_jar()
        sp = write_synth_specs(work)
        tasks = [('synth', work, sp, jar, mod, cfg, fmt, workers, rc) for mod, cfg, fmt, workers, rc in SYNTH_CASES]
        if FM == 'none' or not os.path.isdir(os.path.join(FM, 'models')):
            skipped = len(CASES)
            print(f'skip {skipped} model cases: no formal-methods checkout at {FM} (set FM=<path>, or FM=none)')
        else:
            gen_models = set()
            for model, mod, cfg, fmt in CASES:
                sd = os.path.join(FM, 'models', model, 'specs')
                if not os.path.isfile(os.path.join(sd, cfg + '.cfg')) and model not in gen_models:
                    subprocess.run(['python3', '-I', os.path.join(FM, 'models', model, 'cfgs.py')], stdout=subprocess.DEVNULL, check=True)
                    gen_models.add(model)
                tasks.append(('model', work, model, mod, cfg, fmt))
        workers = min(12, len(tasks), max(1, os.cpu_count() or 4))
        with concurrent.futures.ProcessPoolExecutor(max_workers=workers) as ex:
            results = list(ex.map(_run_task, tasks))
        for ok, msg in results:
            print(msg)
            if ok:
                passed += 1
            else:
                failed += 1
    finally:
        shutil.rmtree(work, ignore_errors=True)
    print(f'{passed} passed, {failed} failed, {skipped} skipped')
    return 0 if failed == 0 and (skipped == 0 or FM == 'none') else 1


if __name__ == '__main__':
    sys.exit(main())
