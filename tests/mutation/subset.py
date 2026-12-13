import sys
sub, m, tests = sys.argv[1:4]
want = None
micro = []
for l in open(sub):
    f = l.rstrip('\n').split('\t')
    if f[0] == 'micro': micro = f[1].split()
    elif f[0] == m: want = f[1].split()
if want is None: sys.exit(1)
keep = set(want + micro)
rows = open(tests + '/expect.tsv').read().split('\n')
open(tests + '/expect.tsv', 'w').write('\n'.join([rows[0]] + [r for r in rows[1:] if r.split('\t')[0] in keep]) + '\n')
km = open(tests + '/known-mismatch.tsv').read().split('\n')
open(tests + '/known-mismatch.tsv', 'w').write(km[0] + '\n')
