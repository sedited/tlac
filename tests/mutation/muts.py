import sys
R='rt/'
M={
'm00_control':(R+'tlac.c','int vcmp(V a, V b) {','int vcmp(V a, V b) {'),
'm01_vcmp_str_flip':(R+'tlac.c','  case K_STR: { uint32_t x = a & VIDX, y = b & VIDX; return x < y ? -1 : x > y; }','  case K_STR: { uint32_t x = a & VIDX, y = b & VIDX; return x > y ? -1 : x < y; }'),
'm02_vcmp_rec_firstfield':(R+'tlac.c','      for (uint32_t i = 0; i < na; i++) { int c = vcmp(xa[i], xb[i]); if (c) return c; }\n      return 0;','      for (uint32_t i = 0; i < na && i < 1; i++) { int c = vcmp(xa[i], xb[i]); if (c) return c; }\n      return 0;'),
'm03_mkset_keepdup':(R+'tlac.c','if (m == 0 || vcmp(e[m - 1], e[i]) != 0) e[m++] = e[i];','if (1) e[m++] = e[i];'),
'm04_except_rec_inplace':(R+'tlac.c','  if (is_rec(f)) {\n    if (tl_transient) {\n      TLC(TLC_TRANS);\n      uint64_t words = (5','  if (is_rec(f)) {\n    fv[pos] = sub; return f;\n    if (tl_transient) {\n      TLC(TLC_TRANS);\n      uint64_t words = (5'),
'm05_reccache_stale':(R+'tlac.h','if ((e[0] & F_REC) && e[4] == (uint32_t)(c >> 32)) return','if ((e[0] & F_REC) && c) return'),
'm06_skip_last_inv':('Tlac.java','    for (int i = 0; i < invs.length; i++) {\n      Ctx c = new Ctx','    for (int i = 0; i < invs.length - 1; i++) {\n      Ctx c = new Ctx'),
'm08_intern_rec_lastfield':(R+'tlac.c','    for (uint32_t i = 0; i < n; i++) if (rv[i] != pv[i]) return 0;','    for (uint32_t i = 0; i + 1 < n; i++) if (rv[i] != pv[i]) return 0;'),
'm09_sym_skip_perm':(R+'tlac.c','  int nc = nperms;\n  for (int p = 0; p < nperms; p++) cands[p] = p;','  int nc = nperms - 1;\n  for (int p = 0; p < nperms; p++) cands[p] = p;'),
'm10_live_drop_fair':(R+'bfs.c','  for (int f = 0; f < nf; f++) {\n    uint64_t m = TL_MARK();\n    if (tl_spec.fen[f](s))','  for (int f = 0; f < nf - 1; f++) {\n    uint64_t m = TL_MARK();\n    if (tl_spec.fen[f](s))'),
'm11_seq_head_last':(R+'tlac.h','VSEQ(s) && VN(s) > 0, 1)) return VD(s)[VN(s)];','VSEQ(s) && VN(s) > 0, 1)) return VD(s)[2 * VN(s) - 1];'),
}
if sys.argv[1]=='list': print('\n'.join(M)); sys.exit()
name,root=sys.argv[1],sys.argv[2]
f,a,b=M[name]; p=root+'/'+f; s=open(p).read()
assert s.count(a)==1,(name,s.count(a)); open(p,'w').write(s.replace(a,b))
