import sys
R='rt/'
M={
'm00_control':(R+'tlac.c','int vcmp(V a, V b) {','int vcmp(V a, V b) {'),
'm01_vcmp_str_flip':(R+'tlac.c','  case K_STR: { uint32_t x = a & VIDX, y = b & VIDX; return x < y ? -1 : x > y; }','  case K_STR: { uint32_t x = a & VIDX, y = b & VIDX; return x > y ? -1 : x < y; }'),
'm02_vcmp_rec_firstfield':[(R+'tlac.c','        if (ea[4] == eb[4]) {\n          for (uint32_t i = 0; i < na; i++)','        if (ea[4] == eb[4]) {\n          for (uint32_t i = 0; i < na && i < 1; i++)'),(R+'tlac.c','        if (sa == sb) {\n          for (uint32_t i = 0; i < na; i++)','        if (sa == sb) {\n          for (uint32_t i = 0; i < na && i < 1; i++)')],
'm03_mkset_keepdup':(R+'tlac.c','if (m == 0 || vcmp(e[m - 1], e[i]) != 0) e[m++] = e[i];','if (1) e[m++] = e[i];'),
'm04_except_rec_inplace':(R+'tlac.c','  if (is_rec(f)) {\n    if (tl_transient\n#ifdef TLAC_LAZY_FCN\n        || ((f | sub) & VT)\n#endif\n    ) {\n      TLC(TLC_TRANS);\n      uint64_t words = (5','  if (is_rec(f)) {\n    fv[pos] = sub; return f;\n    if (tl_transient\n#ifdef TLAC_LAZY_FCN\n        || ((f | sub) & VT)\n#endif\n    ) {\n      TLC(TLC_TRANS);\n      uint64_t words = (5'),
'm05_reccache_stale':(R+'tlac.h','if ((e[0] & F_REC) && e[4] == (uint32_t)(c >> 32)) return','if ((e[0] & F_REC) && c) return'),
'm06_skip_last_inv':[('Tlac.java','      for (int i = 0; i < invs.length; i++) {\n        Ctx ci = ctxOf(','      for (int i = 0; i < invs.length - 1; i++) {\n        Ctx ci = ctxOf('),('Tlac.java','      for (int i = 0; i < invs.length; i++) {\n        Ctx c = ctxOf(invs[i].con, invs[i].pred, true);\n        invB','      for (int i = 0; i < invs.length - 1; i++) {\n        Ctx c = ctxOf(invs[i].con, invs[i].pred, true);\n        invB')],
'm08_intern_rec_lastfield':(R+'tlac.c','    for (uint32_t i = 0; i < n; i++) if (rv[i] != pv[i]) return 0;','    for (uint32_t i = 0; i + 1 < n; i++) if (rv[i] != pv[i]) return 0;'),
'm09_sym_skip_perm':(R+'tlac.c','  int nc = nperms;\n  int oi = 0;','  int nc = nperms - 1;\n  int oi = 0;'),
'm10_live_drop_fair':(R+'bfs.c','for (int c = G->nc; c < GSP; c++) if (LEV(G->sp[c](s0))) loc[c >> 6] |= 1ull << (c & 63);','for (int c = G->nc; c < GSP - 1; c++) if (LEV(G->sp[c](s0))) loc[c >> 6] |= 1ull << (c & 63);'),
'm11_seq_head_last':(R+'tlac.h','VSEQ(s) && VN(s) > 0, 1)) return VD(s)[VN(s)];','VSEQ(s) && VN(s) > 0, 1)) return VD(s)[2 * VN(s) - 1];'),
}
JT='TlacTypes.java'
JE='TlacExpr.java'
JA='TlacAct.java'
JL='TlacLive.java'
N={
'n01_typed_int_range':(JT,'vty[i] = new Ty(TI, u.lo, u.lo + u.n - 1, null, null); }','vty[i] = new Ty(TI, u.lo, u.lo + u.n - 2, null, null); }'),
'n02_mixed_radix':(JT,'up.append("  { uint32_t _r = _acc % ")','up.append("  { uint32_t _r = (_acc ^ 1u) % ")'),
'n03_bitmask_cup':(JT,'String op = oc == OPCODE_cup ? " | "','String op = oc == OPCODE_cup ? " ^ "'),
'n04_fused_filter':(JE,'filterLoop(o, fs, cx -> "if (" + bc(fs.pred(), cx, nbLoc(NB_SSO, fs.pred())) + ") " + c + "++; ");','filterLoop(o, fs, cx -> "if (" + bc(fs.pred(), cx, nbLoc(NB_SSO, fs.pred())) + ") " + c + " += 2; ");'),
'n05_literal_set_in':(JE,'    for (int i = 0; i < atoms.size(); i++) {','    for (int i = 0; i + 1 < atoms.size(); i++) {'),
'n06_set_mem_compare':(R+'tlac.c','(__builtin_expect(fast && (dm >> VKSHIFT) == xk, 1)) ? (dm < x ? -1 : 1)','(__builtin_expect(fast && (dm >> VKSHIFT) == xk, 1)) ? (dm > x ? -1 : 1)'),
'n07_veq_scalar':(R+'tlac.h','(ka == K_INT && !((a | b) & VINT_HEAP))) return 0;','(ka == K_INT && !((a | b) & VINT_HEAP))) return a < b;'),
'n08_vcmp_identity':(R+'tlac.c','#else\n  if (a == b) return 0;\n#endif\n#if defined(TLAC_ANY) && defined(TLAC_LAZY_FCN)\nforce_cmp:;\n#endif\n  uint32_t ka = VK(a), kb = VK(b);','#else\n  if (a == b) return VK(a) == K_SET;\n#endif\n#if defined(TLAC_ANY) && defined(TLAC_LAZY_FCN)\nforce_cmp:;\n#endif\n  uint32_t ka = VK(a), kb = VK(b);'),
'n09_fcn_apply2':(R+'tlac.c','if (!c) { TLC(TLC_APPLY); return fvals(f)[mid]; }','if (!c) { TLC(TLC_APPLY); return fvals(f)[n - 1 - mid]; }'),
'n10_seq_len':(R+'tlac.h','(VSEQ(s) || VN(s) == 0), 1)) return (int64_t)VN(s);','(VSEQ(s) || VN(s) == 0), 1)) return (int64_t)VN(s) - (VN(s) > 2);'),
'n11_rec_cache':(R+'tlac.h','* k->n + (uint32_t)c];','* k->n];'),
'n12_update_memo':(R+'tlac.c','  e->res = res;\n}','  e->res = (V)(k0 >> 32);\n}'),
'n13_operator_memo':(R+'tlac.h','if (e[1] && e[0] == k0) {','if (e[1]) {'),
'n14_let_thunk':(JE,': "tl_force(" + l.th() + ")";',': "(" + l.th() + "->memo != VNONE ? " + l.th() + "->memo : VFALSE)";'),
'n15_hoist':[(JE,'String c = hoisted.get(n);','String c = hoisted.get(n.getOperator());'),(JE,'hoisted.put(n, c);','hoisted.put(n.getOperator(), c);')],
'n16_incremental_inv':(JL,'return "((_d & " + Long.toUnsignedString(m) + "ull) == 0 || (" + bo(n, c) + "))";','return "((_d & " + Long.toUnsignedString(m) + "ull) != 0 || (" + bo(n, c) + "))";'),
'n17_dup_prefilter':(R+'bfs.c','if ((*vp & bit) && rflt1[slot] == x) return 1;','if (*vp & bit) return 1;'),
'n18_sym_prefix':[(R+'tlac.c','spfx[pfx_slot].mask && spfx[pfx_slot].k == pfx_key','spfx[pfx_slot].mask'),(R+'tlac.c','pfx_slot = (uint32_t)(((pfx_key * 0x9e3779b97f4a7c15ull) >> 55) & SPFX_M);','pfx_slot = 0;')],
'n19_read_cse':(JE,'return kc != null ? x.fcnCse.get(vi + ":" + kc) : null;','return kc != null ? x.fcnCse.values().iterator().next() : null;'),
'n20_perm_cache':(R+'tlac.c','if (__builtin_expect(r != 0, 1)) return r;','if (__builtin_expect(r != 0, 1)) return v;'),
'n21_rec_mk_cache':[(R+'tlac.c','if (ce->id && ce->h == h && VRS(ce->id)) {','if (ce->id && VRS(ce->id)) {'),(R+'tlac.c','            if (j == n) { TLC(TLC_IHIT); return ce->id; }','            if (1) { TLC(TLC_IHIT); return ce->id; }')],
'n22_own_update':(R+'tlac.c','  vp(f)[3] = 0;\n  fv[pos] = sub;\n  return f;','  vp(f)[3] = 0;\n  fv[pos ? pos - 1 : 0] = sub;\n  return f;'),
'n23_tail_append':(R+'tlac.c','return seq_ta_build(n, VD(s) + n + 1, n - 1, 1, x,','return seq_ta_build(n, VD(s) + n + 1, n - 1, 1, (VD(s) + n + 1)[0],'),
'n24_int_compare':(JE,'return "(" + iv(g[0], x) + " == " + iv(g[1], x) + ")";','return "(" + iv(g[0], x) + " <= " + iv(g[1], x) + ")";'),
'n25_fused_add':(JA,'.append("if (").append(rv).append(" != ").append(sv).append(") { s1[")','.append("if (").append(rv).append(" == ").append(sv).append(") { s1[")'),
}
M.update(N)
if sys.argv[1]=='list': print('\n'.join(M)); sys.exit()
name,root=sys.argv[1],sys.argv[2]
for f,a,b in (M[name] if isinstance(M[name],list) else [M[name]]):
    p=root+'/'+f; s=open(p).read()
    assert s.count(a)==1,(name,s.count(a)); open(p,'w').write(s.replace(a,b))
