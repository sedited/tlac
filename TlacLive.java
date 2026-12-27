import tla2sany.semantic.*;
import tlc2.output.EC;
import tlc2.output.MP;
import tlc2.tool.BuiltInOPs;
import tlc2.tool.impl.FastTool;
import tlc2.tool.liveness.*;
import tlc2.util.Context;
import tlc2.value.impl.*;

import java.util.*;

abstract class TlacLive extends TlacAct {
  TlacLive(FastTool tool) throws Exception { super(tool); }
  record Leaf(ExprNode e, Context c) {}
  record EnvPair(Env env, Env subst) {}

  Bind bindOfCtxVal(SymbolNode s, Object v, SemanticNode where) {
    if (v instanceof tlc2.value.impl.LazyValue lv) {
      EnvPair p = envPairOf(lv.con, where);
      if (s instanceof OpDeclNode od && (od.getArity() > 0 || lv.expr instanceof OpArgNode))
        return new BSubstOp((ExprOrOpArgNode) lv.expr, p.env(), p.subst());
      if (s instanceof OpDeclNode) return new BSubst((ExprOrOpArgNode) lv.expr, p.env(), p.subst());
      return new BExpr((ExprOrOpArgNode) lv.expr, p.env(), p.subst(), null);
    }
    if (v instanceof tlc2.value.impl.OpLambdaValue olv) {
      EnvPair p = envPairOf(olv.con, where);
      return new BSubstOpDef(olv.opDef, p.env(), p.subst());
    }
    if (v instanceof OpDefNode od) return new BSubstOpDef(od, new Env(null), null);
    if (v instanceof SetPredValue spv) {
      if (isFinVal(spv.inVal)) {
        try {
          tlc2.value.impl.Value se = (tlc2.value.impl.Value) spv.toSetEnum();
          if (se != null) {
            return bv(klConst(se, where));
          }
        } catch (RuntimeException ignored) {}
      }
      EnvPair p = envPairOf(spv.con, where);
      return new BSetPred(spv, p.env(), p.subst());
    }
    if (v instanceof FcnLambdaValue flv) {
      boolean fin = flv.fcnRcd != null;
      if (!fin && flv.params != null) {
        fin = true;
        for (tlc2.value.impl.Value dv : flv.params.domains) if (!isFinVal(dv)) { fin = false; break; }
      }
      if (fin) {
        try {
          tlc2.value.impl.Value fr = flv.fcnRcd != null ? flv.fcnRcd : (tlc2.value.impl.Value) flv.toFcnRcd();
          if (fr != null) {
            return bv(klConst(fr, where));
          }
        } catch (RuntimeException ignored) {}
      }
      EnvPair p = envPairOf(flv.con, where);
      return new BFcnLambda(flv, p.env(), p.subst());
    }
    if (v instanceof tlc2.value.impl.Value tv) {
      return bv(klConst(tv, where));
    }
    throw refuse("temporal formula binding " + s.getName() + " to a non-value", where);
  }

  EnvPair envPairOf(Context c, SemanticNode where) {
    Env e = new Env(null);
    Env se = null;
    for (Context k = c; k != null; k = (Context) rf(k, "next")) {
      SymbolNode s = (SymbolNode) rf(k, "name");
      if (s == null) continue;
      boolean isDecl = s instanceof OpDeclNode;
      if (isDecl ? (se != null && se.m.containsKey(s)) : e.m.containsKey(s)) continue;
      Bind b = bindOfCtxVal(s, rf(k, "value"), where);
      if (isDecl) {
        if (se == null) se = new Env(null);
        se.m.put(s, b);
      } else {
        e.m.put(s, b);
      }
    }
    return new EnvPair(e, se);
  }

  Ctx ctxOf(Context c, SemanticNode where, boolean knownS0) {
    if (c == null || c == Context.Empty) {
      Ctx r = new Ctx(new Env(null), false, false, null, new ArrayList<>());
      return knownS0 ? r.knownS0() : r;
    }
    EnvPair ep = envPairOf(c, where);
    Ctx r = new Ctx(ep.env(), false, false, null, new ArrayList<>(), -1L, 0L, 0, knownS0, Map.of(), Map.of(), ep.subst(), null);
    return r;
  }

  void assumeCode(StringBuilder pre) {
    ExprNode[] as = tool.getAssumptions();
    boolean[] ax = tool.getAssumptionIsAxiom();
    for (int i = 0; i < as.length; i++) {
      if (ax[i]) continue;
      if (!pure(as[i], new HashSet<>(), NON_CONST)) throw refuse("assumption with non-constant operator", as[i]);
      ExprNode a = as[i];
      String[] m = { null };
      String printed = captureTlcOut(() -> {
        try {
          if (!tool.isValid(a)) m[0] = MP.getMessage(EC.TLC_ASSUMPTION_FALSE, a.toString());
        } catch (Throwable e) {
          m[0] = MP.getMessage(EC.TLC_ASSUMPTION_EVALUATION_ERROR, new String[]{a.toString(), e.getMessage()});
        }
      });
      emitPrintC(pre, printed);
      if (m[0] != null) {
        pre.append("  tl_oskip = 1; tl_fail(10 | TL_LOCAL, \"%s\", ").append(cq(m[0])).append(");\n");
        break;
      }
    }
  }

  String statePred(Leaf l) {
    int svFresh = fresh;
    fresh = 0;
    String b;
    try {
      Ctx x = ctxOf(l.c(), l.e(), false);
      b = bo(l.e(), x);
    } finally {
      fresh = svFresh;
    }
    String f = canonId(usedUnitNames, "lp_", "lp:" + b);
    String sig = "int " + f + "(V *s0)";
    String def = sig + " {\n  V *s1 = NULL; (void)s1;\n  return " + b + ";\n}\n";
    addUnit(new CodeUnit(f, f, UnitKind.LIVE, sig, def));
    return f;
  }

  boolean symTables;
  OrderOfSolution[] gOss;

  static final class IdKey {
    final Object o;
    IdKey(Object o) { this.o = o; }
    @Override public int hashCode() { return System.identityHashCode(o); }
    @Override public boolean equals(Object x) { return x instanceof IdKey k && k.o == o; }
  }

  Object ctxKey(Context c) {
    if (c == null || c == Context.Empty) return List.of();
    List<Object> r = new ArrayList<>();
    for (Context k = c; k != null; k = (Context) rf(k, "next")) {
      Object s = rf(k, "name"), v = rf(k, "value");
      if (s == null) continue;
      r.add(new IdKey(s));
      r.add(v instanceof IntValue || v instanceof BoolValue || v instanceof StringValue || v instanceof ModelValue ? v : new IdKey(v));
    }
    return r;
  }

  Object lnKey(LiveExprNode ln) {
    String k = ln.getClass().getSimpleName();
    return switch (k) {
    case "LNBool" -> List.of("B", rf(ln, "b"));
    case "LNNeg" -> List.of("!", lnKey((LiveExprNode) rm(ln, "getBody")));
    case "LNConj", "LNDisj" -> {
      int n = (Integer) rm(ln, "getCount");
      List<Object> r = new ArrayList<>(n + 1);
      r.add(k);
      for (int i = 0; i < n; i++) r.add(lnKey((LiveExprNode) rm(ln, "getBody", i)));
      yield r;
    }
    case "LNStateAST" -> List.of("ST", new IdKey(rf(ln, "body")), ctxKey((Context) rf(ln, "con")));
    case "LNStateEnabled" -> List.of("EN", new IdKey(rf(ln, "pred")), ctxKey((Context) rf(ln, "con")), new IdKey(rf(ln, "subscript")), rf(ln, "isBox"));
    case "LNAction" -> List.of("ACT", new IdKey(rf(ln, "body")), ctxKey((Context) rf(ln, "con")), new IdKey(rf(ln, "subscript")), rf(ln, "isBox"));
    default -> throw new Refuse("liveness formula node " + k);
    };
  }

  String lx(LiveExprNode ln, Map<Object, String> leafFn) {
    String k = ln.getClass().getSimpleName();
    switch (k) {
    case "LNBool": return (Boolean) rf(ln, "b") ? "1" : "0";
    case "LNNeg": return "!(" + lx((LiveExprNode) rm(ln, "getBody"), leafFn) + ")";
    case "LNConj": case "LNDisj": {
      int n = (Integer) rm(ln, "getCount");
      if (n == 0) return k.equals("LNConj") ? "1" : "0";
      StringBuilder b = new StringBuilder("(");
      for (int i = 0; i < n; i++) b.append(i > 0 ? (k.equals("LNConj") ? " && " : " || ") : "").append(lx((LiveExprNode) rm(ln, "getBody", i), leafFn));
      return b.append(")").toString();
    }
    case "LNStateAST":
      return leafFn.computeIfAbsent(lnKey(ln), k0 -> statePred(new Leaf((ExprNode) rf(ln, "body"), (Context) rf(ln, "con")))) + "(s0)";
    case "LNStateEnabled": {
      ExprNode pred = (ExprNode) rf(ln, "pred"), sub = (ExprNode) rf(ln, "subscript");
      if ((Boolean) rf(ln, "isBox") && sub != null) return "1";
      return leafFn.computeIfAbsent(lnKey(ln), k0 -> {
        EnvPair ep = envPairOf((Context) rf(ln, "con"), pred);
        StringBuilder b = new StringBuilder();
        EnScope enScope = new EnScope();
        Env brSub = Env.branch(ep.subst());
        int svFresh = fresh;
        fresh = 0;
        try {
          act(pred, new Ctx(ep.env(), false, false, null, new ArrayList<>(), 0L, 0L, 0, false, Map.of(), Map.of(), brSub, enScope), (oo, y) -> {
            if (sub == null) { oo.append("tl_en_flag = 1;\n"); return; }
            Ctx s0 = new Ctx(ep.env(), false, false, null, y.live, -1L, 0L, 0, false, Map.of(), Map.of(), brSub, enScope);
            oo.append("if (!(").append(unchangedBo(sub, s0, 0)).append(")) tl_en_flag = 1;\n");
          }, b);
        } finally {
          fresh = svFresh;
        }
        int ne = enScope.slots.size();
        String s1decl = ne == 0 ? "V s1b[2 * NS]; V *s1 = s1b; tl_unassigned(s1, NS);" : "V s1b[2 * NS + " + ne + "]; V *s1 = s1b; tl_unassigned(s1, NS); for (int _j = 0; _j < " + ne + "; _j++) s1[2 * NS + _j] = VNONE;";
        String en = canonId(usedUnitNames, "ge_", "ge:" + s1decl + "\0" + b);
        String sig = "int " + en + "(V *s0)";
        String def = sig + " {\n  " + s1decl + "\n  int saved = tl_en_flag; tl_en_flag = 0;\n" + b + "  int r = tl_en_flag; tl_en_flag = saved; return r;\n}\n";
        addUnit(new CodeUnit(en, en, UnitKind.LIVE, sig, def));
        return en;
      }) + "(s0)";
    }
    case "LNAction":
      return leafFn.computeIfAbsent(lnKey(ln), k0 -> {
        ExprNode body = (ExprNode) rf(ln, "body"), sub = (ExprNode) rf(ln, "subscript");
        int svFresh = fresh;
        fresh = 0;
        String r;
        try {
          Ctx x = ctxOf((Context) rf(ln, "con"), body, false);
          r = bo(body, x);
          if (sub != null) {
            String chg = "!(" + unchangedBo(sub, x, 0) + ")";
            r = (Boolean) rf(ln, "isBox") ? "!" + chg + " || " + r : chg + " && " + r;
          }
        } finally {
          fresh = svFresh;
        }
        String f = canonId(usedUnitNames, "gx_", "gx:" + r);
        String sig = "int " + f + "(V *s0, V *s1)";
        String def = sig + " {\n  return " + r + ";\n}\n";
        addUnit(new CodeUnit(f, f, UnitKind.LIVE, sig, def));
        return f;
      }) + "(s0, s1)";
    default: throw new Refuse("liveness formula node " + k);
    }
  }

  int gFn(String b, boolean action, List<String> to) {
    String pfx = action ? "ga_" : "gs_";
    String f = canonId(usedUnitNames, pfx, pfx + ":" + b);
    String sig = "int " + f + (action ? "(V *s0, V *s1)" : "(V *s0)");
    String def = sig + (action ? " {\n  return " : " {\n  V *s1 = NULL; (void)s1;\n  return ") + b + ";\n}\n";
    addUnit(new CodeUnit(f, f, UnitKind.LIVE, sig, def));
    to.add(f);
    return to.size() - 1;
  }

  List<List<Integer>> tabAccSccs(TBGraph tb, Object[] pr) {
    int nt = tb.size(), np = pr.length;
    int[] idx = new int[nt], low = new int[nt], stk = new int[nt], ct = {0, 0};
    boolean[] on = new boolean[nt];
    List<List<Integer>> acc = new ArrayList<>();
    var dfs = new Object() {
      void run(int v) {
        idx[v] = low[v] = ++ct[0]; stk[ct[1]++] = v; on[v] = true;
        TBGraphNode n = tb.getNode(v);
        for (int j = 0; j < n.nextSize(); j++) {
          int w = n.nextAt(j).getIndex();
          if (idx[w] == 0) { run(w); low[v] = Math.min(low[v], low[w]); }
          else if (on[w]) low[v] = Math.min(low[v], idx[w]);
        }
        if (low[v] != idx[v]) return;
        List<Integer> c = new ArrayList<>();
        int w;
        do { w = stk[--ct[1]]; on[w] = false; c.add(w); } while (w != v);
        boolean ok = c.size() > 1;
        for (int j = 0; !ok && j < n.nextSize(); j++) ok = n.nextAt(j).getIndex() == v;
        for (int p = 0; ok && p < np; p++) {
          boolean f = false;
          for (int t : c) if ((Boolean) rm(tb.getNode(t).getPar(), "isFulfilling", pr[p])) { f = true; break; }
          ok = f;
        }
        if (ok) { Collections.sort(c); acc.add(c); }
      }
    };
    for (int t = 0; t < nt; t++) if (idx[t] == 0) dfs.run(t);
    acc.sort(Comparator.comparingInt(c -> c.get(0)));
    return acc;
  }

  Object actKey(LiveExprNode ln, String bodyField) {
    return List.of(new IdKey(rf(ln, bodyField)), ctxKey((Context) rf(ln, "con")), new IdKey(rf(ln, "subscript")));
  }

  LiveExprNode wfInner(LiveExprNode ln) {
    if (!ln.getClass().getSimpleName().equals("LNDisj") || (Integer) rm(ln, "getCount") != 2) return null;
    LiveExprNode d0 = (LiveExprNode) rm(ln, "getBody", 0), d1 = (LiveExprNode) rm(ln, "getBody", 1);
    if (!d0.getClass().getSimpleName().equals("LNNeg") || !d1.getClass().getSimpleName().equals("LNAction") || (Boolean) rf(d1, "isBox") || rf(d1, "subscript") == null) return null;
    LiveExprNode in = (LiveExprNode) rm(d0, "getBody");
    if (!in.getClass().getSimpleName().equals("LNStateEnabled") || (Boolean) rf(in, "isBox") || rf(in, "subscript") == null) return null;
    return actKey(in, "pred").equals(actKey(d1, "body")) ? in : null;
  }

  record Pem(List<Integer> aes, List<Integer> eas, List<Integer> aea, List<Integer> eaa, List<Long> sf) {}

  static List<Integer> sortedUnique(Set<Integer> s) {
    List<Integer> r = new ArrayList<>(s);
    Collections.sort(r);
    return r;
  }

  static List<Integer> withoutIdx(List<Integer> a, int idx) {
    List<Integer> r = new ArrayList<>(a.size() - 1);
    for (int i = 0; i < a.size(); i++) if (i != idx) r.add(a.get(i));
    return r;
  }

  static List<Integer> withVal(List<Integer> a, int v) {
    int p = Collections.binarySearch(a, v);
    if (p >= 0) return a;
    int ins = -p - 1;
    List<Integer> r = new ArrayList<>(a.size() + 1);
    for (int i = 0; i < ins; i++) r.add(a.get(i));
    r.add(v);
    for (int i = ins; i < a.size(); i++) r.add(a.get(i));
    return r;
  }

  static List<Long> withLong(List<Long> a, long v) {
    int p = Collections.binarySearch(a, v);
    if (p >= 0) return a;
    int ins = -p - 1;
    List<Long> r = new ArrayList<>(a.size() + 1);
    for (int i = 0; i < ins; i++) r.add(a.get(i));
    r.add(v);
    for (int i = ins; i < a.size(); i++) r.add(a.get(i));
    return r;
  }

  static int extraOne(List<Integer> sm, List<Integer> bg) {
    int n = sm.size();
    if (bg.size() != n + 1) return -1;
    int i = 0, j = 0, ex = -1;
    while (i < n && j <= n) {
      int a = sm.get(i), b = bg.get(j);
      if (a == b) { i++; j++; }
      else if (a < b || ex >= 0) return -1;
      else { ex = b; j++; }
    }
    if (i < n) return -1;
    return ex < 0 ? bg.get(n) : ex;
  }

  static List<Pem> collapsePems(List<Pem> in) {
    Set<Pem> cur = new LinkedHashSet<>(in);
    for (;;) {
      Map<List<Object>, List<Pem>> groups = new LinkedHashMap<>();
      for (Pem p : cur) groups.computeIfAbsent(List.of(p.aes(), p.eaa(), p.sf()), k -> new ArrayList<>()).add(p);
      boolean changed = false;
      Set<Pem> next = new LinkedHashSet<>();
      for (List<Pem> grp : groups.values()) {
        if (grp.size() < 2) { next.addAll(grp); continue; }
        Map<List<Integer>, List<Pem>> byEas = new HashMap<>();
        for (Pem p : grp) byEas.computeIfAbsent(p.eas(), k -> new ArrayList<>()).add(p);
        int bestE = -1, bestA = -1;
        outer:
        for (Pem p : grp) {
          List<Integer> pe = p.eas();
          for (int i = 0; i < pe.size(); i++) {
            int e = pe.get(i);
            List<Pem> cands = byEas.get(withoutIdx(pe, i));
            if (cands == null) continue;
            for (Pem q : cands) {
              int a = extraOne(p.aea(), q.aea());
              if (a >= 0) { bestE = e; bestA = a; break outer; }
            }
          }
        }
        if (bestE < 0) { next.addAll(grp); continue; }
        changed = true;
        Set<Pem> rem = new LinkedHashSet<>(grp);
        for (Pem p : grp) {
          if (!rem.contains(p)) continue;
          int ei = Collections.binarySearch(p.eas(), bestE);
          if (ei < 0 || Collections.binarySearch(p.aea(), bestA) >= 0) continue;
          List<Integer> eas0 = withoutIdx(p.eas(), ei);
          Pem q = new Pem(p.aes(), eas0, withVal(p.aea(), bestA), p.eaa(), p.sf());
          if (rem.remove(q)) {
            rem.remove(p);
            long sfk = ((long) bestE << 32) | (bestA & 0xFFFFFFFFL);
            next.add(new Pem(p.aes(), eas0, p.aea(), p.eaa(), withLong(p.sf(), sfk)));
          }
        }
        next.addAll(rem);
      }
      cur = next;
      if (!changed) break;
    }
    return new ArrayList<>(cur);
  }

  String gLive(OrderOfSolution[] oss) {
    List<String> sp = new ArrayList<>(), ap = new ArrayList<>();
    List<Integer> apEn = new ArrayList<>(), apKind = new ArrayList<>(), apStut = new ArrayList<>(), en = new ArrayList<>();
    Map<Object, Integer> spMap = new HashMap<>(), apMap = new HashMap<>();
    Map<Object, String> leafFn = new HashMap<>();
    java.util.function.Function<LiveExprNode[], Integer> addCons = ps -> {
      if (ps.length == 0) return -1;
      List<Object> k = new ArrayList<>(ps.length + 1);
      k.add("CONS");
      for (LiveExprNode q : ps) k.add(lnKey(q));
      return spMap.computeIfAbsent(k, k0 -> {
        StringBuilder b = new StringBuilder();
        for (LiveExprNode q : ps) b.append(b.length() > 0 ? " && " : "").append(lx(q, leafFn));
        return gFn(b.toString(), false, sp);
      });
    };
    java.util.function.Function<LiveExprNode, Integer> addSp = ln ->
        spMap.computeIfAbsent(lnKey(ln), k0 -> gFn(lx(ln, leafFn), false, sp));
    int[][] consIdx = new int[oss.length][], csiAll = new int[oss.length][], caiAll = new int[oss.length][];
    boolean[][] caIsSp = new boolean[oss.length][];
    int nci = 0;
    for (int p = 0; p < 2; p++) {
      for (int oi = 0; oi < oss.length; oi++) {
        TBGraph tb = oss[oi].getTableau();
        if (tb == null) continue;
        if (p == 0) consIdx[oi] = new int[tb.size()];
        for (int t = p == 0 ? 0 : tb.getInitCnt(), hi = p == 0 ? tb.getInitCnt() : tb.size(); t < hi; t++)
          consIdx[oi][t] = addCons.apply((LiveExprNode[]) rf(tb.getNode(t), "statePreds"));
      }
      if (p == 0) nci = sp.size();
    }
    int nc = sp.size();
    int[] nstut = {0};
    for (int oi = 0; oi < oss.length; oi++) {
      LiveExprNode[] cs = oss[oi].getCheckState(), ca = oss[oi].getCheckAction();
      csiAll[oi] = new int[cs.length]; caiAll[oi] = new int[ca.length]; caIsSp[oi] = new boolean[ca.length];
      for (int i = 0; i < cs.length; i++) csiAll[oi][i] = addSp.apply(cs[i]);
      for (int i = 0; i < ca.length; i++) {
        if (!ca[i].containAction()) { caiAll[oi][i] = addSp.apply(ca[i]); caIsSp[oi][i] = true; }
        else { LiveExprNode in = wfInner(ca[i]); if (in != null) addSp.apply(in); }
      }
    }
    for (int oi = 0; oi < oss.length; oi++) {
      LiveExprNode[] ca = oss[oi].getCheckAction();
      for (int i = 0; i < ca.length; i++) {
        if (caIsSp[oi][i]) continue;
        LiveExprNode cn = ca[i];
        caiAll[oi][i] = apMap.computeIfAbsent(lnKey(cn), k0 -> {
          int kind = 0, ei = -1, stut = -1;
          LiveExprNode comp = cn, in = wfInner(cn);
          if (in != null) { ei = addSp.apply(in); kind = 1; comp = (LiveExprNode) rm(cn, "getBody", 1); }
          if (kind == 0) stut = nstut[0]++;
          apEn.add(ei); apKind.add(kind); apStut.add(stut);
          return gFn(lx(comp, leafFn), true, ap);
        });
      }
    }
    en.add(oss.length);
    for (int oi = 0; oi < oss.length; oi++) {
      OrderOfSolution os = oss[oi];
      TBGraph tb = os.getTableau();
      Object[] pr = (Object[]) rm(os, "getPromises");
      int nt = tb == null ? -1 : tb.size();
      en.add(nt); en.add(tb == null ? 0 : tb.getInitCnt()); en.add(pr.length);
      if (tb != null) {
        int ni = tb.getInitCnt();
        for (int t = 0; t < nt; t++) en.add(consIdx[oi][t]);
        for (int t = 0; t < nt; t++) {
          boolean u = t < ni && consIdx[oi][t] < 0 && tb.getNode(t).hasLink(tb.getNode(t));
          en.add(u ? 1 : 0);
        }
        for (int t = 0; t < nt; t++) {
          TBGraphNode n = tb.getNode(t);
          en.add(n.nextSize());
          for (int j = 0; j < n.nextSize(); j++) en.add(n.nextAt(j).getIndex());
        }
        for (int t = 0; t < nt; t++) for (Object p : pr) en.add((Boolean) rm(tb.getNode(t).getPar(), "isFulfilling", p) ? 1 : 0);
        List<List<Integer>> accSccs = tabAccSccs(tb, pr);
        en.add(accSccs.size());
        for (List<Integer> sc : accSccs) { en.add(sc.size()); en.addAll(sc); }
      }
      PossibleErrorModel[] pems = os.getPems();
      List<Pem> plist = new ArrayList<>(pems.length);
      for (PossibleErrorModel pm : pems) {
        Set<Integer> aes = new HashSet<>(), eas = new HashSet<>(), aea = new HashSet<>(), eaa = new HashSet<>();
        for (int v : (int[]) rf(pm, "AEState")) aes.add(csiAll[oi][v]);
        for (int v : (int[]) rf(pm, "AEAction")) (caIsSp[oi][v] ? aes : aea).add(caiAll[oi][v]);
        for (int v : (int[]) rf(pm, "EAAction")) (caIsSp[oi][v] ? eas : eaa).add(caiAll[oi][v]);
        plist.add(new Pem(sortedUnique(aes), sortedUnique(eas), sortedUnique(aea), sortedUnique(eaa), List.of()));
      }
      plist = collapsePems(plist);
      en.add(plist.size());
      for (Pem pm : plist) {
        for (List<Integer> s : List.of(pm.aes(), pm.eas(), pm.aea(), pm.eaa())) { en.add(s.size()); en.addAll(s); }
        en.add(pm.sf().size());
        for (long v : pm.sf()) { en.add((int) (v >>> 32)); en.add((int) v); }
      }
    }
    StringBuilder o = new StringBuilder();
    o.append("static int (*const tl_gsp[])(V *) = {").append(String.join(", ", sp)).append(sp.isEmpty() ? "NULL" : "").append("};\n");
    o.append("static int (*const tl_gap[])(V *, V *) = {").append(String.join(", ", ap)).append(ap.isEmpty() ? "NULL" : "").append("};\n");
    o.append("static const int tl_gap_en[] = {");
    for (int v : apEn) o.append(v).append(", ");
    o.append("-1};\nstatic const unsigned char tl_gap_kind[] = {");
    for (int v : apKind) o.append(v).append(", ");
    o.append("0};\nstatic const int tl_gap_stut[] = {");
    for (int v : apStut) o.append(v).append(", ");
    o.append("-1};\nstatic const int tl_gos[] = {");
    for (int v : en) o.append(v).append(", ");
    o.append("0};\nconst tl_glive tl_gl = {").append(sp.size()).append(", ").append(nci).append(", ").append(nc).append(", ")
     .append(ap.size()).append(", ").append(nstut[0]).append(", tl_gsp, tl_gap, tl_gap_en, tl_gap_kind, tl_gap_stut, tl_gos};\n");
    return o.toString();
  }

  long invSlotMask(SemanticNode n) {
    if (nslots <= 0 || nslots > 63 || !pure(n, new HashSet<>(), SIDE_EFFECTS)) return -1L;
    Set<Integer> rv = new HashSet<>();
    if (!readVars(n, new HashSet<>(), rv)) return -1L;
    long m = 0L;
    for (int v : rv) {
      int b = vbase[v], cnt = agg(v) ? vlay[v].n : 1;
      if (b + cnt > 63) return -1L;
      for (int j = 0; j < cnt; j++) m |= 1L << (b + j);
    }
    return m;
  }

  int invIncWork(SemanticNode n, long allMask, Set<OpDefNode> seen) {
    if (n instanceof LabelNode l) return invIncWork(l.getBody(), allMask, seen);
    if (n instanceof SubstInNode s) return isSimpleSubst(s, null) ? invIncWork(s.getBody(), allMask, seen) : 0;
    if (n instanceof OpApplNode a && a.getOperator() instanceof OpDefNode d) {
      ExprOrOpArgNode[] g = a.getArgs();
      int oc = BuiltInOPs.getOpCode(d.getName());
      if (oc == OPCODE_cl || oc == OPCODE_land) {
        int w = 0;
        for (ExprOrOpArgNode arg : g) w += invIncWork(arg, allMask, seen);
        return w;
      }
      if (oc == 0 && g.length == 0 && d.getKind() == UserDefinedOpKind && !isStd(d)) {
        if (tool.lookup(d, Context.Empty, false) instanceof OpDefNode dd && dd.getBody() != null && !dd.getInRecursive() && dd.getArity() == 0 && seen.add(dd)) {
          int w = invIncWork(dd.getBody(), allMask, seen);
          seen.remove(dd);
          return w;
        }
      }
      if (oc == OPCODE_bf) {
        ExprNode[] bs = a.getBdedQuantBounds();
        boolean cdom = bs != null && bs.length > 0;
        if (cdom) for (ExprNode b : bs) if (levelOfNode(b) != 0 || !stateFree(b, new HashSet<>())) { cdom = false; break; }
        if (cdom && pure(a, new HashSet<>(), SIDE_EFFECTS)) {
          long om = invSlotMask(a);
          int w = invIncWork(g[0], allMask, seen);
          if (om == 0L || (om > 0L && (om & allMask) != allMask)) w += Math.max(1, work(a, new HashSet<>(), 0));
          return w;
        }
      }
    }
    long m = invSlotMask(n);
    if (m == 0L || (m > 0L && (m & allMask) != allMask)) return Math.max(1, work(n, new HashSet<>(), 0));
    return 0;
  }

  String invIncBo(SemanticNode n, Ctx c, long allMask, Set<OpDefNode> seen) {
    if (n instanceof LabelNode l) return invIncBo(l.getBody(), c, allMask, seen);
    if (n instanceof SubstInNode s) return isSimpleSubst(s, c) ? invIncBo(s.getBody(), c, allMask, seen) : bo(n, c);
    if (n instanceof OpApplNode a && a.getOperator() instanceof OpDefNode d) {
      ExprOrOpArgNode[] g = a.getArgs();
      int oc = BuiltInOPs.getOpCode(d.getName());
      if (oc == OPCODE_cl || oc == OPCODE_land) {
        StringBuilder sb = new StringBuilder("(");
        for (int i = 0; i < g.length; i++) {
          if (i > 0) sb.append(" && ");
          sb.append(invIncBo(g[i], c, allMask, seen));
        }
        return sb.append(")").toString();
      }
      if (oc == 0 && g.length == 0 && d.getKind() == UserDefinedOpKind && !isStd(d)) {
        if (tool.lookup(d, Context.Empty, false) instanceof OpDefNode dd && dd.getBody() != null && !dd.getInRecursive() && dd.getArity() == 0 && seen.add(dd)) {
          String r = invIncBo(dd.getBody(), c, allMask, seen);
          seen.remove(dd);
          return r;
        }
      }
      if (oc == OPCODE_bf) {
        ExprNode[] bs = a.getBdedQuantBounds();
        boolean cdom = bs != null && bs.length > 0;
        if (cdom) for (ExprNode b : bs) if (levelOfNode(b) != 0 || !stateFree(b, new HashSet<>())) { cdom = false; break; }
        if (cdom && pure(a, new HashSet<>(), SIDE_EFFECTS)) {
          long om = invSlotMask(a);
          FormalParamNode[][] ps = a.getBdedQuantSymbolLists();
          boolean[] tup = a.isBdedQuantATuple();
          String r = nm("_q");
          StringBuilder o = new StringBuilder("({ int " + r + " = 1; ");
          Ctx[] cx = {c};
          tlcLoops(o, ps, bs, tup, cx, null, () -> "if (!(" + invIncBo(g[0], cx[0], allMask, seen) + ")) { " + r + " = 0; goto " + r + "_d; } ");
          o.append(r).append("_d: ; ").append(r).append("; })");
          if (om == 0L) return "((_d & (1ull << 63)) == 0 || " + o + ")";
          if (om > 0L && (om & allMask) != allMask) return "((_d & " + Long.toUnsignedString(om) + "ull) == 0 || " + o + ")";
          return o.toString();
        }
      }
    }
    long m = invSlotMask(n);
    if (m == 0L) return "((_d & (1ull << 63)) == 0 || (" + bo(n, c) + "))";
    if (m > 0L && (m & allMask) != allMask) return "((_d & " + Long.toUnsignedString(m) + "ull) == 0 || (" + bo(n, c) + "))";
    return bo(n, c);
  }

  void collectActOpNames(SemanticNode n, String curName, Map<String, Integer> actOps, Set<OpDefNode> seen) {
    if (n == null) return;
    n = unsub(n);
    if (n instanceof OpApplNode a && a.getOperator() instanceof OpDefNode d) {
      int oc = BuiltInOPs.getOpCode(d.getName());
      if (oc == OPCODE_dl || oc == OPCODE_lor) {
        for (ExprOrOpArgNode g : a.getArgs()) collectActOpNames(g, curName, actOps, seen);
        return;
      }
      if (oc == OPCODE_be) {
        collectActOpNames(a.getArgs()[0], curName, actOps, seen);
        return;
      }
      if (oc == 0 && d.getKind() == UserDefinedOpKind && !isStd(d)) {
        Object lo = tool.lookup(d, Context.Empty, false);
        OpDefNode dd = lo instanceof OpDefNode od ? od : d;
        if (dd.getBody() != null && seen.add(dd)) {
          collectActOpNames(dd.getBody(), d.getName().toString(), actOps, seen);
          seen.remove(dd);
          return;
        }
      }
    }
    if (curName != null && !actOps.containsKey(curName)) actOps.put(curName, actOps.size());
  }

}
