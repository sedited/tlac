import tla2sany.semantic.*;
import tlc2.output.EC;
import tlc2.output.MP;
import tlc2.tool.Action;
import tlc2.tool.BuiltInOPs;
import tlc2.tool.EvalControl;
import tlc2.tool.IContextEnumerator;
import tlc2.tool.StateVec;
import tlc2.tool.TLCState;
import tlc2.tool.ToolGlobals;
import tlc2.tool.impl.FastTool;
import tlc2.util.Context;
import tlc2.util.Vect;
import tlc2.value.impl.*;
import util.SimpleFilenameToStream;
import util.UniqueString;

import java.io.*;
import java.util.*;
import java.util.function.*;

abstract class TlacLive extends TlacAct {
  TlacLive(FastTool tool) throws Exception { super(tool); }
  record Leaf(ExprNode e, Context c) {}
  record Fair(boolean strong, Leaf act, Leaf sub) {}
  record Live(int kind, Leaf p, Leaf q, List<Leaf> init, String name) {}
  static final int EV = 0, LEADSTO = 1, EVALW = 2, ALW = 3, INFOFTEN = 4;
  final List<Fair> fairs = new ArrayList<>();
  final List<Live> lives = new ArrayList<>();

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

  boolean constBool(ExprNode e, Context c) {
    Object v = tool.eval(e, c, TLCState.Empty);
    if (!(v instanceof BoolValue b)) throw refuse("constant condition in a temporal formula is not a Boolean", e);
    return b.val;
  }

  void constDefPrints(StringBuilder pre) {
    Set<OpDefNode> seen = new HashSet<>();
    for (OpDefNode d : tool.getSpecProcessor().getRootModule().getOpDefs()) {
      if (d.getKind() != UserDefinedOpKind || d.getArity() != 0 || d.getBody() == null || d.getInRecursive() || isStd(d)) continue;
      if (d.getLevel() != 0 || !seen.add(d)) continue;
      if (pure(d.getBody(), new HashSet<>(), PRINT_OPS)) continue;
      if (!pure(d.getBody(), new HashSet<>(), NON_CONST) || !probeSafe(d.getBody(), new HashSet<>(), 0)) continue;
      if (!(tool.lookup(d, Context.Empty, false) instanceof tlc2.value.impl.Value)) continue;
      EvalRes r = evalConstCap(d.getBody());
      if (r.err() == null && r.printed() != null && !r.printed().isEmpty()) {
        for (int off = 0; off < r.printed().length(); off += MAX_CONST_STR)
          pre.append("  fputs(").append(cq(r.printed().substring(off, Math.min(r.printed().length(), off + MAX_CONST_STR)))).append(", stdout);\n");
      }
    }
  }

  void assumeCode(StringBuilder pre) {
    ExprNode[] as = tool.getAssumptions();
    boolean[] ax = tool.getAssumptionIsAxiom();
    for (int i = 0; i < as.length; i++) {
      if (ax[i]) continue;
      if (!pure(as[i], new HashSet<>(), NON_CONST)) throw refuse("assumption with non-constant operator", as[i]);
      PrintStream savedOut = util.ToolIO.out;
      ByteArrayOutputStream cap = new ByteArrayOutputStream();
      util.ToolIO.out = new PrintStream(cap);
      String m = null;
      try {
        if (!tool.isValid(as[i])) m = MP.getMessage(EC.TLC_ASSUMPTION_FALSE, as[i].toString());
      } catch (Throwable e) {
        m = MP.getMessage(EC.TLC_ASSUMPTION_EVALUATION_ERROR, new String[]{as[i].toString(), e.getMessage()});
      } finally {
        util.ToolIO.out.flush();
        util.ToolIO.out = savedOut;
      }
      String printed = cap.toString();
      for (int off = 0; off < printed.length(); off += MAX_CONST_STR)
        pre.append("  fputs(").append(cq(printed.substring(off, Math.min(printed.length(), off + MAX_CONST_STR)))).append(", stdout);\n");
      if (m != null) {
        pre.append("  tl_oskip = 1; tl_fail(10, \"%s\", ").append(cq(m)).append(");\n");
        break;
      }
    }
  }

  int opcode(ExprNode n) {
    return n instanceof OpApplNode a && a.getOperator() instanceof OpDefNode d ? BuiltInOPs.getOpCode(d.getName()) : -1;
  }

  Leaf unfold(ExprNode n, Context c) {
    for (;;) {
      if (n instanceof LabelNode l) { n = unlabel(l); continue; }
      if (n instanceof SubstInNode s) {
        Context c1 = c;
        for (Subst u : s.getSubsts()) c1 = c1.cons(u.getOp(), tool.getVal(u.getExpr(), c, false));
        n = s.getBody();
        c = c1;
        continue;
      }
      if (!(n instanceof OpApplNode a)) {
        if (n.getLevel() == 3) throw refuse("temporal expression kind " + n.getKind(), n);
        return new Leaf(n, c);
      }
      int oc = opcode(n);
      if (oc == OPCODE_nop) { n = (ExprNode) a.getArgs()[0]; continue; }
      if (oc != 0 || n.getLevel() < 3) return new Leaf(n, c);
      if (!(tool.lookup(a.getOperator(), c, false) instanceof OpDefNode d) || BuiltInOPs.getOpCode(d.getName()) != 0 || d.getKind() != UserDefinedOpKind)
        throw refuse("temporal operator " + a.getOperator().getName(), n);
      FormalParamNode[] fs = d.getParams();
      ExprOrOpArgNode[] g = a.getArgs();
      Context c1 = c;
      for (int i = 0; i < fs.length; i++) {
        if (fs[i].getArity() > 0 || levelOfNode(g[i]) > 0) throw refuse("temporal operator " + d.getName() + " applied to a non-constant argument", n);
        c1 = c1.cons(fs[i], tool.eval(g[i], c, TLCState.Empty));
      }
      n = d.getBody();
      c = c1;
    }
  }

  void each(OpApplNode a, Context c, java.util.function.Consumer<Context> f) {
    IContextEnumerator en = tool.contexts(a, c, TLCState.Empty, TLCState.Empty, EvalControl.Clear);
    for (Context k; (k = en.nextElement()) != null;) f.accept(k);
  }

  void fairness(ExprNode n0, Context c0) {
    Leaf u = unfold(n0, c0);
    ExprNode n = u.e();
    Context c = u.c();
    if (n.getLevel() == 0) {
      if (constBool(n, c)) return;
      throw refuse("fairness conjunct that is FALSE", n);
    }
    if (n.getLevel() < 3) throw refuse("fairness conjunct of level " + n.getLevel(), n);
    OpApplNode a = (OpApplNode) n;
    ExprOrOpArgNode[] g = a.getArgs();
    switch (opcode(n)) {
    case OPCODE_cl: case OPCODE_land: for (ExprOrOpArgNode x : g) fairness((ExprNode) x, c); return;
    case OPCODE_bf: each(a, c, k -> fairness((ExprNode) g[0], k)); return;
    case OPCODE_implies:
      if (levelOfNode(g[0]) > 0) throw refuse("fairness under a non-constant condition", n);
      if (constBool((ExprNode) g[0], c)) fairness((ExprNode) g[1], c);
      return;
    case OPCODE_dl: case OPCODE_lor: {
      ExprNode rest = null;
      for (ExprOrOpArgNode x : g) {
        if (levelOfNode(x) == 0) { if (constBool((ExprNode) x, c)) return; continue; }
        if (rest != null) throw refuse("disjunction of fairness conditions", n);
        rest = (ExprNode) x;
      }
      if (rest == null) throw refuse("fairness conjunct that is FALSE", n);
      fairness(rest, c);
      return;
    }
    case OPCODE_wf: case OPCODE_sf:
      fairs.add(new Fair(opcode(n) == OPCODE_sf, new Leaf((ExprNode) g[1], c), new Leaf((ExprNode) g[0], c)));
      return;
    default:
      throw refuse("fairness formula " + a.getOperator().getName(), n);
    }
  }

  Leaf state(ExprOrOpArgNode n, Context c) {
    Leaf u = unfold((ExprNode) n, c);
    return u.e().getLevel() <= 1 ? u : null;
  }

  void prop(ExprNode n0, Context c0, List<Leaf> init, String name, boolean top) {
    Leaf u = unfold(n0, c0);
    ExprNode n = u.e();
    Context c = u.c();
    if (n.getLevel() == 0) {
      if (constBool(n, c)) return;
      throw refuse("temporal property " + name + " is FALSE", n);
    }
    if (n.getLevel() < 3) throw refuse("conjunct of level " + n.getLevel() + " in temporal property " + name, n);
    OpApplNode a = (OpApplNode) n;
    ExprOrOpArgNode[] g = a.getArgs();
    switch (opcode(n)) {
    case OPCODE_cl: case OPCODE_land: for (ExprOrOpArgNode x : g) prop((ExprNode) x, c, init, name, top); return;
    case OPCODE_bf: each(a, c, k -> prop((ExprNode) g[0], k, init, name, top)); return;
    case OPCODE_implies: {
      if (levelOfNode(g[0]) == 0) throw refuse("constant premise in temporal property " + name, n);
      Leaf p = state(g[0], c);
      if (p == null || !top) throw refuse("implication in temporal property " + name, n);
      List<Leaf> i2 = new ArrayList<>(init);
      i2.add(p);
      prop((ExprNode) g[1], c, i2, name, true);
      return;
    }
    case OPCODE_diamond: {
      Leaf p = state(g[0], c);
      if (p != null) { addLive(new Live(EV, p, null, init, name)); return; }
      Leaf b = unfold((ExprNode) g[0], c);
      if (opcode(b.e()) == OPCODE_box && (p = state(((OpApplNode) b.e()).getArgs()[0], b.c())) != null) { addLive(new Live(EVALW, p, null, init, name)); return; }
      throw refuse("<> over a formula that is neither a state predicate nor []P in temporal property " + name, n);
    }
    case OPCODE_leadto: {
      Leaf p = state(g[0], c), q = state(g[1], c);
      if (p == null || q == null) throw refuse("~> between temporal formulas in temporal property " + name, n);
      addLive(new Live(LEADSTO, p, q, init, name));
      return;
    }
    case OPCODE_box: {
      Leaf p = state(g[0], c);
      if (p != null) { addLive(new Live(ALW, p, null, init, name)); return; }
      Leaf b = unfold((ExprNode) g[0], c);
      ExprOrOpArgNode[] h = b.e() instanceof OpApplNode ba ? ba.getArgs() : null;
      int bo = opcode(b.e());
      if (bo == OPCODE_diamond) {
        if ((p = state(h[0], b.c())) == null) throw refuse("[]<> over a formula that is not a state predicate in temporal property " + name, n);
        addLive(new Live(INFOFTEN, p, null, init, name));
        return;
      }
      if (bo == OPCODE_leadto) { prop(b.e(), b.c(), init, name, false); return; }
      if (bo == OPCODE_implies && (p = state(h[0], b.c())) != null) {
        Leaf d = unfold((ExprNode) h[1], b.c()), q;
        if (opcode(d.e()) == OPCODE_diamond && (q = state(((OpApplNode) d.e()).getArgs()[0], d.c())) != null) { addLive(new Live(LEADSTO, p, q, init, name)); return; }
      }
      throw refuse("[] over a formula other than a state predicate, <>P, P ~> Q or P => <>Q in temporal property " + name, n);
    }
    default:
      throw refuse("temporal operator " + a.getOperator().getName() + " in temporal property " + name, n);
    }
  }

  void addLive(Live l) {
    for (Leaf x : l.init()) {
      if (levelOfNode(x.e()) == 0) throw refuse("constant predicate in temporal property " + l.name(), x.e());
      if (specHasLazyFcn && hasLazyLet(x.e(), new HashSet<>(), 0)) throw refuse("lazy-function LET domain in fast-path liveness", x.e());
    }
    if (levelOfNode(l.p().e()) == 0 || (l.q() != null && levelOfNode(l.q().e()) == 0)) throw refuse("constant predicate in temporal property " + l.name(), l.p().e());
    if (specHasLazyFcn && (hasLazyLet(l.p().e(), new HashSet<>(), 0) || (l.q() != null && hasLazyLet(l.q().e(), new HashSet<>(), 0))))
      throw refuse("lazy-function LET domain in fast-path liveness", l.p().e());
    lives.add(l);
  }

  String statePred(Leaf l) {
    String f = "lp" + (nk++);
    Ctx x = ctxOf(l.c(), l.e(), false);
    protos.append("static int ").append(f).append("(V *s0);\n");
    String b = bc(l.e(), x, mpFmt(false, EC.TLC_LIVE_STATE_PREDICATE_NON_BOOL));
    bodies.append("static int ").append(f).append("(V *s0) {\n  V *s1 = NULL; (void)s1;\n  return ").append(b).append(";\n}\n");
    return f;
  }

  String liveB() {
    StringBuilder o = new StringBuilder();
    List<String> fe = new ArrayList<>(), fs = new ArrayList<>(), st = new ArrayList<>();
    for (Fair f : fairs) {
      EnvPair ep = envPairOf(f.act().c(), f.act().e());
      String en = "fe" + (nk++), sp = "fs" + (nk++);
      StringBuilder b = new StringBuilder();
      EnScope enScope = new EnScope();
      Env brSub = Env.branch(ep.subst());
      act(f.act().e(), new Ctx(ep.env(), false, false, null, new ArrayList<>(), 0L, 0L, 0, false, Map.of(), Map.of(), brSub, enScope), (oo, y) -> {
        Ctx s0 = new Ctx(ep.env(), false, false, null, y.live, -1L, 0L, 0, false, Map.of(), Map.of(), brSub, enScope);
        oo.append("if (!(").append(unchangedBo(f.sub().e(), s0, 0)).append(")) tl_en_flag = 1;\n");
      }, b);
      int ne = enScope.slots.size();
      String s1decl = ne == 0 ? "V s1b[2 * NS]; V *s1 = s1b; tl_unassigned(s1, NS);" : "V s1b[2 * NS + " + ne + "]; V *s1 = s1b; tl_unassigned(s1, NS); for (int _j = 0; _j < " + ne + "; _j++) s1[2 * NS + _j] = VNONE;";
      protos.append("static int ").append(en).append("(V *s0);\nstatic int ").append(sp).append("(V *s0, V *s1);\n");
      bodies.append("static int ").append(en).append("(V *s0) {\n  ").append(s1decl).append("\n  int saved = tl_en_flag; tl_en_flag = 0;\n").append(b).append("  int r = tl_en_flag; tl_en_flag = saved; return r;\n}\n");
      Ctx x = new Ctx(ep.env(), false, false, null, new ArrayList<>(), -1L, 0L, 0, false, Map.of(), Map.of(), ep.subst(), null);
      String chg = "!(" + unchangedBo(f.sub().e(), x, 0) + ")", ab = bc(f.act().e(), x, mpFmt(false, EC.TLC_LIVE_ENCOUNTERED_NONBOOL_PREDICATE));
      bodies.append("static int ").append(sp).append("(V *s0, V *s1) {\n  return ").append(chg).append(" && ").append(ab).append(";\n}\n");
      fe.add(en);
      fs.add(sp);
      st.add(f.strong() ? "1" : "0");
    }
    o.append("static int (*const tl_fen[])(V *) = {").append(String.join(", ", fe)).append(fe.isEmpty() ? "NULL" : "").append("};\n");
    o.append("static int (*const tl_fstep[])(V *, V *) = {").append(String.join(", ", fs)).append(fs.isEmpty() ? "NULL" : "").append("};\n");
    o.append("static const unsigned char tl_fstrong[] = {").append(String.join(", ", st)).append(st.isEmpty() ? "0" : "").append("};\n");
    o.append("static const tl_live tl_lives[] = {");
    for (Live l : lives) {
      String p = statePred(l.p()), q = l.q() == null ? "NULL" : statePred(l.q()), in = "NULL";
      if (!l.init().isEmpty()) {
        in = "li" + (nk++);
        StringBuilder b = new StringBuilder();
        for (Leaf i : l.init()) b.append(b.length() > 0 ? " && " : "").append(statePred(i)).append("(s0)");
        bodies.append("static int ").append(in).append("(V *s0) {\n  return ").append(b).append(";\n}\n");
      }
      o.append("{").append(l.kind()).append(", ").append(p).append(", ").append(q).append(", ").append(in).append("}, ");
    }
    o.append(lives.isEmpty() ? "{0, NULL, NULL, NULL}" : "").append("};\n");
    return o.toString();
  }

  boolean symTables;
  tlc2.tool.liveness.OrderOfSolution[] gOss;


  String lx(tlc2.tool.liveness.LiveExprNode ln) {
    String k = ln.getClass().getSimpleName();
    switch (k) {
    case "LNBool": return (Boolean) rf(ln, "b") ? "1" : "0";
    case "LNNeg": return "!(" + lx((tlc2.tool.liveness.LiveExprNode) rm(ln, "getBody")) + ")";
    case "LNConj": case "LNDisj": {
      int n = (Integer) rm(ln, "getCount");
      if (n == 0) return k.equals("LNConj") ? "1" : "0";
      StringBuilder b = new StringBuilder("(");
      for (int i = 0; i < n; i++) b.append(i > 0 ? (k.equals("LNConj") ? " && " : " || ") : "").append(lx((tlc2.tool.liveness.LiveExprNode) rm(ln, "getBody", i)));
      return b.append(")").toString();
    }
    case "LNStateAST": return statePred(new Leaf((ExprNode) rf(ln, "body"), (Context) rf(ln, "con"))) + "(s0)";
    case "LNStateEnabled": {
      ExprNode pred = (ExprNode) rf(ln, "pred"), sub = (ExprNode) rf(ln, "subscript");
      if ((Boolean) rf(ln, "isBox") && sub != null) return "1";
      EnvPair ep = envPairOf((Context) rf(ln, "con"), pred);
      String en = "ge" + (nk++);
      StringBuilder b = new StringBuilder();
      EnScope enScope = new EnScope();
      Env brSub = Env.branch(ep.subst());
      act(pred, new Ctx(ep.env(), false, false, null, new ArrayList<>(), 0L, 0L, 0, false, Map.of(), Map.of(), brSub, enScope), (oo, y) -> {
        if (sub == null) { oo.append("tl_en_flag = 1;\n"); return; }
        Ctx s0 = new Ctx(ep.env(), false, false, null, y.live, -1L, 0L, 0, false, Map.of(), Map.of(), brSub, enScope);
        oo.append("if (!(").append(unchangedBo(sub, s0, 0)).append(")) tl_en_flag = 1;\n");
      }, b);
      int ne = enScope.slots.size();
      String s1decl = ne == 0 ? "V s1b[2 * NS]; V *s1 = s1b; tl_unassigned(s1, NS);" : "V s1b[2 * NS + " + ne + "]; V *s1 = s1b; tl_unassigned(s1, NS); for (int _j = 0; _j < " + ne + "; _j++) s1[2 * NS + _j] = VNONE;";
      protos.append("static int ").append(en).append("(V *s0);\n");
      bodies.append("static int ").append(en).append("(V *s0) {\n  ").append(s1decl).append("\n  int saved = tl_en_flag; tl_en_flag = 0;\n").append(b).append("  int r = tl_en_flag; tl_en_flag = saved; return r;\n}\n");
      return en + "(s0)";
    }
    case "LNAction": {
      ExprNode body = (ExprNode) rf(ln, "body"), sub = (ExprNode) rf(ln, "subscript");
      Ctx x = ctxOf((Context) rf(ln, "con"), body, false);
      String f = "gx" + (nk++), r = bc(body, x, mpFmt(false, EC.TLC_LIVE_ENCOUNTERED_NONBOOL_PREDICATE));
      if (sub != null) {
        String chg = "!(" + unchangedBo(sub, x, 0) + ")";
        r = (Boolean) rf(ln, "isBox") ? "!" + chg + " || " + r : chg + " && " + r;
      }
      protos.append("static int ").append(f).append("(V *s0, V *s1);\n");
      bodies.append("static int ").append(f).append("(V *s0, V *s1) {\n  return ").append(r).append(";\n}\n");
      return f + "(s0, s1)";
    }
    default: throw new Refuse("liveness formula node " + k);
    }
  }

  String gFn(String b, boolean action, List<String> to) {
    String f = (action ? "ga" : "gs") + (nk++);
    if (action) bodies.append("static int ").append(f).append("(V *s0, V *s1) {\n  return ").append(b).append(";\n}\n");
    else bodies.append("static int ").append(f).append("(V *s0) {\n  V *s1 = NULL; (void)s1;\n  return ").append(b).append(";\n}\n");
    protos.append(action ? "static int " + f + "(V *s0, V *s1);\n" : "static int " + f + "(V *s0);\n");
    to.add(f);
    return f;
  }

  String gLive(tlc2.tool.liveness.OrderOfSolution[] oss) {
    List<String> sp = new ArrayList<>(), ap = new ArrayList<>();
    List<Integer> en = new ArrayList<>();
    en.add(oss.length);
    for (tlc2.tool.liveness.OrderOfSolution os : oss) {
      tlc2.tool.liveness.LiveExprNode[] cs = os.getCheckState(), ca = os.getCheckAction();
      int[] csi = new int[cs.length], cai = new int[ca.length];
      for (int i = 0; i < cs.length; i++) { gFn(lx(cs[i]), false, sp); csi[i] = sp.size() - 1; }
      for (int i = 0; i < ca.length; i++) { gFn(lx(ca[i]), true, ap); cai[i] = ap.size() - 1; }
      tlc2.tool.liveness.TBGraph tb = os.getTableau();
      Object[] pr = (Object[]) rm(os, "getPromises");
      int nt = tb == null ? 0 : tb.size();
      en.add(tb == null ? -1 : nt);
      en.add(tb == null ? 0 : tb.getInitCnt());
      en.add(pr.length);
      en.add(cs.length);
      for (int v : csi) en.add(v);
      en.add(ca.length);
      for (int v : cai) en.add(v);
      for (int t = 0; t < nt; t++) {
        tlc2.tool.liveness.LiveExprNode[] ps = (tlc2.tool.liveness.LiveExprNode[]) rf(tb.getNode(t), "statePreds");
        if (ps.length == 0) { en.add(-1); continue; }
        StringBuilder b = new StringBuilder();
        for (tlc2.tool.liveness.LiveExprNode q : ps) b.append(b.length() > 0 ? " && " : "").append(lx(q));
        gFn(b.toString(), false, sp);
        en.add(sp.size() - 1);
      }
      for (int t = 0; t < nt; t++) {
        tlc2.tool.liveness.TBGraphNode n = tb.getNode(t);
        en.add(n.nextSize());
        for (int j = 0; j < n.nextSize(); j++) en.add(n.nextAt(j).getIndex());
      }
      for (int t = 0; t < nt; t++) for (Object p : pr) en.add((Boolean) rm(tb.getNode(t).getPar(), "isFulfilling", p) ? 1 : 0);
      tlc2.tool.liveness.PossibleErrorModel[] pems = os.getPems();
      en.add(pems.length);
      for (tlc2.tool.liveness.PossibleErrorModel pm : pems) {
        for (String f : new String[] {"AEState", "AEAction", "EAAction"}) {
          int[] a = (int[]) rf(pm, f);
          en.add(a.length);
          for (int v : a) en.add(f.equals("AEState") ? csi[v] : cai[v]);
        }
      }
    }
    StringBuilder o = new StringBuilder();
    o.append("static int (*const tl_gsp[])(V *) = {").append(String.join(", ", sp)).append(sp.isEmpty() ? "NULL" : "").append("};\n");
    o.append("static int (*const tl_gap[])(V *, V *) = {").append(String.join(", ", ap)).append(ap.isEmpty() ? "NULL" : "").append("};\n");
    o.append("static const int tl_gos[] = {");
    for (int v : en) o.append(v).append(", ");
    o.append("0};\nstatic const tl_glive tl_gl = {").append(sp.size()).append(", ").append(ap.size()).append(", tl_gsp, tl_gap, tl_gos};\n");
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
        String sv = boolCtx;
        try {
          for (int i = 0; i < g.length; i++) {
            if (i > 0) sb.append(" && ");
            boolCtx = i == 0 ? NB_AND_P : NB_AND_Q;
            sb.append(invIncBo(g[i], c, allMask, seen));
          }
        } finally {
          boolCtx = sv;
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
          tlcLoops(o, ps, bs, tup, cx, null, () -> {
            String sv = boolCtx;
            boolCtx = nbAt(a);
            try {
              return "if (!(" + invIncBo(g[0], cx[0], allMask, seen) + ")) { " + r + " = 0; goto " + r + "_d; } ";
            } finally {
              boolCtx = sv;
            }
          });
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
