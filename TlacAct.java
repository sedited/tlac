import tla2sany.semantic.*;
import tlc2.tool.BuiltInOPs;
import tlc2.tool.TLCState;
import tlc2.tool.impl.FastTool;
import tlc2.util.Context;
import tlc2.value.impl.*;
import util.UniqueString;

import java.util.*;

abstract class TlacAct extends TlacExpr {
  TlacAct(FastTool tool) throws Exception { super(tool); }
  final Map<OpDefNode, BRecAct> topRecActs = new HashMap<>();
  final Map<OpDefNode, Env> topRecActSubst = new HashMap<>();
  final Map<String, String> liftedK = new HashMap<>();
  final Map<Integer, String> actIdSyms = new LinkedHashMap<>();
  int nNextAct = 0;
  static final class TailRecK implements K {
    public void emit(StringBuilder o, Ctx x) { o.append("_kf(s0, s1, _kc);\n"); }
    public boolean isSimple() { return true; }
  }
  static final K TAIL_REC_K = new TailRecK();

  K lift(K k, Ctx x) { return lift(k, x, -1L); }

  K lift(K k, Ctx x, long branchMay) {
    if (k.isSimple()) return k;
    boolean inRa = recActDepth > 0;
    long kmay = vars.length > 63 || x.mayAssign == -1L || branchMay == -1L ? -1L : (x.mayAssign | branchMay);
    Ctx lx = new Ctx(x.env, x.primed, x.init, x.at, x.live, kmay, x.mustAssign, ++fnScope, x.s0Known, Map.of(), Map.of(), x.subst, x.en);
    StringBuilder b = new StringBuilder();
    int svFresh = fresh;
    fresh = maxLiveSuffix(x.live);
    try {
      k.emit(b, lx);
    } finally {
      fresh = svFresh;
    }
    List<String> captured = new ArrayList<>();
    for (String v : x.live) {
      String pn = liveArgExpr(v);
      if (mentions(b, pn)) captured.add(v);
    }
    StringBuilder params = new StringBuilder("V *s0, V *s1");
    if (inRa) params.append(", void (*_kf)(V *, V *, void *), void *_kc");
    for (String v : captured) params.append(", ").append(liveParamDecl(v));
    String key = params + "\0" + b;
    boolean hasSelf = b.indexOf("__SELF_") >= 0;
    String f = hasSelf ? null : liftedK.get(key);
    if (f == null) {
      f = canonId(usedUnitNames, "k_", "k:" + key);
      if (!hasSelf) liftedK.put(key, f);
      String sig = "void " + f + "(" + params + ")";
      String def = sig + " {\n" + b + "}\n";
      addUnit(new CodeUnit(f, f, UnitKind.OP, sig, def));
    }
    final String fn = f;
    final List<String> cap = captured;
    return simpleK((o, y) -> {
      o.append(fn).append("(s0, s1");
      if (inRa) o.append(", _kf, _kc");
      for (String v : cap) o.append(", ").append(liveArgExpr(v));
      o.append(");\n");
    });
  }

  long mayWriteUnchanged(ExprOrOpArgNode e, Ctx x, int depth) {
    if (vars.length > 63 || e == null || depth > 32) return -1L;
    if (e instanceof LabelNode l) return mayWriteUnchanged(unlabel(l), x, depth + 1);
    if (e instanceof SubstInNode s) return mayWriteUnchanged(s.getBody(), pushSubst(s, x), depth + 1);
    if (e instanceof OpApplNode a) {
      SymbolNode op = a.getOperator();
      if (op instanceof OpDeclNode d && d.getKind() == VariableDeclKind) {
        if (enSlotExpr(d, x) != null) return 0L;
        Bind sb = lookupSubst(d, x);
        if (sb instanceof BSubst bs) return mayWriteUnchanged(bs.e(), x.withSubst(bs.env(), bs.subst()), depth + 1);
        Integer vi = varIndex.get(d);
        return vi == null ? -1L : (1L << vi);
      }
      if (op instanceof OpDefNode d) {
        int oc = BuiltInOPs.getOpCode(d.getName());
        if (oc == OPCODE_tup) {
          long m = 0L;
          for (ExprOrOpArgNode arg : a.getArgs()) {
            m |= mayWriteUnchanged(arg, x, depth + 1);
            if (m == -1L) return -1L;
          }
          return m;
        }
        if (oc == 0 && a.getArgs().length == 0 && !isStd(d) && x.env.get(d) == null) {
          Object look = tool.lookup(d, Context.Empty, false);
          OpDefNode dd = look instanceof OpDefNode od ? od : d;
          if (dd.getKind() == UserDefinedOpKind && dd.getBody() != null)
            return mayWriteUnchanged(dd.getBody(), x.env(new Env(null)), depth + 1);
        }
      }
      if (op instanceof FormalParamNode fp && a.getArgs().length == 0 && x.env.get(fp) instanceof BExpr be)
        return mayWriteUnchanged(be.e(), x.withSubst(be.env(), be.subst()), depth + 1);
    }
    return 0L;
  }

  long mayWriteInline(OpDefNode d, Env base, Env baseSubst, ExprOrOpArgNode[] g, Ctx x, int depth) {
    if (d == null || d.getBody() == null || d.getInRecursive() || depth > 40) return -1L;
    FormalParamNode[] ps = d.getParams();
    if (ps.length != g.length) return -1L;
    Env e = new Env(base);
    for (int i = 0; i < ps.length; i++) {
      if (ps[i].getArity() > 0) e.m.put(ps[i], new BOpArg(g[i], x.env, x.subst));
      else e.m.put(ps[i], new BExpr(g[i], x.env, x.subst, null));
    }
    return mayWriteVars(d.getBody(), x.withSubst(e, baseSubst), depth + 1);
  }

  long mayWriteVars(SemanticNode n, Ctx x, int depth) {
    if (vars.length > 63 || n == null || depth > 40) return -1L;
    if (n.getKind() == LabelKind) return mayWriteVars(((LabelNode) n).getBody(), x, depth + 1);
    if (n.getKind() == SubstInKind) {
      SubstInNode s = (SubstInNode) n;
      return mayWriteVars(s.getBody(), pushSubst(s, x), depth + 1);
    }
    if (n.getKind() == LetInKind) {
      LetInNode l = (LetInNode) n;
      Ctx c = x;
      for (OpDefNode d : l.getLets()) {
        Env e = c.env.with(d, null);
        if (d.getInRecursive() || d.getArity() > 0 || actRef(l.getBody(), d))
          e.m.put(d, new BLetFn(d, e, c.subst));
        else if (d.getBody() != null)
          e.m.put(d, new BLet(d, e, c.subst, null));
        c = c.env(e);
      }
      return mayWriteVars(l.getBody(), c, depth + 1);
    }
    if (n.getKind() != OpApplKind) return 0L;
    OpApplNode a = (OpApplNode) n;
    SymbolNode op = a.getOperator();
    ExprOrOpArgNode[] g = a.getArgs();
    if (op instanceof FormalParamNode fp) {
      Bind b = x.env.get(fp);
      if (g.length == 0 && b instanceof BExpr e) return mayWriteVars(e.e(), x.withSubst(e.env(), e.subst()), depth + 1);
      if (b instanceof BOpArg) return -1L;
      return 0L;
    }
    if (op instanceof OpDeclNode cd) {
      Bind sb = lookupSubst(cd, x);
      if (sb != null) {
        if (g.length == 0 && sb instanceof BSubst bs) return mayWriteVars(bs.e(), x.withSubst(bs.env(), bs.subst()), depth + 1);
        if (sb instanceof BSubstOpDef bsd && !bsd.def().getInRecursive() && bsd.def().getArity() == g.length)
          return mayWriteInline(bsd.def(), bsd.env(), bsd.subst(), g, x, depth + 1);
        if (sb instanceof BSubstOp) return -1L;
        return 0L;
      }
      if (cd.getKind() == ConstantDeclKind && g.length > 0 && tool.lookup(cd, Context.Empty, false) instanceof OpDefNode od
          && od.getArity() == g.length && od.getKind() == UserDefinedOpKind && !od.getInRecursive()
          && Math.max(levelOf(od), levelOfNode(a)) >= (x.init ? 1 : 2))
        return mayWriteInline(od, new Env(null), x.subst, g, x, depth + 1);
      return 0L;
    }
    if (op instanceof ThmOrAssumpDefNode td && g.length == 0) {
      ExprNode tb = thmBody(td);
      if (tb != null) return mayWriteVars(tb, x.withSubst(new Env(null), x.subst), depth + 1);
    }
    if (!(op instanceof OpDefNode d)) return 0L;
    int oc = BuiltInOPs.getOpCode(d.getName());
    if (oc == 0) {
      Bind lb = x.env.get(d);
      if (lb instanceof BRecAct) return -1L;
      if (lb instanceof BLetFn lf && (!lf.def().getInRecursive() || Math.max(levelOf(lf.def()), levelOfNode(a)) >= (x.init ? 1 : 2))) {
        if (lf.def().getInRecursive()) return -1L;
        return mayWriteInline(lf.def(), lf.env(), lf.subst(), g, x, depth + 1);
      }
      if (lb instanceof BSubstOpDef bsd && bsd.def().getArity() == g.length
          && (!bsd.def().getInRecursive() || Math.max(levelOf(bsd.def()), levelOfNode(a)) >= (x.init ? 1 : 2))) {
        if (bsd.def().getInRecursive()) return -1L;
        return mayWriteInline(bsd.def(), bsd.env(), bsd.subst(), g, x, depth + 1);
      }
      if (lb != null || isStd(d)) return 0L;
      Object look = tool.lookup(d, Context.Empty, false);
      OpDefNode dd = look instanceof OpDefNode od ? od : d;
      if ((Math.max(levelOf(dd), levelOfNode(a)) >= (x.init ? 1 : 2) || look instanceof OpDefNode && !dd.getInRecursive())
          && dd.getKind() == UserDefinedOpKind) {
        if (dd.getInRecursive()) return -1L;
        return mayWriteInline(dd, new Env(null), x.subst, g, x, depth + 1);
      }
      return 0L;
    }
    switch (oc) {
    case OPCODE_cl: case OPCODE_land: case OPCODE_dl: case OPCODE_lor: {
      long m = 0L;
      for (ExprOrOpArgNode b : g) {
        m |= mayWriteVars(b, x, depth + 1);
        if (m == -1L) return -1L;
      }
      return m;
    }
    case OPCODE_be: {
      Env be = x.env;
      for (FormalParamNode[] grp : a.getBdedQuantSymbolLists())
        for (FormalParamNode p : grp) be = be.with(p, bv("_mw"));
      return mayWriteVars(g[0], x.env(be), depth + 1);
    }
    case OPCODE_ite:
      return mayWriteVars(g[1], x, depth + 1) | mayWriteVars(g[2], x, depth + 1);
    case OPCODE_case: {
      long m = 0L;
      for (ExprOrOpArgNode p : g) {
        m |= mayWriteVars(((OpApplNode) p).getArgs()[1], x, depth + 1);
        if (m == -1L) return -1L;
      }
      return m;
    }
    case OPCODE_implies:
      return mayWriteVars(g[1], x, depth + 1);
    case OPCODE_eq: case OPCODE_in: {
      OpDeclNode v = assignTarget(g[0], x, 0);
      if (v == null) return 0L;
      if (enSlotExpr(v, x) != null) return 0L;
      Integer vi = varIndex.get(v);
      return vi == null ? -1L : (1L << vi);
    }
    case OPCODE_unchanged:
      return mayWriteUnchanged(g[0], x, depth + 1);
    case OPCODE_sa:
      return mayWriteVars(g[0], x, depth + 1) | mayWriteUnchanged(g[1], x, depth + 1);
    case OPCODE_nop: case OPCODE_aa:
      return mayWriteVars(g[0], x, depth + 1);
    case OPCODE_fa: {
      if (x.init) return 0L;
      ExprOrOpArgNode fn0 = g[0] instanceof LabelNode ln ? unlabel(ln) : g[0];
      if (fn0 instanceof OpApplNode fa0 && fa0.getOperator() instanceof OpDefNode fd0) {
        int foc = BuiltInOPs.getOpCode(fd0.getName());
        if (foc == OPCODE_fc || foc == OPCODE_nrfs)
          return levelOfNode(fa0.getArgs()[0]) >= 2 ? -1L : 0L;
        if (foc == 0 && fa0.getArgs().length == 0 && fd0.getKind() == UserDefinedOpKind && !isStd(fd0)) {
          Bind lb = x.env.get(fd0);
          OpApplNode bfa = null;
          if (lb instanceof BLet bl && bl.env() != null && bl.def().getBody() instanceof OpApplNode b0) bfa = b0;
          else if (lb == null) {
            Object lo = tool.lookup(fd0, Context.Empty, false);
            OpDefNode dd = lo instanceof OpDefNode od ? od : fd0;
            if (dd.getBody() instanceof OpApplNode b0) bfa = b0;
          }
          if (bfa != null && bfa.getOperator() instanceof OpDefNode bfd) {
            int bfoc = BuiltInOPs.getOpCode(bfd.getName());
            if ((bfoc == OPCODE_fc || bfoc == OPCODE_nrfs) && levelOfNode(bfa.getArgs()[0]) >= 2) return -1L;
          }
        }
      }
      return 0L;
    }
    default:
      return 0L;
    }
  }

  static boolean envBlocksSplit(Env e, Env subst) {
    IdentityHashMap<Env, Boolean> seen = new IdentityHashMap<>();
    ArrayDeque<Env> q = new ArrayDeque<>();
    if (e != null && seen.put(e, Boolean.TRUE) == null) q.add(e);
    if (subst != null && seen.put(subst, Boolean.TRUE) == null) q.add(subst);
    while (!q.isEmpty()) {
      Env c = q.poll();
      if (c.up != null && seen.put(c.up, Boolean.TRUE) == null) q.add(c.up);
      for (Bind b : c.m.values()) {
        if (b instanceof BLoc) return true;
        if (b instanceof BLet bl) {
          if (bl.memo() != null && bl.th() == null) return true;
          if (bl.env() != null && seen.put(bl.env(), Boolean.TRUE) == null) q.add(bl.env());
          if (bl.subst() != null && seen.put(bl.subst(), Boolean.TRUE) == null) q.add(bl.subst());
        } else if (b instanceof BExpr be) {
          if (be.memo() != null) return true;
          if (be.env() != null && seen.put(be.env(), Boolean.TRUE) == null) q.add(be.env());
          if (be.subst() != null && seen.put(be.subst(), Boolean.TRUE) == null) q.add(be.subst());
        } else if (b instanceof BOpArg ba) {
          if (ba.env() != null && seen.put(ba.env(), Boolean.TRUE) == null) q.add(ba.env());
          if (ba.subst() != null && seen.put(ba.subst(), Boolean.TRUE) == null) q.add(ba.subst());
        } else if (b instanceof BLetFn bf) {
          if (bf.env() != null && seen.put(bf.env(), Boolean.TRUE) == null) q.add(bf.env());
          if (bf.subst() != null && seen.put(bf.subst(), Boolean.TRUE) == null) q.add(bf.subst());
        } else if (b instanceof BSubst bs) {
          if (bs.env() != null && seen.put(bs.env(), Boolean.TRUE) == null) q.add(bs.env());
          if (bs.subst() != null && seen.put(bs.subst(), Boolean.TRUE) == null) q.add(bs.subst());
        } else if (b instanceof BSubstOp bso) {
          if (bso.env() != null && seen.put(bso.env(), Boolean.TRUE) == null) q.add(bso.env());
          if (bso.subst() != null && seen.put(bso.subst(), Boolean.TRUE) == null) q.add(bso.subst());
        } else if (b instanceof BSubstOpDef bsd) {
          if (bsd.env() != null && seen.put(bsd.env(), Boolean.TRUE) == null) q.add(bsd.env());
          if (bsd.subst() != null && seen.put(bsd.subst(), Boolean.TRUE) == null) q.add(bsd.subst());
        } else if (b instanceof BSetPred bsp) {
          if (bsp.env() != null && seen.put(bsp.env(), Boolean.TRUE) == null) q.add(bsp.env());
          if (bsp.subst() != null && seen.put(bsp.subst(), Boolean.TRUE) == null) q.add(bsp.subst());
        } else if (b instanceof BFcnLambda bfl) {
          if (bfl.env() != null && seen.put(bfl.env(), Boolean.TRUE) == null) q.add(bfl.env());
          if (bfl.subst() != null && seen.put(bfl.subst(), Boolean.TRUE) == null) q.add(bfl.subst());
        } else if (b instanceof BVal bv) {
          if (bv.domEnv() != null && seen.put(bv.domEnv(), Boolean.TRUE) == null) q.add(bv.domEnv());
          if (bv.setEnv() != null && seen.put(bv.setEnv(), Boolean.TRUE) == null) q.add(bv.setEnv());
        }
      }
    }
    return false;
  }

  boolean isBigActNode(SemanticNode n, Ctx x, int[] budget, int depth) {
    if (budget[0] <= 0) return true;
    if (n == null || depth > 16) return false;
    budget[0]--;
    if (n instanceof LabelNode l) return isBigActNode(l.getBody(), x, budget, depth + 1);
    if (n instanceof SubstInNode s) return isBigActNode(s.getBody(), pushSubst(s, x), budget, depth + 1);
    if (n instanceof LetInNode l) {
      for (OpDefNode d : l.getLets()) if (isBigActNode(d.getBody(), x, budget, depth + 1)) return true;
      return isBigActNode(l.getBody(), x, budget, depth + 1);
    }
    if (!(n instanceof OpApplNode a)) return false;
    if (a.getOperator() instanceof OpDefNode d && BuiltInOPs.getOpCode(d.getName()) == 0 && !isStd(d) && x.env.get(d) == null) {
      Object look = tool.lookup(d, Context.Empty, false);
      OpDefNode dd = look instanceof OpDefNode od ? od : d;
      if (dd.getKind() == UserDefinedOpKind && !dd.getInRecursive() && dd.getBody() != null && depth < 6)
        if (isBigActNode(dd.getBody(), x, budget, depth + 1)) return true;
    }
    for (ExprOrOpArgNode g : a.getArgs()) if (isBigActNode(g, x, budget, depth + 1)) return true;
    return budget[0] <= 0;
  }

  static boolean isSameFormalParam(ExprOrOpArgNode arg, FormalParamNode fp) {
    SemanticNode s = arg;
    while (s instanceof LabelNode l) s = l.getBody();
    while (s instanceof OpApplNode a && a.getOperator() instanceof OpDefNode d && BuiltInOPs.getOpCode(d.getName()) == OPCODE_nop) s = a.getArgs()[0];
    if (s instanceof OpArgNode oa) return oa.getOp() == fp;
    return s instanceof OpApplNode a && a.getArgs().length == 0 && a.getOperator() == fp;
  }

  void emitRecActCall(String fn, List<String> capLive, int[] valIdx, ExprOrOpArgNode[] g, Ctx x, K k, StringBuilder o, String siteAfter) {
    String[] vs = new String[valIdx.length];
    o.append("{\n");
    Ctx cx = x;
    for (int i = 0; i < valIdx.length; i++) {
      vs[i] = nm("_rv");
      o.append("V ").append(vs[i]).append(" = ").append(ev(g[valIdx[i]], cx)).append(";\n");
      cx = cx.live(vs[i]);
    }
    String kfName, kcExpr;
    if (k instanceof TailRecK) {
      kfName = "_kf";
      kcExpr = "_kc";
    } else {
      boolean inRa = recActDepth > 0;
      List<String> lv = new ArrayList<>(x.live);
      boolean needStruct = inRa || !lv.isEmpty();
      StringBuilder sf = new StringBuilder();
      if (needStruct) {
        if (inRa) sf.append("void (*_kf)(V *, V *, void *); void *_kc; ");
        for (int i = 0; i < lv.size(); i++) {
          String v = lv.get(i);
          sf.append(v.endsWith("->memo") ? "tl_th *f" + i + "; " : v.endsWith("[0]") ? "V *f" + i + "; " : "V f" + i + "; ");
        }
      }
      String savedSite = curSite;
      curSite = siteAfter;
      int svFresh = fresh;
      fresh = maxLiveSuffix(lv);
      StringBuilder kb = new StringBuilder();
      try {
        kb.append("  (void)s0; (void)s1; (void)_kc0;\n");
        if (needStruct) {
          kb.append("  __RK_T__ *_cs = (__RK_T__ *)_kc0;\n");
          if (inRa) kb.append("  void (*_kf)(V *, V *, void *) = _cs->_kf; void *_kc = _cs->_kc; (void)_kf; (void)_kc;\n");
          for (int i = 0; i < lv.size(); i++) {
            String v = lv.get(i);
            if (v.endsWith("->memo")) {
              String tn = v.substring(0, v.length() - 6);
              kb.append("  tl_th *").append(tn).append(" = _cs->f").append(i).append("; (void)").append(tn).append(";\n");
            } else if (v.endsWith("[0]")) {
              String tn = v.substring(0, v.length() - 3);
              kb.append("  V *").append(tn).append(" = _cs->f").append(i).append("; (void)").append(tn).append(";\n");
            } else {
              kb.append("  V ").append(v).append(" = _cs->f").append(i).append("; (void)").append(v).append(";\n");
            }
          }
        }
        kb.append("  TL_SITE(").append(siteAfter).append(");\n");
        k.emit(kb, x.unknownAssign(++fnScope));
      } finally {
        fresh = svFresh;
        curSite = savedSite;
      }
      String rkKey = sf + "\0" + kb;
      kfName = canonId(usedUnitNames, "rk_", "rk:" + rkKey);
      String st = kfName + "_t";
      String kbFinal = needStruct ? kb.toString().replace("__RK_T__", st) : kb.toString();
      String extraPre = needStruct ? "#ifndef T_" + st + "\n#define T_" + st + "\ntypedef struct { " + sf + "} " + st + ";\n#endif\n" : "";
      String sig = "void " + kfName + "(V *s0, V *s1, void *_kc0)";
      String def = sig + " {\n" + kbFinal + "}\n";
      addUnit(new CodeUnit(kfName, kfName, UnitKind.OP, sig, def, extraPre, needStruct ? st : null, false));
      if (needStruct) {
        String ks = nm("_ks");
        o.append(st).append(" ").append(ks).append(" = {");
        boolean first = true;
        if (inRa) { o.append("_kf, _kc"); first = false; }
        for (String v : lv) {
          if (!first) o.append(", ");
          first = false;
          o.append(liveArgExpr(v));
        }
        o.append("};\n");
        kcExpr = "&" + ks;
      } else {
        kcExpr = "NULL";
      }
    }
    o.append(fn).append("(s0, s1");
    for (String v : capLive) o.append(", ").append(liveArgExpr(v));
    for (String v : vs) o.append(", ").append(v);
    o.append(", ").append(kfName).append(", ").append(kcExpr).append(");\n");
    if (!(k instanceof TailRecK)) o.append("TL_SITE(").append(siteAfter).append(");\n");
    o.append("}\n");
  }


  boolean recParamPrimed(SemanticNode n, FormalParamNode p, OpDefNode self, boolean pr, int depth) {
    if (depth > 200 || n == null) return false;
    if (n instanceof LabelNode l) return recParamPrimed(l.getBody(), p, self, pr, depth + 1);
    if (n instanceof SubstInNode s) {
      if (recParamPrimed(s.getBody(), p, self, pr, depth + 1)) return true;
      for (Subst u : s.getSubsts()) if (recParamPrimed(u.getExpr(), p, self, pr, depth + 1) || (refers(u.getExpr(), p, 0) && (pr || u.getOp().getKind() == VariableDeclKind))) return true;
      return false;
    }
    if (n instanceof LetInNode l) {
      for (OpDefNode ld : l.getLets()) if (ld.getBody() != null && recParamPrimed(ld.getBody(), p, self, pr, depth + 1)) return true;
      return recParamPrimed(l.getBody(), p, self, pr, depth + 1);
    }
    if (n instanceof OpArgNode) return refers(n, p, 0);
    if (!(n instanceof OpApplNode a)) return false;
    SymbolNode op = a.getOperator();
    if (op == p) return pr;
    ExprNode[] bs = a.getBdedQuantBounds();
    if (bs != null) for (ExprNode b : bs) if (recParamPrimed(b, p, self, pr, depth + 1)) return true;
    ExprOrOpArgNode[] g = a.getArgs();
    OpDefNode dd = null;
    if (op instanceof OpDefNode d) {
      int oc = BuiltInOPs.getOpCode(d.getName());
      if (oc == OPCODE_prime || oc == OPCODE_unchanged || oc == OPCODE_enabled) {
        for (ExprOrOpArgNode x : g) if (recParamPrimed(x, p, self, true, depth + 1)) return true;
        return false;
      }
      if (oc == OPCODE_sa || oc == OPCODE_aa) return recParamPrimed(g[0], p, self, pr, depth + 1) || recParamPrimed(g[1], p, self, true, depth + 1);
      if (oc == 0 && d.getKind() == UserDefinedOpKind && !isStd(d) && g.length > 0) {
        Object o = tool.lookup(d, Context.Empty, false);
        dd = o instanceof OpDefNode od ? od : d;
      }
    }
    for (int i = 0; i < g.length; i++) {
      if (g[i] == null) continue;
      if (recParamPrimed(g[i], p, self, pr, depth + 1)) return true;
      if (dd != null && dd != self && refers(g[i], p, 0)) {
        if (dd.getBody() != null && levelOf(dd) < 2 && !opHasEnabled(dd)) continue;
        if (dd.getInRecursive() && dd.getBody() != null && i < dd.getParams().length && dd.getParams()[i].getArity() == 0 && !pr) {
          if (!rpStack.add(dd)) continue;
          try {
            if (recParamPrimed(dd.getBody(), dd.getParams()[i], dd, false, depth + 1)) return true;
          } finally {
            rpStack.remove(dd);
          }
          continue;
        }
        if (dd.getInRecursive() || dd.getBody() == null || i >= dd.getParams().length || dd.getParams()[i].getArity() > 0 || pr || paramPrimed(dd, i)) return true;
      }
    }
    return false;
  }

  @Override
  void appendRecCtx(StringBuilder sb, EnScope en) {
    super.appendRecCtx(sb, en);
    sb.append(inAct ? "IA1:" : "IA0:");
    if (!topRecActs.isEmpty()) {
      List<String> active = new ArrayList<>(topRecActs.size());
      for (Map.Entry<OpDefNode, BRecAct> e : topRecActs.entrySet()) {
        Env su = topRecActSubst.get(e.getKey());
        active.add(defKey(e.getKey()) + "=" + e.getValue().fn() + "@" + canonEnvKey(su));
      }
      Collections.sort(active);
      sb.append("RA[").append(String.join(",", active)).append("]:");
    }
  }

  void callRecAct(OpDefNode d, Env base, Env baseSubst, ExprOrOpArgNode[] g, Ctx x, K k, StringBuilder o, SemanticNode n) {
    FormalParamNode[] ps = d.getParams();
    List<Integer> vl = new ArrayList<>(), sl = new ArrayList<>();
    for (int i = 0; i < ps.length; i++) {
      boolean isStatic = ps[i].getArity() > 0 || recParamPrimed(d.getBody(), ps[i], d, false, 0) || assignTarget(g[i], x) != null
          || (x.init && levelOfNode(g[i]) >= 1) || (!x.init && levelOfNode(g[i]) >= 2);
      if (isStatic) sl.add(i); else vl.add(i);
    }
    int[] valIdx = vl.stream().mapToInt(Integer::intValue).toArray();
    int[] staticIdx = sl.stream().mapToInt(Integer::intValue).toArray();
    List<String> capLive = (!sl.isEmpty() || base.up != null || !base.m.isEmpty()) ? new ArrayList<>(x.live) : List.of();
    StringBuilder preKey = new StringBuilder("ra:").append(recContextKey(x.en)).append(x.primed ? "P:" : "U:").append(x.init ? "I:" : "N:").append(defKey(d)).append(":").append(Arrays.toString(valIdx)).append(":").append(Arrays.toString(staticIdx)).append(":").append(String.join(",", capLive)).append(":").append(canonEnvKey(base)).append(":").append(canonEnvKey(baseSubst));
    if (staticIdx.length > 0) {
      for (int si : staticIdx) preKey.append(":").append(astKey(g[si]));
      preKey.append(":").append(canonEnvKey(x.env)).append(":").append(canonEnvKey(x.subst));
    }
    String ph = makeSelfPh(preKey.toString());
    BRecAct ra = new BRecAct(d, ph, valIdx, staticIdx, ps, capLive);
    StringBuilder sig = new StringBuilder("void " + ph + "(V *s0, V *s1");
    for (String v : capLive) sig.append(", ").append(liveParamDecl(v));
    Env be = new Env(base);
    be.m.put(d, ra);
    for (int si : staticIdx) {
      if (ps[si].getArity() > 0) be.m.put(ps[si], new BOpArg(g[si], x.env, x.subst));
      else be.m.put(ps[si], new BExpr(g[si], x.env, x.subst, null));
    }
    List<String> blv = new ArrayList<>(capLive);
    int svFresh = fresh;
    fresh = maxLiveSuffix(capLive);
    int unitStart = codeUnits.size();
    String outer = curSite, id = site("action " + d.getName());
    StringBuilder bb = new StringBuilder();
    selfPhDepth++;
    try {
      for (int vi : valIdx) {
        String pn = "_rp" + (fresh++);
        sig.append(", V ").append(pn);
        be.m.put(ps[vi], bv(pn));
        blv.add(pn);
      }
      sig.append(", void (*_kf)(V *, V *, void *), void *_kc)");
      bb.append("  (void)s0; (void)s1; (void)_kf; (void)_kc;\n");
      bb.append("  TL_SITE(").append(id).append(");\n");
      curSite = id;
      recActDepth++;
      boolean top = base.up == null && base.m.isEmpty() && !topRecActs.containsKey(d);
      if (top) { topRecActs.put(d, ra); topRecActSubst.put(d, baseSubst); }
      try {
        Ctx bc = new Ctx(be, x.primed, x.init, null, blv, -1L, 0L, ++fnScope, false, Map.of(), Map.of(), baseSubst, x.en);
        act(d.getBody(), bc, TAIL_REC_K, bb);
      } finally {
        recActDepth--;
        curSite = outer;
        if (top) { topRecActs.remove(d); topRecActSubst.remove(d); }
      }
    } finally {
      selfPhDepth--;
      fresh = svFresh;
    }
    String rawSig = sig.toString();
    String rawBb = bb.toString();
    String normKey = "ra:" + (boxedMode ? "B:" : "T:") + rawSig.replace(ph, "__SELF__") + "\0" + rawBb.replace(ph, "__SELF__");
    String fn = canonId(usedUnitNames, "ra_" + safeShort(d.getName().toString()) + "_", normKey);
    patchNestedSelfPh(unitStart, ph, fn);
    String sigStr = rawSig.replace(ph, fn);
    String defStr = sigStr + " {\n" + rawBb.replace(ph, fn) + "}\n";
    addUnit(new CodeUnit(fn, "ra:" + defBucketKey(d), UnitKind.OP, sigStr, defStr));
    emitRecActCall(fn, capLive, valIdx, g, x, k, o, outer);
  }

  OpDeclNode assignTarget(ExprOrOpArgNode lhs, Ctx x) {
    OpDeclNode d = assignTarget(lhs, x, 0);
    if (d != null && !varIndex.containsKey(d) && !isEnAbstractVar(d, x)) throw refuse("INSTANCE substitution for variable " + d.getName(), lhs);
    return d;
  }

  OpDeclNode assignTarget(ExprOrOpArgNode lhs, Ctx x, int depth) {
    if (depth > 32) return null;
    if (lhs instanceof LabelNode l) return assignTarget(unlabel(l), x, depth + 1);
    if (lhs instanceof SubstInNode s) return assignTarget(s.getBody(), pushSubst(s, x), depth + 1);
    if (!(lhs instanceof OpApplNode a)) return null;
    if (a.getArgs().length == 0) {
      Bind b = x.env.get(a.getOperator());
      if (b instanceof BExpr be) return assignTarget(be.e(), x.withSubst(be.env(), be.subst()), depth + 1);
      if (b instanceof BLet bl && bl.env() != null && bl.def().getArity() == 0) return assignTarget(bl.def().getBody(), x.withSubst(bl.env(), bl.subst()), depth + 1);
      OpDefNode dd = aliasDef(a.getOperator(), b);
      if (dd != null) return assignTarget(dd.getBody(), x.env(new Env(null)), depth + 1);
    }
    if (x.init) {
      if (a.getOperator() instanceof OpDeclNode d && d.getKind() == VariableDeclKind && a.getArgs().length == 0) {
        Bind sb = lookupSubst(d, x);
        if (sb instanceof BSubst bs) return assignTarget(bs.e(), x.withSubst(bs.env(), bs.subst()), depth + 1);
        if (sb != null) return null;
        return d;
      }
      return null;
    }
    if (a.getOperator() instanceof OpDefNode od && BuiltInOPs.getOpCode(od.getName()) == OPCODE_prime) return aliasVar(a.getArgs()[0], x, 0);
    return null;
  }

  String target(Ctx x) { return x.init ? "s0" : "s1"; }

  Map<SemanticNode, Integer> actPreds;
  boolean inAct;
  int curActId = -1;
  String curActSym = null;

  void act(SemanticNode n, Ctx x, K k, StringBuilder o) {
    boolean enteredAct = false;
    String savedAid = null;
    if (actPreds != null) {
      Integer aid = actPreds.get(n);
      if (aid != null) {
        String aSym = actIdSyms.getOrDefault(aid, Integer.toString(aid));
        o.append("tl_actseq++;");
        if (!inAct) {
          o.append(" TL_ACT(").append(aSym).append(");");
          if (recActDepth > 0 && tool.getActions().length > 1) {
            savedAid = nm("_sa");
            o.append(" { int ").append(savedAid).append(" = tl_aid; tl_aid = ").append(aSym).append(";");
          }
          inAct = true;
          enteredAct = true;
          curActId = aid;
          curActSym = aSym;
        }
        o.append("\n");
      }
    }
    try {
      actBody(n, x, k, o);
    } finally {
      if (enteredAct) {
        if (savedAid != null) o.append("tl_aid = ").append(savedAid).append("; }\n");
        inAct = false;
        curActId = -1;
        curActSym = null;
      }
    }
  }

  void actLetIn(LetInNode l, Ctx x, K k, StringBuilder o, boolean allAsgn, boolean mayAllAsgn) {
    Ctx c = x;
    o.append("{\n");
    Set<SymbolNode> stLets = !x.init ? new HashSet<>(strictFirst(l.getBody(), c)) : Set.of();
    boolean noBr = !x.init && !hasActBranch(l.getBody());
    boolean bodyPure = pure(l.getBody(), new HashSet<>(), IMPURE);
    OpDefNode[] lets = l.getLets();
    if (!x.init) {
      for (int i = lets.length - 1; i >= 0; i--) {
        OpDefNode d = lets[i];
        if (d.getArity() == 0 && d.getBody() != null && !d.getInRecursive() && rfsBody(d) == null
            && stLets.contains(d)) {
          if (actRef(l.getBody(), d) || letPrimed(l, d, c)) stLets.remove(d);
          else stLets.addAll(strictFirst(d.getBody(), c));
        }
      }
    }
    int[] refs = letRefCounts(l);
    Set<SymbolNode> lzRefd = letRefdInLazy(l);
    boolean recInLet = specHasLazyFcn && hasRecDefInLet(l);
    String aaVar = null;
    if (specHasLazyFcn && !allAsgn && mayAllAsgn) {
      for (OpDefNode d : lets) {
        if (!d.getInRecursive() && rfsBody(d) == null && d.getArity() == 0 && d.getBody() != null && !actRef(l.getBody(), d) && !letPrimed(l, d, c) && levelInCtx(d.getBody(), c) < (x.init ? 1 : 2)) {
          String sv = x.init ? "s0" : "s1";
          aaVar = nm("_aa");
          String aj = nm("_aj");
          o.append("int ").append(aaVar).append(" = 1; for (int ").append(aj).append(" = 0; ").append(aj).append(" < NS; ").append(aj).append("++) if (").append(sv).append("[").append(aj).append("] == VNONE) { ").append(aaVar).append(" = 0; break; }\n");
          break;
        }
      }
    }
    for (int li = 0; li < lets.length; li++) {
      OpDefNode d = lets[li];
      boolean ar = actRef(l.getBody(), d);
      if (d.getInRecursive()) {
        if (Math.max(levelOf(d), levelInCtx(d.getBody(), c)) >= (x.init ? 1 : 2) || ar) {
          Env e = c.env.with(d, null);
          e.m.put(d, new BLetFn(d, e, c.subst));
          c = c.env(e);
          continue;
        }
        c = letRec(d, c);
        continue;
      }
      if (rfsBody(d) != null) { BRecFn rb = recFn(d, c); c = c.env(c.env.with(d, rb)); continue; }
      if (d.getArity() == 0 && d.getBody() != null && !ar && letPrimed(l, d, c)) { c = c.env(c.env.with(d, new BExpr(d.getBody(), c.env, c.subst, null))); continue; }
      if (d.getArity() == 0 && !ar) {
        if (d.getBody() != null && (resolveInfFcn(d.getBody(), c.env, c.subst, 0) != null || levelInCtx(d.getBody(), c) >= (x.init ? 1 : 2))) {
          Env e = c.env.with(d, null);
          e.m.put(d, new BLet(d, e, c.subst, null));
          c = c.env(e);
          continue;
        }
        if (d.getBody() != null && isLazyLet(d) && klSensitiveInCtx(d.getBody(), c, new HashSet<>(), 0)) {
          String m = nm("_L");
          String fl = allAsgn ? lztFlagsExpr(d.getBody(), c, null) : aaVar != null ? lztFlagsExpr(d.getBody(), c, aaVar) : "1u";
          o.append("V ").append(m).append(" = ").append(lztExpr(d.getBody(), c, fl)).append(";\n");
          Env e = c.env.with(d, null);
          e.m.put(d, new BLet(d, e, c.subst, null, null, false, false, false, List.of(), m));
          c = c.env(e).live(m);
          continue;
        }
        boolean lzTouch = d.getBody() != null && (mayBeLazyInCtx(d.getBody(), c, new HashSet<>(), 0) || klSensitiveInCtx(d.getBody(), c, new HashSet<>(), 0));
        boolean dPure = d.getBody() != null && pure(d.getBody(), new HashSet<>(), IMPURE);
        Lay sk = noBr && dPure && bodyPure && stLets.contains(d) && !lzTouch && !exprHasLazyFcn(d.getBody(), c) && d.getBody() != null && levelInCtx(d.getBody(), c) < 2 ? shapeOf(d.getBody(), c, 0) : null;
        if (sk != null && sk.kind != LLEAF) {
          String m = nm("_Lg"), f = m + "f";
          Lay ul = emitAggTmp(sk, m, d.getBody(), c, o, f);
          Env e = c.env.with(d, null);
          e.m.put(d, new BLoc(new Loc(ul, m, "0", -1, false)));
          c = c.env(e);
          continue;
        }
        String t;
        boolean noThunk = lzTouch || lzRefd.contains(d) || recInLet;
        if (NOFAST) {
          Env e = c.env.with(d, null);
          e.m.put(d, new BLet(d, e, c.subst, null));
          c = c.env(e);
          continue;
        }
        if (!lzTouch && !exprHasLazyFcn(d.getBody(), c) && dPure && bodyPure && stLets.contains(d) && d.getBody() != null && levelInCtx(d.getBody(), c) < 2 && loc(d.getBody(), c) == null && shapeOf(d.getBody(), c, 0) == null) {
          String m = nm("_L");
          o.append("V ").append(m).append(" = ").append(ev(d.getBody(), c)).append(";\n");
          Env e = c.env.with(d, null);
          e.m.put(d, bv(m));
          c = c.env(e).live(m);
          continue;
        }
        if (!noThunk && (t = thunk(d.getBody(), c, o, refs[li] >= 2 ? 0 : LETMIN)) != null) {
          o.append("\n");
          Env e = c.env.with(d, null);
          e.m.put(d, new BLet(d, e, c.subst, t + "->memo", t, c.primed, c.init, lastS1, lastDeps));
          c = c.env(e).live(t + "->memo");
          continue;
        }
        String m = nm("_L");
        o.append("V ").append(m).append(" = VNONE;\n");
        Env e = c.env.with(d, null);
        e.m.put(d, new BLet(d, e, c.subst, m));
        c = c.env(e).live(m);
      } else {
        Env e = c.env.with(d, null);
        e.m.put(d, new BLetFn(d, e, c.subst));
        c = c.env(e);
      }
    }
    act(l.getBody(), c, k, o);
    o.append("}\n");
  }

  void actBody(SemanticNode n, Ctx x, K k, StringBuilder o) {
    if (n.getKind() == LabelKind) { act(((LabelNode) n).getBody(), x, k, o); return; }
    if (n.getKind() == SubstInKind) { SubstInNode s = (SubstInNode) n; act(s.getBody(), pushSubst(s, x), k, o); return; }
    if (n.getKind() == LetInKind) {
      LetInNode l = (LetInNode) n;
      long allMask = vars.length <= 63 ? ((1L << vars.length) - 1L) : -1L;
      boolean allAsgn = x.en == null && (vars.length == 0 || (vars.length <= 63 && (x.mustAssign & allMask) == allMask));
      boolean mayAllAsgn = x.en == null && !allAsgn && (vars.length > 63 || (x.mayAssign & allMask) == allMask);
      actLetIn(l, x, k, o, allAsgn, mayAllAsgn);
      return;
    }
    if (n.getKind() != OpApplKind) { guard(n, x, k, o); return; }
    OpApplNode a = (OpApplNode) n;
    SymbolNode op = a.getOperator();
    ExprOrOpArgNode[] g = a.getArgs();
    if (op instanceof FormalParamNode fp) {
      Bind b = x.env.get(fp);
      if (g.length == 0 && b instanceof BExpr e) { act(e.e(), x.withSubst(e.env(), e.subst()), k, o); return; }
      if (b instanceof BOpArg oa) { actOpArg(oa, a, g, x, k, o); return; }
      guard(n, x, k, o);
      return;
    }
    if (op instanceof OpDeclNode cd) {
      Bind sb = lookupSubst(cd, x);
      if (sb != null) {
        if (g.length == 0 && sb instanceof BSubst bs) { act(bs.e(), x.withSubst(bs.env(), bs.subst()), k, o); return; }
        if (sb instanceof BSubstOpDef bsd && !bsd.def().getInRecursive() && bsd.def().getArity() == g.length) {
          inlineAct(bsd.def(), bsd.env(), bsd.subst(), g, x, k, o, n);
          return;
        }
        if (sb instanceof BSubstOp bso && bso.arg() instanceof OpArgNode) {
          actOpArg(new BOpArg(bso.arg(), bso.env(), bso.subst()), a, g, x, k, o);
          return;
        }
        guard(n, x, k, o);
        return;
      }
      if (cd.getKind() == ConstantDeclKind && g.length > 0 && tool.lookup(cd, Context.Empty, false) instanceof OpDefNode od
          && od.getArity() == g.length && od.getKind() == UserDefinedOpKind && !od.getInRecursive() && Math.max(levelOf(od), levelOfNode(a)) >= (x.init ? 1 : 2)) {
        inlineAct(od, new Env(null), x.subst, g, x, k, o, n);
        return;
      }
      guard(n, x, k, o);
      return;
    }
    if (op instanceof ThmOrAssumpDefNode td && g.length == 0) {
      ExprNode tb = thmBody(td);
      if (tb != null) { act(tb, x.withSubst(new Env(null), x.subst), k, o); return; }
    }
    if (!(op instanceof OpDefNode d)) { guard(n, x, k, o); return; }
    int oc = BuiltInOPs.getOpCode(d.getName());
    if (oc == 0) {
      Bind lb = x.env.get(d);
      if (lb instanceof BRecAct ra) {
        for (int si : ra.staticIdx()) if (!isSameFormalParam(g[si], ra.params()[si])) throw refuse("recursive action operator with non-invariant parameter " + d.getName(), n);
        emitRecActCall(ra.fn(), ra.capLive(), ra.valIdx(), g, x, k, o, curSite);
        return;
      }
      if (lb instanceof BLetFn lf && (!lf.def().getInRecursive() || Math.max(levelOf(lf.def()), levelOfNode(a)) >= (x.init ? 1 : 2))) {
        if (lf.def().getInRecursive()) { callRecAct(lf.def(), lf.env(), lf.subst(), g, x, k, o, n); return; }
        inlineAct(lf.def(), lf.env(), lf.subst(), g, x, k, o, n);
        return;
      }
      if (lb instanceof BSubstOpDef bsd && bsd.def().getArity() == g.length && (!bsd.def().getInRecursive() || Math.max(levelOf(bsd.def()), levelOfNode(a)) >= (x.init ? 1 : 2))) {
        if (bsd.def().getInRecursive()) { callRecAct(bsd.def(), bsd.env(), bsd.subst(), g, x, k, o, n); return; }
        inlineAct(bsd.def(), bsd.env(), bsd.subst(), g, x, k, o, n);
        return;
      }
      if (lb != null || isStd(d)) { guard(n, x, k, o); return; }
      Object look = tool.lookup(d, Context.Empty, false);
      OpDefNode dd = look instanceof OpDefNode od ? od : d;
      if ((Math.max(levelOf(dd), levelOfNode(a)) >= (x.init ? 1 : 2) || look instanceof OpDefNode && !dd.getInRecursive()) && dd.getKind() == UserDefinedOpKind) {
        if (dd.getInRecursive()) {
          BRecAct ra = topRecActs.get(dd);
          if (ra != null && topRecActSubst.get(dd) == x.subst) {
            for (int si : ra.staticIdx()) if (!isSameFormalParam(g[si], ra.params()[si])) throw refuse("recursive action operator with non-invariant parameter " + d.getName(), n);
            if (!x.live.containsAll(ra.capLive())) throw refuse("mutually recursive action operator " + d.getName() + " called from another scope", n);
            emitRecActCall(ra.fn(), ra.capLive(), ra.valIdx(), g, x, k, o, curSite);
            return;
          }
          callRecAct(dd, new Env(null), x.subst, g, x, k, o, n);
          return;
        }
        inlineAct(dd, new Env(null), x.subst, g, x, k, o, n);
        return;
      }
      guard(n, x, k, o);
      return;
    }
    actBuiltin(oc, a, g, x, k, o);
  }

  void actOpArg(BOpArg oa, OpApplNode a, ExprOrOpArgNode[] g, Ctx x, K k, StringBuilder o) {
    ResolvedOpArg r = resolveOpArg(oa, g.length, a, true);
    if (r.oc() != 0) { actBuiltin(r.oc(), a, g, x, k, o); return; }
    if (r.def() == null) { guard(a, x, k, o); return; }
    OpDefNode d = r.def(), tgt = null;
    Env te = null, ts = null;
    if (r.isSubstDef()) { tgt = d; te = r.env(); ts = r.subst(); }
    else if (r.env().get(d) instanceof BLetFn lf && lf.def().getArity() == g.length) { tgt = lf.def(); te = lf.env(); ts = lf.subst(); }
    else if (d.getName().toString().equals("LAMBDA") && d.getArity() == g.length) { inlineAct(d, r.env(), r.subst(), g, x, k, o, a); return; }
    else if (!isStd(d)) {
      Object lo = tool.lookup(d, Context.Empty, false);
      OpDefNode dd = lo instanceof OpDefNode ood ? ood : d;
      if (dd.getKind() == UserDefinedOpKind && dd.getArity() == g.length && Math.max(levelOf(dd), levelOfNode(a)) >= (x.init ? 1 : 2)) {
        tgt = dd; te = new Env(null); ts = r.subst();
      }
    }
    if (tgt != null) {
      if (tgt.getInRecursive()) {
        if (Math.max(levelOf(tgt), levelOfNode(a)) >= (x.init ? 1 : 2)) callRecAct(tgt, te, ts, g, x, k, o, a);
        else guard(a, x, k, o);
      } else inlineAct(tgt, te, ts, g, x, k, o, a);
      return;
    }
    guard(a, x, k, o);
  }

  void actBuiltin(int oc, OpApplNode a, ExprOrOpArgNode[] g, Ctx x, K k, StringBuilder o) {
    SemanticNode n = a;
    switch (oc) {
    case OPCODE_cl: case OPCODE_land: conj(g, 0, x, k, o); return;
    case OPCODE_dl: case OPCODE_lor: {
      if (x.en == null && vars.length > 0 && topRecActs.isEmpty()) {
        long allMask = vars.length <= 63 ? ((1L << vars.length) - 1L) : -1L;
        boolean allAsgn = vars.length <= 63 && (x.mustAssign & allMask) == allMask;
        boolean mayAllAsgn = !allAsgn && (vars.length > 63 || (x.mayAssign & allMask) == allMask);
        if (allAsgn) { guard(n, x, k, o); return; }
        if (mayAllAsgn) {
          List<ExprOrOpArgNode> bs = new ArrayList<>();
          for (ExprOrOpArgNode b : g) collectDisj(b, bs);
          long branchMay = 0L;
          for (ExprOrOpArgNode b : bs) { branchMay |= mayWriteVars(b, x, 0); if (branchMay == -1L) break; }
          K kk = lift(k, x, branchMay);
          String sv = x.init ? "s0" : "s1";
          String aa = nm("_aa"), aj = nm("_aj");
          o.append("{ int ").append(aa).append(" = 1; for (int ").append(aj).append(" = 0; ").append(aj).append(" < NS; ").append(aj).append("++) if (").append(sv).append("[").append(aj).append("] == VNONE) { ").append(aa).append(" = 0; break; }\n");
          o.append("if (").append(aa).append(") {\n");
          guard(n, x, kk, o);
          o.append("} else {\n");
          for (int bi = 0; bi < bs.size(); bi++) {
            ExprOrOpArgNode b = bs.get(bi);
            String rm = nm("_rm");
            if (x.en != null && bi > 0) o.append("if (!tl_en_flag) ");
            o.append("{ uint64_t ").append(rm).append(" = TL_MARK();\n");
            act(b, x, kk, o);
            o.append(rel(rm, x.live)).append("}\n");
          }
          o.append("}\n}\n");
          return;
        }
      }
      List<ExprOrOpArgNode> bs = new ArrayList<>();
      for (ExprOrOpArgNode b : g) collectDisj(b, bs);
      K kk;
      if (bs.size() > 1) {
        long branchMay = 0L;
        for (ExprOrOpArgNode b : bs) { branchMay |= mayWriteVars(b, x, 0); if (branchMay == -1L) break; }
        kk = lift(k, x, branchMay);
      } else {
        kk = k;
      }
      boolean canSplitTop = !x.init && x.en == null && x.mayAssign == 0L && recActDepth == 0
          && kk.isSimple() && bs.size() > 1 && x.at == null && x.fcnCse.isEmpty() && x.recCse.isEmpty()
          && x.live.size() <= 2 && !envBlocksSplit(x.env, x.subst);
      for (int bi = 0; bi < bs.size(); bi++) {
        ExprOrOpArgNode b = bs.get(bi);
        if (canSplitTop && x.live.isEmpty()) {
          Ctx bx = new Ctx(x.env, x.primed, x.init, null, x.live, 0L, x.mustAssign, ++fnScope, x.s0Known, Map.of(), Map.of(), x.subst, x.en);
          StringBuilder bb = new StringBuilder();
          int svFresh = fresh;
          fresh = 0;
          try {
            String rm = nm("_rm");
            bb.append("{ uint64_t ").append(rm).append(" = TL_MARK();\n");
            act(b, bx, kk, bb);
            bb.append(rel(rm, x.live)).append("}\n");
          } finally {
            fresh = svFresh;
          }
          if (bb.length() >= 400) {
            String actNm = actionStableName(b);
            String actBkt = actionStableBucket(b, actNm);
            String fnBase = "tl_next_act_" + safeShort(actNm) + "_" + hash8("actfn:" + astKey(b));
            String fn = claimName(usedUnitNames, fnBase, "actfn:\0" + bb);
            String sig = "void " + fn + "(V *s0, V *s1)";
            String def = "__attribute__((noinline)) " + sig + " {\n" + bb + "}\n";
            addUnit(new CodeUnit(fn, actBkt, UnitKind.ACT, sig, def));
            o.append(fn).append("(s0, s1);\n");
          } else {
            o.append(bb);
          }
          continue;
        }
        if (canSplitTop && !x.live.isEmpty() && isBigActNode(b, x, new int[]{60}, 0)) {
          Ctx bx = new Ctx(x.env, x.primed, x.init, null, x.live, 0L, x.mustAssign, ++fnScope, x.s0Known, Map.of(), Map.of(), x.subst, x.en);
          StringBuilder bb = new StringBuilder();
          int svFresh = fresh;
          fresh = maxLiveSuffix(x.live);
          try {
            act(b, bx, kk, bb);
          } finally {
            fresh = svFresh;
          }
          List<String> cap = new ArrayList<>();
          for (String v : x.live) {
            String pn = liveArgExpr(v);
            if (mentions(bb, pn)) cap.add(v);
          }
          String actNm = actionStableName(b);
          String actBkt = actionStableBucket(b, actNm);
          String fnBase = "tl_next_act_" + safeShort(actNm) + "_" + hash8("actfn:" + astKey(b) + ":" + String.join(",", cap));
          String fn = claimName(usedUnitNames, fnBase, "actfn:" + String.join(",", cap) + "\0" + bb);
          StringBuilder sig = new StringBuilder("void " + fn + "(V *s0, V *s1");
          for (String v : cap) sig.append(", ").append(liveParamDecl(v));
          sig.append(")");
          String sigStr = sig.toString();
          String def = "__attribute__((noinline)) " + sigStr + " {\n" + bb + "}\n";
          addUnit(new CodeUnit(fn, actBkt, UnitKind.ACT, sigStr, def));
          String rm = nm("_rm");
          o.append("{ uint64_t ").append(rm).append(" = TL_MARK();\n");
          o.append(fn).append("(s0, s1");
          for (String v : cap) o.append(", ").append(liveArgExpr(v));
          o.append(");\n");
          o.append(rel(rm, x.live)).append("}\n");
          continue;
        }
        String rm = nm("_rm");
        if (x.en != null && bi > 0) o.append("if (!tl_en_flag) ");
        o.append("{ uint64_t ").append(rm).append(" = TL_MARK();\n");
        act(b, x, kk, o);
        o.append(rel(rm, x.live)).append("}\n");
      }
      return;
    }
    case OPCODE_be: {
      FormalParamNode[][] ps = a.getBdedQuantSymbolLists();
      ExprNode[] bs = a.getBdedQuantBounds();
      boolean[] tup = a.isBdedQuantATuple();
      Ctx[] cx = {x};
      StringBuilder inner = new StringBuilder();
      tlcLoops(inner, ps, bs, tup, cx, null, x.en != null, () -> {
        StringBuilder t = new StringBuilder("\n");
        act(g[0], cx[0], k, t);
        return t.toString();
      });
      o.append(inner).append("\n");
      return;
    }
    case OPCODE_ite: {
      long branchMay = mayWriteVars(g[1], x, 0) | mayWriteVars(g[2], x, 0);
      K kk = lift(k, x, branchMay);
      o.append("if (").append(bo(g[0], x)).append(") {\n");
      act(g[1], x, kk, o);
      o.append("} else {\n");
      act(g[2], x, kk, o);
      o.append("}\n");
      return;
    }
    case OPCODE_case: {
      long branchMay = 0L;
      for (ExprOrOpArgNode p : g) {
        branchMay |= mayWriteVars(((OpApplNode) p).getArgs()[1], x, 0);
        if (branchMay == -1L) break;
      }
      K kk = lift(k, x, branchMay);
      ExprOrOpArgNode other = null;
      boolean first = true;
      for (ExprOrOpArgNode p : g) {
        ExprOrOpArgNode[] pa = ((OpApplNode) p).getArgs();
        if (pa[0] == null) { other = pa[1]; continue; }
        o.append(first ? "if (" : "else if (").append(bo(pa[0], x)).append(") {\n");
        act(pa[1], x, kk, o);
        o.append("}\n");
        first = false;
      }
      o.append(first ? "{\n" : "else {\n");
      if (other != null) act(other, x, kk, o);
      else o.append("tl_fail(75, \"CASE\");\n");
      o.append("}\n");
      return;
    }
    case OPCODE_fa: {
      OpApplNode fc = null;
      Env fcEnv = new Env(null), fcSubst = x.subst;
      ExprOrOpArgNode fn0 = g[0] instanceof LabelNode ln ? unlabel(ln) : g[0];
      if (fn0 instanceof OpApplNode fa0 && fa0.getOperator() instanceof OpDefNode fd0) {
        int foc = BuiltInOPs.getOpCode(fd0.getName());
        if (foc == OPCODE_fc || foc == OPCODE_nrfs) { fc = fa0; fcEnv = x.env; }
        else if (foc == 0 && fa0.getArgs().length == 0 && fd0.getKind() == UserDefinedOpKind && !isStd(fd0)) {
          Bind lb = x.env.get(fd0);
          if (lb instanceof BLet bl && bl.env() != null && bl.def().getBody() instanceof OpApplNode bfa && bfa.getOperator() instanceof OpDefNode bfd
              && (BuiltInOPs.getOpCode(bfd.getName()) == OPCODE_fc || BuiltInOPs.getOpCode(bfd.getName()) == OPCODE_nrfs)) {
            fc = bfa; fcEnv = bl.env(); fcSubst = bl.subst();
          } else if (lb == null) {
            Object lo = tool.lookup(fd0, Context.Empty, false);
            OpDefNode dd = lo instanceof OpDefNode od ? od : fd0;
            if (dd.getBody() instanceof OpApplNode bfa && bfa.getOperator() instanceof OpDefNode bfd
                && (BuiltInOPs.getOpCode(bfd.getName()) == OPCODE_fc || BuiltInOPs.getOpCode(bfd.getName()) == OPCODE_nrfs)) {
              fc = bfa;
            }
          }
        }
      }
      if (fc != null && fc.getBdedQuantSymbolLists().length == 1 && !fc.isBdedQuantATuple()[0] && fc.getBdedQuantSymbolLists()[0].length == 1
          && !x.init && levelOfNode(fc.getArgs()[0]) >= 2) {
        String av = nm("_fa"), dm = nm("_fd");
        Ctx dc = x.withSubst(fcEnv, fcSubst);
        o.append("{ V ").append(av).append(" = ").append(ev(g[1], x)).append("; V ").append(dm).append(" = ").append(ev(fc.getBdedQuantBounds()[0], dc)).append(";\n");
        o.append("if (!set_mem(").append(dm).append(", ").append(av).append(")) tl_fail(75, \"domain\");\n");
        Env be = fcEnv.with(fc.getBdedQuantSymbolLists()[0][0], bv(av));
        act(fc.getArgs()[0], x.withSubst(be, fcSubst).live(av), k, o);
        o.append("}\n");
        return;
      }
      if (fc != null && !x.init && levelOfNode(fc.getArgs()[0]) >= 2 && fc.getBdedQuantSymbolLists().length > 0) {
        FormalParamNode[][] sl = fc.getBdedQuantSymbolLists();
        boolean tup = false;
        int m = 0;
        for (int i = 0; i < sl.length; i++) { tup |= fc.isBdedQuantATuple()[i]; m += sl[i].length; }
        if (!tup && m > 1) {
          String av = nm("_fa");
          Ctx dc = x.withSubst(fcEnv, fcSubst);
          o.append("{ V ").append(av).append(" = ").append(ev(g[1], x)).append(";\n");
          if (specHasLazyFcn) o.append("if (VLAZYF(").append(av).append(")) ").append(av).append(" = fcn_force(").append(av).append(");\n");
          o.append("if (!(VK(").append(av).append(") == K_FCN && VSEQ(").append(av).append(") && VN(").append(av).append(") == ").append(m).append("u)) tl_fail(75, \"domain\");\n");
          Env be = fcEnv;
          List<String> lv = new ArrayList<>();
          lv.add(av);
          int j = 0;
          for (int i = 0; i < sl.length; i++) {
            String dm = nm("_fd");
            o.append("V ").append(dm).append(" = ").append(ev(fc.getBdedQuantBounds()[i], dc.live(lv.toArray(new String[0])))).append(";\n");
            for (FormalParamNode p : sl[i]) {
              String cv = nm("_fc");
              o.append("V ").append(cv).append(" = VD(").append(av).append(")[").append(m + j++).append("];\n");
              o.append("if (!set_mem(").append(dm).append(", ").append(cv).append(")) tl_fail(75, \"domain\");\n");
              be = be.with(p, bv(cv));
              lv.add(cv);
            }
          }
          act(fc.getArgs()[0], x.withSubst(be, fcSubst).live(lv.toArray(new String[0])), k, o);
          o.append("}\n");
          return;
        }
      }
      guard(n, x, k, o);
      return;
    }
    case OPCODE_implies: {
      K kk = lift(k, x, mayWriteVars(g[1], x, 0));
      o.append("if (").append(bo(g[0], x)).append(") {\n");
      act(g[1], x, kk, o);
      o.append("} else {\n");
      kk.emit(o, x);
      o.append("}\n");
      return;
    }
    case OPCODE_eq: {
      OpDeclNode v = assignTarget(g[0], x);
      if (v == null) { guard(n, x, k, o); return; }
      String es = enSlotExpr(v, x);
      if (es != null) {
        String r = nm("_r"), as = nm("_as");
        o.append("{ V ").append(r).append(" = ").append(ev(g[1], x)).append(";\n");
        o.append("int ").append(as).append(" = ").append(es).append(" == VNONE;\n");
        o.append("if (").append(as).append(" || veq(").append(es).append(", ").append(r).append(")) {\n");
        o.append("if (").append(as).append(") ").append(es).append(" = ").append(r).append(";\n");
        k.emit(o, x.live(r));
        o.append("if (").append(as).append(") ").append(es).append(" = VNONE;\n} }\n");
        return;
      }
      int vi = varIndex.get(v);
      if (agg(vi)) { assignAgg(vi, g[1], x, k, o); return; }
      if (!x.init) writes[vi]++;
      int i = vbase[vi];
      String t = target(x), r = nm("_r"), as = nm("_as");
      if (typed(vi)) {
        String rs = r + "s", ti = t + "[" + i + "]";
        String raw = rawOf(vi, g[1], x, rs);
        if (isFresh(vi, x)) {
          if (raw.contains(rs)) {
            o.append("{ V ").append(rs).append(" = VNONE; ").append(ti).append(" = ").append(raw).append("; ").append(t).append("[NS + ").append(i).append("] = ").append(rs).append(";\n");
          } else {
            o.append("{ ").append(ti).append(" = ").append(raw).append(";\n");
          }
          k.emit(o, x.assign(vi));
          o.append(ti).append(" = VNONE; }\n");
          return;
        }
        o.append("{ V ").append(rs).append(" = VNONE; V ").append(r).append(" = ").append(raw).append(";\n");
        o.append("int ").append(as).append(" = ").append(ti).append(" == VNONE;\n");
        o.append("if (").append(as).append(" || TQ").append(vi).append("(").append(ti).append(", ").append(t).append("[NS + ").append(i).append("], ").append(r).append(", ").append(rs).append(")) {\n");
        o.append("if (").append(as).append(") { ").append(ti).append(" = ").append(r).append("; ").append(t).append("[NS + ").append(i).append("] = ").append(rs).append("; }\n");
        k.emit(o, x.assign(vi));
        o.append("if (").append(as).append(") ").append(ti).append(" = VNONE;\n} }\n");
        return;
      }
      o.append("{ V ").append(r).append(" = ").append(ev(g[1], x)).append(";\n");
      if (isFresh(vi, x)) {
        o.append(t).append("[").append(i).append("] = ").append(r).append(";\n");
        k.emit(o, x.live(r).assign(vi));
        o.append(t).append("[").append(i).append("] = VNONE; }\n");
        return;
      }
      o.append("int ").append(as).append(" = ").append(t).append("[").append(i).append("] == VNONE;\n");
      o.append("if (").append(as).append(" || veq(").append(t).append("[").append(i).append("], ").append(r).append(")) {\n");
      o.append("if (").append(as).append(") ").append(t).append("[").append(i).append("] = ").append(r).append(";\n");
      k.emit(o, x.live(r).assign(vi));
      o.append("if (").append(as).append(") ").append(t).append("[").append(i).append("] = VNONE;\n} }\n");
      return;
    }
    case OPCODE_in: {
      OpDeclNode v = assignTarget(g[0], x);
      if (v == null) { guard(n, x, k, o); return; }
      String es = enSlotExpr(v, x);
      if (es != null) {
        String S = nm("_S"), as = nm("_as"), e = nm("_e"), cnt = nm("_n"), one = nm("_o"), j = nm("_j");
        o.append("{ V ").append(S).append(" = ").append(ev(g[1], x)).append("; int ").append(as).append(" = ").append(es).append(" == VNONE;\n");
        o.append("const V *").append(e).append("; uint32_t ").append(cnt).append("; V ").append(one).append(";\n");
        o.append("if (").append(as).append(") { V _f = set_force(").append(S).append("); ").append(cnt).append(" = VN(_f); ").append(e).append(" = VD(_f); } else { ")
         .append(one).append(" = ").append(es).append("; ").append(cnt).append(" = set_mem(").append(S).append(", ").append(one).append("); ")
         .append(e).append(" = &").append(one).append("; }\n");
        o.append("for (uint32_t ").append(j).append(" = 0; ").append(j).append(" < ").append(cnt).append("; ").append(j).append("++) {\n");
        o.append("if (").append(as).append(") ").append(es).append(" = ").append(e).append("[").append(j).append("];\n");
        String rm = nm("_rm");
        o.append("{ uint64_t ").append(rm).append(" = TL_MARK();\n");
        k.emit(o, x);
        o.append(rel(rm, x.live)).append("}\n");
        if (x.en != null) o.append("if (tl_en_flag) break;\n");
        o.append("}\nif (").append(as).append(") ").append(es).append(" = VNONE; }\n");
        return;
      }
      int vi = varIndex.get(v);
      if (agg(vi)) { inAgg(vi, g[1], x, k, o); return; }
      if (!x.init) writes[vi]++;
      int i = vbase[vi];
      String t = target(x), S = nm("_S"), as = nm("_as"), e = nm("_e"), cnt = nm("_n"), one = nm("_o"), j = nm("_j");
      if (isFresh(vi, x)) {
        o.append("{ V _f = set_force(").append(ev(g[1], x)).append("); uint32_t ").append(cnt).append(" = VN(_f); const V *").append(e).append(" = VD(_f);\n");
        o.append("for (uint32_t ").append(j).append(" = 0; ").append(j).append(" < ").append(cnt).append("; ").append(j).append("++) {\n");
        if (typed(vi)) o.append("{ V _rs = VNONE; ").append(t).append("[").append(i).append("] = ").append(unboxTo(vi, e + "[" + j + "]", "_rs")).append("; ").append(t).append("[NS + ").append(i).append("] = _rs; }\n");
        else o.append(t).append("[").append(i).append("] = ").append(e).append("[").append(j).append("];\n");
        String rm = nm("_rm");
        o.append("{ uint64_t ").append(rm).append(" = TL_MARK();\n");
        k.emit(o, x.assign(vi));
        o.append(rel(rm, x.live)).append("}\n");
        if (x.en != null) o.append("if (tl_en_flag) break;\n");
        o.append("}\n").append(t).append("[").append(i).append("] = VNONE; }\n");
        return;
      }
      o.append("{ V ").append(S).append(" = ").append(ev(g[1], x)).append("; int ").append(as).append(" = ").append(t).append("[").append(i).append("] == VNONE;\n");
      o.append("const V *").append(e).append("; uint32_t ").append(cnt).append("; V ").append(one).append(";\n");
      o.append("if (").append(as).append(") { V _f = set_force(").append(S).append("); ").append(cnt).append(" = VN(_f); ").append(e).append(" = VD(_f); } else { ")
       .append(one).append(" = ").append(typed(vi) ? "BXV(" + t + ", " + i + ", " + boxRaw(vi, "_v") + ")" : t + "[" + i + "]").append("; ").append(cnt).append(" = set_mem(").append(S).append(", ").append(one).append("); ")
       .append(e).append(" = &").append(one).append("; }\n");
      o.append("for (uint32_t ").append(j).append(" = 0; ").append(j).append(" < ").append(cnt).append("; ").append(j).append("++) {\n");
      if (typed(vi)) o.append("if (").append(as).append(") { V _rs = VNONE; ").append(t).append("[").append(i).append("] = ").append(unboxTo(vi, e + "[" + j + "]", "_rs")).append("; ").append(t).append("[NS + ").append(i).append("] = _rs; }\n");
      else o.append("if (").append(as).append(") ").append(t).append("[").append(i).append("] = ").append(e).append("[").append(j).append("];\n");
      String rm = nm("_rm");
      o.append("{ uint64_t ").append(rm).append(" = TL_MARK();\n");
      k.emit(o, x.assign(vi));
      o.append(rel(rm, x.live)).append("}\n");
      if (x.en != null) o.append("if (tl_en_flag) break;\n");
      o.append("}\nif (").append(as).append(") ").append(t).append("[").append(i).append("] = VNONE; }\n");
      return;
    }
    case OPCODE_unchanged: unchanged(g[0], x, k, o); return;
    case OPCODE_sa: {
      K kk = lift(k, x, mayWriteVars(g[0], x, 0) | mayWriteUnchanged(g[1], x, 0));
      o.append("{\n");
      act(g[0], x, kk, o);
      o.append("}\n");
      if (x.en != null) o.append("if (!tl_en_flag) ");
      o.append("{\n");
      unchanged(g[1], x, kk, o);
      o.append("}\n");
      return;
    }
    case OPCODE_nop: act(g[0], x, k, o); return;
    case OPCODE_bf: {
      if (x.init && hasUnassignedVar(g[0], x, new HashSet<>(), 0)) throw new InitForallRefuse("\\A in Init");
      if (!x.init && levelOfNode(g[0]) >= 2) throw refuse("\\A over an action", n);
      if (specHasLazyFcn && x.en == null && vars.length > 0) {
        long allMask = vars.length <= 63 ? ((1L << vars.length) - 1L) : -1L;
        boolean allAsgn = vars.length <= 63 && (x.mustAssign & allMask) == allMask;
        boolean mayAllAsgn = !allAsgn && (vars.length > 63 || (x.mayAssign & allMask) == allMask);
        if (!allAsgn && hasLazyLet(g[0], new HashSet<>(), 0)) {
          String svnc = nm("_nc");
          if (mayAllAsgn) {
            String sv = x.init ? "s0" : "s1", aa = nm("_aa"), aj = nm("_aj");
            o.append("{ int ").append(aa).append(" = 1; for (int ").append(aj).append(" = 0; ").append(aj).append(" < NS; ").append(aj).append("++) if (").append(sv).append("[").append(aj).append("] == VNONE) { ").append(aa).append(" = 0; break; }\n");
            o.append("int ").append(svnc).append(" = tl_no_cache; tl_no_cache = !").append(aa).append(";\n");
          } else {
            o.append("{ int ").append(svnc).append(" = tl_no_cache; tl_no_cache = 1;\n");
          }
          String bv = nm("_bf");
          o.append("int ").append(bv).append(" = ").append(bo(n, x)).append(";\ntl_no_cache = ").append(svnc).append(";\nif (").append(bv).append(") {\n");
          k.emit(o, x);
          o.append("}\n}\n");
          return;
        }
      }
      guard(n, x, k, o);
      return;
    }
    case OPCODE_aa: {
      act(g[0], x, simpleK((bo, bx) -> {
        bo.append("if (!(").append(unchangedBo(g[1], bx, 0)).append(")) {\n");
        k.emit(bo, bx);
        bo.append("}\n");
      }), o);
      return;
    }
    default:
      guard(n, x, k, o);
    }
  }

  boolean hasUnassignedVar(SemanticNode n, Ctx x, Set<OpDefNode> seen, int depth) {
    if (n == null || depth > 32) return n != null;
    if (n instanceof LabelNode l) return hasUnassignedVar(l.getBody(), x, seen, depth + 1);
    if (n instanceof SubstInNode s) return hasUnassignedVar(s.getBody(), pushSubst(s, x), seen, depth + 1);
    if (n instanceof LetInNode l) {
      for (OpDefNode d : l.getLets()) if (hasUnassignedVar(d.getBody(), x, seen, depth + 1)) return true;
      return hasUnassignedVar(l.getBody(), x, seen, depth + 1);
    }
    if (n instanceof OpArgNode oa) return oa.getOp() instanceof OpDefNode d && seen.add(d) && hasUnassignedVar(d.getBody(), x, seen, depth + 1);
    if (!(n instanceof OpApplNode a)) return false;
    SymbolNode op = a.getOperator();
    if (op instanceof OpDeclNode d && d.getKind() == VariableDeclKind) {
      if (lookupSubst(d, x) instanceof BSubst bs) return hasUnassignedVar(bs.e(), x.withSubst(bs.env(), bs.subst()), seen, depth + 1);
      Integer vi = varIndex.get(d);
      return vi == null || vars.length > 63 || (x.mustAssign & (1L << vi)) == 0;
    }
    if (op instanceof FormalParamNode fp && x.env.get(fp) instanceof BExpr be && hasUnassignedVar(be.e(), x.withSubst(be.env(), be.subst()), seen, depth + 1)) return true;
    if (op instanceof OpDefNode d && BuiltInOPs.getOpCode(d.getName()) == 0 && !isStd(d)) {
      OpDefNode dd = tool.lookup(d, Context.Empty, false) instanceof OpDefNode od ? od : d;
      if (seen.add(dd) && hasUnassignedVar(dd.getBody(), x, seen, depth + 1)) return true;
    }
    for (ExprOrOpArgNode g : a.getArgs()) if (hasUnassignedVar(g, x, seen, depth + 1)) return true;
    if (a.getBdedQuantBounds() != null) for (ExprNode b : a.getBdedQuantBounds()) if (hasUnassignedVar(b, x, seen, depth + 1)) return true;
    return false;
  }

  static String actionStableName(ExprOrOpArgNode b) {
    SemanticNode n = b;
    for (int d = 0; d < 16 && n != null; d++) {
      if (n instanceof LabelNode l) { n = l.getBody(); continue; }
      if (n instanceof SubstInNode s) { n = s.getBody(); continue; }
      if (n instanceof OpApplNode a && a.getOperator() instanceof OpDefNode od) {
        int oc = BuiltInOPs.getOpCode(od.getName());
        if (oc == OPCODE_be) { n = a.getArgs()[0]; continue; }
        if (oc == 0 && od.getKind() == UserDefinedOpKind) return od.getName().toString();
      }
      break;
    }
    return "act";
  }

  static String actionStableBucket(ExprOrOpArgNode b, String actNm) {
    return !"act".equals(actNm) ? "act:" + actNm : "act:" + astKey(b);
  }

  void emitInit(ExprOrOpArgNode[] ig, Ctx ix, StringBuilder initB) {
    int pLen = protos.length(), bLen = bodies.length(), cLen = consts.length();
    int cpLen = cprog.len, cvCnt = cvalCount;
    int cuLen = codeUnits.size(), lzfLen = lzfDescs.size(), lztLen = lztFns.size();
    int csLen = cprogStrSyms.size(), cmLen = cprogMvSyms.size();
    int[] svW = writes.clone(), svB = boxCount.clone();
    List<Map<?, ?>> maps = List.of(opFns, cdefs, constVals, recShapes, substOpFns, topRecFns, topRecActs, topRecActSubst, liftedK,
        cvalDedup, codeUnitByName, usedUnitNames, usedConstSyms, usedRecShapes, lzfDedup, lztDedup, hoisted, thunkFns,
        aggRecFns, genPosConst, genPosTab, gptSizes, usedGpcSyms, usedGptSyms, cprogStrIdx, cprogMvIdx, sites, siteSyms, usedSiteSyms);
    List<HashSet<Object>> svKeys = maps.stream().map(m -> new HashSet<Object>(m.keySet())).toList();
    Set<Integer> svSo = new HashSet<>(subsetOrders);
    try {
      conj(ig, 0, ix, simpleK((o, y) -> o.append("tl_emit_init(s0);\n")), initB);
      return;
    } catch (InitForallRefuse r) {
      initB.setLength(0);
      protos.setLength(pLen); bodies.setLength(bLen); consts.setLength(cLen);
      cprog.len = cpLen; cvalCount = cvCnt;
      codeUnits.subList(cuLen, codeUnits.size()).clear();
      cvalNames.subList(cvCnt, cvalNames.size()).clear();
      lzfDescs.subList(lzfLen, lzfDescs.size()).clear();
      lzfIdSyms.subList(lzfLen, lzfIdSyms.size()).clear();
      lztFns.subList(lztLen, lztFns.size()).clear();
      lztIdSyms.subList(lztLen, lztIdSyms.size()).clear();
      cprogStrSyms.subList(csLen, cprogStrSyms.size()).clear();
      cprogMvSyms.subList(cmLen, cprogMvSyms.size()).clear();
      subsetOrders.retainAll(svSo);
      System.arraycopy(svW, 0, writes, 0, writes.length);
      System.arraycopy(svB, 0, boxCount, 0, boxCount.length);
      for (int i = 0; i < maps.size(); i++) maps.get(i).keySet().retainAll(svKeys.get(i));
      for (ExprOrOpArgNode e : ig) if (!pure(e, new HashSet<>(), NON_CONST)) throw r;
      List<TLCState> states = new ArrayList<>();
      List<String> prints = new ArrayList<>();
      RuntimeException capEx = new RuntimeException();
      boolean[] initErr = { false };
      boolean[] capped = { false };
      StringBuilder curPrint = new StringBuilder();
      captureTlcOut(curPrint, () -> {
        try {
          tool.getInitStates(st -> {
            if (states.size() >= 2000) throw capEx;
            prints.add(curPrint.toString());
            curPrint.setLength(0);
            states.add(st.copy());
            return null;
          });
        } catch (RuntimeException | StackOverflowError ex) {
          if (ex == capEx) capped[0] = true;
          else initErr[0] = true;
        }
      });
      if (capped[0]) throw r;
      for (int si = 0; si < states.size(); si++) {
        emitPrintC(initB, prints.get(si));
        TLCState st = states.get(si);
        initB.append("  {\n");
        for (int i = 0; i < vars.length; i++) {
          int b = vbase[i];
          tlc2.value.IValue iv = st.lookup(vars[i].getName());
          if (iv == null) {
            if (agg(i)) initB.append("    for (int _j = 0; _j < ").append(vlay[i].n).append("; _j++) s0[").append(b).append(" + _j] = VNONE;\n");
            else initB.append("    s0[").append(b).append("] = VNONE;\n");
            continue;
          }
          if (!(iv instanceof tlc2.value.impl.Value v)) throw r;
          String vc = valExpr(v, ig[0]);
          if (typed(i)) {
            initB.append("    {\n")
                .append("      V _iv = ").append(vc).append(";\n")
                .append("      V _rs = VNONE;\n")
                .append("      s0[").append(b).append("] = ").append(unboxTo(i, "_iv", "_rs")).append(";\n")
                .append("      s0[NS + ").append(b).append("] = _rs;\n")
                .append("    }\n");
          } else if (agg(i)) {
            writes[i]++;
            layIds(vlay[i]);
            initB.append("    {\n")
                .append("      V _iv = ").append(vc).append(";\n")
                .append("      s0[NS + ").append(b).append("] = VNONE;\n")
                .append("      if (!LU_").append(vlay[i].hid).append("(_iv, s0 + ").append(b).append(")) {\n")
                .append("        s0[NS + ").append(b).append("] = _iv;\n")
                .append("        for (int _j = 0; _j < ").append(vlay[i].n).append("; _j++) s0[").append(b).append(" + _j] = VOOT;\n")
                .append("      }\n")
                .append("    }\n");
          } else initB.append("    s0[").append(b).append("] = ").append(vc).append(";\n");
        }
        initB.append("    tl_emit_init(s0);\n  }\n");
      }
      emitPrintC(initB, curPrint.toString());
      if (initErr[0]) initB.append("  (void)").append(deferredFail(null, false)).append(";\n");
    }
  }


  void collectDisj(ExprOrOpArgNode n, List<ExprOrOpArgNode> out) {
    if (n instanceof OpApplNode a && a.getOperator() instanceof OpDefNode d) {
      int oc = BuiltInOPs.getOpCode(d.getName());
      if (oc == OPCODE_dl || oc == OPCODE_lor) {
        for (ExprOrOpArgNode g : a.getArgs()) collectDisj(g, out);
        return;
      }
    }
    out.add(n);
  }

  boolean tryFuseNotInAdd(ExprOrOpArgNode g0, ExprOrOpArgNode g1, Ctx x, K k, StringBuilder o) {
    if (x.init || !(g0 instanceof OpApplNode a0) || !(a0.getOperator() instanceof OpDefNode d0)
        || BuiltInOPs.getOpCode(d0.getName()) != OPCODE_notin) return false;
    if (!(g1 instanceof OpApplNode a1) || !(a1.getOperator() instanceof OpDefNode d1)
        || BuiltInOPs.getOpCode(d1.getName()) != OPCODE_eq) return false;
    OpDeclNode v = assignTarget(a1.getArgs()[0], x);
    if (v == null || !varIndex.containsKey(v) || isEnAbstractVar(v, x)) return false;
    int vi = varIndex.get(v);
    if (agg(vi) || typed(vi) || !isFresh(vi, x)) return false;
    if (!(a1.getArgs()[1] instanceof OpApplNode cup) || !(cup.getOperator() instanceof OpDefNode dc)
        || BuiltInOPs.getOpCode(dc.getName()) != OPCODE_cup) return false;
    ExprOrOpArgNode elem = a0.getArgs()[0], setE = a0.getArgs()[1];
    ExprOrOpArgNode c0 = cup.getArgs()[0], c1 = cup.getArgs()[1];
    boolean match = false, rev = false;
    if (sameExpr(c0, setE, x.env, x.env) && c1 instanceof OpApplNode se && se.getOperator() instanceof OpDefNode sd
        && BuiltInOPs.getOpCode(sd.getName()) == OPCODE_se && se.getArgs().length == 1
        && sameExpr(se.getArgs()[0], elem, x.env, x.env)) match = true;
    else if (sameExpr(c1, setE, x.env, x.env) && c0 instanceof OpApplNode se && se.getOperator() instanceof OpDefNode sd
        && BuiltInOPs.getOpCode(sd.getName()) == OPCODE_se && se.getArgs().length == 1
        && sameExpr(se.getArgs()[0], elem, x.env, x.env)) { match = true; rev = true; }
    if (!match || levelOfNode(setE) > 1 || levelOfNode(elem) > 1) return false;
    if (!pure(setE, new HashSet<>(), SIDE_EFFECTS) || !pure(elem, new HashSet<>(), SIDE_EFFECTS)) return false;
    writes[vi]++;
    int idx = vbase[vi];
    String evv = nm("_fe"), sv = nm("_fs"), rv = nm("_fr");
    o.append("{ V ").append(evv).append(" = ").append(ev(elem, x)).append("; V ").append(sv).append(" = ").append(ev(setE, x.live(evv))).append("; V ").append(rv).append(" = VNONE;\n");
    o.append("if (__builtin_expect(VK(").append(sv).append(") == K_SET, 1)) { ").append(rv).append(" = set_add_in(").append(sv).append(", ").append(evv).append("); if (").append(rv).append(" == ").append(sv).append(") ").append(rv).append(" = VNONE; }\n");
    o.append("else if (!set_mem(").append(sv).append(", ").append(evv).append(")) ").append(rv).append(" = ").append(rev ? "set_add_rev(" + evv + ", " + sv + ")" : "set_add(" + sv + ", " + evv + ")").append(";\n");
    o.append("if (").append(rv).append(" != VNONE) { s1[").append(idx).append("] = ").append(rv).append(";\n");
    k.emit(o, x.live(rv).assign(vi));
    o.append("s1[").append(idx).append("] = VNONE; } }\n");
    return true;
  }

  void collectStrictReads(SemanticNode n, Ctx x, List<int[]> fcnIdx, List<String[]> fcnKeys, List<String[]> recKeys) {
    if (!(n instanceof OpApplNode a) || !(a.getOperator() instanceof OpDefNode d)) return;
    int oc = BuiltInOPs.getOpCode(d.getName());
    ExprOrOpArgNode[] g = a.getArgs();
    if (oc == OPCODE_fa && g.length == 2) {
      int vi = boxedS0Var(g[0], x);
      String kc = vi >= 0 ? localBValC(g[1], x) : null;
      if (kc != null && !x.fcnCse.containsKey(vi + ":" + kc)) {
        fcnIdx.add(new int[] {vi});
        fcnKeys.add(new String[] {vi + ":" + kc, kc});
      }
      collectStrictReads(g[0], x, fcnIdx, fcnKeys, recKeys);
      collectStrictReads(g[1], x, fcnIdx, fcnKeys, recKeys);
      return;
    }
    if (oc == OPCODE_rs && g.length == 2 && g[1] instanceof StringNode sn) {
      String rc = localBValC(g[0], x);
      if (rc != null && !x.recCse.containsKey(rc + ":" + sn.getRep().toString()))
        recKeys.add(new String[] {rc + ":" + sn.getRep().toString(), rc, sn.getRep().toString()});
      collectStrictReads(g[0], x, fcnIdx, fcnKeys, recKeys);
      return;
    }
    if (oc == OPCODE_exc && g.length >= 2) {
      collectStrictReads(g[0], x, fcnIdx, fcnKeys, recKeys);
      ExprOrOpArgNode[] pa = ((OpApplNode) g[1]).getArgs();
      ExprOrOpArgNode[] path = ((OpApplNode) pa[0]).getArgs();
      for (ExprOrOpArgNode p : path) collectStrictReads(p, x, fcnIdx, fcnKeys, recKeys);
      return;
    }
    if (oc == OPCODE_cl || oc == OPCODE_land || oc == OPCODE_dl || oc == OPCODE_lor || oc == OPCODE_ite || oc == OPCODE_implies) {
      if (g.length > 0) collectStrictReads(g[0], x, fcnIdx, fcnKeys, recKeys);
      return;
    }
    if (oc == OPCODE_eq || oc == OPCODE_noteq || oc == OPCODE_in || oc == OPCODE_notin || oc == OPCODE_subseteq
        || oc == OPCODE_lnot || oc == OPCODE_cup || oc == OPCODE_cap || oc == OPCODE_setdiff || oc == OPCODE_se || oc == OPCODE_tup) {
      for (ExprOrOpArgNode b : g) collectStrictReads(b, x, fcnIdx, fcnKeys, recKeys);
      return;
    }
    if (oc == OPCODE_be || oc == OPCODE_bf || oc == OPCODE_fc || oc == OPCODE_soa || oc == OPCODE_sso || oc == OPCODE_bc) {
      ExprNode[] bs = a.getBdedQuantBounds();
      if (bs != null) for (ExprNode b : bs) collectStrictReads(b, x, fcnIdx, fcnKeys, recKeys);
      return;
    }
    if (oc == 0 && isStd(d)) {
      String sn = d.getName().toString();
      if (IARITH.contains(sn) || sn.equals("<") || sn.equals(">") || sn.equals("\\leq") || sn.equals("\\geq") || sn.equals("=<") || sn.equals("<=") || sn.equals(">=")
          || sn.equals("Len") || sn.equals("Cardinality") || sn.equals("Head") || sn.equals("Tail") || sn.equals("Append"))
        for (ExprOrOpArgNode b : g) collectStrictReads(b, x, fcnIdx, fcnKeys, recKeys);
    }
  }

  int countReadUses(SemanticNode n, Ctx x, int targetVi, String targetKc, String targetRc, String targetFld, int depth) {
    if (depth > 24 || n == null) return 0;
    if (n instanceof LetInNode l) {
      int c = countReadUses(l.getBody(), x, targetVi, targetKc, targetRc, targetFld, depth + 1);
      for (OpDefNode d : l.getLets()) c += countReadUses(d.getBody(), x, targetVi, targetKc, targetRc, targetFld, depth + 1);
      return c;
    }
    if (!(n instanceof OpApplNode a)) return 0;
    int c = 0;
    SymbolNode op = a.getOperator();
    ExprOrOpArgNode[] g = a.getArgs();
    if (op instanceof OpDefNode d) {
      int oc = BuiltInOPs.getOpCode(d.getName());
      if (targetVi >= 0 && oc == OPCODE_fa && g.length == 2 && boxedS0Var(g[0], x) == targetVi && targetKc.equals(localBValC(g[1], x))) c++;
      if (targetVi >= 0 && oc == OPCODE_exc && g.length >= 2 && boxedS0Var(g[0], x) == targetVi) {
        ExprOrOpArgNode[] pa = ((OpApplNode) g[1]).getArgs();
        ExprOrOpArgNode[] path = ((OpApplNode) pa[0]).getArgs();
        if (path.length == 1 && targetKc.equals(localBValC(path[0], x))) c++;
      }
      if (targetRc != null && oc == OPCODE_rs && g.length == 2 && g[1] instanceof StringNode sn
          && targetRc.equals(localBValC(g[0], x)) && targetFld.equals(sn.getRep().toString())) c++;
    }
    for (ExprOrOpArgNode b : g) c += countReadUses(b, x, targetVi, targetKc, targetRc, targetFld, depth + 1);
    ExprNode[] bs = a.getBdedQuantBounds();
    if (bs != null) for (ExprNode b : bs) c += countReadUses(b, x, targetVi, targetKc, targetRc, targetFld, depth + 1);
    return c;
  }

  void conj(ExprOrOpArgNode[] g, int i, Ctx x, K k, StringBuilder o) {
    if (i == g.length) { k.emit(o, x); return; }
    if (x.en == null && vars.length > 0 && vars.length < 63 && x.mustAssign == (1L << vars.length) - 1L) {
      StringBuilder c = new StringBuilder();
      for (int j = i; j < g.length; j++) c.append(j > i ? " && " : "").append("(").append(guardCond(g[j], x)).append(")");
      o.append("if (").append(c).append(") {\n");
      k.emit(o, x);
      o.append("}\n");
      return;
    }
    if (!NOFAST && i + 1 < g.length && tryFuseNotInAdd(g[i], g[i + 1], x, (oo, y) -> conj(g, i + 2, x.merge(y), k, oo), o)) return;
    Ctx cx = x;
    if (!x.primed && !x.init && !boxedMode && i + 1 < g.length) {
      List<int[]> fi = new ArrayList<>();
      List<String[]> fk = new ArrayList<>(), rk = new ArrayList<>();
      collectStrictReads(g[i], cx, fi, fk, rk);
      Set<String> doneF = new HashSet<>(), doneR = new HashSet<>();
      for (int t = 0; t < fk.size(); t++) {
        String key = fk.get(t)[0], kc = fk.get(t)[1];
        int vi = fi.get(t)[0];
        if (!doneF.add(key)) continue;
        int uses = 0;
        for (int j = i; j < g.length && uses < 2; j++) uses += countReadUses(g[j], cx, vi, kc, null, null, 0);
        if (uses >= 2) {
          String fv = nm("_fv"), fp = nm("_fp");
          o.append("uint32_t ").append(fp).append(" = 0; V ").append(fv).append(" = fcn_apply_pos(s0[").append(vbase[vi]).append("], ").append(kc).append(", &").append(fp).append(");\n");
          cx = cx.withFcnCse(key, fv, fp);
        }
      }
      for (int t = 0; t < rk.size(); t++) {
        String key = rk.get(t)[0], rc = rk.get(t)[1], fld = rk.get(t)[2];
        if (!doneR.add(key)) continue;
        int uses = 0;
        for (int j = i; j < g.length && uses < 2; j++) uses += countReadUses(g[j], cx, -1, null, rc, fld, 0);
        if (uses >= 2) {
          String rv = nm("_rv");
          o.append("V ").append(rv).append(" = ({ static __thread uint64_t _ic = 0; rec_get_c(").append(rc).append(", ").append(str(UniqueString.uniqueStringOf(fld))).append(", &_ic); });\n");
          cx = cx.withRecCse(key, rv).live(rv);
        }
      }
    }
    Ctx fx = cx;
    K nextK = (i + 1 == g.length && k.isSimple())
        ? simpleK((oo, y) -> k.emit(oo, fx.merge(y)))
        : (oo, y) -> conj(g, i + 1, fx.merge(y), k, oo);
    act(g[i], fx, nextK, o);
  }

  void inlineAct(OpDefNode d, Env base, Env baseSubst, ExprOrOpArgNode[] g, Ctx x, K k0, StringBuilder o, SemanticNode n) {
    FormalParamNode[] ps = d.getParams();
    Env e = new Env(base);
    Ctx c = x;
    String outer = curSite, id = site("action " + d.getName());
    K k = new K() {
      public void emit(StringBuilder oo, Ctx y) {
        String in = curSite;
        oo.append("TL_SITE(").append(outer).append(");\n");
        curSite = outer;
        k0.emit(oo, y);
        curSite = in;
        oo.append("TL_SITE(").append(in).append(");\n");
      }
      public boolean isSimple() { return k0.isSimple(); }
    };
    o.append("{\nTL_SITE(").append(id).append(");\n");
    curSite = id;
    Set<SymbolNode> stParams = !x.init ? strict(d.getBody()) : Set.of();
    for (int i = 0; i < ps.length; i++) {
      if (ps[i].getArity() > 0) { e.m.put(ps[i], new BOpArg(g[i], x.env, x.subst)); continue; }
      if (paramPrimed(d, i)) { e.m.put(ps[i], new BExpr(g[i], x.env, x.subst, null)); continue; }
      if (g[i] instanceof OpApplNode ga && ga.getArgs().length == 0 && ga.getOperator() instanceof FormalParamNode fp && x.env.get(fp) instanceof BVal bv) {
        e.m.put(ps[i], bv);
        continue;
      }
      if (resolveInfFcn(g[i], x.env, x.subst, 0) != null) { e.m.put(ps[i], new BExpr(g[i], x.env, x.subst, null)); continue; }
      if (specHasLazyFcn && (isLazyParam(ps[i]) || (lazyThunkSyms.contains(ps[i]) && mayReturnLazy(g[i]))) && klSensitiveInCtx(g[i], x, new HashSet<>(), 0) && !actRef(d.getBody(), ps[i]) && levelInCtx(g[i], x) < (x.init ? 1 : 2) && assignTarget(g[i], x) == null) {
        String memo = nm("_A");
        o.append("V ").append(memo).append(" = ").append(lztArg(g[i], x)).append(";\n");
        e.m.put(ps[i], new BLzt(memo));
        c = c.live(memo);
        continue;
      }
      if (!NOFAST && !x.init && levelInCtx(g[i], x) < 2 && stParams.contains(ps[i]) && !exprHasLazyFcn(g[i]) && loc(g[i], x) == null && shapeOf(g[i], x, 0) == null) {
        String memo = nm("_A");
        o.append("V ").append(memo).append(" = ").append(ev(g[i], x)).append(";\n");
        TX tg = tv(g[i], x);
        e.m.put(ps[i], new BVal(memo, tg != null && tg.t.k != TS ? tg.t : null));
        c = c.live(memo);
        continue;
      }
      String memo = null;
      if (!NOFAST && levelInCtx(g[i], x) < (x.init ? 1 : 2)) {
        memo = nm("_A");
        o.append("V ").append(memo).append(" = VNONE;\n");
        c = c.live(memo);
      }
      e.m.put(ps[i], new BExpr(g[i], x.env, x.subst, memo));
    }
    act(d.getBody(), c.withSubst(e, baseSubst), k, o);
    curSite = outer;
    o.append("TL_SITE(").append(outer).append(");\n}\n");
  }

  sealed interface UnchItem {}
  record UnchVar(int vi) implements UnchItem {}
  record UnchFallback(ExprOrOpArgNode expr, Env env, Env subst, boolean enVar) implements UnchItem {}

  static String unchSlotInit(List<Integer> slots) {
    StringBuilder sb = new StringBuilder();
    for (int i = 0; i < slots.size(); i++) {
      if (i > 0) sb.append(", ");
      sb.append(slots.get(i));
    }
    return sb.toString();
  }

  void flattenUnchanged(ExprOrOpArgNode e, Ctx x, List<UnchItem> out, int depth) {
    if (depth > 32) { out.add(new UnchFallback(e, x.env, x.subst, false)); return; }
    if (e instanceof LabelNode l) { flattenUnchanged(unlabel(l), x, out, depth + 1); return; }
    if (e instanceof SubstInNode s) { flattenUnchanged(s.getBody(), pushSubst(s, x), out, depth + 1); return; }
    if (e instanceof OpApplNode a) {
      SymbolNode op = a.getOperator();
      if (op instanceof OpDeclNode d && d.getKind() == VariableDeclKind) {
        if (enSlotExpr(d, x) != null) {
          if (x.init) throw refuse("UNCHANGED in initial predicate", e);
          out.add(new UnchFallback(e, x.env, x.subst, true));
          return;
        }
        Bind sb = lookupSubst(d, x);
        if (sb instanceof BSubst bs) { flattenUnchanged(bs.e(), x.withSubst(bs.env(), bs.subst()), out, depth + 1); return; }
        Integer vio = varIndex.get(d);
        if (vio == null) throw refuse((substs.containsKey(d) ? "INSTANCE substitution for variable " : "unknown variable ") + d.getName(), e);
        if (x.init) throw refuse("UNCHANGED in initial predicate", e);
        out.add(new UnchVar(vio));
        return;
      }
      if (op instanceof OpDefNode d) {
        int oc = BuiltInOPs.getOpCode(d.getName());
        if (oc == OPCODE_tup) {
          for (ExprOrOpArgNode arg : a.getArgs()) flattenUnchanged(arg, x, out, depth + 1);
          return;
        }
        if (oc == 0 && a.getArgs().length == 0 && !isStd(d) && x.env.get(d) == null) {
          Object look = tool.lookup(d, Context.Empty, false);
          OpDefNode dd = look instanceof OpDefNode od ? od : d;
          if (dd.getKind() == UserDefinedOpKind && dd.getBody() != null) {
            flattenUnchanged(dd.getBody(), x.env(new Env(null)), out, depth + 1);
            return;
          }
        }
      }
      if (op instanceof FormalParamNode fp && a.getArgs().length == 0 && x.env.get(fp) instanceof BExpr be) {
        flattenUnchanged(be.e(), x.withSubst(be.env(), be.subst()), out, depth + 1);
        return;
      }
    }
    out.add(new UnchFallback(e, x.env, x.subst, false));
  }

  void emitUnchangedItems(List<UnchItem> items, int idx, Ctx x, K k, StringBuilder o) {
    if (idx == items.size()) { k.emit(o, x); return; }
    UnchItem it = items.get(idx);
    if (it instanceof UnchVar uv) {
      int vi0 = uv.vi();
      if (isFresh(vi0, x)) {
        List<Integer> slots = new ArrayList<>();
        List<Integer> bigAggs = new ArrayList<>();
        Ctx cx = x;
        int end = idx;
        while (end < items.size() && items.get(end) instanceof UnchVar u2 && isFresh(u2.vi(), cx)) {
          int vi = u2.vi();
          int b = vbase[vi];
          if (agg(vi)) {
            int n = vlay[vi].n;
            if (n <= 4 && b + n <= 65535) {
              for (int j = 0; j < n; j++) slots.add(b + j);
            } else {
              bigAggs.add(vi);
            }
          } else {
            if (b <= 65535) slots.add(b);
            else bigAggs.add(vi);
          }
          cx = cx.assign(vi);
          end++;
        }
        Collections.sort(slots);
        o.append("{ ");
        boolean useUs = slots.size() >= 3;
        if (useUs) {
          o.append("static const uint16_t _us[").append(slots.size()).append("] = {").append(unchSlotInit(slots)).append("}; tl_unchanged_set(s0, s1, _us, ").append(slots.size()).append(");");
        } else {
          for (int s : slots) o.append("s1[").append(s).append("] = s0[").append(s).append("]; ");
        }
        for (int vi : bigAggs) {
          int b = vbase[vi];
          if (agg(vi)) o.append("memcpy(s1 + ").append(b).append(", s0 + ").append(b).append(", ").append(vlay[vi].n).append(" * sizeof(V)); ");
          else o.append("s1[").append(b).append("] = s0[").append(b).append("]; ");
        }
        o.append("\n");
        emitUnchangedItems(items, end, cx, k, o);
        for (int vi : bigAggs) {
          int b = vbase[vi];
          if (agg(vi)) o.append("memset(s1 + ").append(b).append(", 0xFF, ").append(vlay[vi].n).append(" * sizeof(V)); ");
          else o.append("s1[").append(b).append("] = VNONE; ");
        }
        if (useUs) {
          o.append("tl_unchanged_clr(s1, _us, ").append(slots.size()).append("); }\n");
        } else {
          for (int s : slots) o.append("s1[").append(s).append("] = VNONE; ");
          o.append("}\n");
        }
        return;
      }
      if (!agg(vi0) && !typed(vi0) && vbase[vi0] <= 65535) {
        List<Integer> slots = new ArrayList<>();
        Ctx cx = x;
        int end = idx;
        while (end < items.size() && slots.size() < 64
            && items.get(end) instanceof UnchVar u2
            && !isFresh(u2.vi(), cx) && !agg(u2.vi()) && !typed(u2.vi()) && vbase[u2.vi()] <= 65535) {
          slots.add(vbase[u2.vi()]);
          cx = cx.assign(u2.vi());
          end++;
        }
        if (slots.size() >= 2) {
          o.append("{ static const uint16_t _us[").append(slots.size()).append("] = {").append(unchSlotInit(slots)).append("}; uint64_t _u_m;\nif (tl_unchanged_chk(s0, s1, _us, ").append(slots.size()).append(", &_u_m)) {\n");
          emitUnchangedItems(items, end, cx, k, o);
          o.append("if (_u_m) tl_unchanged_undo(s1, _us, _u_m);\n} }\n");
          return;
        }
      }
      if (agg(vi0)) {
        unchangedAgg(vi0, x, (oo, y) -> emitUnchangedItems(items, idx + 1, x.merge(y), k, oo), o);
        return;
      }
      int i = vbase[vi0];
      o.append("{ V _u_r = s0[").append(i).append("]; int _u_a = s1[").append(i).append("] == VNONE;\n");
      String eq = typed(vi0) ? "TQ" + vi0 + "(s1[" + i + "], s1[NS + " + i + "], _u_r, VNONE)" : "veq(s1[" + i + "], _u_r)";
      o.append("if (_u_a || ").append(eq).append(") {\nif (_u_a) s1[").append(i).append("] = _u_r;\n");
      emitUnchangedItems(items, idx + 1, x.assign(vi0), k, o);
      o.append("if (_u_a) s1[").append(i).append("] = VNONE;\n} }\n");
      return;
    }
    UnchFallback fb = (UnchFallback) it;
    Ctx fx = x.withSubst(fb.env(), fb.subst());
    if (fb.enVar()) {
      OpDeclNode d = (OpDeclNode) ((OpApplNode) fb.expr()).getOperator();
      String es = enSlotExpr(d, fx);
      String r = nm("_r"), as = nm("_as");
      o.append("{ V ").append(r).append(" = ").append(ev(fb.expr(), fx)).append(";\n");
      o.append("int ").append(as).append(" = ").append(es).append(" == VNONE;\n");
      o.append("if (").append(as).append(" || veq(").append(es).append(", ").append(r).append(")) {\n");
      o.append("if (").append(as).append(") ").append(es).append(" = ").append(r).append(";\n");
      emitUnchangedItems(items, idx + 1, x.live(r), k, o);
      o.append("if (").append(as).append(") ").append(es).append(" = VNONE;\n} }\n");
      return;
    }
    o.append("if (veq(").append(ev(fb.expr(), fx.prime())).append(", ").append(ev(fb.expr(), fx)).append(")) {\n");
    emitUnchangedItems(items, idx + 1, x, k, o);
    o.append("}\n");
  }

  void unchanged(ExprOrOpArgNode e, Ctx x, K k, StringBuilder o) {
    List<UnchItem> items = new ArrayList<>();
    flattenUnchanged(e, x, items, 0);
    emitUnchangedItems(items, 0, x, k, o);
  }

  String aggEq1(ExprOrOpArgNode a, ExprOrOpArgNode b, Ctx x) {
    if (boxedMode) return null;
    Loc la = loc(a, x);
    if (la == null || la.lay.kind == LLEAF || la.var < 0) return null;
    Lay sb = shapeOf(b, x, 0);
    if (sb == null || !sb.shapeKey().equals(la.lay.shapeKey())) return null;
    int vi = la.var, n = la.lay.n;
    String g = nm("_g"), f = nm("_gf"), gs = nm("_gs");
    StringBuilder ab = new StringBuilder();
    assignInto(la.lay, g, b, x, ab, f);
    boolean mayOot = mentions(ab, f);
    StringBuilder o = new StringBuilder("({ V " + g + "[" + n + "]; ");
    if (mayOot) o.append("int ").append(f).append(" = 0; V ").append(gs).append(" = VNONE; ");
    o.append(ab);
    if (mayOot) {
      failDepth++;
      try {
        o.append("if (__builtin_expect(").append(f).append(", 0)) { ").append(gs).append(" = ").append(evNorm(b, x)).append("; for (int _j = 0; _j < ").append(n).append("; _j++) ").append(g).append("[_j] = VOOT; } ");
      } finally {
        failDepth--;
      }
    }
    o.append("GQ").append(vi).append("(").append(la.arr).append(" + ").append(la.off).append(", ").append(la.arr).append("[NS + ").append(la.off).append("], ").append(g).append(", ").append(mayOot ? gs : "VNONE").append("); })");
    return o.toString();
  }

  String aggEq(ExprOrOpArgNode a, ExprOrOpArgNode b, Ctx x) {
    String r = aggEq1(a, b, x);
    return r != null ? r : aggEq1(b, a, x);
  }

  String guardCond(SemanticNode n, Ctx x) { return bo(n, x); }

  void guard(SemanticNode n, Ctx x, K k, StringBuilder o) {
    String cond = guardCond(n, x);
    o.append("if (").append(cond).append(") {\n");
    k.emit(o, x);
    o.append("}\n");
  }

  final Map<OpDefNode, Lay> activeRecShape = new HashMap<>();
  final Map<String, String> aggRecFns = new HashMap<>();
  final Set<String> aggRecSafe = new HashSet<>();
  int nAggRec = 0;

  boolean actRef(SemanticNode n, SymbolNode d) {
    if (n instanceof LabelNode l) return actRef(l.getBody(), d);
    if (n instanceof SubstInNode s) return actRef(s.getBody(), d);
    if (n instanceof LetInNode l) {
      if (actRef(l.getBody(), d)) return true;
      for (OpDefNode ld : l.getLets())
        if (ld.getArity() == 0 && ld.getBody() != null && actRef(l.getBody(), ld) && actRef(ld.getBody(), d)) return true;
      return false;
    }
    if (!(n instanceof OpApplNode a)) return false;
    if (a.getOperator() == d) return a.getArgs().length == 0;
    ExprOrOpArgNode[] g = a.getArgs();
    if (a.getOperator() instanceof FormalParamNode) {
      for (ExprOrOpArgNode b : g) if (actRef(b, d)) return true;
      return false;
    }
    if (!(a.getOperator() instanceof OpDefNode od)) return false;
    switch (BuiltInOPs.getOpCode(od.getName())) {
    case OPCODE_cl: case OPCODE_land: case OPCODE_dl: case OPCODE_lor:
      for (ExprOrOpArgNode b : g) if (actRef(b, d)) return true;
      return false;
    case OPCODE_be: case OPCODE_bf: case OPCODE_nop: case OPCODE_sa: case OPCODE_aa: return actRef(g[0], d);
    case OPCODE_implies: return actRef(g[1], d);
    case OPCODE_ite: return actRef(g[1], d) || actRef(g[2], d);
    case OPCODE_case:
      for (ExprOrOpArgNode b : g) if (b instanceof OpApplNode p && p.getArgs().length == 2 && actRef(p.getArgs()[1], d)) return true;
      return false;
    default: return false;
    }
  }

  boolean hasActBranch(SemanticNode n) {
    if (n == null) return false;
    if (n instanceof LabelNode l) return hasActBranch(l.getBody());
    if (n instanceof LetInNode l) return hasActBranch(l.getBody());
    if (!(n instanceof OpApplNode a)) return false;
    if (!(a.getOperator() instanceof OpDefNode d)) return false;
    int oc = BuiltInOPs.getOpCode(d.getName());
    if (oc == OPCODE_cl || oc == OPCODE_land) {
      for (ExprOrOpArgNode g : a.getArgs()) if (hasActBranch(g)) return true;
      return false;
    }
    if (oc == OPCODE_eq || oc == OPCODE_in || oc == OPCODE_unchanged || oc == OPCODE_noteq || oc == OPCODE_notin || oc == OPCODE_subseteq || oc == OPCODE_lnot || oc == OPCODE_bf) return false;
    if (oc == OPCODE_be) return hasActBranch(a.getArgs()[0]);
    if (oc == 0 && isStd(d)) return false;
    return true;
  }

  Lay emitAggTmp(Lay shape, String m, ExprOrOpArgNode rhs, Ctx c, StringBuilder o, String f) {
    if (!shape.hasBox()) {
      int[] savedBox = boxCount != null ? boxCount.clone() : null;
      StringBuilder fo = new StringBuilder();
      assignInto(shape, m, rhs, c, fo, f);
      if (fo.indexOf(f) < 0) {
        o.append("V ").append(m).append("[").append(shape.n).append("];\n").append(fo);
        return shape;
      }
      if (savedBox != null) System.arraycopy(savedBox, 0, boxCount, 0, savedBox.length);
    }
    Lay sk = skel(shape);
    StringBuilder fo = new StringBuilder();
    assignInto(sk, m, rhs, c, fo, f);
    o.append("V ").append(m).append("[").append(sk.n).append("]; int ").append(f).append(" = 0;\n").append(fo);
    o.append("if (").append(f).append(") tl_fail(75, \"internal: LET value outside its shape\");\n");
    return sk;
  }

  String aggRecFn(OpDefNode dd, Lay L, int aggIdx) {
    String key = dd.getName() + "@" + System.identityHashCode(dd) + ":" + L.key() + ":" + aggIdx;
    String fn = aggRecFns.get(key);
    if (fn != null) return fn;
    fn = canonUniqueId(usedUnitNames, "opAgg_" + safeShort(dd.getName().toString()) + "_", "opAgg:" + defKey(dd) + ":" + aggIdx + ":" + L.canonKey());
    aggRecFns.put(key, fn);
    FormalParamNode[] ps = dd.getParams();
    StringBuilder sig = new StringBuilder("int " + fn + "(V *s0, V *s1");
    Env en = new Env(null);
    List<String> lv = new ArrayList<>();
    for (int i = 0; i < ps.length; i++) {
      if (i == aggIdx) {
        sig.append(", const V *_ae");
        en.m.put(ps[i], new BLoc(new Loc(L, "_ae", "0", -1, false)));
      } else {
        String pn = "_ap" + i;
        sig.append(", V ").append(pn);
        en.m.put(ps[i], bv(pn));
        lv.add(pn);
      }
    }
    sig.append(", V *_out)");
    String sigStr = sig.toString();
    StringBuilder fb = new StringBuilder();
    fb.append(sigStr).append(" {\n  (void)s0; (void)s1;\n  int _af = 0;\n");
    int svFresh = fresh;
    fresh = maxLiveSuffix(lv);
    Ctx bx = new Ctx(en, false, false, null, lv, -1L, 0L, ++fnScope, true);
    s0Unsure++;
    try {
      assignInto(L, "_out", dd.getBody(), bx, fb, "_af");
    } finally {
      s0Unsure--;
      fresh = svFresh;
    }
    if (fb.indexOf("_af = 1") < 0) aggRecSafe.add(fn);
    fb.append("  return !_af;\n}\n");
    addUnit(new CodeUnit(fn, "opAgg:" + defBucketKey(dd), UnitKind.OP, sigStr, fb.toString()));
    return fn;
  }

  void assignInto(Lay L, String p, ExprOrOpArgNode e, Ctx x, StringBuilder o, String f) {
    if (e instanceof LetInNode l) {
      Ctx c = x;
      o.append("{\n");
      Set<SymbolNode> stLets = strictFirstLets(l, c);
      boolean bodyPure = pure(l.getBody(), new HashSet<>(), IMPURE);
      OpDefNode[] lets = l.getLets();
      int[] refs = letRefCounts(l);
      Set<SymbolNode> lzRefd = letRefdInLazy(l);
      boolean recInLet = specHasLazyFcn && hasRecDefInLet(l);
      for (int li = 0; li < lets.length; li++) {
        OpDefNode d = lets[li];
        if (d.getInRecursive()) { c = letRec(d, c); continue; }
        if (rfsBody(d) != null) { BRecFn rb = recFn(d, c); c = c.env(c.env.with(d, rb)); continue; }
        if (d.getArity() == 0 && d.getBody() != null && letPrimed(l, d, c)) {
          c = c.env(c.env.with(d, new BExpr(d.getBody(), c.env, c.subst, null)));
          continue;
        }
        if (d.getArity() == 0) {
          if (d.getBody() != null && resolveInfFcn(d.getBody(), c.env, c.subst, 0) != null) {
            Env en = c.env.with(d, null);
            en.m.put(d, new BLet(d, en, c.subst, null));
            c = c.env(en);
            continue;
          }
          if (d.getBody() != null && isLazyLet(d) && klSensitiveInCtx(d.getBody(), c, new HashSet<>(), 0)) {
            String m = nm("_L");
            o.append("V ").append(m).append(" = ").append(lztExpr(d.getBody(), c, lztFlagsExpr(d.getBody(), c, null))).append(";\n");
            Env en = c.env.with(d, null);
            en.m.put(d, new BLet(d, en, c.subst, null, null, false, false, false, List.of(), m));
            c = c.env(en).live(m);
            continue;
          }
          boolean lzTouch = d.getBody() != null && (mayBeLazyInCtx(d.getBody(), c, new HashSet<>(), 0) || klSensitiveInCtx(d.getBody(), c, new HashSet<>(), 0));
          boolean dPure = d.getBody() != null && pure(d.getBody(), new HashSet<>(), IMPURE);
          Lay sk = d.getBody() != null && dPure && bodyPure && !lzTouch && !exprHasLazyFcn(d.getBody(), c) ? shapeOf(d.getBody(), c, 0) : null;
          if (sk != null && sk.kind != LLEAF && stLets.contains(d)) {
            String m = nm("_Lg"), lf = m + "f";
            Lay want = sk.shapeKey().equals(L.shapeKey()) ? L : sk;
            Lay ul = emitAggTmp(want, m, d.getBody(), c, o, lf);
            Env en = c.env.with(d, null);
            en.m.put(d, new BLoc(new Loc(ul, m, "0", -1, false)));
            c = c.env(en);
            continue;
          }
          String t;
          boolean noThunk = lzTouch || lzRefd.contains(d) || recInLet;
          if (!lzTouch && !exprHasLazyFcn(d.getBody(), c) && dPure && bodyPure && stLets.contains(d) && d.getBody() != null && loc(d.getBody(), c) == null && shapeOf(d.getBody(), c, 0) == null) {
            String m = nm("_L");
            o.append("V ").append(m).append(" = ").append(ev(d.getBody(), c)).append(";\n");
            Env en = c.env.with(d, null);
            en.m.put(d, bv(m));
            c = c.env(en).live(m);
          } else if (!NOFAST && !noThunk && d.getBody() != null && (t = thunk(d.getBody(), c, o, refs[li] >= 2 ? 0 : LETMIN)) != null) {
            o.append("\n");
            Env en = c.env.with(d, null);
            en.m.put(d, new BLet(d, en, c.subst, t + "->memo", t, c.primed, c.init, lastS1, lastDeps));
            c = c.env(en).live(t + "->memo");
          } else {
            String m = nm("_L");
            o.append("V ").append(m).append(" = VNONE;\n");
            Env en = c.env.with(d, null);
            en.m.put(d, new BLet(d, en, c.subst, m, c.at));
            c = c.env(en).live(m);
          }
        } else {
          Env en = c.env.with(d, null);
          en.m.put(d, new BLetFn(d, en, c.subst));
          c = c.env(en);
        }
      }
      assignInto(L, p, l.getBody(), c, o, f);
      o.append("}\n");
      return;
    }
    if (e instanceof OpApplNode a && a.getOperator() instanceof OpDefNode d) {
      int oc = BuiltInOPs.getOpCode(d.getName());
      ExprOrOpArgNode[] g = a.getArgs();
      if (oc == OPCODE_ite) {
        o.append("if (").append(bo(g[0], x)).append(") {\n");
        assignInto(L, p, g[1], x, o, f);
        o.append("} else {\n");
        assignInto(L, p, g[2], x, o, f);
        o.append("}\n");
        return;
      }
    }
    Loc src = loc(e, x);
    if (src != null && src.lay.shapeKey().equals(L.shapeKey())) { copyConv(src, L, p, o, f); return; }
    if (L.kind == LLEAF) {
      if (L.t == null) o.append(p).append("[0] = ").append(evNorm(e, x)).append(";\n");
      else {
        String raw = rawOfT(L.t, e, x, "_sd");
        if (raw.contains("_sd"))
          o.append("if (!").append(f).append(") { V _sd = VNONE; ").append(p).append("[0] = ").append(raw).append("; if (").append(p).append("[0] == VOOT) ").append(f).append(" = 1; }\n");
        else
          o.append("if (!").append(f).append(") ").append(p).append("[0] = ").append(raw).append(";\n");
      }
      return;
    }
    if (e instanceof OpApplNode a && a.getOperator() instanceof OpDefNode d) {
      int oc = BuiltInOPs.getOpCode(d.getName());
      ExprOrOpArgNode[] g = a.getArgs();
      if (oc == OPCODE_exc) {
        Loc b = loc(g[0], x);
        Lay bs = b != null ? b.lay : shapeOf(g[0], x, 0);
        boolean ok = bs != null && bs.shapeKey().equals(L.shapeKey());
        for (int i = 1; i < g.length && ok; i++) ok = excOk(L, ((OpApplNode) ((OpApplNode) g[i]).getArgs()[0]).getArgs(), 0);
        if (ok) {
          StringBuilder bb = new StringBuilder();
          if (b != null) copyConv(b, L, p, bb, f);
          else assignInto(L, p, g[0], x, bb, f);
          o.append(bb);
          boolean prevFail = mentions(bb, f);
          for (int i = 1; i < g.length; i++) {
            ExprOrOpArgNode[] pa = ((OpApplNode) g[i]).getArgs();
            ExprOrOpArgNode[] path = ((OpApplNode) pa[0]).getArgs();
            StringBuilder cb = new StringBuilder();
            excInto(L, p, path, 0, pa[1], x, cb, f, b != null && !b.chk && i == 1);
            if (prevFail) o.append("if (!").append(f).append(") {\n").append(cb).append("}\n");
            else o.append(cb);
            prevFail = prevFail || mentions(cb, f);
          }
          return;
        }
      }
      if (oc == OPCODE_fc && L.kind == LFCN) {
        if (isClosedConst(a, x) && pure(a, new HashSet<>(), SIDE_EFFECTS) && probeSafe(a)) {
          EvalRes er = evalConstCap(a);
          if (er.err() != null) { o.append("(void)").append(deferredFail(null, false)).append(";\n"); return; }
          if (er.val() != null && smallVal(er.val(), new int[]{MAX_CONST_NODES}, false)) {
            try { er.val().fingerPrint(0L); } catch (RuntimeException | StackOverflowError ex) {
              o.append("(void)").append(deferredFail(null, false)).append(";\n");
              return;
            }
          }
        }
        FormalParamNode[][] ps = a.getBdedQuantSymbolLists();
        ExprNode[] bs = a.getBdedQuantBounds();
        boolean[] tup = a.isBdedQuantATuple();
        tlc2.value.impl.Value dv = x.subst == null && levelOfNode(bs[0]) == 0 && stateFree(bs[0], new HashSet<>()) ? constEval(bs[0]) : null;
        if (ps.length == 1 && !tup[0] && ps[0].length == 1 && dv != null && domUniv(dv) == L.dom) {
          String k = nm("_k"), xv = nm("_x");
          Ty et = L.dom.comps != null ? null : L.dom.ints ? tInt(L.dom.lo, L.dom.lo + L.dom.n - 1) : new Ty(TE, 0, 0, L.dom, null);
          o.append("for (uint32_t ").append(k).append(" = 0; ").append(k).append(" < ").append(L.dom.n).append("u; ").append(k).append("++) { V ").append(xv).append(" = ").append(L.dom.hid).append("v[").append(k).append("];\n");
          BVal kbv = new BVal(xv, et, null, null, false, null, null, null, false, null, null, -1, L.dom, k, x.scope);
          Ctx kx = x.env(x.env.with(ps[0][0], kbv)).live(xv);
          assignInto(L.el, "(" + p + " + " + k + " * " + L.el.n + ")", g[0], kx, o, f);
          o.append("}\n");
          return;
        }
      }
      if (oc == OPCODE_rc && L.kind == LREC && g.length == L.fn.size()) {
        Map<String, ExprOrOpArgNode> fs = new HashMap<>();
        for (ExprOrOpArgNode q : g) {
          ExprOrOpArgNode[] pa = ((OpApplNode) q).getArgs();
          if (pa[0] instanceof StringNode sn) fs.put(atomOf(new StringValue(sn.getRep())), pa[1]);
        }
        if (fs.keySet().equals(new HashSet<>(L.fn))) {
          List<ExprOrOpArgNode> order = new ArrayList<>();
          for (ExprOrOpArgNode q : g) order.add(q);
          for (ExprOrOpArgNode q : order) {
            ExprOrOpArgNode[] pa = ((OpApplNode) q).getArgs();
            int fi = L.fn.indexOf(atomOf(new StringValue(((StringNode) pa[0]).getRep())));
            assignInto(L.fl.get(fi), "(" + p + " + " + L.foff(fi) + ")", pa[1], x, o, f);
          }
          return;
        }
      }
    }
    if (e instanceof OpApplNode a && L.kind != LLEAF && inlining < 20) {
      SymbolNode op = a.getOperator();
      if (op instanceof FormalParamNode fp && a.getArgs().length == 0 && x.env.get(fp) instanceof BExpr be) { assignInto(L, p, be.e(), x.withSubst(be.env(), be.subst()), o, f); return; }
      if (op instanceof OpDefNode d && BuiltInOPs.getOpCode(d.getName()) == 0 && d.getKind() == UserDefinedOpKind && !isStd(d) && x.env.get(d) == null) {
        Object look = tool.lookup(d, Context.Empty, false);
        OpDefNode dd = look instanceof OpDefNode od ? od : d;
        if (dd.getBody() != null && dd.getArity() == a.getArgs().length) {
          boolean ho = false;
          for (FormalParamNode q : dd.getParams()) ho |= q.getArity() > 0;
          if (!ho && dd.getInRecursive()) {
            ExprOrOpArgNode[] g = a.getArgs();
            int aggIdx = -1;
            for (int i = 0; i < g.length; i++) {
              Lay gs = shapeOf(g[i], x, 0);
              if (gs != null && gs.shapeKey().equals(L.shapeKey())) { aggIdx = i; break; }
            }
            if (aggIdx >= 0 && shapeOf(e, x, 0) != null) {
              String fn = aggRecFn(dd, L, aggIdx);
              o.append("{\n");
              String aptr;
              Loc gl = loc(g[aggIdx], x);
              if (gl != null && gl.lay.key().equals(L.key()) && !gl.chk) {
                aptr = "(" + gl.arr + ") + (" + gl.off + ")";
              } else {
                String tmp = nm("_at");
                o.append("V ").append(tmp).append("[").append(L.n).append("];\n");
                assignInto(L, tmp, g[aggIdx], x, o, f);
                aptr = tmp;
              }
              StringBuilder call = new StringBuilder((aggRecSafe.contains(fn) ? "" : "if (!") + fn + "(" + (x.primed ? "s1" : "s0") + ", " + (x.primed ? "NULL" : "s1"));
              for (int i = 0; i < g.length; i++) {
                if (i == aggIdx) call.append(", ").append(aptr);
                else {
                  String av = nm("_ra");
                  o.append("V ").append(av).append(" = ").append(ev(g[i], x)).append(";\n");
                  call.append(", ").append(av);
                }
              }
              if (aggRecSafe.contains(fn)) call.append(", ").append(p).append(");\n");
              else call.append(", ").append(p).append(")) ").append(f).append(" = 1;\n");
              o.append(call).append("}\n");
              return;
            }
          }
          if (!ho && !dd.getInRecursive() && shapeOf(e, x, 0) != null) {
            ExprOrOpArgNode[] g = a.getArgs();
            FormalParamNode[] ps = dd.getParams();
            Env en = new Env(null);
            List<String> lv = new ArrayList<>(x.live);
            o.append("{\n");
            boolean[] st = strictParams(dd);
            for (int i = 0; i < ps.length; i++) {
              Loc gl = loc(g[i], x);
              if (gl != null && gl.lay.kind != LLEAF) { en.m.put(ps[i], new BLoc(gl)); continue; }
              Lay gs = shapeOf(g[i], x, 0);
              if (gs != null && gs.kind != LLEAF && st[i]) {
                String m = nm("_ag"), lf = m + "f";
                Lay want = gs.shapeKey().equals(L.shapeKey()) ? L : gs;
                Lay ul = emitAggTmp(want, m, g[i], x, o, lf);
                en.m.put(ps[i], new BLoc(new Loc(ul, m, "0", -1, false)));
                continue;
              }
              String th;
              if (!st[i] && !safe(g[i], x) && (th = thunk(g[i], x, o)) != null) { en.m.put(ps[i], new BThunk(th)); lv.add(th + "->memo"); continue; }
              String c = nm("_a");
              o.append("V ").append(c).append(" = ").append(ev(g[i], x)).append(";\n");
              TX tg = tv(g[i], x);
              en.m.put(ps[i], new BVal(c, tg != null && tg.t.k != TS ? tg.t : null));
              lv.add(c);
            }
            inlining++;
            try {
              assignInto(L, p, dd.getBody(), new Ctx(en, x.primed, x.init, x.at, lv, -1L, 0L, x.scope), o, f);
            } finally {
              inlining--;
            }
            o.append("}\n");
            return;
          }
        }
      }
    }
    layIds(L);
    o.append("if (!LU_").append(L.hid).append("(").append(evNorm(e, x)).append(", ").append(p).append(")) ").append(f).append(" = 1;\n");
  }

  Lay skel(Lay l) {
    switch (l.kind) {
    case LLEAF: return new Lay(LLEAF, null, null, null, null, null, 1, null, true);
    case LFCN: { Lay e = skel(l.el); return new Lay(LFCN, null, l.dom, e, null, null, e.n * l.dom.n, null, true); }
    default: {
      List<Lay> fs = new ArrayList<>();
      int n = 0;
      for (Lay f : l.fl) { Lay k = skel(f); fs.add(k); n += k.n; }
      return new Lay(LREC, null, null, null, l.fn, fs, n, null, true);
    }
    }
  }


  Lay shapeOf(SemanticNode e, Ctx x, int depth) {
    if (depth > 32 || boxedMode || !hasAnyAgg()) return null;
    if (e instanceof LetInNode l) {
      Ctx c = x;
      for (OpDefNode d : l.getLets()) {
        if (d.getInRecursive() || d.getArity() != 0) continue;
        Lay ds = d.getBody() != null ? shapeOf(d.getBody(), c, depth + 1) : null;
        Env en = c.env.with(d, ds != null && ds.kind != LLEAF ? new BLoc(new Loc(ds, "0", "0", -1, false)) : bv("0"));
        c = c.env(en);
      }
      return shapeOf(l.getBody(), c, depth + 1);
    }
    Loc l = loc(e, x);
    if (l != null) return l.lay.kind == LLEAF ? null : l.lay;
    if (!(e instanceof OpApplNode a)) return null;
    SymbolNode op = a.getOperator();
    ExprOrOpArgNode[] g = a.getArgs();
    if (op instanceof FormalParamNode fp) return g.length == 0 && x.env.get(fp) instanceof BExpr be ? shapeOf(be.e(), x.withSubst(be.env(), be.subst()), depth + 1) : null;
    if (!(op instanceof OpDefNode d)) return null;
    int oc = BuiltInOPs.getOpCode(d.getName());
    if (oc == OPCODE_exc) {
      Lay b = shapeOf(g[0], x, depth + 1);
      if (b == null) return null;
      for (int i = 1; i < g.length; i++) if (!excOk(b, ((OpApplNode) ((OpApplNode) g[i]).getArgs()[0]).getArgs(), 0)) return null;
      return b;
    }
    if (oc == OPCODE_ite) {
      Lay p = shapeOf(g[1], x, depth + 1), q = shapeOf(g[2], x, depth + 1);
      if (p == null || q == null || !p.shapeKey().equals(q.shapeKey())) return null;
      return p.key().equals(q.key()) ? p : !p.hasBox() ? p : !q.hasBox() ? q : skel(p);
    }
    if (oc == OPCODE_fc) {
      FormalParamNode[][] ps = a.getBdedQuantSymbolLists();
      ExprNode[] bs = a.getBdedQuantBounds();
      boolean[] tup = a.isBdedQuantATuple();
      if (x.subst == null && ps.length == 1 && !tup[0] && ps[0].length == 1 && levelOfNode(bs[0]) == 0 && stateFree(bs[0], new HashSet<>())) {
        Univ du = domUniv(constEval(bs[0]));
        if (du != null) {
          Lay el = shapeOf(g[0], x.bindVal(ps[0][0], "0"), depth + 1);
          if (el == null) el = new Lay(LLEAF, null, null, null, null, null, 1, null, true);
          return new Lay(LFCN, null, du, el, null, null, du.n * el.n, null, true);
        }
      }
      return null;
    }
    if (oc == OPCODE_rc && g.length > 0) {
      TreeMap<String, Lay> m = new TreeMap<>(this::atomCmp);
      for (ExprOrOpArgNode q : g) {
        ExprOrOpArgNode[] pa = ((OpApplNode) q).getArgs();
        if (!(pa[0] instanceof StringNode sn)) return null;
        String k = atomOf(new StringValue(sn.getRep()));
        if (k == null || m.containsKey(k)) return null;
        Lay fl = shapeOf(pa[1], x, depth + 1);
        m.put(k, fl != null ? fl : new Lay(LLEAF, null, null, null, null, null, 1, null, true));
      }
      int n = 0;
      for (Lay fl : m.values()) n += fl.n;
      return new Lay(LREC, null, null, null, new ArrayList<>(m.keySet()), new ArrayList<>(m.values()), n, null, true);
    }
    if (oc != 0 || d.getKind() != UserDefinedOpKind || isStd(d) || x.env.get(d) != null) return null;
    Object look = tool.lookup(d, Context.Empty, false);
    OpDefNode dd = look instanceof OpDefNode od ? od : d;
    if (dd.getBody() == null || dd.getArity() != g.length) return null;
    if (dd.getInRecursive()) {
      Lay act = activeRecShape.get(dd);
      if (act != null) {
        for (int i = 0; i < g.length; i++) {
          Lay gs = shapeOf(g[i], x, depth + 1);
          if (gs != null && gs.shapeKey().equals(act.shapeKey())) return act;
        }
        return null;
      }
      FormalParamNode[] ps = dd.getParams();
      for (FormalParamNode p : ps) if (p.getArity() > 0) return null;
      int aggIdx = -1;
      Lay argL = null;
      for (int i = 0; i < g.length; i++) {
        Lay gs = shapeOf(g[i], x, depth + 1);
        if (gs != null && gs.kind != LLEAF) { aggIdx = i; argL = gs; break; }
      }
      if (aggIdx < 0) return null;
      Env en = new Env(null);
      for (int i = 0; i < ps.length; i++) en.m.put(ps[i], i == aggIdx ? new BLoc(new Loc(argL, "0", "0", -1, false)) : bv("0"));
      activeRecShape.put(dd, argL);
      Lay res;
      try {
        res = shapeOf(dd.getBody(), new Ctx(en, x.primed, x.init, null, x.live, -1L, 0L, x.scope), depth + 1);
      } finally {
        activeRecShape.remove(dd);
      }
      return res != null && res.shapeKey().equals(argL.shapeKey()) ? argL : null;
    }
    Env en = new Env(null);
    FormalParamNode[] ps = dd.getParams();
    for (int i = 0; i < ps.length; i++) {
      if (ps[i].getArity() > 0) return null;
      Loc gl = loc(g[i], x);
      if (gl != null && gl.lay.kind != LLEAF) { en.m.put(ps[i], new BLoc(gl)); continue; }
      Lay gs = shapeOf(g[i], x, depth + 1);
      en.m.put(ps[i], gs != null && gs.kind != LLEAF ? new BLoc(new Loc(gs, "0", "0", -1, false)) : bv("0"));
    }
    return shapeOf(dd.getBody(), new Ctx(en, x.primed, x.init, null, x.live, -1L, 0L, x.scope), depth + 1);
  }

  void copyConv(Loc src, Lay dst, String p, StringBuilder o, String f) {
    if (src.lay.key().equals(dst.key())) { copyFrom(src, p, dst.n, o); return; }
    String sp = nm("_cp");
    if (!src.chk) o.append("{ const V *").append(sp).append(" = (").append(src.arr).append(") + (").append(src.off).append(");\n");
    else o.append("{ int _co = ").append(src.off).append("; if (RV(").append(src.arr).append(", _co) == VOOT) tl_oot(tl_spec.slotnames[_co]); const V *").append(sp).append(" = (").append(src.arr).append(") + _co;\n");
    conv(src.lay, sp, dst, p, o, f);
    o.append("}\n");
  }

  void conv(Lay a, String ap, Lay b, String bp, StringBuilder o, String f) {
    if (a.key().equals(b.key())) { o.append("memcpy(").append(bp).append(", ").append(ap).append(", ").append(a.n).append(" * sizeof(V));\n"); return; }
    switch (a.kind) {
    case LFCN: {
      String k = nm("_k");
      o.append("for (uint32_t ").append(k).append(" = 0; ").append(k).append(" < ").append(a.dom.n).append("u; ").append(k).append("++) {\n");
      conv(a.el, "(" + ap + " + " + k + " * " + a.el.n + ")", b.el, "(" + bp + " + " + k + " * " + b.el.n + ")", o, f);
      o.append("}\n");
      return;
    }
    case LREC:
      for (int i = 0; i < a.fl.size(); i++) conv(a.fl.get(i), "(" + ap + " + " + a.foff(i) + ")", b.fl.get(i), "(" + bp + " + " + b.foff(i) + ")", o, f);
      return;
    default: {
      String v = a.t == null ? "(" + ap + ")[0]" : boxRawT(a.t, "(" + ap + ")[0]");
      if (b.t == null) o.append("(").append(bp).append(")[0] = ").append(v).append(";\n");
      else o.append("{ V _sd = VNONE; (").append(bp).append(")[0] = ").append(unboxT(b.t, v, "_sd")).append("; if ((").append(bp).append(")[0] == VOOT) ").append(f).append(" = 1; }\n");
    }
    }
  }

  void copyFrom(Loc src, String p, int n, StringBuilder o) {
    if (!src.chk) { o.append("memcpy(").append(p).append(", (").append(src.arr).append(") + (").append(src.off).append("), ").append(n).append(" * sizeof(V));\n"); return; }
    o.append("{ int _co = ").append(src.off).append("; if (RV(").append(src.arr).append(", _co) == VOOT) tl_oot(tl_spec.slotnames[_co]); memcpy(").append(p).append(", (").append(src.arr).append(") + _co, ").append(n).append(" * sizeof(V)); }\n");
  }

  boolean excOk(Lay L, ExprOrOpArgNode[] path, int pi) {
    if (pi == path.length) return true;
    if (L.kind == LLEAF) return L.t == null;
    if (L.kind == LFCN) return excOk(L.el, path, pi + 1);
    if (!(path[pi] instanceof StringNode sn)) return false;
    int fi = L.fn.indexOf(atomOf(new StringValue(sn.getRep())));
    return fi < 0 || excOk(L.fl.get(fi), path, pi + 1);
  }

  void excInto(Lay L, String p, ExprOrOpArgNode[] path, int pi, ExprOrOpArgNode val, Ctx x, StringBuilder o, String f, boolean fromS0) {
    if (pi == path.length) {
      Ctx c = x;
      if (usesAt(val)) {
        String at = nm("_at");
        String atKey = x.scope + ":" + at;
        TX prevAtTx = atTx.remove(atKey);
        boolean prevUsedAt = usedAt.remove(at);
        if (L.kind == LLEAF && L.t != null) atTx.put(atKey, txOfRaw(L.t, p + "[0]", fromS0));
        c = x.at(at).live(at);
        StringBuilder body = new StringBuilder();
        try {
          assignInto(L, p, val, c, body, f);
          if (usedAt.contains(at) || mentions(body, at)) {
            o.append("{ V ").append(at).append(" = ").append(L.kind == LLEAF ? boxLeaf(L, p + "[0]") : lb(L) + "(" + p + ")").append(";\n")
             .append(body).append("}\n");
          } else {
            o.append(body);
          }
        } finally {
          if (prevAtTx != null) atTx.put(atKey, prevAtTx);
          else atTx.remove(atKey);
          if (prevUsedAt) usedAt.add(at);
          else usedAt.remove(at);
        }
        return;
      }
      assignInto(L, p, val, c, o, f);
      return;
    }
    if (L.kind == LFCN) {
      String dp = directPos(L.dom, path[pi], x);
      if (dp != null) {
        excInto(L.el, "(" + p + " + " + dp + " * " + L.el.n + ")", path, pi + 1, val, x, o, f, fromS0);
        return;
      }
      String q = nm("_p");
      o.append("{ int ").append(q).append(" = ").append(posAny(L.dom, path[pi], x)).append("; if (").append(q).append(" >= 0) {\n");
      excInto(L.el, "(" + p + " + " + q + " * " + L.el.n + ")", path, pi + 1, val, x, o, f, fromS0);
      o.append("} }\n");
      return;
    }
    if (L.kind == LREC) {
      int fi = L.fn.indexOf(atomOf(new StringValue(((StringNode) path[pi]).getRep())));
      if (fi >= 0) excInto(L.fl.get(fi), "(" + p + " + " + L.foff(fi) + ")", path, pi + 1, val, x, o, f, fromS0);
      return;
    }
    if (L.t != null) return;
    int k = path.length - pi;
    String at = nm("_at");
    String atKey = x.scope + ":" + at;
    TX prevAtTx = atTx.remove(atKey);
    try {
      if (k == 1) {
        String pos = nm("_pos");
        o.append("{ uint32_t ").append(pos).append("; V ").append(at).append(" = fcn_select1_pos(").append(p).append("[0], ").append(ev(path[pi], x)).append(", &").append(pos).append(");\n");
        o.append("if (").append(at).append(" != VNONE) ").append(p).append("[0] = fcn_update1_pos(").append(p).append("[0], ").append(pos).append(", ").append(ev(val, x.at(at).live(at))).append("); }\n");
        return;
      }
      String pv = nm("_pv");
      o.append("{ V ").append(pv).append("[").append(k).append("]; ");
      for (int i = pi; i < path.length; i++) o.append(pv).append("[").append(i - pi).append("] = ").append(ev(path[i], x)).append("; ");
      o.append("V ").append(at).append(" = fcn_select(").append(p).append("[0], ").append(pv).append(", ").append(k).append(");\n");
      o.append("if (").append(at).append(" != VNONE) ").append(p).append("[0] = fcn_update(").append(p).append("[0], ").append(pv).append(", ").append(k).append(", ").append(ev(val, x.at(at).live(at))).append("); }\n");
    } finally {
      if (prevAtTx != null) atTx.put(atKey, prevAtTx);
    }
  }

  void commitAgg(int vi, String t, String g, String gs, Ctx x, K k, StringBuilder o) {
    int b = vbase[vi], n = vlay[vi].n;
    if (isFresh(vi, x)) {
      o.append("memcpy(").append(t).append(" + ").append(b).append(", ").append(g).append(", ").append(n).append(" * sizeof(V)); ");
      if (!gs.equals("VNONE")) o.append(t).append("[NS + ").append(b).append("] = ").append(gs).append(";\n");
      else o.append("\n");
      k.emit(o, x.assign(vi));
      o.append("memset(").append(t).append(" + ").append(b).append(", 0xFF, ").append(n).append(" * sizeof(V));\n");
      return;
    }
    String as = nm("_as");
    o.append("int ").append(as).append(" = ").append(t).append("[").append(b).append("] == VNONE;\n");
    o.append("if (").append(as).append(" || GQ").append(vi).append("(").append(t).append(" + ").append(b).append(", ").append(t).append("[NS + ").append(b).append("], ").append(g).append(", ").append(gs).append(")) {\n");
    o.append("if (").append(as).append(") { memcpy(").append(t).append(" + ").append(b).append(", ").append(g).append(", ").append(n).append(" * sizeof(V)); ").append(t).append("[NS + ").append(b).append("] = ").append(gs).append("; }\n");
    k.emit(o, x.assign(vi));
    o.append("if (").append(as).append(") memset(").append(t).append(" + ").append(b).append(", 0xFF, ").append(n).append(" * sizeof(V));\n}\n");
  }

  void assignAgg(int vi, ExprOrOpArgNode rhs, Ctx x, K k, StringBuilder o) {
    if (!x.init && !(rhs instanceof OpApplNode ra && ra.getOperator() instanceof OpDeclNode)) writes[vi]++;
    String t = target(x), g = nm("_g"), f = nm("_gf"), gs = nm("_gs");
    int b = vbase[vi], n = vlay[vi].n;
    StringBuilder ab = new StringBuilder();
    assignInto(vlay[vi], g, rhs, x, ab, f);
    boolean mayOot = mentions(ab, f);
    String fb = null;
    if (mayOot) {
      failDepth++;
      try { fb = evNorm(rhs, x); } finally { failDepth--; }
    }
    boolean direct = isFresh(vi, x) && !x.init && !mentions(ab, "s1") && !mentions(ab, "TL_TH") && !mentions(ab, "TL_THP")
      && (fb == null || (!mentions(new StringBuilder(fb), "s1") && !mentions(new StringBuilder(fb), "TL_TH") && !mentions(new StringBuilder(fb), "TL_THP")));
    if (direct) {
      o.append("{ V *").append(g).append(" = s1 + ").append(b).append(";\n");
      if (mayOot) { layIds(vlay[vi]); o.append("int ").append(f).append(" = 0;\n"); }
      o.append(ab);
      if (mayOot) o.append("if (__builtin_expect(").append(f).append(", 0)) { V _fv = ").append(fb).append("; if (!LU_").append(vlay[vi].hid).append("(_fv, ").append(g).append(")) { s1[NS + ").append(b).append("] = _fv; for (int _j = 0; _j < ").append(n).append("; _j++) s1[").append(b).append(" + _j] = VOOT; } }\n");
      k.emit(o, x.assign(vi));
      o.append("memset(s1 + ").append(b).append(", 0xFF, ").append(n).append(" * sizeof(V)); }\n");
      return;
    }
    o.append("{ V ").append(g).append("[").append(n).append("]; ");
    if (mayOot) { layIds(vlay[vi]); o.append("int ").append(f).append(" = 0; V ").append(gs).append(" = VNONE;\n"); }
    else o.append("\n");
    o.append(ab);
    if (mayOot) o.append("if (__builtin_expect(").append(f).append(", 0)) { V _fv = ").append(fb).append("; if (!LU_").append(vlay[vi].hid).append("(_fv, ").append(g).append(")) { ").append(gs).append(" = _fv; for (int _j = 0; _j < ").append(n).append("; _j++) ").append(g).append("[_j] = VOOT; } }\n");
    commitAgg(vi, t, g, mayOot ? gs : "VNONE", x, k, o);
    o.append("}\n");
  }

  boolean tryDirectInAgg(int vi, ExprOrOpArgNode set, Ctx x, K kk, boolean fresh, StringBuilder o) {
    if (NOFAST || boxedMode || x.subst != null) return false;
    Lay ly = vlay[vi];
    if (ly.kind != LFCN || ly.el.kind != LLEAF || ly.el.t == null) return false;
    if (!(set instanceof OpApplNode a) || !(a.getOperator() instanceof OpDefNode d) || BuiltInOPs.getOpCode(d.getName()) != OPCODE_sof) return false;
    ExprOrOpArgNode[] g = a.getArgs();
    if (levelOfNode(g[0]) != 0 || levelOfNode(g[1]) != 0 || !stateFree(g[0], new HashSet<>()) || !stateFree(g[1], new HashSet<>()) || !pure(g[0], new HashSet<>()) || !pure(g[1], new HashSet<>())) return false;
    Univ dom = domUniv(constEval(g[0]));
    if (dom == null || dom != ly.dom) return false;
    tlc2.value.impl.Value rv = constEval(g[1]);
    if (rv == null) return false;
    Ty et = ly.el.t;
    int rcard = -1;
    String ixVar = nm("_ix");
    String qVar = nm("_q");
    String elemExpr = null;
    if (et.k == TB) {
      if (rv instanceof SetEnumValue se) {
        if (!safeNormalize(se)) return false;
        boolean ok = true;
        for (int i = 0; i < se.elems.size(); i++) if (!(se.elems.elementAt(i) instanceof BoolValue)) { ok = false; break; }
        if (ok) {
          rcard = se.elems.size();
          if (rcard == 2) elemExpr = ixVar + "[" + qVar + "]";
          else if (rcard == 1) elemExpr = ((BoolValue) se.elems.elementAt(0)).val ? "1u" : "0u";
          else elemExpr = "0u";
        }
      }
    } else if (et.k == TI) {
      if (rv instanceof IntervalValue || rv instanceof SetEnumValue) {
        if (rv instanceof SetEnumValue se0 && !safeNormalize(se0)) return false;
        if (rv instanceof SetEnumValue se1 && se1.elems.size() == 0) { rcard = 0; elemExpr = "0u"; }
        else {
          Univ ru = setUniv(rv, 1 << 16);
          if (ru != null && ru.ints && ru.lo >= et.lo && ru.lo + ru.n - 1 <= et.hi && (rv instanceof IntervalValue || ((SetEnumValue) rv).elems.size() == ru.n)) {
            rcard = ru.n;
            long off = ru.lo - et.lo;
            elemExpr = off == 0 ? ixVar + "[" + qVar + "]" : "(" + ixVar + "[" + qVar + "] + " + off + "u)";
          }
        }
      }
    } else if (et.k == TE) {
      if (rv instanceof SetEnumValue se0) {
        if (!safeNormalize(se0)) return false;
        if (se0.elems.size() == 0) { rcard = 0; elemExpr = "0u"; }
        else {
          Univ ru = setUniv(se0, 1 << 16);
          if (ru != null && !ru.ints && ru.at != null) { rcard = ru.n; elemExpr = ru.hid + "a[" + ixVar + "[" + qVar + "]]"; }
        }
      }
    } else if (et.k == TS) {
      if (g[1] instanceof OpApplNode ra && ra.getOperator() instanceof OpDefNode rd && BuiltInOPs.getOpCode(rd.getName()) == OPCODE_subset) {
        tlc2.value.impl.Value rsv = constEval(ra.getArgs()[0]);
        Univ ru = setUnivTS(rsv, MAXVU);
        if (ru != null && ru == et.fixed && ru.n <= 12 && (!ru.ints || rsv instanceof IntervalValue || (rsv instanceof SetEnumValue se && safeNormalize(se) && se.elems.size() == ru.n))) {
          rcard = 1 << ru.n; elemExpr = ru.n < 3 ? ixVar + "[" + qVar + "]" : subsetOrder(ru.n) + "[" + ixVar + "[" + qVar + "]]";
        }
      }
    }
    if (rcard < 0 || elemExpr == null) return false;
    long total = 1;
    if (rcard == 0) total = 0;
    else {
      for (int i = 0; i < dom.n; i++) {
        if (total > (1L << 28) / rcard) return false;
        total *= rcard;
      }
    }
    String t = target(x), gv = nm("_g"), cVar = nm("_c"), rm = nm("_rm");
    int b = vbase[vi], n = ly.n;
    layIds(ly);
    if (!fresh) o.append("if (").append(t).append("[").append(b).append("] == VNONE) {\n");
    if (total > 0) {
      o.append("{ V ").append(gv).append("[").append(n).append("]; uint32_t ").append(ixVar).append("[").append(n).append("] = {0};\n");
      o.append("for (uint64_t ").append(cVar).append(" = 0; ").append(cVar).append(" < ").append(total).append("ull; ").append(cVar).append("++) {\n");
      o.append("for (uint32_t ").append(qVar).append(" = 0; ").append(qVar).append(" < ").append(n).append("u; ").append(qVar).append("++) ").append(gv).append("[").append(qVar).append("] = ").append(elemExpr).append(";\n");
      o.append("{ uint64_t ").append(rm).append(" = TL_MARK();\n");
      commitAgg(vi, t, gv, "VNONE", x, kk, o);
      o.append(rel(rm, x.live)).append("}\n");
      o.append("for (uint32_t ").append(qVar).append(" = ").append(n).append("u; ").append(qVar).append("-- > 0;) { if (++").append(ixVar).append("[").append(qVar).append("] < ").append(rcard).append("u) break; ").append(ixVar).append("[").append(qVar).append("] = 0; }\n");
      o.append("} }\n");
    }
    if (!fresh) {
      o.append("} else if (set_mem(").append(ev(set, x)).append(", BXG(").append(t).append(", ").append(b).append(", LB_").append(ly.hid).append("))) {\n");
      kk.emit(o, x.assign(vi));
      o.append("}\n");
    }
    return true;
  }

  final Set<Integer> subsetOrders = new TreeSet<>();

  String subsetOrder(int n) {
    String nm = "SO" + n;
    subsetOrders.add(n);
    return nm;
  }

  static String subsetOrderInit(int n) {
    List<Integer> ms = new ArrayList<>();
    for (int m = 0; m < 1 << n; m++) ms.add(m);
    ms.sort((a, b) -> {
      if (Integer.bitCount(a) != Integer.bitCount(b)) return Integer.bitCount(a) - Integer.bitCount(b);
      int c = a ^ b;
      return (a & Integer.lowestOneBit(c)) != 0 ? -1 : 1;
    });
    StringBuilder t = new StringBuilder();
    for (int i = 0; i < ms.size(); i++) t.append(i == 0 ? "" : ", ").append(ms.get(i)).append("u");
    return t.toString();
  }

  void inAgg(int vi, ExprOrOpArgNode set, Ctx x, K k, StringBuilder o) {
    boolean fresh = isFresh(vi, x);
    K kk = fresh ? k : lift(k, x.assign(vi), 0L);
    if (x.en == null && tryDirectInAgg(vi, set, x, kk, fresh, o)) return;
    String t = target(x), S = nm("_S"), g = nm("_g"), gs = g + "s", j = nm("_j");
    int b = vbase[vi], n = vlay[vi].n;
    layIds(vlay[vi]);
    o.append("{ V ").append(S).append(" = ").append(ev(set, x)).append(";\n");
    if (!fresh) o.append("if (").append(t).append("[").append(b).append("] == VNONE) ");
    o.append("{ V _f = set_force(").append(S).append("); for (uint32_t ").append(j).append(" = 0; ").append(j).append(" < VN(_f); ").append(j).append("++) {\n");
    o.append("V ").append(g).append("[").append(n).append("]; V ").append(gs).append(" = VNONE; if (!LU_").append(vlay[vi].hid).append("(VD(_f)[").append(j).append("], ").append(g).append(")) { ").append(gs).append(" = VD(_f)[").append(j).append("]; for (int _i = 0; _i < ").append(n).append("; _i++) ").append(g).append("[_i] = VOOT; }\n");
    String rm = nm("_rm");
    o.append("{ uint64_t ").append(rm).append(" = TL_MARK();\n");
    commitAgg(vi, t, g, gs, x, kk, o);
    o.append(rel(rm, x.live)).append("}\n");
    if (x.en != null) o.append("if (tl_en_flag) break;\n");
    if (fresh) o.append("} } }\n");
    else {
      o.append("} } else if (set_mem(").append(S).append(", BXG(").append(t).append(", ").append(b).append(", LB_").append(vlay[vi].hid).append("))) {\n");
      kk.emit(o, x.assign(vi));
      o.append("} }\n");
    }
  }

  void unchangedAgg(int vi, Ctx x, K k, StringBuilder o) {
    int b = vbase[vi], n = vlay[vi].n;
    if (isFresh(vi, x)) {
      o.append("{ memcpy(s1 + ").append(b).append(", s0 + ").append(b).append(", ").append(n).append(" * sizeof(V));\n");
      k.emit(o, x.assign(vi));
      o.append("memset(s1 + ").append(b).append(", 0xFF, ").append(n).append(" * sizeof(V)); }\n");
      return;
    }
    String g = nm("_g");
    o.append("{ V ").append(g).append("[").append(n).append("]; memcpy(").append(g).append(", s0 + ").append(b).append(", ").append(n).append(" * sizeof(V));\n");
    commitAgg(vi, "s1", g, "VNONE", x, k, o);
    o.append("}\n");
  }

}
