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

abstract class TlacAct extends TlacExpr {
  TlacAct(FastTool tool) throws Exception { super(tool); }
  final Map<OpDefNode, BRecAct> topRecActs = new HashMap<>();
  final Map<OpDefNode, Env> topRecActSubst = new HashMap<>();
  static final class TailRecK implements K {
    public void emit(StringBuilder o, Ctx x) { o.append("_kf(s0, s1, _kc);\n"); }
    public boolean isSimple() { return true; }
  }
  static final K TAIL_REC_K = new TailRecK();

  K lift(K k, Ctx x) {
    if (k.isSimple()) return k;
    String f = "k" + (nk++);
    boolean inRa = recActDepth > 0;
    StringBuilder sig = new StringBuilder("static void " + f + "(V *s0, V *s1");
    if (inRa) sig.append(", void (*_kf)(V *, V *, void *), void *_kc");
    for (String v : x.live) sig.append(v.endsWith("->memo") ? ", tl_th *" + v.substring(0, v.length() - 6) : ", V " + v);
    sig.append(")");
    protos.append(sig).append(";\n");
    StringBuilder b = new StringBuilder();
    k.emit(b, x.unknownAssign(++fnScope));
    bodies.append(sig).append(" {\n").append(b).append("}\n");
    final List<String> captured = new ArrayList<>(x.live);
    return simpleK((o, y) -> {
      o.append(f).append("(s0, s1");
      if (inRa) o.append(", _kf, _kc");
      for (String v : captured) o.append(", ").append(v.endsWith("->memo") ? v.substring(0, v.length() - 6) : v);
      o.append(");\n");
    });
  }

  static boolean isSameFormalParam(ExprOrOpArgNode arg, FormalParamNode fp) {
    SemanticNode s = arg;
    while (s instanceof LabelNode l) s = l.getBody();
    while (s instanceof OpApplNode a && a.getOperator() instanceof OpDefNode d && BuiltInOPs.getOpCode(d.getName()) == OPCODE_nop) s = a.getArgs()[0];
    if (s instanceof OpArgNode oa) return oa.getOp() == fp;
    return s instanceof OpApplNode a && a.getArgs().length == 0 && a.getOperator() == fp;
  }

  void emitRecActCall(String fn, List<String> capLive, int[] valIdx, ExprOrOpArgNode[] g, Ctx x, K k, StringBuilder o, int siteAfter) {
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
      kfName = "rk" + (nk++);
      boolean inRa = recActDepth > 0;
      List<String> lv = new ArrayList<>(x.live);
      boolean needStruct = inRa || !lv.isEmpty();
      String st = kfName + "_t";
      if (needStruct) {
        protos.append("typedef struct { ");
        if (inRa) protos.append("void (*_kf)(V *, V *, void *); void *_kc; ");
        for (int i = 0; i < lv.size(); i++) {
          String v = lv.get(i);
          protos.append(v.endsWith("->memo") ? "tl_th *f" + i + "; " : "V f" + i + "; ");
        }
        protos.append("} ").append(st).append(";\n");
      }
      protos.append("static void ").append(kfName).append("(V *s0, V *s1, void *_kc0);\n");
      int savedSite = curSite;
      curSite = siteAfter;
      StringBuilder kb = new StringBuilder();
      kb.append("  (void)s0; (void)s1; (void)_kc0;\n");
      if (needStruct) {
        kb.append("  ").append(st).append(" *_cs = (").append(st).append(" *)_kc0;\n");
        if (inRa) kb.append("  void (*_kf)(V *, V *, void *) = _cs->_kf; void *_kc = _cs->_kc; (void)_kf; (void)_kc;\n");
        for (int i = 0; i < lv.size(); i++) {
          String v = lv.get(i);
          if (v.endsWith("->memo")) {
            String tn = v.substring(0, v.length() - 6);
            kb.append("  tl_th *").append(tn).append(" = _cs->f").append(i).append("; (void)").append(tn).append(";\n");
          } else {
            kb.append("  V ").append(v).append(" = _cs->f").append(i).append("; (void)").append(v).append(";\n");
          }
        }
      }
      kb.append("  TL_SITE(").append(siteAfter).append(");\n");
      k.emit(kb, x.unknownAssign(++fnScope));
      curSite = savedSite;
      bodies.append("static void ").append(kfName).append("(V *s0, V *s1, void *_kc0) {\n").append(kb).append("}\n");
      if (needStruct) {
        String ks = nm("_ks");
        o.append(st).append(" ").append(ks).append(" = {");
        boolean first = true;
        if (inRa) { o.append("_kf, _kc"); first = false; }
        for (String v : lv) {
          if (!first) o.append(", ");
          first = false;
          o.append(v.endsWith("->memo") ? v.substring(0, v.length() - 6) : v);
        }
        o.append("};\n");
        kcExpr = "&" + ks;
      } else {
        kcExpr = "NULL";
      }
    }
    o.append(fn).append("(s0, s1");
    for (String v : capLive) o.append(", ").append(v.endsWith("->memo") ? v.substring(0, v.length() - 6) : v);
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
        if (dd.getBody() != null && dd.getBody().getLevel() < 2 && !opHasEnabled(dd)) continue;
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
    String fn = "ra" + (nra++) + "_" + safe(d.getName().toString());
    BRecAct ra = new BRecAct(d, fn, valIdx, staticIdx, ps, capLive);
    StringBuilder sig = new StringBuilder("static void " + fn + "(V *s0, V *s1");
    for (String v : capLive) sig.append(v.endsWith("->memo") ? ", tl_th *" + v.substring(0, v.length() - 6) : ", V " + v);
    Env be = new Env(base);
    be.m.put(d, ra);
    for (int si : staticIdx) {
      if (ps[si].getArity() > 0) be.m.put(ps[si], new BOpArg(g[si], x.env, x.subst));
      else be.m.put(ps[si], new BExpr(g[si], x.env, x.subst, null));
    }
    List<String> blv = new ArrayList<>(capLive);
    for (int vi : valIdx) {
      String pn = "_rp" + (fresh++);
      sig.append(", V ").append(pn);
      be.m.put(ps[vi], bv(pn));
      blv.add(pn);
    }
    sig.append(", void (*_kf)(V *, V *, void *), void *_kc)");
    protos.append(sig).append(";\n");
    int outer = curSite, id = site("action " + d.getName());
    StringBuilder bb = new StringBuilder();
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
    bodies.append(sig).append(" {\n").append(bb).append("}\n");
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

  void act(SemanticNode n, Ctx x, K k, StringBuilder o) {
    boolean enteredAct = false;
    String savedAid = null;
    if (actPreds != null) {
      Integer aid = actPreds.get(n);
      if (aid != null) {
        o.append("tl_actseq++;");
        if (!inAct) {
          o.append(" TL_ACT(").append(aid).append(");");
          if (recActDepth > 0 && tool.getActions().length > 1) {
            savedAid = nm("_sa");
            o.append(" { int ").append(savedAid).append(" = tl_aid; tl_aid = ").append(aid).append(";");
          }
          inAct = true;
          enteredAct = true;
          curActId = aid;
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
      }
    }
  }

  void actLetIn(LetInNode l, Ctx x, K k, StringBuilder o, boolean allAsgn) {
    Ctx c = x;
    o.append("{\n");
    Set<SymbolNode> stLets = !x.init ? strict(l.getBody()) : Set.of();
    boolean noBr = !x.init && !hasActBranch(l.getBody());
    OpDefNode[] lets = l.getLets();
    for (int li = 0; li < lets.length; li++) {
      OpDefNode d = lets[li];
      boolean ar = x.init ? initActRef(l.getBody(), d) : actRef(l.getBody(), d);
      if (d.getInRecursive()) {
        if (levelOf(d) >= (x.init ? 1 : 2) || ar) {
          Env e = c.env.with(d, null);
          e.m.put(d, new BLetFn(d, e, c.subst));
          c = c.env(e);
          continue;
        }
        c = letRec(d, c);
        continue;
      }
      if (rfsBody(d) != null) { BRecFn rb = recFn(d, c); c = c.env(c.env.with(d, rb)); continue; }
      if (d.getArity() == 0 && d.getBody() != null && !ar && letPrimed(l, d)) { c = c.env(c.env.with(d, new BExpr(d.getBody(), c.env, c.subst, null))); continue; }
      if (d.getArity() == 0 && !ar) {
        if (allAsgn && needsLazyDom(l, li, d, c)) {
          String dm = nm("_Ld");
          if (NOFAST) {
            o.append("V ").append(dm).append(" = VNONE;\n");
            Env e = c.env.with(d, null);
            e.m.put(d, new BLet(d, e, c.subst, null, null, false, false, false, List.of(), dm));
            c = c.env(e).live(dm);
          } else {
            String m = nm("_L");
            o.append("V ").append(m).append(" = VNONE, ").append(dm).append(" = VNONE;\n");
            Env e = c.env.with(d, null);
            e.m.put(d, new BLet(d, e, c.subst, m, null, false, false, false, List.of(), dm));
            c = c.env(e).live(m, dm);
          }
          continue;
        }
        boolean md = mentionsDomLet(d.getBody(), c.env);
        boolean isLz = d.getBody() != null && canBeLazyFcn(d.getBody(), c.env, 0);
        Lay sk = !md && noBr && stLets.contains(d) && d.getBody() != null && levelOfNode(d.getBody()) < 2 && !(isLz && appliedUse(l.getBody(), d)) ? shapeOf(d.getBody(), c, 0) : null;
        if (sk != null && sk.kind != LLEAF) {
          String m = nm("_Lg"), f = m + "f";
          Lay ul = emitAggTmp(sk, m, d.getBody(), c, o, f);
          Env e = c.env.with(d, null);
          e.m.put(d, new BLoc(new Loc(ul, m, "0", -1, false)));
          c = c.env(e);
          continue;
        }
        String t;
        if (NOFAST || x.init && d.getBody() != null && levelOfNode(d.getBody()) >= 1) {
          Env e = c.env.with(d, null);
          e.m.put(d, new BLet(d, e, c.subst, null));
          c = c.env(e);
          continue;
        }
        if ((t = thunk(d.getBody(), c, o, LETMIN)) != null) {
          o.append("\n");
          Env e = c.env.with(d, null);
          e.m.put(d, new BLet(d, e, c.subst, t + "->memo", t, c.primed, c.init, lastS1, lastDeps));
          c = c.env(e).live(t + "->memo");
          continue;
        }
        String m = nm("_L");
        if (!md && !isLz && stLets.contains(d) && d.getBody() != null && levelOfNode(d.getBody()) < 2 && loc(d.getBody(), c) == null && shapeOf(d.getBody(), c, 0) == null) {
          o.append("V ").append(m).append(" = ").append(ev(d.getBody(), c)).append(";\n");
          Env e = c.env.with(d, null);
          e.m.put(d, bv(m));
          c = c.env(e).live(m);
        } else {
          o.append("V ").append(m).append(" = VNONE;\n");
          Env e = c.env.with(d, null);
          e.m.put(d, new BLet(d, e, c.subst, m));
          c = c.env(e).live(m);
        }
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
      boolean allAsgn = vars.length == 0 || (vars.length <= 63 && (x.mustAssign & allMask) == allMask);
      boolean mayAllAsgn = !allAsgn && (vars.length > 63 || (x.mayAssign & allMask) == allMask);
      if (mayAllAsgn) {
        boolean anyLz = false;
        OpDefNode[] lets0 = l.getLets();
        for (int li = 0; li < lets0.length; li++) {
          OpDefNode d = lets0[li];
          boolean ar = x.init ? initActRef(l.getBody(), d) : actRef(l.getBody(), d);
          if (!d.getInRecursive() && rfsBody(d) == null && d.getArity() == 0 && !ar && !(d.getBody() != null && letPrimed(l, d)) && needsLazyDom(l, li, d, x)) {
            anyLz = true;
            break;
          }
        }
        if (anyLz) {
          K kk = lift(k, x);
          String sv = x.init ? "s0" : "s1";
          String aa = nm("_aa"), aj = nm("_aj");
          o.append("{ int ").append(aa).append(" = 1; for (int ").append(aj).append(" = 0; ").append(aj).append(" < NS; ").append(aj).append("++) if (").append(sv).append("[").append(aj).append("] == VNONE) { ").append(aa).append(" = 0; break; }\n");
          o.append("if (").append(aa).append(") {\n");
          Ctx xAll = new Ctx(x.env, x.primed, x.init, x.at, x.live, -1L, allMask, x.scope, x.s0Known, x.fcnCse, x.recCse, x.subst, x.en);
          actLetIn(l, xAll, kk, o, true);
          o.append("} else {\n");
          actLetIn(l, x, kk, o, false);
          o.append("}\n}\n");
          return;
        }
      }
      actLetIn(l, x, k, o, allAsgn);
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
          && od.getArity() == g.length && od.getKind() == UserDefinedOpKind && !od.getInRecursive() && Math.max(levelOf(od), a.getLevel()) >= (x.init ? 1 : 2)) {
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
      if (lb instanceof BLetFn lf && (!lf.def().getInRecursive() || Math.max(levelOf(lf.def()), a.getLevel()) >= (x.init ? 1 : 2))) {
        if (lf.def().getInRecursive()) { callRecAct(lf.def(), lf.env(), lf.subst(), g, x, k, o, n); return; }
        inlineAct(lf.def(), lf.env(), lf.subst(), g, x, k, o, n);
        return;
      }
      if (lb instanceof BSubstOpDef bsd && bsd.def().getArity() == g.length && (!bsd.def().getInRecursive() || Math.max(levelOf(bsd.def()), a.getLevel()) >= (x.init ? 1 : 2))) {
        if (bsd.def().getInRecursive()) { callRecAct(bsd.def(), bsd.env(), bsd.subst(), g, x, k, o, n); return; }
        inlineAct(bsd.def(), bsd.env(), bsd.subst(), g, x, k, o, n);
        return;
      }
      if (lb != null || isStd(d)) { guard(n, x, k, o); return; }
      Object look = tool.lookup(d, Context.Empty, false);
      OpDefNode dd = look instanceof OpDefNode od ? od : d;
      if ((Math.max(levelOf(dd), a.getLevel()) >= (x.init ? 1 : 2) || look instanceof OpDefNode && !dd.getInRecursive()) && dd.getKind() == UserDefinedOpKind) {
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
    oa = unwrapOpArg(oa, a);
    SymbolNode rop = ((OpArgNode) oa.arg()).getOp();
    if (rop instanceof OpDeclNode cd) {
      if (oa.subst() != null && oa.subst().get(cd) instanceof BSubstOpDef bsd && bsd.def().getArity() == g.length) {
        if (bsd.def().getInRecursive()) {
          if (Math.max(levelOf(bsd.def()), a.getLevel()) >= (x.init ? 1 : 2)) callRecAct(bsd.def(), bsd.env(), bsd.subst(), g, x, k, o, a);
          else guard(a, x, k, o);
          return;
        }
        inlineAct(bsd.def(), bsd.env(), bsd.subst(), g, x, k, o, a);
        return;
      }
      if (cd.getKind() == ConstantDeclKind) {
        Object lo = tool.lookup(cd, Context.Empty, false);
        OpDefNode od = lo instanceof OpDefNode ood && ood.getArity() == g.length ? ood : cfgOverrideOp(cd);
        if (od != null && od.getArity() == g.length) rop = od;
      }
    }
    if (!(rop instanceof OpDefNode d)) { guard(a, x, k, o); return; }
    int oc = BuiltInOPs.getOpCode(d.getName());
    if (oc != 0) { actBuiltin(oc, a, g, x, k, o); return; }
    OpDefNode ov = cfgOverrideOp(d);
    if (ov != null && ov != d && ov.getArity() == g.length) {
      int ooc = BuiltInOPs.getOpCode(ov.getName());
      if (ooc != 0) { actBuiltin(ooc, a, g, x, k, o); return; }
      d = ov;
    }
    Bind lfb = oa.env().get(d);
    if (lfb instanceof BLetFn lf && lf.def().getArity() == g.length) {
      if (lf.def().getInRecursive()) {
        if (Math.max(levelOf(lf.def()), a.getLevel()) >= (x.init ? 1 : 2)) callRecAct(lf.def(), lf.env(), lf.subst(), g, x, k, o, a);
        else guard(a, x, k, o);
        return;
      }
      inlineAct(lf.def(), lf.env(), lf.subst(), g, x, k, o, a);
      return;
    }
    if (d.getName().toString().equals("LAMBDA") && d.getArity() == g.length) {
      inlineAct(d, oa.env(), oa.subst(), g, x, k, o, a);
      return;
    }
    if (!isStd(d)) {
      Object lo = tool.lookup(d, Context.Empty, false);
      OpDefNode dd = lo instanceof OpDefNode ood ? ood : d;
      if (dd.getKind() == UserDefinedOpKind && dd.getArity() == g.length && Math.max(levelOf(dd), a.getLevel()) >= (x.init ? 1 : 2)) {
        if (dd.getInRecursive()) { callRecAct(dd, new Env(null), oa.subst(), g, x, k, o, a); return; }
        inlineAct(dd, new Env(null), oa.subst(), g, x, k, o, a);
        return;
      }
    }
    guard(a, x, k, o);
  }

  void actBuiltin(int oc, OpApplNode a, ExprOrOpArgNode[] g, Ctx x, K k, StringBuilder o) {
    SemanticNode n = a;
    switch (oc) {
    case OPCODE_cl: case OPCODE_land: conj(g, 0, x, k, o); return;
    case OPCODE_dl: case OPCODE_lor: {
      if (vars.length > 0 && topRecActs.isEmpty()) {
        long allMask = vars.length <= 63 ? ((1L << vars.length) - 1L) : -1L;
        boolean allAsgn = vars.length <= 63 && (x.mustAssign & allMask) == allMask;
        boolean mayAllAsgn = !allAsgn && (vars.length > 63 || (x.mayAssign & allMask) == allMask);
        if (allAsgn) { guard(n, x, k, o); return; }
        if (mayAllAsgn) {
          List<ExprOrOpArgNode> bs = new ArrayList<>();
          for (ExprOrOpArgNode b : g) collectDisj(b, bs);
          K kk = lift(k, x);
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
      K kk = bs.size() > 1 ? lift(k, x) : k;
      for (int bi = 0; bi < bs.size(); bi++) {
        ExprOrOpArgNode b = bs.get(bi);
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
      K kk = lift(k, x);
      o.append("if (").append(bc(g[0], x, NB_IF + "\n" + n.getLocation())).append(") {\n");
      act(g[1], x, kk, o);
      o.append("} else {\n");
      act(g[2], x, kk, o);
      o.append("}\n");
      return;
    }
    case OPCODE_case: {
      K kk = lift(k, x);
      ExprOrOpArgNode other = null;
      boolean first = true;
      for (ExprOrOpArgNode p : g) {
        ExprOrOpArgNode[] pa = ((OpApplNode) p).getArgs();
        if (pa[0] == null) { other = pa[1]; continue; }
        o.append(first ? "if (" : "else if (").append(bc(pa[0], x, NB_CASE + pa[0].getLocation())).append(") {\n");
        act(pa[1], x, kk, o);
        o.append("}\n");
        first = false;
      }
      o.append(first ? "{\n" : "else {\n");
      if (other != null) act(other, x, kk, o);
      else o.append("tl_fail(75, \"In computing next states, TLC encountered a CASE with no conditions true.\\n" + n.getLocation() + "\");\n");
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
        o.append("if (!set_mem(").append(dm).append(", ").append(av).append(")) tl_fail(75, \"In applying a function, an argument is not in its domain.\");\n");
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
          o.append("if (!(VK(").append(av).append(") == K_FCN && VSEQ(").append(av).append(") && VN(").append(av).append(") == ").append(m).append("u)) tl_fail(75, \"In applying a function, an argument is not in its domain.\");\n");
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
              o.append("if (!set_mem(").append(dm).append(", ").append(cv).append(")) tl_fail(75, \"In applying a function, an argument is not in its domain.\");\n");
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
      K kk = lift(k, x);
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
        o.append("{ V ").append(r).append(" = ").append(ev(g[1], x)).append("; if (VK(").append(r).append(") == K_LAZY) ").append(r).append(" = v_norm(").append(r).append(");\n");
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
      o.append("{ V ").append(r).append(" = ").append(ev(g[1], x)).append("; if (VK(").append(r).append(") == K_LAZY) ").append(r).append(" = v_norm(").append(r).append(");\n");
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
      K kk = lift(k, x);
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
      if (x.init && canInitAssign(g[0], x, new HashSet<>(), 0)) { initForall(a, x, k, o, true); return; }
      if (!x.init && levelOfNode(g[0]) >= 2) throw refuse("\\A over an action", n);
      if (x.en == null && vars.length > 0) {
        long allMask = vars.length <= 63 ? ((1L << vars.length) - 1L) : -1L;
        boolean allAsgn = vars.length <= 63 && (x.mustAssign & allMask) == allMask;
        boolean mayAllAsgn = !allAsgn && (vars.length > 63 || (x.mayAssign & allMask) == allMask);
        if (!allAsgn) {
          Env be = x.env;
          for (FormalParamNode[] grp : a.getBdedQuantSymbolLists())
            for (FormalParamNode p : grp) be = be.with(p, bv("0"));
          if (hasActDomLet(g[0], x.env(be), new HashSet<>(), 0)) {
            if (mayAllAsgn) {
              K kk = lift(k, x);
              String sv = x.init ? "s0" : "s1";
              String aa = nm("_aa"), aj = nm("_aj");
              o.append("{ int ").append(aa).append(" = 1; for (int ").append(aj).append(" = 0; ").append(aj).append(" < NS; ").append(aj).append("++) if (").append(sv).append("[").append(aj).append("] == VNONE) { ").append(aa).append(" = 0; break; }\n");
              o.append("if (").append(aa).append(") {\n");
              Ctx xAll = new Ctx(x.env, x.primed, x.init, x.at, x.live, -1L, allMask, x.scope, x.s0Known, x.fcnCse, x.recCse, x.subst, x.en);
              guard(n, xAll, kk, o);
              o.append("} else {\n");
              initForall(a, x, kk, o, false);
              o.append("}\n}\n");
              return;
            }
            initForall(a, x, k, o, false);
            return;
          }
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

  boolean hasActDomLet(SemanticNode n, Ctx x, Set<OpDefNode> seen, int depth) {
    if (n == null || depth > 64) return false;
    if (n.getKind() == LabelKind) return hasActDomLet(((LabelNode) n).getBody(), x, seen, depth);
    if (n.getKind() == SubstInKind) {
      SubstInNode s = (SubstInNode) n;
      return hasActDomLet(s.getBody(), pushSubst(s, x), seen, depth);
    }
    if (n.getKind() == LetInKind) {
      LetInNode l = (LetInNode) n;
      Ctx c = x;
      OpDefNode[] lets = l.getLets();
      for (int li = 0; li < lets.length; li++) {
        OpDefNode d = lets[li];
        boolean ar = x.init ? initActRef(l.getBody(), d) : actRef(l.getBody(), d);
        if (!d.getInRecursive() && rfsBody(d) == null && d.getArity() == 0 && !ar && !(d.getBody() != null && letPrimed(l, d)) && needsLazyDom(l, li, d, c))
          return true;
        Env e = c.env.with(d, null);
        if (d.getInRecursive() || d.getArity() > 0 || ar) e.m.put(d, new BLetFn(d, e, c.subst));
        else e.m.put(d, new BLet(d, e, c.subst, null));
        c = c.env(e);
      }
      return hasActDomLet(l.getBody(), c, seen, depth);
    }
    if (n.getKind() != OpApplKind) return false;
    OpApplNode a = (OpApplNode) n;
    SymbolNode op = a.getOperator();
    ExprOrOpArgNode[] g = a.getArgs();
    if (op instanceof FormalParamNode fp && g.length == 0 && x.env.get(fp) instanceof BExpr e)
      return hasActDomLet(e.e(), x.withSubst(e.env(), e.subst()), seen, depth + 1);
    if (op instanceof OpDeclNode cd) {
      Bind sb = lookupSubst(cd, x);
      if (sb instanceof BSubst bs && g.length == 0) return hasActDomLet(bs.e(), x.withSubst(bs.env(), bs.subst()), seen, depth + 1);
      if (sb instanceof BSubstOpDef bsd && !bsd.def().getInRecursive() && bsd.def().getArity() == g.length)
        return hasActDomLetOp(bsd.def(), bsd.env(), bsd.subst(), g, x, seen, depth + 1);
      return false;
    }
    if (op instanceof ThmOrAssumpDefNode td && g.length == 0) {
      ExprNode tb = thmBody(td);
      return tb != null && hasActDomLet(tb, x.withSubst(new Env(null), x.subst), seen, depth + 1);
    }
    if (!(op instanceof OpDefNode d)) return false;
    int oc = BuiltInOPs.getOpCode(d.getName());
    if (oc == 0) {
      Bind lb = x.env.get(d);
      if (lb instanceof BLetFn lf && !lf.def().getInRecursive())
        return hasActDomLetOp(lf.def(), lf.env(), lf.subst(), g, x, seen, depth + 1);
      if (lb instanceof BSubstOpDef bsd && !bsd.def().getInRecursive() && bsd.def().getArity() == g.length)
        return hasActDomLetOp(bsd.def(), bsd.env(), bsd.subst(), g, x, seen, depth + 1);
      if (lb != null || isStd(d)) return false;
      Object look = tool.lookup(d, Context.Empty, false);
      OpDefNode dd = look instanceof OpDefNode od ? od : d;
      if (dd.getKind() == UserDefinedOpKind && !dd.getInRecursive() && dd.getBody() != null && dd.getParams().length == g.length)
        return hasActDomLetOp(dd, new Env(null), x.subst, g, x, seen, depth + 1);
      return false;
    }
    switch (oc) {
    case OPCODE_cl: case OPCODE_land: case OPCODE_dl: case OPCODE_lor:
      for (ExprOrOpArgNode y : g) if (hasActDomLet(y, x, seen, depth)) return true;
      return false;
    case OPCODE_be: case OPCODE_bf: {
      Env e = x.env;
      for (FormalParamNode[] grp : a.getBdedQuantSymbolLists())
        for (FormalParamNode p : grp) e = e.with(p, bv("0"));
      return hasActDomLet(g[0], x.env(e), seen, depth);
    }
    case OPCODE_ite:
      return hasActDomLet(g[1], x, seen, depth) || hasActDomLet(g[2], x, seen, depth);
    case OPCODE_case:
      for (ExprOrOpArgNode p : g) if (hasActDomLet(((OpApplNode) p).getArgs()[1], x, seen, depth)) return true;
      return false;
    case OPCODE_implies:
      return hasActDomLet(g[1], x, seen, depth);
    case OPCODE_nop: case OPCODE_sa: case OPCODE_aa:
      return hasActDomLet(g[0], x, seen, depth);
    default:
      return false;
    }
  }

  boolean hasActDomLetOp(OpDefNode d, Env base, Env baseSubst, ExprOrOpArgNode[] g, Ctx x, Set<OpDefNode> seen, int depth) {
    if (d.getBody() == null || !seen.add(d)) return false;
    try {
      FormalParamNode[] ps = d.getParams();
      Env e = new Env(base);
      for (int i = 0; i < ps.length && i < g.length; i++) {
        if (ps[i].getArity() > 0) e.m.put(ps[i], new BOpArg(g[i], x.env, x.subst));
        else e.m.put(ps[i], new BExpr(g[i], x.env, x.subst, null));
      }
      return hasActDomLet(d.getBody(), x.withSubst(e, baseSubst), seen, depth + 1);
    } finally {
      seen.remove(d);
    }
  }

  boolean initActRef(SemanticNode n, OpDefNode d) {
    if (n instanceof LabelNode l) return initActRef(l.getBody(), d);
    if (n instanceof SubstInNode s) return initActRef(s.getBody(), d);
    if (n instanceof LetInNode l) {
      if (initActRef(l.getBody(), d)) return true;
      for (OpDefNode ld : l.getLets())
        if (ld.getArity() == 0 && ld.getBody() != null && initActRef(l.getBody(), ld) && initActRef(ld.getBody(), d)) return true;
      return false;
    }
    if (!(n instanceof OpApplNode a)) return false;
    if (a.getOperator() == d) return a.getArgs().length == 0;
    ExprOrOpArgNode[] g = a.getArgs();
    if (a.getOperator() instanceof FormalParamNode) {
      for (ExprOrOpArgNode b : g) if (initActRef(b, d)) return true;
      return false;
    }
    if (!(a.getOperator() instanceof OpDefNode od)) return false;
    switch (BuiltInOPs.getOpCode(od.getName())) {
    case OPCODE_cl: case OPCODE_land: case OPCODE_dl: case OPCODE_lor:
      for (ExprOrOpArgNode b : g) if (initActRef(b, d)) return true;
      return false;
    case OPCODE_be: case OPCODE_bf: case OPCODE_nop: case OPCODE_sa: case OPCODE_aa: return initActRef(g[0], d);
    case OPCODE_implies: return initActRef(g[1], d);
    case OPCODE_ite: return initActRef(g[1], d) || initActRef(g[2], d);
    case OPCODE_case:
      for (ExprOrOpArgNode b : g) if (b instanceof OpApplNode p && p.getArgs().length == 2 && initActRef(p.getArgs()[1], d)) return true;
      return false;
    default: return false;
    }
  }

  boolean canInitAssign(SemanticNode n, Ctx x, Set<OpDefNode> seen, int depth) {
    if (n == null) return false;
    if (depth > 64) return true;
    if (n.getKind() == LabelKind) return canInitAssign(((LabelNode) n).getBody(), x, seen, depth + 1);
    if (n.getKind() == SubstInKind) {
      SubstInNode s = (SubstInNode) n;
      return canInitAssign(s.getBody(), pushSubst(s, x), seen, depth + 1);
    }
    if (n.getKind() == LetInKind) {
      LetInNode l = (LetInNode) n;
      Ctx c = x;
      for (OpDefNode d : l.getLets()) {
        Env e = c.env.with(d, null);
        if (d.getInRecursive() || d.getArity() > 0 || initActRef(l.getBody(), d)) e.m.put(d, new BLetFn(d, e, c.subst));
        else e.m.put(d, new BLet(d, e, c.subst, null));
        c = c.env(e);
      }
      return canInitAssign(l.getBody(), c, seen, depth + 1);
    }
    if (n.getKind() != OpApplKind) return false;
    OpApplNode a = (OpApplNode) n;
    SymbolNode op = a.getOperator();
    ExprOrOpArgNode[] g = a.getArgs();
    if (op instanceof FormalParamNode fp) {
      Bind b = x.env.get(fp);
      if (g.length == 0 && b instanceof BExpr e) return canInitAssign(e.e(), x.withSubst(e.env(), e.subst()), seen, depth + 1);
      if (b instanceof BOpArg oa) return canInitAssignOpArg(oa, a, g, x, seen, depth + 1);
      return false;
    }
    if (op instanceof OpDeclNode cd) {
      Bind sb = lookupSubst(cd, x);
      if (sb != null) {
        if (g.length == 0 && sb instanceof BSubst bs) return canInitAssign(bs.e(), x.withSubst(bs.env(), bs.subst()), seen, depth + 1);
        if (sb instanceof BSubstOpDef bsd && !bsd.def().getInRecursive() && bsd.def().getArity() == g.length)
          return canInitAssignOp(bsd.def(), bsd.env(), bsd.subst(), g, x, seen, depth + 1);
        if (sb instanceof BSubstOp bso && bso.arg() instanceof OpArgNode)
          return canInitAssignOpArg(new BOpArg(bso.arg(), bso.env(), bso.subst()), a, g, x, seen, depth + 1);
        if (sb instanceof BSubstOp) return true;
        return false;
      }
      if (cd.getKind() == ConstantDeclKind && g.length > 0 && tool.lookup(cd, Context.Empty, false) instanceof OpDefNode od
          && od.getArity() == g.length && od.getKind() == UserDefinedOpKind && !od.getInRecursive() && Math.max(levelOf(od), a.getLevel()) >= 1)
        return canInitAssignOp(od, new Env(null), x.subst, g, x, seen, depth + 1);
      return false;
    }
    if (op instanceof ThmOrAssumpDefNode td && g.length == 0) {
      ExprNode tb = thmBody(td);
      return tb != null && canInitAssign(tb, x.withSubst(new Env(null), x.subst), seen, depth + 1);
    }
    if (!(op instanceof OpDefNode d)) return false;
    int oc = BuiltInOPs.getOpCode(d.getName());
    if (oc == 0) {
      Bind lb = x.env.get(d);
      if (lb instanceof BRecAct) return true;
      if (lb instanceof BLetFn lf) {
        if (lf.def().getInRecursive()) return true;
        return canInitAssignOp(lf.def(), lf.env(), lf.subst(), g, x, seen, depth + 1);
      }
      if (lb instanceof BSubstOpDef bsd && bsd.def().getArity() == g.length) {
        if (bsd.def().getInRecursive()) return true;
        return canInitAssignOp(bsd.def(), bsd.env(), bsd.subst(), g, x, seen, depth + 1);
      }
      if (lb instanceof BLet bl && g.length == 0)
        return bl.def().getBody() != null && canInitAssign(bl.def().getBody(), x.withSubst(bl.env(), bl.subst()), seen, depth + 1);
      if (lb != null || isStd(d)) return false;
      Object look = tool.lookup(d, Context.Empty, false);
      OpDefNode dd = look instanceof OpDefNode od ? od : d;
      if ((Math.max(levelOf(dd), a.getLevel()) >= 1 || look instanceof OpDefNode && !dd.getInRecursive()) && dd.getKind() == UserDefinedOpKind) {
        if (dd.getInRecursive()) return true;
        return canInitAssignOp(dd, new Env(null), x.subst, g, x, seen, depth + 1);
      }
      return false;
    }
    return canInitAssignBuiltin(oc, a, g, x, seen, depth);
  }

  boolean canInitAssignOpArg(BOpArg oa, OpApplNode a, ExprOrOpArgNode[] g, Ctx x, Set<OpDefNode> seen, int depth) {
    if (depth > 64) return true;
    for (int k = 0; k < 64; k++) {
      if (!(oa.arg() instanceof OpArgNode on)) return false;
      SymbolNode rop = on.getOp();
      if (rop instanceof FormalParamNode fp) {
        Bind b = oa.env().get(fp);
        if (b instanceof BOpArg inner) { oa = inner; continue; }
        return false;
      }
      if (rop instanceof OpDeclNode cd && oa.subst() != null) {
        Bind sb = oa.subst().get(cd);
        if (sb instanceof BSubstOp bso) { oa = new BOpArg(bso.arg(), bso.env(), bso.subst()); continue; }
        if (sb instanceof BSubstOpDef bsd && bsd.def().getArity() == g.length) {
          if (bsd.def().getInRecursive()) return true;
          return canInitAssignOp(bsd.def(), bsd.env(), bsd.subst(), g, x, seen, depth + 1);
        }
      }
      if (rop instanceof OpDeclNode cd && cd.getKind() == ConstantDeclKind) {
        Object lo = tool.lookup(cd, Context.Empty, false);
        OpDefNode od = lo instanceof OpDefNode ood && ood.getArity() == g.length ? ood : cfgOverrideOp(cd);
        if (od != null && od.getArity() == g.length) rop = od;
      }
      if (!(rop instanceof OpDefNode d)) return false;
      int oc = BuiltInOPs.getOpCode(d.getName());
      if (oc != 0) return canInitAssignBuiltin(oc, a, g, x, seen, depth);
      OpDefNode ov = cfgOverrideOp(d);
      if (ov != null && ov != d && ov.getArity() == g.length) {
        int ooc = BuiltInOPs.getOpCode(ov.getName());
        if (ooc != 0) return canInitAssignBuiltin(ooc, a, g, x, seen, depth);
        d = ov;
      }
      Bind lfb = oa.env().get(d);
      if (lfb instanceof BLetFn lf && lf.def().getArity() == g.length) {
        if (lf.def().getInRecursive()) return true;
        return canInitAssignOp(lf.def(), lf.env(), lf.subst(), g, x, seen, depth + 1);
      }
      if (d.getName().toString().equals("LAMBDA") && d.getArity() == g.length)
        return canInitAssignOp(d, oa.env(), oa.subst(), g, x, seen, depth + 1);
      if (!isStd(d)) {
        Object lo = tool.lookup(d, Context.Empty, false);
        OpDefNode dd = lo instanceof OpDefNode ood ? ood : d;
        if (dd.getKind() == UserDefinedOpKind && dd.getArity() == g.length) {
          if (dd.getInRecursive()) return true;
          return canInitAssignOp(dd, new Env(null), oa.subst(), g, x, seen, depth + 1);
        }
      }
      return false;
    }
    return false;
  }

  boolean canInitAssignBuiltin(int oc, OpApplNode a, ExprOrOpArgNode[] g, Ctx x, Set<OpDefNode> seen, int depth) {
    switch (oc) {
    case OPCODE_cl: case OPCODE_land: case OPCODE_dl: case OPCODE_lor:
      for (ExprOrOpArgNode y : g) if (canInitAssign(y, x, seen, depth + 1)) return true;
      return false;
    case OPCODE_be: case OPCODE_bf: {
      Env e = x.env;
      for (FormalParamNode[] grp : a.getBdedQuantSymbolLists())
        for (FormalParamNode p : grp) e = e.with(p, bv("0"));
      return canInitAssign(g[0], x.env(e), seen, depth + 1);
    }
    case OPCODE_ite:
      return canInitAssign(g[1], x, seen, depth + 1) || canInitAssign(g[2], x, seen, depth + 1);
    case OPCODE_case:
      for (ExprOrOpArgNode p : g) if (canInitAssign(((OpApplNode) p).getArgs()[1], x, seen, depth + 1)) return true;
      return false;
    case OPCODE_implies:
      return canInitAssign(g[1], x, seen, depth + 1);
    case OPCODE_nop:
      return canInitAssign(g[0], x, seen, depth + 1);
    case OPCODE_eq: case OPCODE_in: {
      OpDeclNode v = assignTarget(g[0], x, 0);
      if (v == null) return false;
      Integer vi = varIndex.get(v);
      if (vi == null) return true;
      return !(vars.length <= 63 && vi >= 0 && vi < 63 && (x.mustAssign & (1L << vi)) != 0);
    }
    default:
      return false;
    }
  }

  boolean canInitAssignOp(OpDefNode d, Env base, Env baseSubst, ExprOrOpArgNode[] g, Ctx x, Set<OpDefNode> seen, int depth) {
    if (d.getBody() == null) return false;
    if (!seen.add(d)) return true;
    try {
      FormalParamNode[] ps = d.getParams();
      Env e = new Env(base);
      for (int i = 0; i < ps.length && i < g.length; i++) {
        if (ps[i].getArity() > 0) e.m.put(ps[i], new BOpArg(g[i], x.env, x.subst));
        else e.m.put(ps[i], new BExpr(g[i], x.env, x.subst, null));
      }
      return canInitAssign(d.getBody(), x.withSubst(e, baseSubst), seen, depth + 1);
    } finally {
      seen.remove(d);
    }
  }

  void initForall(OpApplNode a, Ctx x, K k, StringBuilder o, boolean canAssign) {
    FormalParamNode[][] ps = a.getBdedQuantSymbolLists();
    ExprNode[] bs = a.getBdedQuantBounds();
    boolean[] tup = a.isBdedQuantATuple();
    int G = bs.length;
    String fn = "bf" + (nk++);
    String st = fn + "_t";
    String dst = fn + "_d_t";
    String cst = fn + "_c_t";
    String fst = fn + "_f_t";
    String stepFn = fn + "_s";
    String colFn = fn + "_c";
    String iterFn = fn + "_it";
    boolean hasSlots = nslots > 0;
    int nst = hasSlots ? 2 * nslots : 1;
    List<String> capLive = new ArrayList<>(x.live);
    protos.append("typedef struct { V bs[").append(G).append("]; uint64_t n; void (*kf)(V *, V *, void *); void *kc; ");
    for (int i = 0; i < capLive.size(); i++) {
      String v = capLive.get(i);
      protos.append(v.endsWith("->memo") ? "tl_th *f" + i + "; " : "V f" + i + "; ");
    }
    protos.append("} ").append(st).append(";\n");
    protos.append("typedef struct { const ").append(st).append(" *cs; uint64_t i; uint32_t d; } ").append(dst).append(";\n");
    if (hasSlots) {
      protos.append("typedef struct { V first[").append(nst).append("]; V *more; size_t n, cap; } ").append(cst).append(";\n");
      protos.append("typedef struct { uint64_t i; V s[").append(nst).append("]; } ").append(fst).append(";\n");
    } else {
      protos.append("typedef struct { size_t n; } ").append(cst).append(";\n");
      protos.append("typedef struct { uint64_t i; } ").append(fst).append(";\n");
    }
    protos.append("static void ").append(stepFn).append("(V *s0, V *s1, const ").append(st).append(" *_cs, uint64_t _i, void (*_kf)(V *, V *, void *), void *_kc);\n");
    protos.append("static void ").append(colFn).append("(V *s0, V *s1, void *_kc0);\n");
    protos.append("static void ").append(iterFn).append("(V *s0, V *s1, const ").append(st).append(" *_cs, uint64_t _i);\n");
    protos.append("static void ").append(fn).append("(V *s0, V *s1, void *_kc0);\n");

    int outerSite = curSite;
    StringBuilder bb = new StringBuilder();
    bb.append("  (void)s0; (void)s1; (void)_kf; (void)_kc;\n");
    for (int i = 0; i < capLive.size(); i++) {
      String v = capLive.get(i);
      if (v.endsWith("->memo")) {
        String tn = v.substring(0, v.length() - 6);
        bb.append("  tl_th *").append(tn).append(" = _cs->f").append(i).append("; (void)").append(tn).append(";\n");
      } else {
        bb.append("  V ").append(v).append(" = _cs->f").append(i).append("; (void)").append(v).append(";\n");
      }
    }
    bb.append("  uint64_t _q = _i == 0 ? 0 : _cs->n - _i;\n");
    int totalFactors = 0;
    for (int gi = 0; gi < G; gi++) totalFactors += tup[gi] ? 1 : ps[gi].length;
    Ctx bc = canAssign ? x.unknownAssign(++fnScope) : new Ctx(x.env, x.primed, x.init, x.at, x.live, x.mayAssign, x.mustAssign, ++fnScope, x.s0Known, Map.of(), Map.of(), x.subst, x.en);
    int fi = 0;
    for (int gi = 0; gi < G; gi++) {
      int nf = tup[gi] ? 1 : ps[gi].length;
      for (int pi = 0; pi < nf; pi++) {
        boolean last = (++fi == totalFactors);
        String idxExpr;
        if (last) {
          idxExpr = "(uint32_t)_q";
        } else {
          String idx = nm("_bi");
          bb.append("  uint32_t ").append(idx).append(" = (uint32_t)(_q % VN(_cs->bs[").append(gi).append("])); _q /= VN(_cs->bs[").append(gi).append("]);\n");
          idxExpr = idx;
        }
        String e = nm("_x");
        bb.append("  V ").append(e).append(" = VD(_cs->bs[").append(gi).append("])[").append(idxExpr).append("]; (void)").append(e).append(";\n");
        if (tup[gi]) {
          FormalParamNode[] t = ps[gi];
          bb.append("  if (VK(").append(e).append(") != K_FCN || !VSEQ(").append(e).append(") || VN(").append(e).append(") != ").append(t.length).append(") tl_fail(75, tl_msgs[TL_MSG_ARG_MISMATCH]);\n");
          bc = bc.live(e);
          for (int ti = 0; ti < t.length; ti++) {
            String tv = nm("_t");
            bb.append("  V ").append(tv).append(" = VD(").append(e).append(")[").append(t.length + ti).append("]; (void)").append(tv).append(";\n");
            bc = bc.bindVal(t[ti], tv);
          }
        } else {
          bc = bc.bindValT(ps[gi][pi], e, elemTy(bs[gi], x));
        }
      }
    }
    String rm = nm("_rm");
    bb.append("  { uint64_t ").append(rm).append(" = TL_MARK();\n");
    recActDepth++;
    try {
      act(a.getArgs()[0], bc, TAIL_REC_K, bb);
    } finally {
      recActDepth--;
      curSite = outerSite;
    }
    bb.append("  ").append(rel(rm, capLive)).append("}\n");
    bodies.append("static void ").append(stepFn).append("(V *s0, V *s1, const ").append(st).append(" *_cs, uint64_t _i, void (*_kf)(V *, V *, void *), void *_kc) {\n").append(bb).append("}\n");

    if (hasSlots) {
      String sz = nst + " * sizeof(V)";
      bodies.append("static void ").append(colFn).append("(V *s0, V *s1, void *_kc0) {\n")
        .append("  (void)s1;\n")
        .append("  ").append(cst).append(" *_c = (").append(cst).append(" *)_kc0;\n")
        .append("  if (_c->n == 0) { memcpy(_c->first, s0, ").append(sz).append("); }\n")
        .append("  else {\n")
        .append("    size_t _idx = _c->n - 1;\n")
        .append("    if (_idx == _c->cap) {\n")
        .append("      size_t _nc = _c->cap ? _c->cap * 2 : 8;\n")
        .append("      V *_nm = (V *)realloc(_c->more, _nc * ").append(sz).append(");\n")
        .append("      if (!_nm) tl_fail(75, \"Out of memory.\");\n")
        .append("      _c->more = _nm; _c->cap = _nc;\n")
        .append("    }\n")
        .append("    memcpy(_c->more + _idx * ").append(nst).append(", s0, ").append(sz).append(");\n")
        .append("  }\n")
        .append("  _c->n++;\n}\n");
      bodies.append("static void ").append(iterFn).append("(V *s0, V *s1, const ").append(st).append(" *_cs, uint64_t _i) {\n")
        .append("  V _cur[").append(nst).append("];\n")
        .append("  memcpy(_cur, s0, ").append(sz).append(");\n")
        .append("  ").append(cst).append(" _col; _col.more = NULL; _col.n = 0; _col.cap = 0;\n")
        .append("  ").append(fst).append(" *_stk = NULL; size_t _sn = 0, _scap = 0;\n")
        .append("  for (;;) {\n")
        .append("    if (_i == _cs->n) {\n")
        .append("      _cs->kf(_cur, s1, _cs->kc);\n")
        .append("      if (_sn == 0) break;\n")
        .append("      _sn--; _i = _stk[_sn].i; memcpy(_cur, _stk[_sn].s, ").append(sz).append(");\n")
        .append("      continue;\n")
        .append("    }\n")
        .append("    _col.n = 0;\n")
        .append("    ").append(stepFn).append("(_cur, s1, _cs, _i, ").append(colFn).append(", &_col);\n")
        .append("    if (_col.n == 0) {\n")
        .append("      if (_sn == 0) break;\n")
        .append("      _sn--; _i = _stk[_sn].i; memcpy(_cur, _stk[_sn].s, ").append(sz).append(");\n")
        .append("      continue;\n")
        .append("    }\n")
        .append("    if (_col.n > 1) {\n")
        .append("      size_t _add = _col.n - 1;\n")
        .append("      if (_sn + _add > _scap) {\n")
        .append("        size_t _nc = _scap ? _scap : 8;\n")
        .append("        while (_nc < _sn + _add) _nc *= 2;\n")
        .append("        ").append(fst).append(" *_ns = (").append(fst).append(" *)realloc(_stk, _nc * sizeof(").append(fst).append("));\n")
        .append("        if (!_ns) { free(_stk); free(_col.more); tl_fail(75, \"Out of memory.\"); }\n")
        .append("        _stk = _ns; _scap = _nc;\n")
        .append("      }\n")
        .append("      for (size_t _k = _add; _k-- > 0; ) {\n")
        .append("        _stk[_sn].i = _i + 1;\n")
        .append("        memcpy(_stk[_sn].s, _col.more + _k * ").append(nst).append(", ").append(sz).append(");\n")
        .append("        _sn++;\n")
        .append("      }\n")
        .append("    }\n")
        .append("    memcpy(_cur, _col.first, ").append(sz).append(");\n")
        .append("    _i++;\n")
        .append("  }\n")
        .append("  free(_stk); free(_col.more);\n}\n");
    } else {
      bodies.append("static void ").append(colFn).append("(V *s0, V *s1, void *_kc0) { (void)s0; (void)s1; ((").append(cst).append(" *)_kc0)->n++; }\n");
      bodies.append("static void ").append(iterFn).append("(V *s0, V *s1, const ").append(st).append(" *_cs, uint64_t _i) {\n")
        .append("  ").append(cst).append(" _col; ").append(fst).append(" *_stk = NULL; size_t _sn = 0, _scap = 0;\n")
        .append("  for (;;) {\n")
        .append("    if (_i == _cs->n) { _cs->kf(s0, s1, _cs->kc); if (_sn == 0) break; _i = _stk[--_sn].i; continue; }\n")
        .append("    _col.n = 0; ").append(stepFn).append("(s0, s1, _cs, _i, ").append(colFn).append(", &_col);\n")
        .append("    if (_col.n == 0) { if (_sn == 0) break; _i = _stk[--_sn].i; continue; }\n")
        .append("    if (_col.n > 1) {\n")
        .append("      size_t _add = _col.n - 1;\n")
        .append("      if (_sn + _add > _scap) {\n")
        .append("        size_t _nc = _scap ? _scap : 8; while (_nc < _sn + _add) _nc *= 2;\n")
        .append("        ").append(fst).append(" *_ns = (").append(fst).append(" *)realloc(_stk, _nc * sizeof(").append(fst).append("));\n")
        .append("        if (!_ns) { free(_stk); tl_fail(75, \"Out of memory.\"); }\n")
        .append("        _stk = _ns; _scap = _nc;\n")
        .append("      }\n")
        .append("      for (size_t _k = 0; _k < _add; _k++) _stk[_sn++].i = _i + 1;\n")
        .append("    }\n")
        .append("    _i++;\n")
        .append("  }\n")
        .append("  free(_stk);\n}\n");
    }
    bodies.append("static void ").append(fn).append("(V *s0, V *s1, void *_kc0) {\n")
      .append("  ").append(dst).append(" *_ds = (").append(dst).append(" *)_kc0;\n")
      .append("  if (_ds->i == _ds->cs->n) { _ds->cs->kf(s0, s1, _ds->cs->kc); return; }\n")
      .append("  if (_ds->d >= 8u) { ").append(iterFn).append("(s0, s1, _ds->cs, _ds->i); return; }\n")
      .append("  ").append(dst).append(" _nx = { _ds->cs, _ds->i + 1, _ds->d + 1 };\n")
      .append("  ").append(stepFn).append("(s0, s1, _ds->cs, _ds->i, ").append(fn).append(", &_nx);\n}\n");

    o.append("{\n");
    String[] bvs = new String[G];
    Ctx ec = x;
    for (int gi = 0; gi < G; gi++) {
      bvs[gi] = nm("_bs");
      o.append("V ").append(bvs[gi]).append(" = set_bound(").append(ev(bs[gi], ec)).append(", 0);\n");
      ec = ec.live(bvs[gi]);
    }
    String tot = nm("_tot");
    o.append("uint64_t ").append(tot).append(" = 1;\n");
    o.append("if (");
    for (int gi = 0; gi < G; gi++) {
      if (gi > 0) o.append(" || ");
      o.append("VN(").append(bvs[gi]).append(") == 0");
    }
    o.append(") ").append(tot).append(" = 0;\nelse {\n");
    for (int gi = 0; gi < G; gi++) {
      int nf = tup[gi] ? 1 : ps[gi].length;
      for (int pi = 0; pi < nf; pi++) {
        o.append("  if (").append(tot).append(" > UINT64_MAX / VN(").append(bvs[gi]).append(")) tl_fail(75, \"Bounded quantifier domain too large.\");\n");
        o.append("  ").append(tot).append(" *= VN(").append(bvs[gi]).append(");\n");
      }
      if (tup[gi]) {
        String tj = nm("_tj"), te = nm("_te");
        o.append("  for (uint32_t ").append(tj).append(" = 0; ").append(tj).append(" < VN(").append(bvs[gi]).append("); ").append(tj).append("++) { V ").append(te).append(" = VD(").append(bvs[gi]).append(")[").append(tj).append("]; if (VK(").append(te).append(") != K_FCN || !VSEQ(").append(te).append(") || VN(").append(te).append(") != ").append(ps[gi].length).append("u) tl_fail(75, tl_msgs[TL_MSG_ARG_MISMATCH]); }\n");
      }
    }
    o.append("}\n");
    String kfName, kcExpr;
    if (k instanceof TailRecK) {
      kfName = "_kf";
      kcExpr = "_kc";
    } else {
      kfName = "rk" + (nk++);
      boolean inRa = recActDepth > 0;
      List<String> lv = new ArrayList<>(x.live);
      boolean needStruct = inRa || !lv.isEmpty();
      String kst = kfName + "_t";
      if (needStruct) {
        protos.append("typedef struct { ");
        if (inRa) protos.append("void (*_kf)(V *, V *, void *); void *_kc; ");
        for (int i = 0; i < lv.size(); i++) {
          String v = lv.get(i);
          protos.append(v.endsWith("->memo") ? "tl_th *f" + i + "; " : "V f" + i + "; ");
        }
        protos.append("} ").append(kst).append(";\n");
      }
      protos.append("static void ").append(kfName).append("(V *s0, V *s1, void *_kc0);\n");
      int savedSite = curSite;
      StringBuilder kb = new StringBuilder();
      kb.append("  (void)s0; (void)s1; (void)_kc0;\n");
      if (needStruct) {
        kb.append("  ").append(kst).append(" *_cs = (").append(kst).append(" *)_kc0;\n");
        if (inRa) kb.append("  void (*_kf)(V *, V *, void *) = _cs->_kf; void *_kc = _cs->_kc; (void)_kf; (void)_kc;\n");
        for (int i = 0; i < lv.size(); i++) {
          String v = lv.get(i);
          if (v.endsWith("->memo")) {
            String tn = v.substring(0, v.length() - 6);
            kb.append("  tl_th *").append(tn).append(" = _cs->f").append(i).append("; (void)").append(tn).append(";\n");
          } else {
            kb.append("  V ").append(v).append(" = _cs->f").append(i).append("; (void)").append(v).append(";\n");
          }
        }
      }
      kb.append("  TL_SITE(").append(outerSite).append(");\n");
      k.emit(kb, x.unknownAssign(++fnScope));
      curSite = savedSite;
      bodies.append("static void ").append(kfName).append("(V *s0, V *s1, void *_kc0) {\n").append(kb).append("}\n");
      if (needStruct) {
        String ks = nm("_ks");
        o.append(kst).append(" ").append(ks).append(" = {");
        boolean first = true;
        if (inRa) { o.append("_kf, _kc"); first = false; }
        for (String v : lv) {
          if (!first) o.append(", ");
          first = false;
          o.append(v.endsWith("->memo") ? v.substring(0, v.length() - 6) : v);
        }
        o.append("};\n");
        kcExpr = "&" + ks;
      } else {
        kcExpr = "NULL";
      }
    }
    String bfVar = nm("_bf"), bfdVar = nm("_bfd");
    o.append(st).append(" ").append(bfVar).append(" = { { ");
    for (int gi = 0; gi < G; gi++) o.append(gi > 0 ? ", " : "").append(bvs[gi]);
    o.append(" }, ").append(tot).append(", ").append(kfName).append(", ").append(kcExpr);
    for (String v : capLive) o.append(", ").append(v.endsWith("->memo") ? v.substring(0, v.length() - 6) : v);
    o.append(" };\n");
    o.append(dst).append(" ").append(bfdVar).append(" = { &").append(bfVar).append(", 0, 0 };\n");
    o.append(fn).append("(s0, s1, &").append(bfdVar).append(");\n");
    if (!(k instanceof TailRecK)) o.append("TL_SITE(").append(outerSite).append(");\n");
    o.append("}\n");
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
    boolean match = false;
    if (sameExpr(c0, setE, x.env, x.env) && c1 instanceof OpApplNode se && se.getOperator() instanceof OpDefNode sd
        && BuiltInOPs.getOpCode(sd.getName()) == OPCODE_se && se.getArgs().length == 1
        && sameExpr(se.getArgs()[0], elem, x.env, x.env)) match = true;
    else if (sameExpr(c1, setE, x.env, x.env) && c0 instanceof OpApplNode se && se.getOperator() instanceof OpDefNode sd
        && BuiltInOPs.getOpCode(sd.getName()) == OPCODE_se && se.getArgs().length == 1
        && sameExpr(se.getArgs()[0], elem, x.env, x.env)) match = true;
    if (!match || levelOfNode(setE) > 1 || levelOfNode(elem) > 1) return false;
    if (!pure(setE, new HashSet<>(), SIDE_EFFECTS) || !pure(elem, new HashSet<>(), SIDE_EFFECTS)) return false;
    writes[vi]++;
    int idx = vbase[vi];
    String sv = nm("_fs"), rv = nm("_fr");
    o.append("{ V ").append(sv).append(" = set_force(").append(ev(setE, x)).append("); V ").append(rv)
     .append(" = set_add_in(").append(sv).append(", ").append(ev(elem, x)).append(");\n");
    o.append("if (").append(rv).append(" != ").append(sv).append(") { s1[").append(idx).append("] = ").append(rv).append(";\n");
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
    if (vars.length > 0 && vars.length < 63 && x.mustAssign == (1L << vars.length) - 1L) {
      StringBuilder c = new StringBuilder();
      for (int j = i; j < g.length; j++) c.append(j > i ? " && " : "").append("(").append(bo(g[j], x)).append(")");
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
          String rv = nm("_rv"), ic = "_ic" + (icCount++);
          protos.append("static __thread uint64_t ").append(ic).append(";\n");
          o.append("V ").append(rv).append(" = rec_get_c(").append(rc).append(", ").append(str(UniqueString.uniqueStringOf(fld))).append(", &").append(ic).append(");\n");
          cx = cx.withRecCse(key, rv).live(rv);
        }
      }
    }
    Ctx fx = cx;
    act(g[i], fx, (oo, y) -> conj(g, i + 1, fx.merge(y), k, oo), o);
  }

  void inlineAct(OpDefNode d, Env base, Env baseSubst, ExprOrOpArgNode[] g, Ctx x, K k0, StringBuilder o, SemanticNode n) {
    FormalParamNode[] ps = d.getParams();
    Env e = new Env(base);
    Ctx c = x;
    int outer = curSite, id = site("action " + d.getName());
    K k = new K() {
      public void emit(StringBuilder oo, Ctx y) {
        int in = curSite;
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
      if (!NOFAST && !x.init && levelOfNode(g[i]) < 2 && stParams.contains(ps[i]) && loc(g[i], x) == null && shapeOf(g[i], x, 0) == null) {
        String memo = nm("_A");
        o.append("V ").append(memo).append(" = ").append(ev(g[i], x)).append(";\n");
        TX tg = tv(g[i], x);
        e.m.put(ps[i], new BVal(memo, tg != null && tg.t.k != TS ? tg.t : null));
        c = c.live(memo);
        continue;
      }
      String memo = null;
      if (!NOFAST && (!x.init || x.subst == null) && levelOfNode(g[i]) < (x.init ? 1 : 2)) {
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

  void unchanged(ExprOrOpArgNode e, Ctx x, K k, StringBuilder o) {
    if (e instanceof LabelNode l) { unchanged(unlabel(l), x, k, o); return; }
    if (e instanceof SubstInNode s) { unchanged(s.getBody(), pushSubst(s, x), k, o); return; }
    if (e instanceof OpApplNode a) {
      SymbolNode op = a.getOperator();
      if (op instanceof OpDeclNode d && d.getKind() == VariableDeclKind) {
        String es = enSlotExpr(d, x);
        if (es != null) {
          if (x.init) throw refuse("UNCHANGED in initial predicate", e);
          String r = nm("_r"), as = nm("_as");
          o.append("{ V ").append(r).append(" = ").append(ev(e, x)).append("; if (VK(").append(r).append(") == K_LAZY) ").append(r).append(" = v_norm(").append(r).append(");\n");
          o.append("int ").append(as).append(" = ").append(es).append(" == VNONE;\n");
          o.append("if (").append(as).append(" || veq(").append(es).append(", ").append(r).append(")) {\n");
          o.append("if (").append(as).append(") ").append(es).append(" = ").append(r).append(";\n");
          k.emit(o, x.live(r));
          o.append("if (").append(as).append(") ").append(es).append(" = VNONE;\n} }\n");
          return;
        }
        Bind sb = lookupSubst(d, x);
        if (sb instanceof BSubst bs) { unchanged(bs.e(), x.withSubst(bs.env(), bs.subst()), k, o); return; }
        Integer vio = varIndex.get(d);
        if (vio == null) throw refuse((substs.containsKey(d) ? "INSTANCE substitution for variable " : "unknown variable ") + d.getName(), e);
        int vi = vio;
        if (x.init) throw refuse("UNCHANGED in initial predicate", e);
        if (agg(vi)) { unchangedAgg(vi, x, k, o); return; }
        int i = vbase[vi];
        if (isFresh(vi, x)) {
          o.append("{ s1[").append(i).append("] = s0[").append(i).append("];\n");
          k.emit(o, x.assign(vi));
          o.append("s1[").append(i).append("] = VNONE; }\n");
          return;
        }
        String t = target(x), r = nm("_r"), as = nm("_as");
        o.append("{ V ").append(r).append(" = s0[").append(i).append("]; int ").append(as).append(" = s1[").append(i).append("] == VNONE;\n");
        String eq = typed(vi) ? "TQ" + vi + "(s1[" + i + "], s1[NS + " + i + "], " + r + ", VNONE)" : "veq(s1[" + i + "], " + r + ")";
        o.append("if (").append(as).append(" || ").append(eq).append(") {\nif (").append(as).append(") s1[").append(i).append("] = ").append(r).append(";\n");
        k.emit(o, x.assign(vi));
        o.append("if (").append(as).append(") s1[").append(i).append("] = VNONE;\n} }\n");
        return;
      }
      if (op instanceof OpDefNode d) {
        int oc = BuiltInOPs.getOpCode(d.getName());
        if (oc == OPCODE_tup) { unchangedList(a.getArgs(), 0, x, k, o); return; }
        if (oc == 0 && a.getArgs().length == 0 && !isStd(d) && x.env.get(d) == null) {
          Object look = tool.lookup(d, Context.Empty, false);
          OpDefNode dd = look instanceof OpDefNode od ? od : d;
          if (dd.getKind() == UserDefinedOpKind) { unchanged(dd.getBody(), x.env(new Env(null)), k, o); return; }
        }
      }
      if (op instanceof FormalParamNode fp && a.getArgs().length == 0 && x.env.get(fp) instanceof BExpr be) {
        unchanged(be.e(), x.withSubst(be.env(), be.subst()), k, o);
        return;
      }
    }
    o.append("if (veq(").append(ev(e, x.prime())).append(", ").append(ev(e, x)).append(")) {\n");
    k.emit(o, x);
    o.append("}\n");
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

  void unchangedList(ExprOrOpArgNode[] g, int i, Ctx x, K k, StringBuilder o) {
    if (i == g.length) { k.emit(o, x); return; }
    unchanged(g[i], x, (oo, y) -> unchangedList(g, i + 1, x.merge(y), k, oo), o);
  }

  void guard(SemanticNode n, Ctx x, K k, StringBuilder o) {
    String cond = x.en != null ? bc(n, x, "In computing ENABLED, TLC expected a boolean expression,\nbut instead found %s.") : bo(n, x);
    o.append("if (").append(cond).append(") {\n");
    k.emit(o, x);
    o.append("}\n");
  }

  final Map<OpDefNode, Lay> activeRecShape = new HashMap<>();
  final Map<String, String> aggRecFns = new HashMap<>();
  final Set<String> aggRecSafe = new HashSet<>();
  int nAggRec = 0;

  boolean actRef(SemanticNode n, OpDefNode d) {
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
    fn = "opAgg" + (nAggRec++) + "_" + safe(dd.getName().toString());
    aggRecFns.put(key, fn);
    FormalParamNode[] ps = dd.getParams();
    StringBuilder sig = new StringBuilder("static int " + fn + "(V *s0, V *s1");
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
    protos.append(sig).append(";\n");
    StringBuilder fb = new StringBuilder();
    fb.append(sig).append(" {\n  (void)s0; (void)s1;\n  int _af = 0;\n");
    Ctx bx = new Ctx(en, false, false, null, lv, -1L, 0L, ++fnScope, true);
    s0Unsure++;
    try {
      assignInto(L, "_out", dd.getBody(), bx, fb, "_af");
    } finally {
      s0Unsure--;
    }
    if (fb.indexOf("_af = 1") < 0) aggRecSafe.add(fn);
    fb.append("  return !_af;\n}\n");
    bodies.append(fb);
    return fn;
  }

  void assignInto(Lay L, String p, ExprOrOpArgNode e, Ctx x, StringBuilder o, String f) {
    if (e instanceof LetInNode l) {
      Ctx c = x;
      o.append("{\n");
      Set<SymbolNode> stLets = strict(l.getBody());
      OpDefNode[] lets = l.getLets();
      for (int li = 0; li < lets.length; li++) {
        OpDefNode d = lets[li];
        if (d.getInRecursive()) { c = letRec(d, c); continue; }
        if (d.getArity() == 0) {
          if (needsLazyDom(l, li, d, c)) {
            String dm = nm("_Ld");
            if (NOFAST) {
              o.append("V ").append(dm).append(" = VNONE;\n");
              Env en = c.env.with(d, null);
              en.m.put(d, new BLet(d, en, c.subst, null, null, false, false, false, List.of(), dm));
              c = c.env(en).live(dm);
            } else {
              String m = nm("_L");
              o.append("V ").append(m).append(" = VNONE, ").append(dm).append(" = VNONE;\n");
              Env en = c.env.with(d, null);
              en.m.put(d, new BLet(d, en, c.subst, m, null, false, false, false, List.of(), dm));
              c = c.env(en).live(m, dm);
            }
            continue;
          }
          boolean md = mentionsDomLet(d.getBody(), c.env);
          boolean isLzApp = d.getBody() != null && canBeLazyFcn(d.getBody(), c.env, 0) && appliedUse(l.getBody(), d);
          Lay sk = !md && !isLzApp && d.getBody() != null ? shapeOf(d.getBody(), c, 0) : null;
          if (sk != null && sk.kind != LLEAF && stLets.contains(d)) {
            String m = nm("_Lg"), lf = m + "f";
            Lay want = sk.shapeKey().equals(L.shapeKey()) ? L : sk;
            Lay ul = emitAggTmp(want, m, d.getBody(), c, o, lf);
            Env en = c.env.with(d, null);
            en.m.put(d, new BLoc(new Loc(ul, m, "0", -1, false)));
            c = c.env(en);
            continue;
          }
          String m = nm("_L");
          if (!md && !isLzApp && stLets.contains(d) && d.getBody() != null && loc(d.getBody(), c) == null && shapeOf(d.getBody(), c, 0) == null) {
            o.append("V ").append(m).append(" = ").append(ev(d.getBody(), c)).append(";\n");
            Env en = c.env.with(d, null);
            en.m.put(d, bv(m));
            c = c.env(en).live(m);
          } else {
            o.append("V ").append(m).append(" = VNONE;\n");
            Env en = c.env.with(d, null);
            en.m.put(d, new BLet(d, en, c.subst, m));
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
          if (b != null) copyConv(b, L, p, o, f);
          else assignInto(L, p, g[0], x, o, f);
          for (int i = 1; i < g.length; i++) {
            ExprOrOpArgNode[] pa = ((OpApplNode) g[i]).getArgs();
            ExprOrOpArgNode[] path = ((OpApplNode) pa[0]).getArgs();
            excInto(L, p, path, 0, pa[1], x, o, f, b != null && !b.chk && i == 1);
          }
          return;
        }
      }
      if (oc == OPCODE_fc && L.kind == LFCN) {
        if (isClosedConst(a, x) && pure(a, new HashSet<>(), SIDE_EFFECTS) && probeSafe(a, new HashSet<>(), 0)) {
          EvalRes er = evalConstCap(a);
          if (er.err() != null) { o.append("(void)").append(deferredFail(er.err(), null, false)).append(";\n"); return; }
          if (er.val() != null && valSmallForForce(er.val(), new int[]{MAX_CONST_NODES})) {
            try { er.val().fingerPrint(0L); } catch (RuntimeException ex) {
              o.append("(void)").append(deferredFail(fpCheck(a, ex, true), null, false)).append(";\n");
              return;
            }
          }
        }
        FormalParamNode[][] ps = a.getBdedQuantSymbolLists();
        ExprNode[] bs = a.getBdedQuantBounds();
        boolean[] tup = a.isBdedQuantATuple();
        tlc2.value.impl.Value dv = levelOfNode(bs[0]) == 0 && stateFree(bs[0], new HashSet<>()) ? constEval(bs[0]) : null;
        if (ps.length == 1 && !tup[0] && ps[0].length == 1 && dv != null && domUniv(dv) == L.dom) {
          String k = nm("_k"), xv = nm("_x");
          Ty et = L.dom.comps != null ? null : L.dom.ints ? tInt(L.dom.lo, L.dom.lo + L.dom.n - 1) : new Ty(TE, 0, 0, L.dom, null);
          o.append("for (uint32_t ").append(k).append(" = 0; ").append(k).append(" < ").append(L.dom.n).append("u; ").append(k).append("++) { V ").append(xv).append(" = U").append(L.dom.id).append("v[").append(k).append("];\n");
          BVal kbv = new BVal(xv, et, null, null, false, null, null, null, false, null, null, -1, L.dom, k, x.scope);
          Ctx kx = new Ctx(x.env.with(ps[0][0], kbv), x.primed, x.init, x.at, x.live, x.mayAssign, x.mustAssign, x.scope, x.s0Known, x.fcnCse, x.recCse).live(xv);
          boolean red = dv instanceof tlc2.value.impl.Reducible;
          if (red) o.append("tl_in_fcn++;\n");
          assignInto(L.el, "(" + p + " + " + k + " * " + L.el.n + ")", g[0], kx, o, f);
          if (red) o.append("tl_in_fcn--;\n");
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
    o.append("if (!LU").append(L.id).append("(").append(evNorm(e, x)).append(", ").append(p).append(")) ").append(f).append(" = 1;\n");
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
      if (ps.length == 1 && !tup[0] && ps[0].length == 1 && levelOfNode(bs[0]) == 0 && stateFree(bs[0], new HashSet<>())) {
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

  boolean usesAt(SemanticNode n) {
    if (n == null) return false;
    if (n.getKind() == AtNodeKind) return true;
    if (n instanceof LetInNode l) {
      for (OpDefNode d : l.getLets()) if (usesAt(d.getBody())) return true;
      return usesAt(l.getBody());
    }
    if (!(n instanceof OpApplNode a)) return false;
    for (ExprOrOpArgNode g : a.getArgs()) if (usesAt(g)) return true;
    ExprNode[] bs = a.getBdedQuantBounds();
    if (bs != null) for (ExprNode b : bs) if (usesAt(b)) return true;
    return false;
  }

  boolean excOk(Lay L, ExprOrOpArgNode[] path, int pi) {
    if (pi == path.length || L.kind == LLEAF) return true;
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
        if (L.kind == LLEAF && L.t != null) atTx.put(at, txOfRaw(L.t, p + "[0]", fromS0));
        c = x.at(at).live(at);
        StringBuilder body = new StringBuilder();
        assignInto(L, p, val, c, body, f);
        if (usedAt.contains(at) || mentions(body, at)) {
          o.append("{ V ").append(at).append(" = ").append(L.kind == LLEAF ? boxLeaf(L, p + "[0]") : lb(L) + "(" + p + ")").append(";\n")
           .append(body).append("}\n");
        } else {
          o.append(body);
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
      if (mayOot) o.append("int ").append(f).append(" = 0;\n");
      o.append(ab);
      if (mayOot) o.append("if (__builtin_expect(").append(f).append(", 0)) { s1[NS + ").append(b).append("] = ").append(fb).append("; for (int _j = 0; _j < ").append(n).append("; _j++) s1[").append(b).append(" + _j] = VOOT; }\n");
      k.emit(o, x.assign(vi));
      o.append("memset(s1 + ").append(b).append(", 0xFF, ").append(n).append(" * sizeof(V)); }\n");
      return;
    }
    o.append("{ V ").append(g).append("[").append(n).append("]; ");
    if (mayOot) o.append("int ").append(f).append(" = 0; V ").append(gs).append(" = VNONE;\n");
    else o.append("\n");
    o.append(ab);
    if (mayOot) o.append("if (__builtin_expect(").append(f).append(", 0)) { ").append(gs).append(" = ").append(fb).append("; for (int _j = 0; _j < ").append(n).append("; _j++) ").append(g).append("[_j] = VOOT; }\n");
    commitAgg(vi, t, g, mayOot ? gs : "VNONE", x, k, o);
    o.append("}\n");
  }

  boolean tryDirectInAgg(int vi, ExprOrOpArgNode set, Ctx x, K kk, StringBuilder o) {
    if (NOFAST || boxedMode) return false;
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
          if (ru != null && !ru.ints && ru.at != null) { rcard = ru.n; elemExpr = "U" + ru.id + "a[" + ixVar + "[" + qVar + "]]"; }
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
    o.append("if (").append(t).append("[").append(b).append("] == VNONE) {\n");
    if (total > 0) {
      o.append("V ").append(gv).append("[").append(n).append("]; uint32_t ").append(ixVar).append("[").append(n).append("] = {0};\n");
      o.append("for (uint64_t ").append(cVar).append(" = 0; ").append(cVar).append(" < ").append(total).append("ull; ").append(cVar).append("++) {\n");
      o.append("for (uint32_t ").append(qVar).append(" = 0; ").append(qVar).append(" < ").append(n).append("u; ").append(qVar).append("++) ").append(gv).append("[").append(qVar).append("] = ").append(elemExpr).append(";\n");
      o.append("{ uint64_t ").append(rm).append(" = TL_MARK();\n");
      commitAgg(vi, t, gv, "VNONE", x, kk, o);
      o.append(rel(rm, x.live)).append("}\n");
      o.append("for (uint32_t ").append(qVar).append(" = ").append(n).append("u; ").append(qVar).append("-- > 0;) { if (++").append(ixVar).append("[").append(qVar).append("] < ").append(rcard).append("u) break; ").append(ixVar).append("[").append(qVar).append("] = 0; }\n");
      o.append("}\n");
    }
    o.append("} else if (set_mem(").append(ev(set, x)).append(", BXG(").append(t).append(", ").append(b).append(", LB").append(ly.id).append("))) {\n");
    kk.emit(o, x.assign(vi));
    o.append("}\n");
    return true;
  }

  final Set<Integer> subsetOrders = new HashSet<>();

  String subsetOrder(int n) {
    String nm = "SO" + n;
    if (!subsetOrders.add(n)) return nm;
    List<Integer> ms = new ArrayList<>();
    for (int m = 0; m < 1 << n; m++) ms.add(m);
    ms.sort((a, b) -> {
      if (Integer.bitCount(a) != Integer.bitCount(b)) return Integer.bitCount(a) - Integer.bitCount(b);
      int c = a ^ b;
      return (a & Integer.lowestOneBit(c)) != 0 ? -1 : 1;
    });
    StringBuilder t = new StringBuilder("static const uint32_t " + nm + "[] = {");
    for (int i = 0; i < ms.size(); i++) t.append(i == 0 ? "" : ", ").append(ms.get(i)).append("u");
    protos.append(t).append("};\n");
    return nm;
  }

  void inAgg(int vi, ExprOrOpArgNode set, Ctx x, K k, StringBuilder o) {
    K kk = lift(k, x);
    if (x.en == null && tryDirectInAgg(vi, set, x, kk, o)) return;
    String t = target(x), S = nm("_S"), g = nm("_g"), gs = g + "s", j = nm("_j");
    int b = vbase[vi], n = vlay[vi].n;
    layIds(vlay[vi]);
    o.append("{ V ").append(S).append(" = ").append(ev(set, x)).append(";\n");
    o.append("if (").append(t).append("[").append(b).append("] == VNONE) { V _f = set_force(").append(S).append("); for (uint32_t ").append(j).append(" = 0; ").append(j).append(" < VN(_f); ").append(j).append("++) {\n");
    o.append("V ").append(g).append("[").append(n).append("]; V ").append(gs).append(" = VNONE; if (!LU").append(vlay[vi].id).append("(VD(_f)[").append(j).append("], ").append(g).append(")) { ").append(gs).append(" = VD(_f)[").append(j).append("]; for (int _i = 0; _i < ").append(n).append("; _i++) ").append(g).append("[_i] = VOOT; }\n");
    String rm = nm("_rm");
    o.append("{ uint64_t ").append(rm).append(" = TL_MARK();\n");
    commitAgg(vi, t, g, gs, x, kk, o);
    o.append(rel(rm, x.live)).append("}\n");
    if (x.en != null) o.append("if (tl_en_flag) break;\n");
    o.append("} } else if (set_mem(").append(S).append(", BXG(").append(t).append(", ").append(b).append(", LB").append(vlay[vi].id).append("))) {\n");
    kk.emit(o, x.assign(vi));
    o.append("} }\n");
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
