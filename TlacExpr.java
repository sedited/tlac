import tla2sany.semantic.*;
import tlc2.output.EC;
import tlc2.output.MP;
import tlc2.tool.Action;
import tlc2.tool.BuiltInOPs;
import tlc2.tool.TLCState;
import tlc2.tool.impl.FastTool;
import tlc2.util.Context;
import tlc2.util.Vect;
import tlc2.value.impl.*;

import java.util.*;
import java.util.function.*;

abstract class TlacExpr extends TlacTypes {
  TlacExpr(FastTool tool) throws Exception { super(tool); }
  abstract void act(SemanticNode n, Ctx x, K k, StringBuilder o);
  abstract Lay shapeOf(SemanticNode e, Ctx x, int depth);
  abstract Lay emitAggTmp(Lay shape, String m, ExprOrOpArgNode rhs, Ctx c, StringBuilder o, String f);
  abstract String aggEq(ExprOrOpArgNode a, ExprOrOpArgNode b, Ctx x);
  String varRead(OpDeclNode d, Ctx x, SemanticNode where) {
    if (x.primed && isEnAbstractVar(d, x)) return enSlotRead(d, x);
    Integer i = varIndex.get(d);
    if (i == null) throw refuse((substs.containsKey(d) ? "INSTANCE substitution for variable " : "unknown variable ") + d.getName(), where);
    if (!x.primed && x.s0Known && s0Unsure == 0) {
      if (boxedMode) return "s0[" + i + "]";
      if (agg(i)) { if (failDepth == 0) boxCount[i]++; return lb(vlay[i]) + "(s0 + " + vbase[i] + ")"; }
      if (typed(i)) return boxRaw(i, "s0[" + vbase[i] + "]");
      return "s0[" + vbase[i] + "]";
    }
    String s = x.primed ? "s1" : "s0";
    if (boxedMode) return "RV(" + s + ", " + i + ")";
    if (agg(i)) { if (failDepth == 0) boxCount[i]++; return "BXG(" + s + ", " + vbase[i] + ", " + lb(vlay[i]) + ")"; }
    if (typed(i)) return "BXV(" + s + ", " + vbase[i] + ", " + boxRaw(i, "_v") + ")";
    return "RV(" + s + ", " + vbase[i] + ")";
  }

  String args(String[] a) { return String.join(", ", a); }

  String ev(SemanticNode n, Ctx x) {
    switch (n.getKind()) {
    case NumeralKind: {
      NumeralNode nn = (NumeralNode) n;
      if (nn.bigVal() != null) {
        if (inWork) {
          try {
            long v = nn.bigVal().longValueExact();
            String lit = v == Long.MIN_VALUE ? "(-9223372036854775807ll - 1)" : v + "ll";
            return "v_int(" + lit + ")";
          } catch (ArithmeticException e) {
            throw refuse("big integer literal", n);
          }
        }
        throw refuse("big integer literal", n);
      }
      return "v_int(" + nn.val() + ")";
    }
    case StringKind: return str(((StringNode) n).getRep());
    case OpApplKind: {
      String ce = narrowConst((OpApplNode) n, x, false);
      if (ce != null) return ce;
      String h = hoist((OpApplNode) n, x);
      if (h != null) return h;
      return evAppl((OpApplNode) n, x);
    }
    case LetInKind: return letIn((LetInNode) n, x, false);
    case LabelKind: return ev(((LabelNode) n).getBody(), x);
    case SubstInKind: {
      SubstInNode s = (SubstInNode) n;
      return ev(s.getBody(), pushSubst(s, x));
    }
    case AtNodeKind:
      if (x.at == null) throw refuse("@ outside EXCEPT", n);
      usedAt.add(x.at);
      return x.at;
    case OpArgKind: throw refuse("operator argument used as a value", n);
    default: throw refuse("expression kind " + n.getKind(), n);
    }
  }

  String boOp(int oc, OpApplNode a, ExprOrOpArgNode[] g, Ctx x) {
    switch (oc) {
    case OPCODE_cl: case OPCODE_land: {
      StringBuilder b = new StringBuilder("(");
      for (int i = 0; i < g.length; i++) { if (i > 0) b.append(" && "); b.append(bo(g[i], x)); }
      return b.append(")").toString();
    }
    case OPCODE_dl: case OPCODE_lor: {
      StringBuilder b = new StringBuilder("(");
      for (int i = 0; i < g.length; i++) { if (i > 0) b.append(" || "); b.append(bo(g[i], x)); }
      return b.append(")").toString();
    }
    case OPCODE_lnot: return "(!" + bo(g[0], x) + ")";
    case OPCODE_implies: return "(!" + bo(g[0], x) + " || " + bo(g[1], x) + ")";
    case OPCODE_equiv:
      if (seqDom(g[0], g[1], x)) {
        String o1 = nm("_o"), o2 = nm("_o");
        return "({ int " + o1 + " = " + bo(g[0], x) + "; int " + o2 + " = " + bo(g[1], x) + "; " + o1 + " == " + o2 + "; })";
      }
      return "(" + bo(g[0], x) + " == " + bo(g[1], x) + ")";
    case OPCODE_eq: {
      if (seqDom(g[0], g[1], x)) return veqOf(g[0], g[1], x);
      String t = tvEq(g[0], g[1], x);
      if (t != null) return t;
      String ag = aggEq(g[0], g[1], x);
      if (ag != null) return ag;
      String fe = filterEmptyBo(g[0], g[1], x, true);
      if (fe != null) return fe;
      if (!NOFAST && isInt(g[0], x) && isInt(g[1], x)) return "(" + iv(g[0], x) + " == " + iv(g[1], x) + ")";
      return veqOf(g[0], g[1], x);
    }
    case OPCODE_noteq: {
      if (seqDom(g[0], g[1], x)) return "(!" + veqOf(g[0], g[1], x) + ")";
      String t = tvEq(g[0], g[1], x);
      if (t != null) return "(!" + t + ")";
      String ag = aggEq(g[0], g[1], x);
      if (ag != null) return "(!" + ag + ")";
      String fe = filterEmptyBo(g[0], g[1], x, false);
      if (fe != null) return fe;
      if (!NOFAST && isInt(g[0], x) && isInt(g[1], x)) return "(" + iv(g[0], x) + " != " + iv(g[1], x) + ")";
      return "(!" + veqOf(g[0], g[1], x) + ")";
    }
    case OPCODE_in: {
      if (seqDom(g[0], g[1], x)) return memIn(g[0], g[1], x);
      String t = tvIn(g[0], g[1], x);
      if (t != null) return t;
      String sa = smallAtomIn(g[0], g[1], x);
      return sa != null ? sa : memIn(g[0], g[1], x);
    }
    case OPCODE_notin: {
      if (seqDom(g[0], g[1], x)) return "(!" + memIn(g[0], g[1], x) + ")";
      String t = tvIn(g[0], g[1], x);
      if (t != null) return "(!" + t + ")";
      String sa = smallAtomIn(g[0], g[1], x);
      return "(!" + (sa != null ? sa : memIn(g[0], g[1], x)) + ")";
    }
    case OPCODE_subseteq: {
      if (seqDom(g[0], g[1], x)) {
        String o1 = nm("_o"), o2 = nm("_o");
        return "({ V " + o1 + " = " + ev(g[0], x) + "; V " + o2 + " = " + ev(g[1], x) + "; set_subseteq(" + o1 + ", " + o2 + "); })";
      }
      TX t = tv(a, x); return t != null ? t.c : "set_subseteq(" + ev(g[0], x) + ", " + ev(g[1], x) + ")";
    }
    case OPCODE_be: return quant(a, x, true);
    case OPCODE_bf: return quant(a, x, false);
    case OPCODE_unchanged: return unchangedBo(g[0], x, 0);
    case OPCODE_sa: return "(" + bo(g[0], x) + " || " + unchangedBo(g[1], x, 0) + ")";
    case OPCODE_aa: return "(" + bo(g[0], x) + " && !(" + unchangedBo(g[1], x, 0) + "))";
    default: return null;
    }
  }

  String bo(SemanticNode n, Ctx x) {
    if (n.getKind() == LabelKind) return bo(((LabelNode) n).getBody(), x);
    if (n.getKind() == SubstInKind) {
      SubstInNode s = (SubstInNode) n;
      return bo(s.getBody(), pushSubst(s, x));
    }
    if (n.getKind() == OpApplKind) {
      OpApplNode a = (OpApplNode) n;
      String ce = narrowConst(a, x, true);
      if (ce != null) return ce;
      SymbolNode op = a.getOperator();
      ExprOrOpArgNode[] g = a.getArgs();
      int oc = op instanceof OpDefNode ? BuiltInOPs.getOpCode(op.getName()) : 0;
      if (oc != 0) {
        String r = boOp(oc, a, g, x);
        if (r != null) return r;
      }
      if (op instanceof OpDefNode d && oc == 0 && isStd(d)) {
        String co = cmpOp(d.getName().toString());
        if (co != null) {
          if (seqDom(g[0], g[1], x)) {
            String o1 = nm("_o"), o2 = nm("_o");
            return "({ int64_t " + o1 + " = " + iv(g[0], x) + "; int64_t " + o2 + " = " + iv(g[1], x) + "; " + o1 + " " + co + " " + o2 + "; })";
          }
          return "(" + iv(g[0], x) + " " + co + " " + iv(g[1], x) + ")";
        }
      }
    }
    TX t = tv(n, x);
    if (t != null && t.t.k == TB) return t.c;
    return "truth(" + ev(n, x) + ")";
  }

  static final Set<String> IARITH = Set.of("+", "-", "*", "\\div", "%", "^", "-.");

  OpDefNode stdOp(SemanticNode n) {
    if (n.getKind() != OpApplKind) return null;
    if (!(((OpApplNode) n).getOperator() instanceof OpDefNode d)) return null;
    if (BuiltInOPs.getOpCode(d.getName()) != 0 || d.getKind() == BuiltInKind || !isStd(d)) return null;
    return d;
  }

  tlc2.value.impl.IntValue intConst(SemanticNode n) {
    if (n.getKind() != OpApplKind) return null;
    OpApplNode a = (OpApplNode) n;
    if (!(a.getOperator() instanceof OpDeclNode d) || d.getKind() != ConstantDeclKind || a.getArgs().length > 0) return null;
    if (!pureSym(tool, d, new HashSet<>(), SIDE_EFFECTS)) return null;
    return tool.lookup(d, Context.Empty, false) instanceof tlc2.value.impl.IntValue v ? v : null;
  }

  boolean isInt(SemanticNode n, Ctx x) {
    if (n.getKind() == LabelKind) return isInt(((LabelNode) n).getBody(), x);
    if (n.getKind() == SubstInKind) {
      SubstInNode s = (SubstInNode) n;
      return isInt(s.getBody(), pushSubst(s, x));
    }
    if (x.subst != null && n instanceof OpApplNode a && a.getArgs().length == 0 && a.getOperator() instanceof OpDeclNode d) {
      Bind sb = lookupSubst(d, x);
      if (sb instanceof BSubst bs) return isInt(bs.e(), x.withSubst(bs.env(), bs.subst()));
      if (sb != null) return false;
    }
    TX t = tv(n, x);
    return t != null ? t.t.k == TI : x.subst == null && isInt(n);
  }

  boolean isInt(SemanticNode n) {
    if (n.getKind() == LabelKind) return isInt(((LabelNode) n).getBody());
    if (n.getKind() == SubstInKind) return false;
    if (n.getKind() == NumeralKind) return ((NumeralNode) n).bigVal() == null;
    if (n.getKind() == LetInKind) return isInt(((LetInNode) n).getBody());
    if (n.getKind() != OpApplKind) return false;
    OpApplNode a = (OpApplNode) n;
    if (a.getOperator() instanceof OpDefNode d && BuiltInOPs.getOpCode(d.getName()) == OPCODE_ite) return isInt(a.getArgs()[1]) && isInt(a.getArgs()[2]);
    OpDefNode d = stdOp(n);
    if (d != null) {
      String s = d.getName().toString();
      return IARITH.contains(s) || s.equals("Len") || s.equals("Cardinality");
    }
    return intConst(n) != null;
  }

  String iv(SemanticNode n, Ctx x) {
    if (n.getKind() == LabelKind) return iv(((LabelNode) n).getBody(), x);
    if (n.getKind() == SubstInKind) {
      SubstInNode s = (SubstInNode) n;
      return iv(s.getBody(), pushSubst(s, x));
    }
    if (n.getKind() == NumeralKind) {
      NumeralNode nn = (NumeralNode) n;
      if (nn.bigVal() == null) return Integer.toString(nn.val());
      if (inWork) {
        try {
          long v = nn.bigVal().longValueExact();
          return v == Long.MIN_VALUE ? "(-9223372036854775807ll - 1)" : v + "ll";
        } catch (ArithmeticException e) {
          throw refuse("big integer literal", n);
        }
      }
    }
    if (n.getKind() == LetInKind) return letIn((LetInNode) n, x, true);
    if (n.getKind() != OpApplKind) return "int_of(" + ev(n, x) + ")";
    ExprOrOpArgNode[] g = ((OpApplNode) n).getArgs();
    if (((OpApplNode) n).getOperator() instanceof OpDeclNode sd && g.length == 0 && x.subst != null) {
      Bind sb = lookupSubst(sd, x);
      if (sb instanceof BSubst bs) return iv(bs.e(), x.withSubst(bs.env(), bs.subst()));
      if (sb != null) return "int_of(" + ev(n, x) + ")";
    }
    if (!boxedMode && ((OpApplNode) n).getOperator() instanceof OpDeclNode) {
      TX t = tv(n, x);
      if (t != null && t.t.k == TI) return t.c;
    }
    if (((OpApplNode) n).getOperator() instanceof OpDefNode od && BuiltInOPs.getOpCode(od.getName()) == OPCODE_ite)
      return "(" + bo(g[0], x) + " ? " + iv(g[1], x) + " : " + iv(g[2], x) + ")";
    tlc2.value.impl.IntValue c = intConst(n);
    if (c != null) return "(" + c.val + ")";
    OpDefNode d = stdOp(n);
    if (d != null) {
      String sn = d.getName().toString();
      String af = arithFn(sn);
      if (af != null) {
        if (seqDom(g[0], g[1], x)) {
          String o1 = nm("_o"), o2 = nm("_o");
          return "({ int64_t " + o1 + " = " + iv(g[0], x) + "; int64_t " + o2 + " = " + iv(g[1], x) + "; " + af + "(" + o1 + ", " + o2 + "); })";
        }
        return af + "(" + iv(g[0], x) + ", " + iv(g[1], x) + ")";
      }
      switch (sn) {
      case "-.": return "i_neg(" + iv(g[0], x) + ")";
      case "Len": return "seq_len(" + ev(g[0], x) + ")";
      case "Cardinality": {
        TX t = tv(n, x);
        if (t != null) return t.c;
        String fc = filterCardIv(g[0], x);
        return fc != null ? fc : "i_chk(set_card(" + ev(g[0], x) + "))";
      }
      default:
      }
    }
    TX t = tv(n, x);
    if (t != null && t.t.k == TI) return t.c;
    return "int_of(" + ev(n, x) + ")";
  }

  String quant(OpApplNode a, Ctx x, boolean exists) {
    FormalParamNode[][] ps = a.getBdedQuantSymbolLists();
    ExprNode[] bs = a.getBdedQuantBounds();
    boolean[] tup = a.isBdedQuantATuple();
    String r = nm("_q");
    StringBuilder o = new StringBuilder("({ int " + r + " = " + (exists ? "0" : "1") + "; ");
    Ctx[] cx = {x};
    tlcLoops(o, ps, bs, tup, cx, null, () -> {
      String test = bo(a.getArgs()[0], cx[0]);
      return exists ? "if (" + test + ") { " + r + " = 1; goto " + r + "_d; } " : "if (!(" + test + ")) { " + r + " = 0; goto " + r + "_d; } ";
    });
    o.append(r).append("_d: ; ").append(r).append("; })");
    return o.toString();
  }

  interface Body { String get(); }

  String recCall(String fn, List<String> pre, ExprOrOpArgNode[] g, Ctx x) { return recCall(fn, pre, g, x, null); }

  String recCall(String fn, List<String> pre, ExprOrOpArgNode[] g, Ctx x, FormalParamNode[] lzPs) {
    String rm = nm("_rm");
    StringBuilder o = new StringBuilder("({ uint64_t " + rm + " = TL_MARK(); ");
    StringBuilder c = new StringBuilder(fn + "(");
    c.append(String.join(", ", pre));
    String[] av = new String[g.length];
    for (int i = 0; i < g.length; i++) {
      av[i] = nm("_a");
      String ae = lzPs != null && i < lzPs.length && isLazyParam(lzPs[i]) ? lztArg(g[i], x, true) : ev(g[i], x);
      o.append("V ").append(av[i]).append(" = ").append(ae).append("; ");
      c.append(", ").append(av[i]);
    }
    o.append(rel(rm, x.live, av));
    return o.append("uint64_t ").append(rm).append("k = TL_MARK(); TL_KEEP(").append(rm).append("k, ").append(c).append(")); })").toString();
  }

  static String rel(String m, List<String> live, String... extra) {
    LinkedHashSet<String> s = new LinkedHashSet<>();
    for (String v : live) if (v.startsWith("_L") || v.startsWith("_A") || v.startsWith("_lm")) s.add(v);
    List<String> ex = Arrays.asList(extra);
    if (s.isEmpty() && ex.isEmpty()) return "TL_REL0(" + m + "); ";
    StringBuilder b = new StringBuilder("TL_REL(" + m + ", " + (s.size() + ex.size()));
    for (String v : s) b.append(", &").append(v);
    for (String v : ex) b.append(", &(").append(v).append(")");
    return b.append("); ").toString();
  }

  ExprOrOpArgNode domArg(ExprNode b, Ctx x) {
    if (!NOFAST && b instanceof OpApplNode a && a.getOperator() instanceof OpDefNode d && BuiltInOPs.getOpCode(d.getName()) == OPCODE_domain) {
      ExprOrOpArgNode arg = a.getArgs()[0];
      if (recFnOf(arg, x) != null) return null;
      if (resolveBind(arg, x.env, BFcnLambda.class, 0) != null) return null;
      if (resolveInfFcn(arg, x.env, x.subst, 0) != null) return null;
      if (specHasLazyFcn && mayReturnLazy(arg)) return null;
      return arg;
    }
    return null;
  }

  boolean seqDom(ExprOrOpArgNode a, ExprOrOpArgNode b, Ctx x) {
    return specHasLazyFcn && !safe(a, x) && !safe(b, x) && exprHasLazyFcn(a) && exprHasLazyFcn(b);
  }

  boolean seqDomAny(ExprOrOpArgNode[] g, Ctx x) {
    if (!specHasLazyFcn) return false;
    int c = 0;
    for (ExprOrOpArgNode a : g) if (a != null && !safe(a, x) && exprHasLazyFcn(a) && ++c >= 2) return true;
    return false;
  }

  String seqVV(String fn, ExprOrOpArgNode a, ExprOrOpArgNode b, Ctx x) {
    String o1 = nm("_o"), o2 = nm("_o");
    return "({ V " + o1 + " = " + ev(a, x) + "; V " + o2 + " = " + ev(b, x) + "; " + fn + "(" + o1 + ", " + o2 + "); })";
  }

  record PreBounds(String[] vars, boolean[] isDom, ExprOrOpArgNode[] domArgs, Ctx ctx) {
    PreBounds reverse() {
      int n = vars.length;
      String[] rv = new String[n];
      boolean[] rd = new boolean[n];
      ExprOrOpArgNode[] ra = new ExprOrOpArgNode[n];
      for (int i = 0; i < n; i++) {
        int j = n - 1 - i;
        rv[i] = vars[j];
        rd[i] = isDom[j];
        ra[i] = domArgs[j];
      }
      return new PreBounds(rv, rd, ra, ctx);
    }
  }

  PreBounds evalBounds(StringBuilder o, FormalParamNode[][] ps, ExprNode[] bs, boolean[] tup, Ctx x, String cap) {
    String[] vs = new String[bs.length];
    boolean[] isDom = new boolean[bs.length];
    ExprOrOpArgNode[] das = new ExprOrOpArgNode[bs.length];
    Ctx cx = x;
    for (int i = 0; i < bs.length; i++) {
      String v = nm("_sb");
      vs[i] = v;
      ExprOrOpArgNode da = domArg(bs[i], x);
      if (da != null) {
        isDom[i] = true;
        das[i] = da;
        o.append("V ").append(v).append(" = ").append(ev(da, cx)).append("; if (VK(").append(v).append(") != K_FCN) fcn_domain(").append(v).append("); ");
      } else {
        o.append("V ").append(v).append(" = set_force(").append(ev(bs[i], cx)).append("); ");
      }
      cx = cx.live(v);
      if (cap != null) {
        int reps = tup[i] ? 1 : ps[i].length;
        for (int k = 0; k < reps; k++) o.append(cap).append(" *= VN(").append(v).append("); ");
      }
    }
    return new PreBounds(vs, isDom, das, cx);
  }

  boolean sameExpr(ExprOrOpArgNode a, ExprOrOpArgNode b, Env ea, Env eb) {
    if (a == null || b == null) return a == b;
    if (a instanceof StringNode sa && b instanceof StringNode sb) return sa.getRep().equals(sb.getRep());
    if (a instanceof NumeralNode na && b instanceof NumeralNode nb) return na.val() == nb.val();
    if (!(a instanceof OpApplNode aa) || !(b instanceof OpApplNode ba)) return false;
    SymbolNode oa = aa.getOperator(), ob = ba.getOperator();
    if (oa != ob) return false;
    if (oa instanceof FormalParamNode fp && ea.get(fp) != eb.get(fp)) return false;
    ExprOrOpArgNode[] ga = aa.getArgs(), gb = ba.getArgs();
    if (ga.length != gb.length) return false;
    if ((aa.getBdedQuantBounds() != null && aa.getBdedQuantBounds().length > 0) || (ba.getBdedQuantBounds() != null && ba.getBdedQuantBounds().length > 0)) return false;
    for (int i = 0; i < ga.length; i++) if (!sameExpr(ga[i], gb[i], ea, eb)) return false;
    return true;
  }
  record FilterSpec(String prelude, FormalParamNode param, ExprNode bound, ExprOrOpArgNode pred, Ctx bodyCtx) {}

  static boolean isEmptySetExpr(ExprOrOpArgNode e) {
    return e instanceof OpApplNode a && a.getOperator() instanceof OpDefNode d
        && BuiltInOPs.getOpCode(d.getName()) == OPCODE_se && a.getArgs().length == 0;
  }

  List<String> smallAtomElems(ExprOrOpArgNode s, Env env, int depth) {
    if (depth > 4 || !(s instanceof OpApplNode a)) return null;
    SymbolNode op = a.getOperator();
    if (op instanceof FormalParamNode fp && a.getArgs().length == 0 && env.get(fp) instanceof BExpr be)
      return smallAtomElems(be.e(), be.env(), depth + 1);
    if (!(op instanceof OpDefNode d) || BuiltInOPs.getOpCode(d.getName()) != OPCODE_se) return null;
    ExprOrOpArgNode[] g = a.getArgs();
    if (g.length == 0 || g.length > 4) return null;
    List<String> out = new ArrayList<>(g.length);
    for (ExprOrOpArgNode e : g) {
      if (e instanceof StringNode sn) { out.add(str(sn.getRep())); continue; }
      if (e instanceof OpApplNode ea && ea.getArgs().length == 0) {
        if (ea.getOperator() instanceof OpDefNode ed && ed.getKind() == BuiltInKind) {
          String nm = ed.getName().toString();
          if (nm.equals("TRUE")) { out.add("VTRUE"); continue; }
          if (nm.equals("FALSE")) { out.add("VFALSE"); continue; }
        }
        if (ea.getOperator() instanceof OpDeclNode cd && cd.getKind() == ConstantDeclKind) {
          Object o = tool.lookup(cd, Context.Empty, false);
          if (o instanceof ModelValue mv) { out.add(value(mv, null)); continue; }
          if (o instanceof StringValue sv) { out.add(str(sv.getVal())); continue; }
        }
      }
      return null;
    }
    return out;
  }

  int enumKind(ExprOrOpArgNode s, Env env, int depth) {
    if (depth > 4) return 0;
    if (s instanceof LetInNode l) {
      Env e = env;
      for (OpDefNode d : l.getLets()) if (d.getArity() == 0 && d.getBody() != null) e = e.with(d, new BExpr(d.getBody(), e, null));
      return enumKind(l.getBody(), e, depth + 1);
    }
    if (!(s instanceof OpApplNode a)) return 0;
    SymbolNode op = a.getOperator();
    if ((op instanceof FormalParamNode || op instanceof OpDefNode) && a.getArgs().length == 0 && env.get(op) instanceof BExpr be)
      return enumKind(be.e(), be.env(), depth + 1);
    if (!(op instanceof OpDefNode d)) return 0;
    int oc = BuiltInOPs.getOpCode(d.getName());
    if (oc == OPCODE_nop) return enumKind(a.getArgs()[0], env, depth + 1);
    if (oc == 0 && a.getArgs().length == 0 && d.getKind() == UserDefinedOpKind) {
      if (env.get(d) instanceof BLet bl) return enumKind(d.getBody(), bl.env(), depth + 1);
      if (env.get(d) != null || constDef(d) || !(tool.lookup(d, Context.Empty, false) instanceof OpDefNode dd) || dd.getArity() != 0 || dd.getBody() == null) return 0;
      return enumKind(dd.getBody(), new Env(null), depth + 1);
    }
    return oc == OPCODE_se || oc == OPCODE_soa ? 1 : oc == OPCODE_cup ? 2 : 0;
  }

  final List<String> lzfDescs = new ArrayList<>();
  final List<String> lzfIdSyms = new ArrayList<>();
  final Map<String, String> lzfDedup = new HashMap<>();
  final List<String> lztFns = new ArrayList<>();
  final List<String> lztIdSyms = new ArrayList<>();
  final Map<String, String> lztDedup = new HashMap<>();
  final Map<SemanticNode, Optional<tlc2.value.impl.Value>> boundConstMemo = new HashMap<>();

  tlc2.value.impl.Value constBoundEval(ExprNode b) {
    Optional<tlc2.value.impl.Value> m = boundConstMemo.get(b);
    if (m != null) return m.orElse(null);
    tlc2.value.impl.Value v = constEval(b);
    if (v == null && pure(b, new HashSet<>(), SIDE_EFFECTS)
        && smallAst(tool, b, Map.of(), new HashSet<>(), new int[]{4096}, 65536, 0, false)) {
      try {
        Object o = tool.eval(b, Context.Empty, TLCState.Empty);
        if (o instanceof tlc2.value.impl.Value tv) v = tv;
      } catch (Throwable t) {
      }
    }
    boundConstMemo.put(b, Optional.ofNullable(v));
    return v;
  }

  int constValBoundKind(tlc2.value.impl.Value v) {
    if (v instanceof SetEnumValue || v instanceof IntervalValue) return 3;
    if (!isFinVal(v)) return 0;
    try {
      int sz = v.size();
      if (sz >= 0 && sz <= 4096 && v.toSetEnum() != null) return 2;
    } catch (Throwable t) {
    }
    return 1;
  }

  OpDefNode resolveOpDef(OpDefNode d) {
    Object lo = tool.lookup(d, Context.Empty, false);
    if (lo instanceof OpDefNode od && od != d) return od;
    OpDefNode ov = cfgOverrideOp(d);
    return ov != null ? ov : d;
  }

  int boundKind(ExprNode b, Set<OpDefNode> seen, int depth) {
    if (b == null || depth > 24) return 0;
    if (b instanceof LabelNode l) return boundKind(unlabel(l), seen, depth + 1);
    if (b instanceof SubstInNode s) return isSimpleSubst(s, null) ? boundKind(s.getBody(), seen, depth + 1) : 0;
    if (levelOfNode(b) == 0 && stateFree(b, new HashSet<>()) && pure(b, new HashSet<>())) {
      tlc2.value.impl.Value v = constBoundEval(b);
      if (v != null) return constValBoundKind(v);
    }
    if (!(b instanceof OpApplNode a)) return 0;
    SymbolNode op = a.getOperator();
    ExprOrOpArgNode[] g = a.getArgs();
    if (op instanceof OpDeclNode cd && g.length == 0 && cd.getKind() == ConstantDeclKind) {
      Object o = tool.lookup(cd, Context.Empty, false);
      if (o instanceof tlc2.value.impl.Value v) return constValBoundKind(v);
      if (o instanceof OpDefNode od && od.getArity() == 0 && od.getBody() != null && seen.add(od)) return boundKind(od.getBody(), seen, depth + 1);
      return 0;
    }
    if (!(op instanceof OpDefNode d)) return 0;
    int oc = BuiltInOPs.getOpCode(d.getName());
    switch (oc) {
    case OPCODE_se: case OPCODE_domain: return 3;
    case OPCODE_nop: return g[0] instanceof ExprNode e ? boundKind(e, seen, depth + 1) : 0;
    case OPCODE_subset: return g[0] instanceof ExprNode e && boundKind(e, seen, depth + 1) > 0 ? 1 : 0;
    case OPCODE_cp: case OPCODE_sof:
      for (ExprOrOpArgNode x : g) if (!(x instanceof ExprNode e) || boundKind(e, seen, depth + 1) == 0) return 0;
      return 1;
    case OPCODE_cup: {
      int k0 = g[0] instanceof ExprNode e0 ? boundKind(e0, seen, depth + 1) : 0, k1 = g[1] instanceof ExprNode e1 ? boundKind(e1, seen, depth + 1) : 0;
      return k0 == 0 || k1 == 0 ? 0 : Math.min(k0, k1);
    }
    case OPCODE_cap: {
      int k0 = g[0] instanceof ExprNode e0 ? boundKind(e0, seen, depth + 1) : 0, k1 = g[1] instanceof ExprNode e1 ? boundKind(e1, seen, depth + 1) : 0;
      return k0 == 0 && k1 == 0 ? 0 : (k0 == 3 && k1 == 3 ? 3 : 1);
    }
    case OPCODE_setdiff: {
      int k0 = g[0] instanceof ExprNode e0 ? boundKind(e0, seen, depth + 1) : 0, k1 = g[1] instanceof ExprNode e1 ? boundKind(e1, seen, depth + 1) : 0;
      return k0 == 0 ? 0 : (k0 == 3 && k1 == 3 ? 3 : 1);
    }
    case OPCODE_sso: case OPCODE_soa:
      for (ExprNode bd : a.getBdedQuantBounds()) if (boundKind(bd, seen, depth + 1) == 0) return 0;
      return 3;
    case OPCODE_sor:
      for (ExprOrOpArgNode p : g) if (!(p instanceof OpApplNode pa) || !(pa.getArgs()[1] instanceof ExprNode e) || boundKind(e, seen, depth + 1) == 0) return 0;
      return 1;
    case 0:
      if (d.getKind() == BuiltInKind) return d.getName().toString().equals("BOOLEAN") ? 3 : 0;
      if (isStd(d)) return d.getName().toString().equals("..") ? 3 : 0;
      if (g.length == 0 && d.getKind() == UserDefinedOpKind) {
        OpDefNode dd = resolveOpDef(d);
        if (dd.getBody() != null && !dd.getInRecursive() && seen.add(dd)) return boundKind(dd.getBody(), seen, depth + 1);
      }
      return 0;
    default: return 0;
    }
  }

  long[] valAsInterval(tlc2.value.impl.Value v) {
    if (v instanceof IntervalValue iv && iv.low <= iv.high) return new long[]{iv.low, iv.high};
    if (v instanceof SetEnumValue se && safeNormalize(se) && se.elems.size() > 0) {
      long lo = Long.MAX_VALUE, hi = Long.MIN_VALUE;
      int n = se.elems.size();
      for (int i = 0; i < n; i++) {
        if (!(se.elems.elementAt(i) instanceof IntValue iv)) return null;
        if (iv.val < lo) lo = iv.val;
        if (iv.val > hi) hi = iv.val;
      }
      if (hi - lo + 1 == n) return new long[]{lo, hi};
    }
    return null;
  }

  long[] constInterval(ExprNode bd, int depth) {
    if (bd == null || depth > 16) return null;
    if (bd instanceof LabelNode l) return constInterval(unlabel(l), depth + 1);
    if (bd instanceof OpApplNode a && a.getOperator() instanceof OpDefNode d) {
      int oc = BuiltInOPs.getOpCode(d.getName());
      if (oc == OPCODE_nop && a.getArgs()[0] instanceof ExprNode e) return constInterval(e, depth + 1);
    }
    if (levelOfNode(bd) != 0 || !stateFree(bd, new HashSet<>()) || !pure(bd, new HashSet<>())) return null;
    return valAsInterval(constBoundEval(bd));
  }

  List<long[]> constIntervalProd(ExprNode bd, int expectedLen, int depth) {
    if (bd == null || depth > 16 || expectedLen <= 0) return null;
    if (bd instanceof LabelNode l) return constIntervalProd(unlabel(l), expectedLen, depth + 1);
    if (bd instanceof OpApplNode a && a.getOperator() instanceof OpDefNode d) {
      int oc = BuiltInOPs.getOpCode(d.getName());
      if (oc == OPCODE_nop && a.getArgs()[0] instanceof ExprNode e) return constIntervalProd(e, expectedLen, depth + 1);
      if (oc == OPCODE_cp && a.getArgs().length == expectedLen) {
        List<long[]> res = new ArrayList<>(expectedLen);
        for (ExprOrOpArgNode g : a.getArgs()) {
          long[] iv = g instanceof ExprNode e ? constInterval(e, depth + 1) : null;
          if (iv == null) return null;
          res.add(iv);
        }
        return res;
      }
      if (oc == 0 && a.getArgs().length == 0 && d.getKind() == UserDefinedOpKind && !isStd(d)) {
        OpDefNode dd = resolveOpDef(d);
        if (dd.getBody() != null && !dd.getInRecursive()) {
          List<long[]> r = constIntervalProd(dd.getBody(), expectedLen, depth + 1);
          if (r != null) return r;
        }
      }
    }
    if (levelOfNode(bd) != 0 || !stateFree(bd, new HashSet<>()) || !pure(bd, new HashSet<>())) return null;
    tlc2.value.impl.Value v = constBoundEval(bd);
    if (v instanceof SetOfTuplesValue st && st.sets.length == expectedLen) {
      List<long[]> res = new ArrayList<>(expectedLen);
      for (int i = 0; i < expectedLen; i++) {
        long[] iv = valAsInterval(st.sets[i]);
        if (iv == null) return null;
        res.add(iv);
      }
      return res;
    }
    if (v instanceof SetEnumValue se && safeNormalize(se) && se.elems.size() > 0 && se.elems.size() <= 4096) {
      int n = se.elems.size();
      long[] lo = new long[expectedLen], hi = new long[expectedLen];
      Arrays.fill(lo, Long.MAX_VALUE);
      Arrays.fill(hi, Long.MIN_VALUE);
      for (int i = 0; i < n; i++) {
        if (!(se.elems.elementAt(i) instanceof TupleValue tv) || tv.elems.length != expectedLen) return null;
        for (int c = 0; c < expectedLen; c++) {
          if (!(tv.elems[c] instanceof IntValue iv)) return null;
          if (iv.val < lo[c]) lo[c] = iv.val;
          if (iv.val > hi[c]) hi[c] = iv.val;
        }
      }
      long prod = 1;
      List<long[]> res = new ArrayList<>(expectedLen);
      for (int c = 0; c < expectedLen; c++) {
        long sz = hi[c] - lo[c] + 1;
        if (sz <= 0 || prod > (long) n / sz + 1) return null;
        prod *= sz;
        res.add(new long[]{lo[c], hi[c]});
      }
      if (prod == n) return res;
    }
    return null;
  }

  sealed interface FVal permits FInt, FBool, FStr, FUniv, FTup, FFcn, FRec, FSet, FAny {}
  record FInt(long lo, long hi) implements FVal {}
  record FBool() implements FVal {}
  record FStr() implements FVal {}
  record FUniv(Univ u) implements FVal {}
  record FTup(List<FVal> comps) implements FVal {}
  record FFcn(Univ dom, long[] intDom, FVal rng) implements FVal {}
  record FRec(Map<String, FVal> fields) implements FVal {}
  record FSet(Univ u, long[] intDom) implements FVal {}
  record FAny() implements FVal {}

  static final FBool F_BOOL = new FBool();
  static final FStr F_STR = new FStr();
  static final FAny F_ANY = new FAny();

  static final class FEnv {
    static final FEnv EMPTY_UNSAFE = new FEnv(Map.of(), false, false);
    static final FEnv EMPTY_SAFE = new FEnv(Map.of(), true, false);
    static final FEnv UNREACHABLE = new FEnv(Map.of(), false, true);
    final Map<SymbolNode, FVal> vars;
    final boolean s0Safe;
    final boolean unreachable;
    FEnv(Map<SymbolNode, FVal> vars, boolean s0Safe, boolean unreachable) {
      this.vars = vars; this.s0Safe = s0Safe; this.unreachable = unreachable;
    }
    FEnv with(SymbolNode s, FVal v) {
      if (unreachable) return this;
      Map<SymbolNode, FVal> m = new HashMap<>(vars);
      m.put(s, v);
      return new FEnv(m, s0Safe, false);
    }
    FEnv withS0Safe(boolean safe) {
      if (unreachable || safe == s0Safe) return this;
      return new FEnv(vars, safe, false);
    }
    FEnv clearLocals() {
      if (unreachable || vars.isEmpty()) return this;
      return s0Safe ? EMPTY_SAFE : EMPTY_UNSAFE;
    }
    FEnv refineInt(SymbolNode s, long nlo, long nhi) {
      if (unreachable) return this;
      FVal cur = vars.get(s);
      long lo = cur instanceof FInt fi ? Math.max(fi.lo, nlo) : nlo;
      long hi = cur instanceof FInt fi ? Math.min(fi.hi, nhi) : nhi;
      if (lo > hi) return UNREACHABLE;
      if (cur instanceof FInt fi && fi.lo == lo && fi.hi == hi) return this;
      return with(s, new FInt(lo, hi));
    }
    FEnv refineUniv(SymbolNode s, Univ u) {
      if (unreachable || u == null) return this;
      if (u.n == 0) return UNREACHABLE;
      if (u.ints) return refineInt(s, u.lo, u.lo + u.n - 1);
      return with(s, new FUniv(u));
    }
  }

  FVal fValOfTy(Ty t) {
    if (t == null) return F_ANY;
    switch (t.k) {
    case TB: return F_BOOL;
    case TI: return new FInt(t.lo, t.hi);
    case TE: return t.fixed != null ? new FUniv(t.fixed) : F_ANY;
    case TS: return t.fixed != null ? new FSet(t.fixed, null) : F_ANY;
    default: return F_ANY;
    }
  }

  FVal fValOfLay(Lay l) {
    if (l == null) return F_ANY;
    if (l.kind == LLEAF) return fValOfTy(l.t);
    if (l.kind == LFCN) return new FFcn(l.dom, l.dom.ints ? new long[]{l.dom.lo, l.dom.lo + l.dom.n - 1} : null, fValOfLay(l.el));
    Map<String, FVal> fs = new HashMap<>();
    for (int i = 0; i < l.fn.size(); i++) {
      String txt = atomText.get(l.fn.get(i));
      if (txt != null) fs.put(txt, fValOfLay(l.fl.get(i)));
    }
    return new FRec(fs);
  }

  FVal fValOfConst(tlc2.value.impl.Value v) {
    if (v instanceof IntValue iv) return new FInt(iv.val, iv.val);
    if (v instanceof BoolValue) return F_BOOL;
    if (v instanceof StringValue) return F_STR;
    if (v instanceof IntervalValue iv) return new FSet(null, iv.low <= iv.high ? new long[]{iv.low, iv.high} : new long[]{1, 0});
    if (v instanceof TupleValue tv) {
      List<FVal> cs = new ArrayList<>(tv.elems.length);
      for (tlc2.value.impl.Value e : tv.elems) cs.add(fValOfConst(e));
      return new FTup(cs);
    }
    if (v instanceof RecordValue rv) {
      Map<String, FVal> fs = new HashMap<>();
      for (int i = 0; i < rv.names.length; i++) fs.put(rv.names[i].toString(), fValOfConst(rv.values[i]));
      return new FRec(fs);
    }
    if (v instanceof FcnRcdValue fv) {
      long[] id = null;
      if (fv.intv != null) id = new long[]{fv.intv.low, fv.intv.high};
      else if (fv.domain != null && fv.domain.length > 0) {
        long lo = Long.MAX_VALUE, hi = Long.MIN_VALUE;
        boolean allI = true;
        for (tlc2.value.impl.Value dk : fv.domain) {
          if (dk instanceof IntValue iv) { lo = Math.min(lo, iv.val); hi = Math.max(hi, iv.val); }
          else { allI = false; break; }
        }
        if (allI && hi - lo + 1 == fv.domain.length) id = new long[]{lo, hi};
      }
      if (id != null) {
        FVal rng = null;
        for (tlc2.value.impl.Value rv : fv.values) rng = rng == null ? fValOfConst(rv) : fJoin(rng, fValOfConst(rv));
        return new FFcn(null, id, rng != null ? rng : F_ANY);
      }
    }
    if (v instanceof SetEnumValue se) {
      long[] iv = valAsInterval(se);
      if (iv != null) return new FSet(null, iv);
    }
    return F_ANY;
  }

  FVal fJoin(FVal a, FVal b) {
    if (a == null || b == null) return null;
    if (a instanceof FInt ia && b instanceof FInt ib) return new FInt(Math.min(ia.lo, ib.lo), Math.max(ia.hi, ib.hi));
    if (a == F_BOOL && b == F_BOOL) return F_BOOL;
    if (a == F_STR && b == F_STR) return F_STR;
    if (a instanceof FUniv ua && b instanceof FUniv ub && ua.u == ub.u) return a;
    if (a instanceof FFcn fa && b instanceof FFcn fb && fa.dom == fb.dom && Arrays.equals(fa.intDom, fb.intDom))
      return new FFcn(fa.dom, fa.intDom, fJoin(fa.rng, fb.rng));
    return F_ANY;
  }

  boolean fComparable(FVal a, FVal b) {
    if (a instanceof FInt && b instanceof FInt) return true;
    if (a == F_BOOL && b == F_BOOL) return true;
    if (a == F_STR && b == F_STR) return true;
    if (a == F_STR && b instanceof FUniv ub && ub.u.at != null && !ub.u.hasMv()) return true;
    if (b == F_STR && a instanceof FUniv ua && ua.u.at != null && !ua.u.hasMv()) return true;
    if (a instanceof FUniv ua && b instanceof FUniv ub && ua.u.at != null && ub.u.at != null)
      return !hasTypedMv() || (!ua.u.hasMv() && !ub.u.hasMv());
    if (a instanceof FTup ta && b instanceof FTup tb && ta.comps.size() == tb.comps.size()) {
      for (int i = 0; i < ta.comps.size(); i++) if (!fComparable(ta.comps.get(i), tb.comps.get(i))) return false;
      return true;
    }
    return false;
  }

  boolean fSubUniv(FVal k, Univ dom) {
    if (dom == null || dom.n == 0) return false;
    if (dom.ints) return k instanceof FInt fi && fi.lo >= dom.lo && fi.hi <= dom.lo + dom.n - 1;
    if (dom.comps != null) {
      if (k instanceof FUniv ku && ku.u == dom) return true;
      if (k instanceof FTup kt && kt.comps.size() == dom.comps.size()) {
        for (int i = 0; i < dom.comps.size(); i++) if (!fSubUniv(kt.comps.get(i), dom.comps.get(i))) return false;
        return true;
      }
      return false;
    }
    return k instanceof FUniv ku && dom.has(ku.u);
  }

  boolean fComparableWithUniv(FVal k, Univ u) {
    if (u == null) return false;
    if (u.n == 0) return true;
    if (u.ints) return k instanceof FInt;
    if (u.comps != null) {
      if (k instanceof FUniv ku && ku.u == u) return true;
      if (k instanceof FTup kt && kt.comps.size() == u.comps.size()) {
        for (int i = 0; i < u.comps.size(); i++) if (!fComparableWithUniv(kt.comps.get(i), u.comps.get(i))) return false;
        return true;
      }
      return false;
    }
    if (u.at != null) return fComparable(k, new FUniv(u));
    return false;
  }

  Long fConstInt(SemanticNode n, FEnv env) {
    if (n == null) return null;
    if (n instanceof LabelNode l) return fConstInt(l.getBody(), env);
    if (n instanceof NumeralNode nn) return nn.bigVal() == null ? (long) nn.val() : null;
    if (n instanceof OpApplNode a && a.getOperator() instanceof OpDefNode d && BuiltInOPs.getOpCode(d.getName()) == OPCODE_nop)
      return fConstInt(a.getArgs()[0], env);
    if (n instanceof ExprNode e && levelOfNode(e) == 0 && stateFree(e, new HashSet<>()) && pure(e, new HashSet<>())) {
      tlc2.value.impl.Value v = constBoundEval(e);
      if (v instanceof IntValue iv) return (long) iv.val;
    }
    return null;
  }

  SymbolNode fBoundSym(SemanticNode n, FEnv env) {
    if (n instanceof LabelNode l) return fBoundSym(l.getBody(), env);
    if (n instanceof OpApplNode a) {
      if (a.getOperator() instanceof OpDefNode d && BuiltInOPs.getOpCode(d.getName()) == OPCODE_nop) return fBoundSym(a.getArgs()[0], env);
      if (a.getArgs().length == 0 && env.vars.containsKey(a.getOperator())) return a.getOperator();
    }
    return null;
  }

  FEnv fBindBound(FEnv env, FormalParamNode[] ps, ExprNode bd, boolean isTup, int depth) {
    if (env.unreachable) return env;
    if (depth > 24) return null;
    if (isTup) {
      List<long[]> ivs = constIntervalProd(bd, ps.length, 0);
      if (ivs != null) {
        FEnv r = env;
        for (int k = 0; k < ps.length; k++) r = r.with(ps[k], new FInt(ivs.get(k)[0], ivs.get(k)[1]));
        return r;
      }
      if (bd instanceof OpApplNode ba && ba.getOperator() instanceof OpDefNode bdOp && BuiltInOPs.getOpCode(bdOp.getName()) == OPCODE_domain) {
        FVal fv = evalFVal(ba.getArgs()[0], env, new HashSet<>(), depth + 1);
        if (fv instanceof FFcn ff && ff.dom != null && ff.dom.comps != null && ff.dom.comps.size() == ps.length) {
          FEnv r = env;
          for (int k = 0; k < ps.length; k++) {
            Univ cu = ff.dom.comps.get(k);
            r = r.with(ps[k], cu.ints ? new FInt(cu.lo, cu.lo + cu.n - 1) : new FUniv(cu));
          }
          return r;
        }
      }
      if (levelOfNode(bd) == 0 && stateFree(bd, new HashSet<>()) && pure(bd, new HashSet<>())) {
        tlc2.value.impl.Value cv = constBoundEval(bd);
        if (cv instanceof SetEnumValue se && safeNormalize(se) && se.elems.size() == 0) return FEnv.UNREACHABLE;
        if (cv instanceof SetOfTuplesValue st && st.sets.length == ps.length) {
          FEnv r = env;
          for (int k = 0; k < ps.length; k++) {
            long[] iv = valAsInterval(st.sets[k]);
            r = r.with(ps[k], iv != null ? new FInt(iv[0], iv[1]) : F_ANY);
          }
          return r;
        }
      }
      return null;
    }
    FVal ev = fElemValOfBound(bd, env, depth + 1);
    if (ev == null) return FEnv.UNREACHABLE;
    FEnv r = env;
    for (FormalParamNode fp : ps) r = r.with(fp, ev);
    return r;
  }

  FVal fElemValOfBound(ExprNode bd, FEnv env, int depth) {
    if (bd == null || depth > 24) return F_ANY;
    if (bd instanceof LabelNode l) return fElemValOfBound(unlabel(l), env, depth + 1);
    if (bd instanceof OpApplNode a && a.getOperator() instanceof OpDefNode d) {
      int oc = BuiltInOPs.getOpCode(d.getName());
      ExprOrOpArgNode[] g = a.getArgs();
      if (oc == OPCODE_nop && g[0] instanceof ExprNode e) return fElemValOfBound(e, env, depth + 1);
      if (oc == OPCODE_domain) {
        FVal fv = evalFVal(g[0], env, new HashSet<>(), depth + 1);
        if (fv instanceof FFcn ff) {
          if (ff.intDom != null) return ff.intDom[0] > ff.intDom[1] ? null : new FInt(ff.intDom[0], ff.intDom[1]);
          if (ff.dom != null) return ff.dom.n == 0 ? null : ff.dom.ints ? new FInt(ff.dom.lo, ff.dom.lo + ff.dom.n - 1) : new FUniv(ff.dom);
        }
      }
      if (oc == OPCODE_cp) {
        List<FVal> cs = new ArrayList<>(g.length);
        for (ExprOrOpArgNode c : g) {
          FVal cv = c instanceof ExprNode ce ? fElemValOfBound(ce, env, depth + 1) : F_ANY;
          if (cv == null) return null;
          cs.add(cv);
        }
        return new FTup(cs);
      }
      if (oc == 0 && d.getKind() == BuiltInKind && d.getName().toString().equals("BOOLEAN")) return F_BOOL;
      if (oc == 0 && isStd(d)) {
        String sn = d.getName().toString();
        if (sn.equals("Nat")) return new FInt(0, Integer.MAX_VALUE);
        if (sn.equals("Int")) return new FInt(Integer.MIN_VALUE, Integer.MAX_VALUE);
      }
    }
    long[] iv = constInterval(bd, 0);
    if (iv != null) return new FInt(iv[0], iv[1]);
    if (levelOfNode(bd) == 0 && stateFree(bd, new HashSet<>()) && pure(bd, new HashSet<>())) {
      tlc2.value.impl.Value cv = constBoundEval(bd);
      if (cv instanceof IntervalValue itv) return itv.low > itv.high ? null : new FInt(itv.low, itv.high);
      if (cv instanceof SetEnumValue se && safeNormalize(se)) {
        if (se.elems.size() == 0) return null;
        boolean allB = true, allS = true, allI = true;
        long lo = Long.MAX_VALUE, hi = Long.MIN_VALUE;
        for (int i = 0; i < se.elems.size(); i++) {
          tlc2.value.impl.Value el = se.elems.elementAt(i);
          if (!(el instanceof BoolValue)) allB = false;
          if (!(el instanceof StringValue)) allS = false;
          if (el instanceof IntValue iel) { lo = Math.min(lo, iel.val); hi = Math.max(hi, iel.val); } else allI = false;
        }
        if (allI) return new FInt(lo, hi);
        if (allB) return F_BOOL;
        if (allS) return F_STR;
      }
      if (cv instanceof SetOfTuplesValue st) {
        List<FVal> cs = new ArrayList<>(st.sets.length);
        for (tlc2.value.impl.Value s : st.sets) {
          long[] siv = valAsInterval(s);
          cs.add(siv != null ? new FInt(siv[0], siv[1]) : F_ANY);
        }
        return new FTup(cs);
      }
    }
    FVal sv = evalFVal(bd, env, new HashSet<>(), depth + 1);
    if (sv instanceof FSet fs) {
      if (fs.intDom != null) return fs.intDom[0] > fs.intDom[1] ? null : new FInt(fs.intDom[0], fs.intDom[1]);
      if (fs.u != null) return fs.u.n == 0 ? null : fs.u.ints ? new FInt(fs.u.lo, fs.u.lo + fs.u.n - 1) : new FUniv(fs.u);
    }
    return F_ANY;
  }

  FEnv fRefine(FEnv env, SemanticNode pred, boolean truth, int depth) {
    if (env.unreachable || pred == null || depth > 24) return env;
    if (pred instanceof LabelNode l) return fRefine(env, l.getBody(), truth, depth + 1);
    if (!(pred instanceof OpApplNode a) || !(a.getOperator() instanceof OpDefNode d)) return env;
    int oc = BuiltInOPs.getOpCode(d.getName());
    ExprOrOpArgNode[] g = a.getArgs();
    switch (oc) {
    case OPCODE_nop: return fRefine(env, g[0], truth, depth + 1);
    case OPCODE_lnot: return fRefine(env, g[0], !truth, depth + 1);
    case OPCODE_land: case OPCODE_cl:
      if (!truth) return env;
      for (ExprOrOpArgNode x : g) { env = fRefine(env, x, true, depth + 1); if (env.unreachable) return env; }
      return env;
    case OPCODE_lor: case OPCODE_dl:
      if (truth) return env;
      for (ExprOrOpArgNode x : g) { env = fRefine(env, x, false, depth + 1); if (env.unreachable) return env; }
      return env;
    case OPCODE_implies:
      if (truth) return env;
      env = fRefine(env, g[0], true, depth + 1);
      return fRefine(env, g[1], false, depth + 1);
    case OPCODE_eq: case OPCODE_noteq: {
      boolean eq = (oc == OPCODE_eq) == truth;
      SymbolNode sym = fBoundSym(g[0], env);
      Long c = sym != null ? fConstInt(g[1], env) : null;
      if (c == null) { sym = fBoundSym(g[1], env); c = sym != null ? fConstInt(g[0], env) : null; }
      if (sym != null && c != null && env.vars.get(sym) instanceof FInt fi) {
        if (eq) return env.refineInt(sym, c, c);
        if (c == fi.lo) return env.refineInt(sym, fi.lo + 1, fi.hi);
        if (c == fi.hi) return env.refineInt(sym, fi.lo, fi.hi - 1);
      }
      return env;
    }
    case OPCODE_in: case OPCODE_notin: {
      boolean in = (oc == OPCODE_in) == truth;
      if (!in) return env;
      SymbolNode sym = fBoundSym(g[0], env);
      if (sym != null && g[1] instanceof ExprNode rh) {
        FVal ev = fElemValOfBound(rh, env, depth + 1);
        if (ev == null) return FEnv.UNREACHABLE;
        if (ev instanceof FInt fi) return env.refineInt(sym, fi.lo, fi.hi);
        if (ev instanceof FUniv fu) return env.refineUniv(sym, fu.u);
      }
      if (g[0] instanceof OpApplNode ta && ta.getOperator() instanceof OpDefNode td && BuiltInOPs.getOpCode(td.getName()) == OPCODE_tup && g[1] instanceof ExprNode rh) {
        ExprOrOpArgNode[] tg = ta.getArgs();
        List<long[]> ivs = constIntervalProd(rh, tg.length, 0);
        if (ivs != null) {
          for (int i = 0; i < tg.length; i++) {
            SymbolNode s = fBoundSym(tg[i], env);
            if (s != null) env = env.refineInt(s, ivs.get(i)[0], ivs.get(i)[1]);
          }
          return env;
        }
        if (rh instanceof OpApplNode da && da.getOperator() instanceof OpDefNode dd && BuiltInOPs.getOpCode(dd.getName()) == OPCODE_domain) {
          FVal fv = evalFVal(da.getArgs()[0], env, new HashSet<>(), depth + 1);
          if (fv instanceof FFcn ff && ff.dom != null && ff.dom.comps != null && ff.dom.comps.size() == tg.length) {
            for (int i = 0; i < tg.length; i++) {
              SymbolNode s = fBoundSym(tg[i], env);
              if (s != null) env = env.refineUniv(s, ff.dom.comps.get(i));
            }
          }
        }
      }
      return env;
    }
    case 0:
      if (isStd(d) && g.length == 2) {
        String co = cmpOp(d.getName().toString());
        if (co != null) {
          SymbolNode sym = fBoundSym(g[0], env);
          Long c = sym != null ? fConstInt(g[1], env) : null;
          boolean flip = false;
          if (c == null) { sym = fBoundSym(g[1], env); c = sym != null ? fConstInt(g[0], env) : null; flip = true; }
          if (sym != null && c != null && env.vars.get(sym) instanceof FInt) {
            String op = flip ? (co.equals("<") ? ">" : co.equals(">") ? "<" : co.equals("<=") ? ">=" : "<=") : co;
            if (!truth) op = op.equals("<") ? ">=" : op.equals("<=") ? ">" : op.equals(">") ? "<=" : "<";
            switch (op) {
            case "<": return env.refineInt(sym, Integer.MIN_VALUE, c - 1);
            case "<=": return env.refineInt(sym, Integer.MIN_VALUE, c);
            case ">": return env.refineInt(sym, c + 1, Integer.MAX_VALUE);
            case ">=": return env.refineInt(sym, c, Integer.MAX_VALUE);
            default: break;
            }
          }
        }
      }
      return env;
    default: return env;
    }
  }

  FVal evalFVal(SemanticNode n, FEnv env, Set<OpDefNode> seen, int depth) {
    if (env.unreachable) return F_ANY;
    if (n == null || depth > 24) return null;
    switch (n.getKind()) {
    case NumeralKind: {
      NumeralNode nn = (NumeralNode) n;
      return nn.bigVal() == null ? new FInt(nn.val(), nn.val()) : null;
    }
    case StringKind: return F_STR;
    case LabelKind: return evalFVal(((LabelNode) n).getBody(), env, seen, depth + 1);
    case SubstInKind: {
      SubstInNode sn = (SubstInNode) n;
      return sn.getSubsts().length == 0 ? evalFVal(sn.getBody(), env, seen, depth + 1) : null;
    }
    case LetInKind: {
      LetInNode l = (LetInNode) n;
      FEnv cur = env;
      for (OpDefNode ld : l.getLets()) {
        if (ld.getArity() != 0 || ld.getInRecursive() || ld.getBody() == null) return null;
        FVal lv = evalFVal(ld.getBody(), cur, seen, depth + 1);
        if (lv == null) return null;
        cur = cur.with(ld, lv);
      }
      return evalFVal(l.getBody(), cur, seen, depth + 1);
    }
    case OpApplKind: break;
    default: return null;
    }
    OpApplNode a = (OpApplNode) n;
    SymbolNode op = a.getOperator();
    ExprOrOpArgNode[] g = a.getArgs();
    if (op instanceof FormalParamNode fp) {
      if (g.length > 0) return null;
      return env.vars.getOrDefault(fp, F_ANY);
    }
    if (op instanceof OpDeclNode cd) {
      if (g.length > 0 || badSubsts.contains(cd) || aliasedVars.contains(cd)) return null;
      if (cd.getKind() == VariableDeclKind) {
        if (env.s0Safe) {
          Integer vi = varIndex.get(cd);
          if (vi != null) {
            if (agg(vi)) return fValOfLay(vlay[vi]);
            if (typed(vi)) return fValOfTy(vty[vi]);
          }
        }
        return F_ANY;
      }
      if (cd.getKind() == ConstantDeclKind) {
        if (!pureSym(tool, cd, new HashSet<>(), SIDE_EFFECTS)) return null;
        Object o = tool.lookup(cd, Context.Empty, false);
        if (o instanceof tlc2.value.impl.Value cv) return fValOfConst(cv);
        if (o instanceof OpDefNode od && od.getArity() == 0 && od.getBody() != null && !od.getInRecursive() && seen.add(od)) {
          FVal r = evalFVal(od.getBody(), env.clearLocals(), seen, depth + 1);
          seen.remove(od);
          return r;
        }
        return F_ANY;
      }
      return null;
    }
    if (!(op instanceof OpDefNode d)) return null;
    if (g.length == 0 && env.vars.containsKey(d)) return env.vars.get(d);
    int oc = BuiltInOPs.getOpCode(d.getName());
    switch (oc) {
    case OPCODE_nop: return evalFVal(g[0], env, seen, depth + 1);
    case OPCODE_tup: {
      List<FVal> cs = new ArrayList<>(g.length);
      for (ExprOrOpArgNode x : g) {
        FVal v = evalFVal(x, env, seen, depth + 1);
        if (v == null) return null;
        cs.add(v);
      }
      return new FTup(cs);
    }
    case OPCODE_se: {
      FVal[] vs = new FVal[g.length];
      boolean allInt = g.length > 0;
      long lo = Long.MAX_VALUE, hi = Long.MIN_VALUE;
      for (int i = 0; i < g.length; i++) {
        vs[i] = evalFVal(g[i], env, seen, depth + 1);
        if (vs[i] == null) return null;
        if (vs[i] instanceof FInt fi) { lo = Math.min(lo, fi.lo); hi = Math.max(hi, fi.hi); }
        else allInt = false;
      }
      if (g.length >= 2) {
        for (int i = 1; i < g.length; i++) if (!fComparable(vs[0], vs[i])) return null;
      }
      if (g.length == 0) return new FSet(null, new long[]{1, 0});
      if (allInt) return new FSet(null, new long[]{lo, hi});
      return F_ANY;
    }
    case OPCODE_cp: case OPCODE_sof: case OPCODE_subset:
      for (ExprOrOpArgNode x : g) if (evalFVal(x, env, seen, depth + 1) == null) return null;
      return F_ANY;
    case OPCODE_rc: {
      Map<String, FVal> fs = new HashMap<>();
      for (ExprOrOpArgNode p : g) {
        if (!(p instanceof OpApplNode pa)) return null;
        FVal fv = evalFVal(pa.getArgs()[1], env, seen, depth + 1);
        if (fv == null) return null;
        if (pa.getArgs()[0] instanceof StringNode sn) fs.put(sn.getRep().toString(), fv);
      }
      return new FRec(fs);
    }
    case OPCODE_sor:
      for (ExprOrOpArgNode p : g) if (!(p instanceof OpApplNode pa) || evalFVal(pa.getArgs()[1], env, seen, depth + 1) == null) return null;
      return F_ANY;
    case OPCODE_lnot: {
      FVal v = evalFVal(g[0], env, seen, depth + 1);
      return v == F_BOOL ? F_BOOL : null;
    }
    case OPCODE_land: case OPCODE_cl: {
      FEnv cur = env;
      for (ExprOrOpArgNode x : g) {
        if (cur.unreachable) break;
        if (evalFVal(x, cur, seen, depth + 1) != F_BOOL) return null;
        cur = fRefine(cur, x, true, depth + 1);
      }
      return F_BOOL;
    }
    case OPCODE_lor: case OPCODE_dl: {
      FEnv cur = env;
      for (ExprOrOpArgNode x : g) {
        if (cur.unreachable) break;
        if (evalFVal(x, cur, seen, depth + 1) != F_BOOL) return null;
        cur = fRefine(cur, x, false, depth + 1);
      }
      return F_BOOL;
    }
    case OPCODE_implies: {
      if (evalFVal(g[0], env, seen, depth + 1) != F_BOOL) return null;
      FEnv cur = fRefine(env, g[0], true, depth + 1);
      if (!cur.unreachable && evalFVal(g[1], cur, seen, depth + 1) != F_BOOL) return null;
      return F_BOOL;
    }
    case OPCODE_equiv:
      return evalFVal(g[0], env, seen, depth + 1) == F_BOOL && evalFVal(g[1], env, seen, depth + 1) == F_BOOL ? F_BOOL : null;
    case OPCODE_eq: case OPCODE_noteq: {
      FVal a0 = evalFVal(g[0], env, seen, depth + 1), a1 = evalFVal(g[1], env, seen, depth + 1);
      return a0 != null && a1 != null && fComparable(a0, a1) ? F_BOOL : null;
    }
    case OPCODE_in: case OPCODE_notin: {
      FVal lv = evalFVal(g[0], env, seen, depth + 1);
      if (lv == null) return null;
      if (g[1] instanceof OpApplNode sa && sa.getOperator() instanceof OpDefNode sd) {
        int soc = BuiltInOPs.getOpCode(sd.getName());
        if (soc == 0 && sd.getKind() == BuiltInKind && sd.getName().toString().equals("BOOLEAN")) return lv == F_BOOL ? F_BOOL : null;
        if (soc == 0 && isStd(sd) && (sd.getName().toString().equals("Nat") || sd.getName().toString().equals("Int"))) return lv instanceof FInt ? F_BOOL : null;
        if (soc == OPCODE_domain) {
          FVal fv = evalFVal(sa.getArgs()[0], env, seen, depth + 1);
          if (fv instanceof FFcn ff) {
            if (ff.intDom != null) return lv instanceof FInt ? F_BOOL : null;
            if (ff.dom != null) return fComparableWithUniv(lv, ff.dom) ? F_BOOL : null;
          }
          return null;
        }
      }
      if (g[1] instanceof ExprNode re) {
        long[] iv = constInterval(re, 0);
        if (iv != null) return lv instanceof FInt ? F_BOOL : null;
        FVal rv = evalFVal(re, env, seen, depth + 1);
        if (rv instanceof FSet fs) {
          if (fs.intDom != null) return lv instanceof FInt ? F_BOOL : null;
          if (fs.u != null) return fComparableWithUniv(lv, fs.u) ? F_BOOL : null;
        }
      }
      return null;
    }
    case OPCODE_ite: {
      if (evalFVal(g[0], env, seen, depth + 1) != F_BOOL) return null;
      FEnv eT = fRefine(env, g[0], true, depth + 1), eF = fRefine(env, g[0], false, depth + 1);
      FVal vT = eT.unreachable ? null : evalFVal(g[1], eT, seen, depth + 1);
      if (!eT.unreachable && vT == null) return null;
      FVal vF = eF.unreachable ? null : evalFVal(g[2], eF, seen, depth + 1);
      if (!eF.unreachable && vF == null) return null;
      if (eT.unreachable && eF.unreachable) return F_ANY;
      if (eT.unreachable) return vF;
      if (eF.unreachable) return vT;
      return fJoin(vT, vF);
    }
    case OPCODE_case: {
      FEnv cur = env;
      FVal res = null;
      boolean hasOther = false;
      for (ExprOrOpArgNode p : g) {
        if (!(p instanceof OpApplNode pa)) return null;
        if (cur.unreachable) continue;
        if (pa.getArgs()[0] == null) {
          hasOther = true;
          FVal v = evalFVal(pa.getArgs()[1], cur, seen, depth + 1);
          if (v == null) return null;
          res = res == null ? v : fJoin(res, v);
          cur = FEnv.UNREACHABLE;
        } else {
          if (evalFVal(pa.getArgs()[0], cur, seen, depth + 1) != F_BOOL) return null;
          FEnv eArm = fRefine(cur, pa.getArgs()[0], true, depth + 1);
          if (!eArm.unreachable) {
            FVal v = evalFVal(pa.getArgs()[1], eArm, seen, depth + 1);
            if (v == null) return null;
            res = res == null ? v : fJoin(res, v);
          }
          cur = fRefine(cur, pa.getArgs()[0], false, depth + 1);
        }
      }
      if (!hasOther && !cur.unreachable) return null;
      return res != null ? res : F_ANY;
    }
    case OPCODE_fa: {
      FVal fv = evalFVal(g[0], env, seen, depth + 1);
      FVal kv = evalFVal(g[1], env, seen, depth + 1);
      if (fv == null || kv == null) return null;
      if (fv instanceof FFcn ff) {
        if (ff.intDom != null && kv instanceof FInt ki && ki.lo >= ff.intDom[0] && ki.hi <= ff.intDom[1]) return ff.rng;
        if (ff.dom != null && fSubUniv(kv, ff.dom)) return ff.rng;
      }
      if (fv instanceof FTup ft && kv instanceof FInt ki && ki.lo == ki.hi && ki.lo >= 1 && ki.lo <= ft.comps.size())
        return ft.comps.get((int) ki.lo - 1);
      return null;
    }
    case OPCODE_rs: {
      if (!(g[1] instanceof StringNode sn)) return null;
      FVal rv = evalFVal(g[0], env, seen, depth + 1);
      return rv instanceof FRec fr ? fr.fields.get(sn.getRep().toString()) : null;
    }
    case 0:
      if (d.getKind() == BuiltInKind) {
        if (g.length > 0) return null;
        String nm = d.getName().toString();
        if (nm.equals("TRUE") || nm.equals("FALSE")) return F_BOOL;
        return F_ANY;
      }
      if (isStd(d)) {
        String sn = d.getName().toString();
        String co = cmpOp(sn);
        if (co != null && g.length == 2) {
          FVal a0 = evalFVal(g[0], env, seen, depth + 1), a1 = evalFVal(g[1], env, seen, depth + 1);
          return a0 instanceof FInt && a1 instanceof FInt ? F_BOOL : null;
        }
        if (sn.equals("-.") && g.length == 1) {
          FVal a0 = evalFVal(g[0], env, seen, depth + 1);
          if (!(a0 instanceof FInt fi) || fi.lo == Integer.MIN_VALUE) return null;
          return new FInt(-fi.hi, -fi.lo);
        }
        if ((sn.equals("+") || sn.equals("-") || sn.equals("*")) && g.length == 2) {
          FVal a0 = evalFVal(g[0], env, seen, depth + 1), a1 = evalFVal(g[1], env, seen, depth + 1);
          if (!(a0 instanceof FInt f0) || !(a1 instanceof FInt f1)) return null;
          long lo, hi;
          if (sn.equals("+")) { lo = f0.lo + f1.lo; hi = f0.hi + f1.hi; }
          else if (sn.equals("-")) { lo = f0.lo - f1.hi; hi = f0.hi - f1.lo; }
          else {
            long p1 = f0.lo * f1.lo, p2 = f0.lo * f1.hi, p3 = f0.hi * f1.lo, p4 = f0.hi * f1.hi;
            lo = Math.min(Math.min(p1, p2), Math.min(p3, p4));
            hi = Math.max(Math.max(p1, p2), Math.max(p3, p4));
          }
          if (lo < Integer.MIN_VALUE || hi > Integer.MAX_VALUE) return null;
          return new FInt(lo, hi);
        }
        if (sn.equals("\\div") && g.length == 2) {
          FVal a0 = evalFVal(g[0], env, seen, depth + 1), a1 = evalFVal(g[1], env, seen, depth + 1);
          if (!(a0 instanceof FInt f0) || !(a1 instanceof FInt f1)) return null;
          if (f1.lo <= 0 && f1.hi >= 0) return null;
          if (f0.lo == Integer.MIN_VALUE && f1.lo <= -1 && f1.hi >= -1) return null;
          return new FInt(Integer.MIN_VALUE, Integer.MAX_VALUE);
        }
        if (sn.equals("%") && g.length == 2) {
          FVal a0 = evalFVal(g[0], env, seen, depth + 1), a1 = evalFVal(g[1], env, seen, depth + 1);
          if (!(a0 instanceof FInt) || !(a1 instanceof FInt f1) || f1.lo < 1) return null;
          return new FInt(0, f1.hi - 1);
        }
        return null;
      }
      OpDefNode dd = resolveOpDef(d);
      if (dd.getKind() == UserDefinedOpKind && !dd.getInRecursive() && dd.getBody() != null && dd.getArity() == g.length && seen.add(dd)) {
        FEnv ce = env.clearLocals();
        FormalParamNode[] dps = dd.getParams();
        for (int i = 0; i < g.length; i++) {
          if (dps[i].getArity() > 0) { seen.remove(dd); return null; }
          FVal av = evalFVal(g[i], env, seen, depth + 1);
          if (av == null) { seen.remove(dd); return null; }
          ce = ce.with(dps[i], av);
        }
        FVal r = evalFVal(dd.getBody(), ce, seen, depth + 1);
        seen.remove(dd);
        return r;
      }
      return null;
    default: return null;
    }
  }

  boolean fcnMayFail(OpApplNode fc, FEnv outerEnv) {
    FEnv env = outerEnv;
    FormalParamNode[][] ps = fc.getBdedQuantSymbolLists();
    ExprNode[] bs = fc.getBdedQuantBounds();
    boolean[] tup = fc.isBdedQuantATuple();
    for (int i = 0; i < bs.length; i++) {
      FEnv next = fBindBound(env, ps[i], bs[i], tup[i], 0);
      if (next == null) return true;
      env = next;
    }
    return evalFVal(fc.getArgs()[0], env, new HashSet<>(), 0) == null;
  }

  Boolean constBoolVal(SemanticNode n) { return constBoolVal(n, 0); }

  Boolean constBoolVal(SemanticNode n, int depth) {
    if (n == null || depth > 16) return null;
    if (n instanceof LabelNode l) return constBoolVal(l.getBody(), depth);
    if (n instanceof OpApplNode a && a.getOperator() instanceof OpDefNode d) {
      int oc = BuiltInOPs.getOpCode(d.getName());
      ExprOrOpArgNode[] g = a.getArgs();
      if (oc == OPCODE_nop) return constBoolVal(g[0], depth + 1);
      if (oc == OPCODE_lnot) { Boolean b = constBoolVal(g[0], depth + 1); return b == null ? null : !b; }
      if (oc == OPCODE_land || oc == OPCODE_cl) {
        for (ExprOrOpArgNode x : g) {
          Boolean b = constBoolVal(x, depth + 1);
          if (Boolean.FALSE.equals(b)) return Boolean.FALSE;
          if (!Boolean.TRUE.equals(b)) return null;
        }
        return Boolean.TRUE;
      }
      if (oc == OPCODE_lor || oc == OPCODE_dl) {
        for (ExprOrOpArgNode x : g) {
          Boolean b = constBoolVal(x, depth + 1);
          if (Boolean.TRUE.equals(b)) return Boolean.TRUE;
          if (!Boolean.FALSE.equals(b)) return null;
        }
        return Boolean.FALSE;
      }
    }
    if (!(n instanceof ExprNode e)) return null;
    if (levelOfNode(e) != 0 || !stateFree(e, new HashSet<>()) || !pure(e, new HashSet<>())) return null;
    tlc2.value.impl.Value v = constBoundEval(e);
    return v instanceof BoolValue bv ? bv.val : null;
  }

  Set<SymbolNode> strictAtZero(SemanticNode n) { return strictAtZero(n, new HashSet<>(), 0); }

  Set<SymbolNode> strictAtZero(SemanticNode n, Set<OpDefNode> seen, int depth) {
    if (n == null || depth > 24) return Set.of();
    if (n.getKind() == LabelKind) return strictAtZero(((LabelNode) n).getBody(), seen, depth);
    if (n.getKind() == SubstInKind) return Set.of();
    if (n.getKind() == LetInKind) return strictAtZero(((LetInNode) n).getBody(), seen, depth);
    if (!(n instanceof OpApplNode a)) return Set.of();
    SymbolNode op = a.getOperator();
    ExprOrOpArgNode[] g = a.getArgs();
    if (op instanceof FormalParamNode fp) return g.length == 0 ? Set.of(fp) : Set.of();
    if (!(op instanceof OpDefNode d)) return Set.of();
    int oc = BuiltInOPs.getOpCode(d.getName());
    Set<SymbolNode> r = new HashSet<>();
    switch (oc) {
    case OPCODE_fa: return strictAtZero(g[1], seen, depth + 1);
    case OPCODE_domain: return strictAtZero(g[0], seen, depth + 1);
    case OPCODE_ite: {
      Set<SymbolNode> t = new HashSet<>(strictAtZero(g[1], seen, depth + 1));
      t.retainAll(strictAtZero(g[2], seen, depth + 1));
      r.addAll(strictAtZero(g[0], seen, depth + 1));
      r.addAll(t);
      return r;
    }
    case OPCODE_land: case OPCODE_cl:
      for (int i = 0; i < g.length; i++) {
        r.addAll(strictAtZero(g[i], seen, depth + 1));
        if (!Boolean.TRUE.equals(constBoolVal(g[i]))) break;
      }
      return r;
    case OPCODE_lor: case OPCODE_dl:
      for (int i = 0; i < g.length; i++) {
        r.addAll(strictAtZero(g[i], seen, depth + 1));
        if (!Boolean.FALSE.equals(constBoolVal(g[i]))) break;
      }
      return r;
    case OPCODE_implies:
      return g.length > 0 ? strictAtZero(g[0], seen, depth + 1) : r;
    case OPCODE_case:
      return g.length > 0 && g[0] instanceof OpApplNode p && p.getArgs()[0] != null ? strictAtZero(p.getArgs()[0], seen, depth + 1) : r;
    case 0: break;
    default: {
      ExprNode[] bs = a.getBdedQuantBounds();
      if (bs != null && bs.length > 0) {
        for (ExprNode b : bs) r.addAll(strictAtZero(b, seen, depth + 1));
        return r;
      }
      if (a.getUnbdedQuantSymbols() != null && a.getUnbdedQuantSymbols().length > 0) return r;
      for (ExprOrOpArgNode b : g) r.addAll(strictAtZero(b, seen, depth + 1));
      return r;
    }
    }
    if (d.getKind() == BuiltInKind) return r;
    if (isStd(d)) {
      String sn = d.getName().toString();
      if (sn.equals("SelectSeq") && g.length >= 1) return strictAtZero(g[0], seen, depth + 1);
      if (STD_LAZY.contains(sn)) return r;
      for (ExprOrOpArgNode b : g) r.addAll(strictAtZero(b, seen, depth + 1));
      return r;
    }
    if (d.getKind() == UserDefinedOpKind) {
      if (g.length == 0) {
        r.add(d);
        OpDefNode dd = resolveOpDef(d);
        if (dd.getBody() != null && !dd.getInRecursive() && seen.add(dd)) {
          r.addAll(strictAtZero(dd.getBody(), seen, depth + 1));
          seen.remove(dd);
        }
        return r;
      }
      OpDefNode dd = resolveOpDef(d);
      if (dd.getBody() != null && !dd.getInRecursive() && dd.getArity() == g.length && seen.add(dd)) {
        Set<SymbolNode> bs = strictAtZero(dd.getBody(), seen, depth + 1);
        seen.remove(dd);
        FormalParamNode[] ps = dd.getParams();
        for (int i = 0; i < ps.length; i++) if (bs.contains(ps[i])) r.addAll(strictAtZero(g[i], seen, depth + 1));
      }
    }
    return r;
  }

  Set<SymbolNode> strictAtZeroOn(SemanticNode n, boolean wantTrue, int depth) {
    if (n == null || depth > 16) return Set.of();
    if (n.getKind() == LabelKind) return strictAtZeroOn(((LabelNode) n).getBody(), wantTrue, depth);
    if (n instanceof OpApplNode a && a.getOperator() instanceof OpDefNode d) {
      int oc = BuiltInOPs.getOpCode(d.getName());
      ExprOrOpArgNode[] g = a.getArgs();
      if (oc == OPCODE_nop) return strictAtZeroOn(g[0], wantTrue, depth);
      if (oc == OPCODE_lnot) return strictAtZeroOn(g[0], !wantTrue, depth + 1);
      if (wantTrue && (oc == OPCODE_land || oc == OPCODE_cl)) {
        Set<SymbolNode> r = new HashSet<>();
        for (ExprOrOpArgNode x : g) r.addAll(strictAtZeroOn(x, true, depth + 1));
        return r;
      }
      if (!wantTrue && (oc == OPCODE_lor || oc == OPCODE_dl)) {
        Set<SymbolNode> r = new HashSet<>();
        for (ExprOrOpArgNode x : g) r.addAll(strictAtZeroOn(x, false, depth + 1));
        return r;
      }
    }
    return strictAtZero(n);
  }

  boolean deepForceOk(tlc2.value.impl.Value v, int depth) {
    if (v == null || depth > 16 || v instanceof LazyValue) return false;
    if (v instanceof FcnLambdaValue lv) {
      tlc2.value.impl.Value f = lv.toFcnRcd();
      return f != null && deepForceOk(f, depth + 1);
    }
    if (v instanceof FcnRcdValue f) {
      if (f.values.length > 65536) return false;
      for (tlc2.value.impl.Value e : f.values) if (!deepForceOk(e, depth + 1)) return false;
      return true;
    }
    if (v instanceof TupleValue t) {
      for (tlc2.value.impl.Value e : t.elems) if (!deepForceOk(e, depth + 1)) return false;
      return true;
    }
    if (v instanceof RecordValue r) {
      for (tlc2.value.impl.Value e : r.values) if (!deepForceOk(e, depth + 1)) return false;
      return true;
    }
    if (v instanceof SetEnumValue s) {
      if (s.elems.size() > 65536) return false;
      for (int i = 0; i < s.elems.size(); i++) if (!deepForceOk(s.elems.elementAt(i), depth + 1)) return false;
      return true;
    }
    return true;
  }

  boolean constFcnOk(OpApplNode a) {
    if (levelOfNode(a) != 0 || !stateFree(a, new HashSet<>()) || !pure(a, new HashSet<>(), SIDE_EFFECTS)) return false;
    try {
      long sz = 1;
      FormalParamNode[][] ps = a.getBdedQuantSymbolLists();
      ExprNode[] bs = a.getBdedQuantBounds();
      boolean[] tup = a.isBdedQuantATuple();
      for (int i = 0; i < bs.length; i++) {
        Object bo = tool.eval(bs[i], Context.Empty, TLCState.Empty);
        if (!(bo instanceof tlc2.value.impl.Value bv) || !isFinVal(bv)) return false;
        int n = bv.size();
        if (n < 0) return false;
        int reps = tup[i] ? 1 : ps[i].length;
        for (int k = 0; k < reps; k++) if ((sz *= n) > 4096) return false;
      }
      Object o = tool.eval(a, Context.Empty, TLCState.Empty);
      return o instanceof tlc2.value.impl.Value v && deepForceOk(v, 0);
    } catch (Throwable t) {
      return false;
    }
  }

  static final class ScanSt {
    final Set<OpDefNode> opsUnderFa = new HashSet<>(), opsUnderDom = new HashSet<>(), letDefs = new HashSet<>();
    final Set<SymbolNode> symsUnderFa = new HashSet<>(), symsUnderDom = new HashSet<>();
    final Map<OpDefNode, Set<SymbolNode>> letPre = new HashMap<>();
    final boolean rankFilter;
    Map<OpDefNode, Integer> visited;
    Set<OpDefNode> active;
    int substDepth;
    boolean chg;
    ScanSt() { this(false); }
    ScanSt(boolean rf) { this.rankFilter = rf; }
    void resetIter() { visited = new HashMap<>(); active = new HashSet<>(); letPre.clear(); chg = false; }
    boolean markVisited(OpDefNode od, boolean u, boolean ud, boolean s0Safe) {
      int bit = 1 << ((s0Safe ? 0 : 3) + (u ? 2 : ud ? 1 : 0));
      int old = visited.getOrDefault(od, 0);
      if ((old & bit) != 0) return false;
      visited.put(od, old | bit);
      return true;
    }
    void recLetPre(OpDefNode d, Set<SymbolNode> sp) {
      Set<SymbolNode> cur = letPre.get(d);
      if (cur == null) letPre.put(d, new HashSet<>(sp));
      else cur.retainAll(sp);
    }
  }

  void scanNode(SemanticNode n, boolean underFa, boolean underDom, Set<SymbolNode> strictPre, FEnv fenv, ScanSt s) {
    if (n == null) return;
    if (n instanceof LabelNode l) { scanNode(l.getBody(), underFa, underDom, strictPre, fenv, s); return; }
    if (n instanceof SubstInNode sn) {
      for (Subst u : sn.getSubsts())
        scanNode(u.getExpr(), underFa || s.symsUnderFa.contains(u.getOp()), underDom || s.symsUnderDom.contains(u.getOp()), Set.of(), fenv.withS0Safe(fenv.s0Safe && s.substDepth == 0), s);
      boolean simple = isSimpleSubst(sn, null);
      if (!simple) s.substDepth++;
      try {
        scanNode(sn.getBody(), underFa, underDom, strictPre, sn.getSubsts().length > 0 ? FEnv.EMPTY_UNSAFE : fenv, s);
      } finally {
        if (!simple) s.substDepth--;
      }
      return;
    }
    if (n instanceof LetInNode l) {
      OpDefNode[] lets = l.getLets();
      for (OpDefNode d : lets) if (d.getArity() == 0 && !d.getInRecursive()) s.letDefs.add(d);
      scanNode(l.getBody(), underFa, underDom, strictPre, fenv, s);
      for (int i = lets.length - 1; i >= 0; i--) {
        OpDefNode d = lets[i];
        if (d.getBody() == null) continue;
        boolean du = (d.getArity() == 0 && s.symsUnderFa.contains(d)) || (d.getArity() > 0 && s.opsUnderFa.contains(d));
        boolean dd = (d.getArity() == 0 && s.symsUnderDom.contains(d)) || (d.getArity() > 0 && s.opsUnderDom.contains(d));
        Set<SymbolNode> lp = d.getArity() == 0 ? s.letPre.getOrDefault(d, Set.of()) : Set.of();
        scanNode(d.getBody(), du, dd, lp, fenv, s);
      }
      return;
    }
    if (n instanceof OpArgNode oa) {
      if (oa.getOp() instanceof OpDefNode od) {
        OpDefNode dd = resolveOpDef(od);
        boolean isLam = dd.getName().toString().equals("LAMBDA");
        if (dd.getBody() != null && s.active.add(dd)) {
          if (!isLam && s.opsUnderFa.add(dd)) s.chg = true;
          scanNode(dd.getBody(), isLam ? underFa : true, isLam ? underDom : true, isLam ? strictPre : Set.of(), isLam ? fenv : FEnv.EMPTY_UNSAFE, s);
          s.active.remove(dd);
        }
      }
      return;
    }
    if (!(n instanceof OpApplNode a)) return;
    SymbolNode op = a.getOperator();
    ExprOrOpArgNode[] g = a.getArgs();
    if (op instanceof FormalParamNode fp) {
      if (g.length == 0) {
        if (underFa && !strictPre.contains(fp) && s.symsUnderFa.add(fp)) s.chg = true;
        if (underDom && s.symsUnderDom.add(fp)) s.chg = true;
      } else {
        for (ExprOrOpArgNode arg : g) scanNode(arg, true, true, strictPre, fenv, s);
      }
      return;
    }
    if (op instanceof OpDeclNode cd) {
      if (underFa && !strictPre.contains(cd) && s.symsUnderFa.add(cd)) s.chg = true;
      if (underDom && s.symsUnderDom.add(cd)) s.chg = true;
      if (cd.getKind() == ConstantDeclKind) {
        Object o = tool.lookup(cd, Context.Empty, false);
        OpDefNode od = o instanceof OpDefNode d ? d : cfgOverrideOp(cd);
        if (od != null && od.getBody() != null) {
          if (underFa && s.opsUnderFa.add(od)) s.chg = true;
          if (underDom && s.opsUnderDom.add(od)) s.chg = true;
          boolean u = underFa || s.opsUnderFa.contains(od), ud = underDom || s.opsUnderDom.contains(od);
          boolean cs = fenv.s0Safe && s.substDepth == 0;
          if (s.markVisited(od, u, ud, cs) && s.active.add(od)) {
            scanNode(od.getBody(), u, ud, Set.of(), cs ? FEnv.EMPTY_SAFE : FEnv.EMPTY_UNSAFE, s);
            s.active.remove(od);
          }
          for (int i = 0; i < g.length; i++)
            scanNode(g[i], i < od.getParams().length && s.symsUnderFa.contains(od.getParams()[i]), i < od.getParams().length && s.symsUnderDom.contains(od.getParams()[i]), strictPre, fenv, s);
          return;
        }
      }
      for (ExprOrOpArgNode arg : g) scanNode(arg, false, false, strictPre, fenv, s);
      return;
    }
    if (op instanceof ThmOrAssumpDefNode td && g.length == 0) {
      ExprNode tb = thmBody(td);
      if (tb != null) scanNode(tb, underFa, underDom, Set.of(), FEnv.EMPTY_UNSAFE, s);
      return;
    }
    if (!(op instanceof OpDefNode d)) return;
    int oc = BuiltInOPs.getOpCode(d.getName());
    if (oc == OPCODE_fa) {
      scanNode(g[0], !s.rankFilter || underFa || (mayReturnLazyRank(g[0], new HashSet<>(), 0) & 1) != 0, false, strictPre, fenv, s);
      scanNode(g[1], false, false, strictPre, fenv, s);
      return;
    }
    if (oc == OPCODE_domain) {
      scanNode(g[0], false, true, strictPre, fenv, s);
      return;
    }
    if (oc == OPCODE_rfs) {
      ExprNode[] bs = a.getBdedQuantBounds();
      for (ExprNode bd : bs) scanNode(bd, false, false, strictPre, fenv, s);
      scanNode(g[0], underFa, false, strictPre, fenv, s);
      return;
    }
    if (oc == OPCODE_fc || oc == OPCODE_nrfs) {
      ExprNode[] bs = a.getBdedQuantBounds();
      int mk = 3;
      Set<SymbolNode> bsp = strictPre;
      for (ExprNode bd : bs) {
        scanNode(bd, false, false, strictPre, fenv, s);
        if (!s.rankFilter) mk = Math.min(mk, s.substDepth == 0 ? boundKind(bd, new HashSet<>(), 0) : 0);
        Set<SymbolNode> sb = strictAtZero(bd);
        if (!sb.isEmpty()) { if (bsp == strictPre) bsp = new HashSet<>(strictPre); bsp.addAll(sb); }
      }
      boolean lz;
      if (s.rankFilter) {
        lz = lazyFcs.contains(a);
      } else {
        FEnv checkEnv = s.substDepth == 0 ? fenv : FEnv.EMPTY_UNSAFE;
        if (mk == 0) lz = true;
        else if (mk == 1) lz = underFa || (underDom && fcnMayFail(a, checkEnv));
        else if (mk == 2) lz = (underFa || underDom) && fcnMayFail(a, checkEnv);
        else lz = underFa && fcnMayFail(a, checkEnv);
        if (lz && (oc == OPCODE_fc || oc == OPCODE_nrfs) && mk >= 1 && s.substDepth == 0 && constFcnOk(a)) lz = false;
        if (lz && lazyFcs.add(a)) s.chg = true;
      }
      scanNode(g[0], lz, false, bsp, fenv, s);
      return;
    }
    if (oc == OPCODE_cl || oc == OPCODE_land || oc == OPCODE_dl || oc == OPCODE_lor || oc == OPCODE_implies) {
      Set<SymbolNode> sp = strictPre;
      for (int i = 0; i < g.length; i++) {
        scanNode(g[i], false, false, sp, fenv, s);
        if (i + 1 < g.length) {
          Set<SymbolNode> s0 = strictAtZero(g[i]);
          if (!s0.isEmpty()) { if (sp == strictPre) sp = new HashSet<>(strictPre); sp.addAll(s0); }
        }
      }
      return;
    }
    if (oc == OPCODE_ite) {
      scanNode(g[0], false, false, strictPre, fenv, s);
      Boolean cb = s.substDepth == 0 ? constBoolVal(g[0]) : null;
      Set<SymbolNode> sT = strictAtZeroOn(g[0], true, 0), sF = strictAtZeroOn(g[0], false, 0);
      Set<SymbolNode> spT = sT.isEmpty() ? strictPre : new HashSet<>(strictPre);
      if (!sT.isEmpty()) spT.addAll(sT);
      Set<SymbolNode> spF = sF.isEmpty() ? strictPre : new HashSet<>(strictPre);
      if (!sF.isEmpty()) spF.addAll(sF);
      if (!Boolean.FALSE.equals(cb)) scanNode(g[1], underFa, underDom, spT, fenv, s);
      if (!Boolean.TRUE.equals(cb)) scanNode(g[2], underFa, underDom, spF, fenv, s);
      return;
    }
    if (oc == OPCODE_case) {
      for (ExprOrOpArgNode p : g) {
        ExprOrOpArgNode[] pa = ((OpApplNode) p).getArgs();
        if (pa[0] != null) scanNode(pa[0], false, false, strictPre, fenv, s);
        scanNode(pa[1], underFa, underDom, strictPre, fenv, s);
      }
      return;
    }
    if (oc == OPCODE_tup || oc == OPCODE_nop) {
      for (ExprOrOpArgNode x : g) scanNode(x, underFa, underDom, strictPre, fenv, s);
      return;
    }
    if (oc == OPCODE_rc) {
      for (ExprOrOpArgNode p : g) scanNode(((OpApplNode) p).getArgs()[1], underFa, underDom, strictPre, fenv, s);
      return;
    }
    if (oc == OPCODE_rs) {
      scanNode(g[0], underFa, underDom, strictPre, fenv, s);
      scanNode(g[1], false, false, strictPre, fenv, s);
      return;
    }
    if (oc == OPCODE_exc) {
      scanNode(g[0], underFa, underDom, strictPre, fenv, s);
      for (int i = 1; i < g.length; i++) {
        ExprOrOpArgNode[] pa = ((OpApplNode) g[i]).getArgs();
        for (ExprOrOpArgNode pk : ((OpApplNode) pa[0]).getArgs()) scanNode(pk, false, false, strictPre, fenv, s);
        scanNode(pa[1], underFa, underDom, strictPre, fenv, s);
      }
      return;
    }
    if (oc == 0 && d.getKind() == UserDefinedOpKind && !isStd(d)) {
      if (g.length == 0 && d.getBody() != null) {
        if (underFa && !strictPre.contains(d) && s.symsUnderFa.add(d)) s.chg = true;
        if (underDom && s.symsUnderDom.add(d)) s.chg = true;
        if (s.letDefs.contains(d)) { s.recLetPre(d, strictPre); return; }
      }
      OpDefNode dd = resolveOpDef(d);
      if (underFa && s.opsUnderFa.add(dd)) s.chg = true;
      if (underDom && s.opsUnderDom.add(dd)) s.chg = true;
      if (dd.getBody() != null) {
        boolean u = underFa || s.opsUnderFa.contains(dd), ud = underDom || s.opsUnderDom.contains(dd);
        boolean cs = fenv.s0Safe && s.substDepth == 0;
        if (s.markVisited(dd, u, ud, cs) && s.active.add(dd)) {
          scanNode(dd.getBody(), u, ud, Set.of(), cs ? FEnv.EMPTY_SAFE : FEnv.EMPTY_UNSAFE, s);
          s.active.remove(dd);
        }
        FormalParamNode[] ps = dd.getParams();
        for (int i = 0; i < g.length; i++) {
          boolean af = i < ps.length && (ps[i].getArity() > 0 || s.symsUnderFa.contains(ps[i]));
          boolean ad = i < ps.length && (ps[i].getArity() > 0 || s.symsUnderDom.contains(ps[i]));
          scanNode(g[i], af, ad, strictPre, fenv, s);
        }
        return;
      }
    }
    if (oc == 0 && isStd(d)) {
      String sn = d.getName().toString();
      if (sn.equals("@@") || sn.equals("TLCEval")) {
        for (ExprOrOpArgNode x : g) scanNode(x, underFa, underDom, strictPre, fenv, s);
        return;
      }
      if (sn.equals("Print")) {
        scanNode(g[0], false, false, strictPre, fenv, s);
        scanNode(g[1], underFa, underDom, strictPre, fenv, s);
        return;
      }
      if (sn.equals("SelectSeq") && g.length >= 2) {
        scanNode(g[0], false, false, strictPre, fenv, s);
        Set<SymbolNode> sp = strictPre, s0 = strictAtZero(g[0]);
        if (!s0.isEmpty()) { sp = new HashSet<>(strictPre); sp.addAll(s0); }
        scanNode(g[1], false, false, sp, fenv, s);
        return;
      }
    }
    boolean childSafe = fenv.s0Safe && oc != OPCODE_prime && oc != OPCODE_enabled && oc != OPCODE_unchanged && oc != OPCODE_sa && oc != OPCODE_aa;
    FEnv cfenv = childSafe ? fenv : fenv.withS0Safe(false);
    ExprNode[] bs = a.getBdedQuantBounds();
    FormalParamNode[][] qps = a.getBdedQuantSymbolLists();
    boolean[] qtup = a.isBdedQuantATuple();
    Set<SymbolNode> bsp = strictPre;
    if (bs != null && bs.length > 0) {
      for (int i = 0; i < bs.length; i++) {
        ExprNode bd = bs[i];
        scanNode(bd, false, false, strictPre, cfenv, s);
        Set<SymbolNode> sb = strictAtZero(bd);
        if (!sb.isEmpty()) { if (bsp == strictPre) bsp = new HashSet<>(strictPre); bsp.addAll(sb); }
        if (!s.rankFilter && s.substDepth == 0 && qps != null && i < qps.length && qtup != null && i < qtup.length) {
          FEnv bf = fBindBound(cfenv, qps[i], bd, qtup[i], 0);
          if (bf != null && !bf.unreachable) cfenv = bf;
        }
      }
    }
    for (ExprOrOpArgNode x : g) scanNode(x, false, false, bsp, cfenv, s);
  }

  static int mlJoin(int a, int b) { return a | b; }
  static int mlWrap(int v) { return ((v << 1) & 15) | (v & 8); }
  static int mlWrapN(int v, int n) { for (int i = 0; i < n && v != 0; i++) v = mlWrap(v); return v; }
  static int mlIndex(int v) { return (v >> 1) | (v & 8); }
  static <K> boolean mlPut(Map<K, Integer> m, K k, int v) {
    if (v == 0) return false;
    int old = m.getOrDefault(k, 0), nv = mlJoin(old, v);
    if (nv == old) return false;
    m.put(k, nv);
    return true;
  }

  int mayReturnLazyRank(SemanticNode n, Set<OpDefNode> seen, int depth) {
    return mayReturnLazyRank(n, seen, depth, false);
  }

  int mayReturnLazyRank(SemanticNode n, Set<OpDefNode> seen, int depth, boolean inSubst) {
    if (n == null) return 0;
    if (depth > 64) return 15;
    if (n instanceof LabelNode l) return mayReturnLazyRank(l.getBody(), seen, depth, inSubst);
    if (n instanceof SubstInNode s) return mayReturnLazyRank(s.getBody(), seen, depth, inSubst || !isSimpleSubst(s, null));
    if (n instanceof LetInNode l) return mayReturnLazyRank(l.getBody(), seen, depth, inSubst);
    if (n instanceof AtNode at) return atLazyRank(at, seen, depth + 1);
    if (!(n instanceof OpApplNode a)) return 0;
    SymbolNode op = a.getOperator();
    ExprOrOpArgNode[] g = a.getArgs();
    if (op instanceof FormalParamNode fp) return fp.getArity() > 0 ? 15 : lazyFormalParams.getOrDefault(fp, 0);
    if (op instanceof OpDeclNode cd) {
      int r = lazySubstOps.getOrDefault(cd, 0);
      if (r == 15) return 15;
      if (cd.getKind() == ConstantDeclKind) {
        Object o = tool.lookup(cd, Context.Empty, false);
        OpDefNode od = o instanceof OpDefNode d ? d : cfgOverrideOp(cd);
        if (od != null) {
          r = mlJoin(r, lazyOps.getOrDefault(od, 0));
          if (r < 15 && od.getBody() != null && seen.add(od)) r = mlJoin(r, mayReturnLazyRank(od.getBody(), seen, depth + 1));
        }
      }
      return r;
    }
    if (op instanceof ThmOrAssumpDefNode td && g.length == 0) {
      ExprNode tb = thmBody(td);
      return tb != null ? mayReturnLazyRank(tb, seen, depth + 1, inSubst) : 0;
    }
    if (!(op instanceof OpDefNode d)) return 0;
    int oc = BuiltInOPs.getOpCode(d.getName());
    if (oc == OPCODE_rfs) return mlWrap(mayReturnLazyRank(g[0], seen, depth + 1, inSubst));
    if (oc == OPCODE_fc || oc == OPCODE_nrfs) {
      int br = mayReturnLazyRank(g[0], seen, depth + 1, inSubst);
      return lazyFcs.contains(a) ? (1 | mlWrap(br)) : mlWrap(br);
    }
    switch (oc) {
    case OPCODE_nop: return mayReturnLazyRank(g[0], seen, depth, inSubst);
    case OPCODE_rs:
      if (g[1] instanceof StringNode sn) return mayReturnLazyField(g[0], sn.getRep().toString(), seen, depth);
      return mlIndex(mayReturnLazyRank(g[0], seen, depth, inSubst));
    case OPCODE_fa: return mlIndex(mayReturnLazyRank(g[0], seen, depth, inSubst));
    case OPCODE_ite: {
      Boolean cb = inSubst ? null : constBoolVal(g[0]);
      if (Boolean.TRUE.equals(cb)) return mayReturnLazyRank(g[1], seen, depth, inSubst);
      if (Boolean.FALSE.equals(cb)) return mayReturnLazyRank(g[2], seen, depth, inSubst);
      return mlJoin(mayReturnLazyRank(g[1], seen, depth, inSubst), mayReturnLazyRank(g[2], seen, depth, inSubst));
    }
    case OPCODE_case: {
      int r = 0;
      for (ExprOrOpArgNode p : g) r = mlJoin(r, mayReturnLazyRank(((OpApplNode) p).getArgs()[1], seen, depth, inSubst));
      return r;
    }
    case OPCODE_tup: {
      int r = 0;
      for (ExprOrOpArgNode x : g) r = mlJoin(r, mayReturnLazyRank(x, seen, depth, inSubst));
      return mlWrap(r);
    }
    case OPCODE_rc: {
      int r = 0;
      for (ExprOrOpArgNode p : g) r = mlJoin(r, mayReturnLazyRank(((OpApplNode) p).getArgs()[1], seen, depth, inSubst));
      return mlWrap(r);
    }
    case OPCODE_se: return g.length == 1 ? mlWrap(mayReturnLazyRank(g[0], seen, depth, inSubst)) : 0;
    case OPCODE_exc: {
      int r = mayReturnLazyRank(g[0], seen, depth, inSubst);
      for (int i = 1; i < g.length; i++) {
        OpApplNode pa = (OpApplNode) g[i];
        ExprOrOpArgNode[] ks = ((OpApplNode) pa.getArgs()[0]).getArgs();
        r = mlJoin(r, mlWrapN(mayReturnLazyRank(pa.getArgs()[1], seen, depth, inSubst), Math.max(1, ks.length)));
      }
      return r;
    }
    case OPCODE_bc: return a.getBdedQuantBounds() != null && a.getBdedQuantBounds().length > 0 ? mlIndex(mayReturnLazyRank(a.getBdedQuantBounds()[0], seen, depth, inSubst)) : 0;
    case OPCODE_sso: return a.getBdedQuantBounds() != null && a.getBdedQuantBounds().length > 0 ? mayReturnLazyRank(a.getBdedQuantBounds()[0], seen, depth, inSubst) : 0;
    case OPCODE_soa: return mlWrap(mayReturnLazyRank(g[0], seen, depth, inSubst));
    case 0:
      if (d.getKind() == BuiltInKind) return 0;
      if (isStd(d)) {
        String sn = d.getName().toString();
        if (sn.equals("Head")) return mlIndex(mayReturnLazyRank(g[0], seen, depth, inSubst));
        if (sn.equals("Tail") || sn.equals("SubSeq") || sn.equals("SelectSeq") || sn.equals("SortSeq") || sn.equals("TLCEval")) return mayReturnLazyRank(g[0], seen, depth, inSubst);
        if (sn.equals("@@") || sn.equals("\\o") || sn.equals("\\circ")) return mlJoin(mayReturnLazyRank(g[0], seen, depth, inSubst), mayReturnLazyRank(g[1], seen, depth, inSubst));
        if (sn.equals("Append")) return mlJoin(mayReturnLazyRank(g[0], seen, depth, inSubst), mlWrap(mayReturnLazyRank(g[1], seen, depth, inSubst)));
        if (sn.equals(":>")) return mlWrap(mayReturnLazyRank(g[1], seen, depth, inSubst));
        if (sn.equals("Print")) return mayReturnLazyRank(g[1], seen, depth, inSubst);
        return 0;
      }
      int r = g.length == 0 ? lazyLetDefs.getOrDefault(d, 0) : 0;
      if (d.getKind() == UserDefinedOpKind) {
        OpDefNode dd = resolveOpDef(d);
        r = mlJoin(r, lazyOps.getOrDefault(dd, 0));
        if (r < 15 && dd.getBody() != null && seen.add(dd)) r = mlJoin(r, mayReturnLazyRank(dd.getBody(), seen, depth + 1, inSubst));
      }
      return r;
    default: return 0;
    }
  }

  int atLazyRank(AtNode at, Set<OpDefNode> seen, int depth) {
    ExprOrOpArgNode[] g = at.getExceptRef().getArgs();
    OpApplNode me = at.getExceptComponentRef();
    ExprOrOpArgNode[] path = ((OpApplNode) me.getArgs()[0]).getArgs();
    boolean fld = path[0] instanceof StringNode;
    int r = fld ? mayReturnLazyField(g[0], ((StringNode) path[0]).getRep().toString(), seen, depth) : mlIndex(mayReturnLazyRank(g[0], seen, depth));
    for (int i = 1; i < g.length && g[i] != me; i++) {
      ExprOrOpArgNode[] pa = ((OpApplNode) g[i]).getArgs();
      r = mlJoin(r, mlWrapN(mayReturnLazyRank(pa[1], seen, depth), ((OpApplNode) pa[0]).getArgs().length - 1));
    }
    for (int i = 1; i < path.length; i++) r = mlIndex(r);
    return r;
  }

  int mayReturnLazyField(SemanticNode n, String fld, Set<OpDefNode> seen, int depth) {
    if (n == null) return 0;
    if (depth > 64) return 15;
    if (n instanceof LabelNode l) return mayReturnLazyField(l.getBody(), fld, seen, depth);
    if (n instanceof SubstInNode s) return mayReturnLazyField(s.getBody(), fld, seen, depth);
    if (n instanceof LetInNode l) return mayReturnLazyField(l.getBody(), fld, seen, depth);
    if (n instanceof AtNode at) return mlIndex(atLazyRank(at, seen, depth + 1));
    if (!(n instanceof OpApplNode a)) return 0;
    SymbolNode op = a.getOperator();
    ExprOrOpArgNode[] g = a.getArgs();
    if (op instanceof OpDefNode d) {
      int oc = BuiltInOPs.getOpCode(d.getName());
      switch (oc) {
      case OPCODE_nop: return mayReturnLazyField(g[0], fld, seen, depth);
      case OPCODE_ite: return mlJoin(mayReturnLazyField(g[1], fld, seen, depth), mayReturnLazyField(g[2], fld, seen, depth));
      case OPCODE_case: {
        int r = 0;
        for (ExprOrOpArgNode p : g) r = mlJoin(r, mayReturnLazyField(((OpApplNode) p).getArgs()[1], fld, seen, depth));
        return r;
      }
      case OPCODE_rc: {
        for (ExprOrOpArgNode p : g) {
          OpApplNode pa = (OpApplNode) p;
          if (pa.getArgs()[0] instanceof StringNode sn && sn.getRep().toString().equals(fld))
            return mayReturnLazyRank(pa.getArgs()[1], seen, depth);
        }
        return 0;
      }
      case OPCODE_exc: {
        int r = mayReturnLazyField(g[0], fld, seen, depth);
        for (int i = 1; i < g.length; i++) {
          OpApplNode pa = (OpApplNode) g[i];
          ExprOrOpArgNode[] ks = ((OpApplNode) pa.getArgs()[0]).getArgs();
          int vr = mayReturnLazyRank(pa.getArgs()[1], seen, depth);
          if (vr == 0) continue;
          if (ks.length > 0 && ks[0] instanceof StringNode sn) {
            if (sn.getRep().toString().equals(fld)) r = mlJoin(r, ks.length == 1 ? vr : mlWrapN(vr, ks.length - 1));
          } else {
            r = mlJoin(r, ks.length <= 1 ? vr : mlWrapN(vr, ks.length - 1));
          }
        }
        return r;
      }
      case 0:
        if (d.getKind() == UserDefinedOpKind && !isStd(d)) {
          OpDefNode dd = resolveOpDef(d);
          if (dd.getBody() != null && !dd.getInRecursive() && seen.add(dd)) {
            int r = mayReturnLazyField(dd.getBody(), fld, seen, depth + 1);
            seen.remove(dd);
            return r;
          }
        }
        break;
      default: break;
      }
    }
    return mlIndex(mayReturnLazyRank(n, seen, depth));
  }

  boolean mayReturnLazy(SemanticNode n) { return specHasLazyFcn && mayReturnLazyRank(n, new HashSet<>(), 0) != 0; }

  boolean fcnSafeInCtx(SemanticNode n, Ctx x, int depth) {
    if (n == null || depth > 20) return false;
    switch (n.getKind()) {
    case NumeralKind: return ((NumeralNode) n).bigVal() == null;
    case StringKind: return true;
    case LabelKind: return fcnSafeInCtx(((LabelNode) n).getBody(), x, depth + 1);
    case SubstInKind: return fcnSafeInCtx(((SubstInNode) n).getBody(), pushSubst((SubstInNode) n, x), depth + 1);
    case OpApplKind: break;
    default: return false;
    }
    OpApplNode a = (OpApplNode) n;
    SymbolNode op = a.getOperator();
    ExprOrOpArgNode[] g = a.getArgs();
    if (op instanceof FormalParamNode fp && g.length == 0) {
      Bind b = x.env.get(fp);
      return b instanceof BVal || b instanceof BLoc;
    }
    if (op instanceof OpDeclNode cd && g.length == 0) {
      if (x.subst != null) {
        Bind sb = lookupSubst(cd, x);
        if (sb instanceof BSubst bs) return fcnSafeInCtx(bs.e(), x.withSubst(bs.env(), bs.subst()), depth + 1);
        if (sb != null) return false;
      }
      if (cd.getKind() == VariableDeclKind) return !x.primed && !x.init && s0Unsure == 0;
      return cd.getKind() == ConstantDeclKind && constEval(a) != null;
    }
    if (!(op instanceof OpDefNode d)) return false;
    int oc = BuiltInOPs.getOpCode(d.getName());
    switch (oc) {
    case OPCODE_nop: return fcnSafeInCtx(g[0], x, depth + 1);
    case OPCODE_eq: case OPCODE_noteq: {
      if (!fcnSafeInCtx(g[0], x, depth + 1) || !fcnSafeInCtx(g[1], x, depth + 1)) return false;
      TX t0 = tv(g[0], x), t1 = tv(g[1], x);
      return t0 != null && t1 != null && t0.t.k == t1.t.k && (t0.t.k == TB || t0.t.k == TI || (t0.t.k == TE && !hasTypedMv()));
    }
    case OPCODE_ite: {
      if (!(g[0] instanceof OpApplNode ca && ca.getOperator() instanceof OpDefNode cd)) return false;
      int coc = BuiltInOPs.getOpCode(cd.getName());
      if (coc != OPCODE_eq && coc != OPCODE_noteq) return false;
      return fcnSafeInCtx(g[0], x, depth + 1) && fcnSafeInCtx(g[1], x, depth + 1) && fcnSafeInCtx(g[2], x, depth + 1);
    }
    case OPCODE_fa: {
      if (g[0] instanceof OpApplNode fa && fa.getArgs().length == 0 && fa.getOperator() instanceof FormalParamNode fp && x.env.get(fp) instanceof BVal bv && bv.idxUniv() != null && bv.idxUniv().comps != null && g[1] instanceof NumeralNode nn && nn.bigVal() == null)
        return nn.val() >= 1 && nn.val() <= bv.idxUniv().comps.size();
      Loc fl = loc(g[0], x);
      if (fl != null && !fl.chk && fl.lay.kind == LFCN && g[1] instanceof OpApplNode ka && ka.getArgs().length == 0 && ka.getOperator() instanceof FormalParamNode kfp && x.env.get(kfp) instanceof BVal kbv && kbv.idxUniv() == fl.lay.dom)
        return true;
      return false;
    }
    case OPCODE_rc:
      for (ExprOrOpArgNode p : g) if (!fcnSafeInCtx(((OpApplNode) p).getArgs()[1], x, depth + 1)) return false;
      return true;
    case OPCODE_tup: case OPCODE_se:
      for (ExprOrOpArgNode p : g) if (!fcnSafeInCtx(p, x, depth + 1)) return false;
      return true;
    case 0:
      if (d.getKind() == BuiltInKind) return g.length == 0;
      if (isStd(d)) return false;
      if (x.subst == null && g.length == 0 && levelOfNode(a) == 0 && stateFree(a, new HashSet<>()) && pure(a, new HashSet<>(), SIDE_EFFECTS) && constEval(a) != null) return true;
      return false;
    default: return false;
    }
  }

  boolean mayBeLazyFieldInCtx(SemanticNode n, String fld, Ctx x, Set<OpDefNode> seen, int depth) {
    if (!specHasLazyFcn || n == null) return false;
    if (depth > 24) return true;
    if (n instanceof LabelNode l) return mayBeLazyFieldInCtx(l.getBody(), fld, x, seen, depth);
    if (n instanceof SubstInNode s) return mayBeLazyFieldInCtx(s.getBody(), fld, pushSubst(s, x), seen, depth);
    if (n instanceof LetInNode l) {
      Ctx c = x;
      for (OpDefNode d : l.getLets()) {
        if (d.getInRecursive() || d.getArity() != 0) continue;
        boolean lz = d.getBody() != null && mayBeLazyInCtx(d.getBody(), c, seen, depth + 1);
        c = c.env(c.env.with(d, lz ? new BLzt("0") : bv("__nonlazy__")));
      }
      return mayBeLazyFieldInCtx(l.getBody(), fld, c, seen, depth + 1);
    }
    if (loc(n, x) != null) return false;
    if (n instanceof AtNode at) return mlIndex(atLazyRank(at, new HashSet<>(), 0)) != 0;
    if (!(n instanceof OpApplNode a)) return false;
    SymbolNode op = a.getOperator();
    ExprOrOpArgNode[] g = a.getArgs();
    if (op instanceof OpDefNode d) {
      int oc = BuiltInOPs.getOpCode(d.getName());
      switch (oc) {
      case OPCODE_nop: return mayBeLazyFieldInCtx(g[0], fld, x, seen, depth);
      case OPCODE_ite: return mayBeLazyFieldInCtx(g[1], fld, x, seen, depth) || mayBeLazyFieldInCtx(g[2], fld, x, seen, depth);
      case OPCODE_case: {
        for (ExprOrOpArgNode p : g) if (mayBeLazyFieldInCtx(((OpApplNode) p).getArgs()[1], fld, x, seen, depth)) return true;
        return false;
      }
      case OPCODE_rc: {
        for (ExprOrOpArgNode p : g) {
          OpApplNode pa = (OpApplNode) p;
          if (pa.getArgs()[0] instanceof StringNode sn && sn.getRep().toString().equals(fld))
            return mayBeLazyInCtx(pa.getArgs()[1], x, seen, depth);
        }
        return false;
      }
      case OPCODE_exc: {
        if (mayBeLazyFieldInCtx(g[0], fld, x, seen, depth)) return true;
        for (int i = 1; i < g.length; i++) {
          OpApplNode pa = (OpApplNode) g[i];
          ExprOrOpArgNode[] ks = ((OpApplNode) pa.getArgs()[0]).getArgs();
          if (ks.length > 0 && ks[0] instanceof StringNode sn && !sn.getRep().toString().equals(fld)) continue;
          if (mayBeLazyInCtx(pa.getArgs()[1], x, seen, depth)) return true;
        }
        return false;
      }
      case 0:
        if (d.getKind() == UserDefinedOpKind && !isStd(d)) {
          if (g.length == 0) {
            Bind b = x.env.get(d);
            if (b instanceof BLoc || b instanceof BTyped) return false;
            if (b instanceof BVal v && "__nonlazy__".equals(v.c())) return false;
            if (b instanceof BLet bl && bl.def().getBody() != null && bl.env() != null)
              return mayBeLazyFieldInCtx(bl.def().getBody(), fld, x.withSubst(bl.env(), bl.subst()), seen, depth + 1);
            if (b instanceof BExpr be)
              return mayBeLazyFieldInCtx(be.e(), fld, x.withSubst(be.env(), be.subst()), seen, depth + 1);
          }
          OpDefNode dd = resolveOpDef(d);
          if (dd.getBody() != null && !dd.getInRecursive() && dd.getArity() == g.length && !seen.contains(dd)) {
            Env en = new Env(null);
            FormalParamNode[] ps = dd.getParams();
            for (int i = 0; i < ps.length; i++) {
              if (ps[i].getArity() > 0) continue;
              Loc gl = loc(g[i], x);
              if (gl != null && gl.lay.kind != LLEAF) en.m.put(ps[i], new BLoc(gl));
              else if (!mayBeLazyInCtx(g[i], x, seen, depth + 1)) en.m.put(ps[i], bv("__nonlazy__"));
              else en.m.put(ps[i], new BLzt("0"));
            }
            seen.add(dd);
            boolean r = mayBeLazyFieldInCtx(dd.getBody(), fld, x.env(en), seen, depth + 1);
            seen.remove(dd);
            return r;
          }
        }
        break;
      default: break;
      }
    }
    return mayBeLazyInCtx(n, x, seen, depth) && mayReturnLazyField(n, fld, new HashSet<>(), 0) != 0;
  }

  boolean mayBeLazyInCtx(SemanticNode n, Ctx x, Set<OpDefNode> seen, int depth) {
    if (!specHasLazyFcn || n == null) return false;
    if (depth > 24) return true;
    if (n instanceof LabelNode l) return mayBeLazyInCtx(l.getBody(), x, seen, depth);
    if (n instanceof SubstInNode s) return mayBeLazyInCtx(s.getBody(), pushSubst(s, x), seen, depth);
    if (n instanceof LetInNode l) {
      Ctx c = x;
      for (OpDefNode d : l.getLets()) {
        if (d.getInRecursive() || d.getArity() != 0) continue;
        boolean lz = d.getBody() != null && mayBeLazyInCtx(d.getBody(), c, seen, depth + 1);
        c = c.env(c.env.with(d, lz ? new BLzt("0") : bv("__nonlazy__")));
      }
      return mayBeLazyInCtx(l.getBody(), c, seen, depth + 1);
    }
    if (loc(n, x) != null) return false;
    if (n instanceof AtNode at) return atLazyRank(at, new HashSet<>(), 0) != 0;
    if (!(n instanceof OpApplNode a)) return false;
    SymbolNode op = a.getOperator();
    ExprOrOpArgNode[] g = a.getArgs();
    if (op instanceof FormalParamNode fp) {
      if (fp.getArity() > 0) return true;
      Bind b = x.env.get(fp);
      if (b instanceof BLoc || b instanceof BTyped) return false;
      if (b instanceof BVal v) return !"__nonlazy__".equals(v.c()) && lazyFormalParams.containsKey(fp);
      if (b instanceof BThunk) return lazyFormalParams.containsKey(fp);
      if (b instanceof BExpr be) return mayBeLazyInCtx(be.e(), x.withSubst(be.env(), be.subst()), seen, depth + 1);
      return b instanceof BLzt || lazyFormalParams.containsKey(fp);
    }
    if (op instanceof OpDeclNode cd) {
      if (cd.getKind() == VariableDeclKind) return false;
      return mayReturnLazyRank(a, new HashSet<>(), 0) != 0;
    }
    if (!(op instanceof OpDefNode d)) return false;
    int oc = BuiltInOPs.getOpCode(d.getName());
    if (oc == OPCODE_fc || oc == OPCODE_nrfs) {
      if (!lazyFcs.contains(a)) {
        Ctx kx = x;
        FormalParamNode[][] qps = a.getBdedQuantSymbolLists();
        if (qps != null) {
          Env en = new Env(x.env);
          for (FormalParamNode[] grp : qps) for (FormalParamNode fp : grp) en.m.put(fp, bv("__nonlazy__"));
          kx = x.env(en);
        }
        return mayBeLazyInCtx(g[0], kx, seen, depth + 1);
      }
      if (oc == OPCODE_fc && a.getBdedQuantSymbolLists().length == 1 && !a.isBdedQuantATuple()[0] && a.getBdedQuantSymbolLists()[0].length == 1) {
        ExprNode bd = a.getBdedQuantBounds()[0];
        tlc2.value.impl.Value dv = x.subst == null && levelOfNode(bd) == 0 && stateFree(bd, new HashSet<>()) ? constBoundEval(bd) : null;
        if (dv != null && domUniv(dv) != null) {
          Univ u = domUniv(dv);
          Ty kt = u.comps != null || u.vals != null ? null : u.ints ? tInt(u.lo, u.lo + u.n - 1) : new Ty(TE, 0, 0, u, null);
          BVal kbv = new BVal("__nonlazy__", kt, null, null, false, null, null, null, false, null, null, -1, u, "0", x.scope);
          Ctx kx = x.env(x.env.with(a.getBdedQuantSymbolLists()[0][0], kbv));
          if (fcnSafeInCtx(g[0], kx, 0) && !mayBeLazyInCtx(g[0], kx, seen, depth + 1)) return false;
        }
      }
      return true;
    }
    if (oc == OPCODE_nop) return mayBeLazyInCtx(g[0], x, seen, depth);
    if (oc == OPCODE_rs) {
      if (g[1] instanceof StringNode sn) return mayBeLazyFieldInCtx(g[0], sn.getRep().toString(), x, seen, depth);
      return mayBeLazyInCtx(g[0], x, seen, depth) && mayReturnLazyRank(a, new HashSet<>(), 0) != 0;
    }
    if (oc == OPCODE_fa) return mayBeLazyInCtx(g[0], x, seen, depth) && mayReturnLazyRank(a, new HashSet<>(), 0) != 0;
    if (oc == OPCODE_rc) {
      for (ExprOrOpArgNode p : g) if (mayBeLazyInCtx(((OpApplNode) p).getArgs()[1], x, seen, depth)) return true;
      return false;
    }
    if (oc == OPCODE_tup || oc == OPCODE_se) {
      for (ExprOrOpArgNode p : g) if (mayBeLazyInCtx(p, x, seen, depth)) return true;
      return false;
    }
    if (oc == OPCODE_ite) {
      Boolean cb = x.subst == null ? constBoolVal(g[0]) : null;
      if (Boolean.TRUE.equals(cb)) return mayBeLazyInCtx(g[1], x, seen, depth);
      if (Boolean.FALSE.equals(cb)) return mayBeLazyInCtx(g[2], x, seen, depth);
      return mayBeLazyInCtx(g[1], x, seen, depth) || mayBeLazyInCtx(g[2], x, seen, depth);
    }
    if (oc == OPCODE_case) {
      for (ExprOrOpArgNode p : g) if (mayBeLazyInCtx(((OpApplNode) p).getArgs()[1], x, seen, depth)) return true;
      return false;
    }
    if (oc == OPCODE_exc) {
      if (mayBeLazyInCtx(g[0], x, seen, depth)) return true;
      for (int i = 1; i < g.length; i++) if (mayBeLazyInCtx(((OpApplNode) g[i]).getArgs()[1], x, seen, depth)) return true;
      return false;
    }
    if (oc == 0 && d.getKind() == UserDefinedOpKind && !isStd(d)) {
      if (g.length == 0) {
        Bind b = x.env.get(d);
        if (b instanceof BLoc || b instanceof BTyped) return false;
        if (b instanceof BVal v) return !"__nonlazy__".equals(v.c()) && lazyLetDefs.containsKey(d);
        if (b instanceof BLet bl) return bl.lzt() != null || (bl.env() != null && bl.def().getBody() != null ? mayBeLazyInCtx(bl.def().getBody(), x.withSubst(bl.env(), bl.subst()), seen, depth + 1) : lazyLetDefs.containsKey(d));
        if (b instanceof BExpr be) return mayBeLazyInCtx(be.e(), x.withSubst(be.env(), be.subst()), seen, depth + 1);
      }
      OpDefNode dd = resolveOpDef(d);
      if (dd.getBody() != null && !dd.getInRecursive() && dd.getArity() == g.length && !seen.contains(dd)) {
        Env en = new Env(null);
        FormalParamNode[] ps = dd.getParams();
        for (int i = 0; i < ps.length; i++) {
          if (ps[i].getArity() > 0) continue;
          Loc gl = loc(g[i], x);
          if (gl != null && gl.lay.kind != LLEAF) en.m.put(ps[i], new BLoc(gl));
          else if (!mayBeLazyInCtx(g[i], x, seen, depth + 1)) en.m.put(ps[i], bv("__nonlazy__"));
          else en.m.put(ps[i], new BLzt("0"));
        }
        seen.add(dd);
        boolean r = mayBeLazyInCtx(dd.getBody(), x.env(en), seen, depth + 1);
        seen.remove(dd);
        return r;
      }
    }
    return mayReturnLazyRank(a, new HashSet<>(), 0) != 0;
  }

  boolean klSensitiveInCtx(SemanticNode n, Ctx x, Set<OpDefNode> seen, int depth) {
    if (!specHasLazyFcn || n == null) return false;
    if (depth > 24) return true;
    if (n instanceof LabelNode l) return klSensitiveInCtx(l.getBody(), x, seen, depth);
    if (n instanceof SubstInNode s) return klSensitiveInCtx(s.getBody(), pushSubst(s, x), seen, depth);
    if (n instanceof LetInNode l) {
      Ctx c = x;
      for (OpDefNode d : l.getLets()) {
        if (d.getInRecursive() || d.getArity() != 0) continue;
        boolean kl = d.getBody() != null && klSensitiveInCtx(d.getBody(), c, seen, depth + 1);
        boolean ml = kl || (d.getBody() != null && mayBeLazyInCtx(d.getBody(), c, seen, depth + 1));
        c = c.env(c.env.with(d, kl ? new BLzt("0") : ml ? bv("0") : bv("__nonlazy__")));
      }
      return klSensitiveInCtx(l.getBody(), c, seen, depth + 1);
    }
    if (loc(n, x) != null) return false;
    if (!(n instanceof OpApplNode a)) return false;
    SymbolNode op = a.getOperator();
    ExprOrOpArgNode[] g = a.getArgs();
    if (op instanceof FormalParamNode fp) {
      if (fp.getArity() > 0) return true;
      Bind b = x.env.get(fp);
      if (b instanceof BLoc || b instanceof BTyped || b instanceof BVal || b instanceof BThunk) return false;
      if (b instanceof BExpr be) return klSensitiveInCtx(be.e(), x.withSubst(be.env(), be.subst()), seen, depth + 1);
      return b instanceof BLzt || lazyFormalParams.containsKey(fp);
    }
    if (op instanceof OpDeclNode cd) {
      if (cd.getKind() == VariableDeclKind) return false;
      return mayReturnLazyRank(a, new HashSet<>(), 0) != 0;
    }
    if (!(op instanceof OpDefNode d)) return false;
    int oc = BuiltInOPs.getOpCode(d.getName());
    if (oc == OPCODE_fc || oc == OPCODE_nrfs) {
      if (lazyFcs.contains(a) && mayBeLazyInCtx(a, x, seen, depth)) return true;
      Ctx kx = x;
      FormalParamNode[][] qps = a.getBdedQuantSymbolLists();
      if (qps != null) {
        Env en = new Env(x.env);
        for (FormalParamNode[] grp : qps) for (FormalParamNode fp : grp) en.m.put(fp, bv("__nonlazy__"));
        kx = x.env(en);
      }
      return klSensitiveInCtx(g[0], kx, seen, depth + 1);
    }
    if (oc == OPCODE_nop) return klSensitiveInCtx(g[0], x, seen, depth);
    if (oc == OPCODE_rs) return klSensitiveInCtx(g[0], x, seen, depth);
    if (oc == OPCODE_fa) return klSensitiveInCtx(g[0], x, seen, depth) || mayBeLazyInCtx(g[0], x, seen, depth);
    if (oc == OPCODE_rc) {
      for (ExprOrOpArgNode p : g) if (klSensitiveInCtx(((OpApplNode) p).getArgs()[1], x, seen, depth)) return true;
      return false;
    }
    if (oc == OPCODE_tup || oc == OPCODE_se) {
      for (ExprOrOpArgNode p : g) if (klSensitiveInCtx(p, x, seen, depth)) return true;
      return false;
    }
    if (oc == OPCODE_ite) {
      Boolean cb = x.subst == null ? constBoolVal(g[0]) : null;
      if (Boolean.TRUE.equals(cb)) return klSensitiveInCtx(g[1], x, seen, depth);
      if (Boolean.FALSE.equals(cb)) return klSensitiveInCtx(g[2], x, seen, depth);
      return klSensitiveInCtx(g[1], x, seen, depth) || klSensitiveInCtx(g[2], x, seen, depth);
    }
    if (oc == OPCODE_case) {
      for (ExprOrOpArgNode p : g) if (klSensitiveInCtx(((OpApplNode) p).getArgs()[1], x, seen, depth)) return true;
      return false;
    }
    if (oc == OPCODE_exc) {
      if (klSensitiveInCtx(g[0], x, seen, depth)) return true;
      for (int i = 1; i < g.length; i++) if (klSensitiveInCtx(((OpApplNode) g[i]).getArgs()[1], x, seen, depth)) return true;
      return false;
    }
    if (oc == 0 && d.getKind() == UserDefinedOpKind && !isStd(d)) {
      if (g.length == 0) {
        Bind b = x.env.get(d);
        if (b instanceof BLoc || b instanceof BTyped || b instanceof BVal) return false;
        if (b instanceof BLet bl) return bl.lzt() != null || (bl.env() != null && bl.def().getBody() != null ? klSensitiveInCtx(bl.def().getBody(), x.withSubst(bl.env(), bl.subst()), seen, depth + 1) : lazyLetDefs.containsKey(d));
        if (b instanceof BExpr be) return klSensitiveInCtx(be.e(), x.withSubst(be.env(), be.subst()), seen, depth + 1);
      }
      OpDefNode dd = resolveOpDef(d);
      if (dd.getBody() != null && !dd.getInRecursive() && dd.getArity() == g.length && !seen.contains(dd)) {
        Env en = new Env(null);
        FormalParamNode[] ps = dd.getParams();
        for (int i = 0; i < ps.length; i++) {
          if (ps[i].getArity() > 0) continue;
          Loc gl = loc(g[i], x);
          if (gl != null && gl.lay.kind != LLEAF) en.m.put(ps[i], new BLoc(gl));
          else if (!mayBeLazyInCtx(g[i], x, seen, depth + 1)) en.m.put(ps[i], bv("__nonlazy__"));
          else if (!klSensitiveInCtx(g[i], x, seen, depth + 1)) en.m.put(ps[i], bv("0"));
          else en.m.put(ps[i], new BLzt("0"));
        }
        seen.add(dd);
        boolean r = klSensitiveInCtx(dd.getBody(), x.env(en), seen, depth + 1);
        seen.remove(dd);
        return r;
      }
    }
    return mayReturnLazyRank(a, new HashSet<>(), 0) != 0;
  }

  void propLazy(SemanticNode n, Set<SymbolNode> symsUnderFa, Set<SymbolNode> symsUnderDom, Set<OpDefNode> seen, boolean[] chg) {
    if (n == null) return;
    if (n instanceof LabelNode l) { propLazy(l.getBody(), symsUnderFa, symsUnderDom, seen, chg); return; }
    if (n instanceof SubstInNode s) {
      for (Subst u : s.getSubsts()) {
        propLazy(u.getExpr(), symsUnderFa, symsUnderDom, seen, chg);
        if (mlPut(lazySubstOps, u.getOp(), mayReturnLazyRank(u.getExpr(), new HashSet<>(), 0))) chg[0] = true;
      }
      propLazy(s.getBody(), symsUnderFa, symsUnderDom, seen, chg);
      return;
    }
    if (n instanceof LetInNode l) {
      for (OpDefNode d : l.getLets()) {
        if (d.getBody() == null) continue;
        propLazy(d.getBody(), symsUnderFa, symsUnderDom, seen, chg);
        int rk = mayReturnLazyRank(d.getBody(), new HashSet<>(), 0);
        if (d.getArity() == 0 && mlPut(lazyLetDefs, d, rk)) chg[0] = true;
        if (d.getArity() > 0 && mlPut(lazyOps, d, rk)) chg[0] = true;
      }
      propLazy(l.getBody(), symsUnderFa, symsUnderDom, seen, chg);
      return;
    }
    if (n instanceof OpArgNode oa) {
      if (oa.getOp() instanceof OpDefNode od) {
        OpDefNode dd = resolveOpDef(od);
        for (FormalParamNode p : dd.getParams()) if (p.getArity() == 0 && mlPut(lazyFormalParams, p, 15)) chg[0] = true;
        if (dd.getBody() != null && seen.add(dd)) {
          propLazy(dd.getBody(), symsUnderFa, symsUnderDom, seen, chg);
          if (mlPut(lazyOps, dd, mayReturnLazyRank(dd.getBody(), new HashSet<>(), 0))) chg[0] = true;
        }
      }
      return;
    }
    if (!(n instanceof OpApplNode a)) return;
    SymbolNode op = a.getOperator();
    ExprOrOpArgNode[] g = a.getArgs();
    OpDefNode callDef = null;
    if (op instanceof OpDefNode d && BuiltInOPs.getOpCode(d.getName()) == 0 && !isStd(d) && d.getKind() == UserDefinedOpKind) callDef = resolveOpDef(d);
    else if (op instanceof OpDeclNode cd && cd.getKind() == ConstantDeclKind) {
      Object o = tool.lookup(cd, Context.Empty, false);
      callDef = o instanceof OpDefNode d ? d : cfgOverrideOp(cd);
    }
    if (callDef != null && callDef.getBody() != null) {
      FormalParamNode[] ps = callDef.getParams();
      for (int i = 0; i < g.length && i < ps.length; i++)
        if (ps[i].getArity() == 0 && g[i] != null && mlPut(lazyFormalParams, ps[i], mayReturnLazyRank(g[i], new HashSet<>(), 0))) chg[0] = true;
      if (seen.add(callDef)) {
        propLazy(callDef.getBody(), symsUnderFa, symsUnderDom, seen, chg);
        if (mlPut(lazyOps, callDef, mayReturnLazyRank(callDef.getBody(), new HashSet<>(), 0))) chg[0] = true;
      }
    }
    ExprNode[] bs = a.getBdedQuantBounds();
    FormalParamNode[][] qps = a.getBdedQuantSymbolLists();
    if (bs != null) {
      for (int i = 0; i < bs.length; i++) {
        propLazy(bs[i], symsUnderFa, symsUnderDom, seen, chg);
        int bk = mlIndex(mayReturnLazyRank(bs[i], new HashSet<>(), 0));
        if (qps != null && i < qps.length && bk != 0)
          for (FormalParamNode fp : qps[i]) if (mlPut(lazyFormalParams, fp, bk)) chg[0] = true;
      }
    }
    for (ExprOrOpArgNode x : g) propLazy(x, symsUnderFa, symsUnderDom, seen, chg);
  }

  void scanLazyFcns() {
    List<SemanticNode> roots = new ArrayList<>();
    Vect<Action> inits = tool.getInitStateSpec();
    for (int i = 0; i < inits.size(); i++) roots.add(inits.elementAt(i).pred);
    if (tool.getNextStateSpec() != null) roots.add(tool.getNextStateSpec().pred);
    for (Action ac : tool.getInvariants()) roots.add(ac.pred);
    for (Action ac : tool.getImpliedActions()) roots.add(ac.pred);
    for (Action ac : tool.getImpliedInits()) roots.add(ac.pred);
    for (ExprNode e : tool.getModelConstraints()) roots.add(e);
    for (ExprNode e : tool.getActionConstraints()) roots.add(e);
    if (tool.getViewSpec() != null) roots.add(tool.getViewSpec());
    for (Action ac : tool.getTemporals()) roots.add(ac.pred);
    for (Action ac : tool.getImpliedTemporals()) roots.add(ac.pred);
    for (ExprNode e : tool.getAssumptions()) roots.add(e);
    String sym = tool.getModelConfig().getSymmetry();
    if (sym != null && !sym.isEmpty())
      for (OpDefNode od : tool.getSpecProcessor().getRootModule().getOpDefs())
        if (od.getName().toString().equals(sym) && od.getBody() != null) roots.add(od.getBody());
    Action nextAct = tool.getNextStateSpec();
    SemanticNode nextSafeRoot = (!NOFAST && !boxedMode && nextAct != null && nextAct.con == Context.Empty) ? nextAct.pred : null;
    ScanSt st = new ScanSt();
    boolean conv = false;
    for (int iter = 0; iter < 256; iter++) {
      st.resetIter();
      for (SemanticNode r : roots) scanNode(r, false, false, Set.of(), r == nextSafeRoot ? FEnv.EMPTY_SAFE : FEnv.EMPTY_UNSAFE, st);
      if (!st.chg) { conv = true; break; }
    }
    if (!conv) throw refuse("lazy analysis did not converge", null);
    specHasLazyFcn = !lazyFcs.isEmpty() && System.getenv("TLAC_EAGER_FCN") == null;
    if (!specHasLazyFcn) return;
    conv = false;
    for (int iter = 0; iter < 256; iter++) {
      boolean[] chg = {false};
      Set<OpDefNode> seen = new HashSet<>();
      for (SemanticNode r : roots) propLazy(r, st.symsUnderFa, st.symsUnderDom, seen, chg);
      if (!chg[0]) { conv = true; break; }
    }
    if (!conv) throw refuse("lazy analysis did not converge", null);
    ScanSt st2 = new ScanSt(true);
    conv = false;
    for (int iter = 0; iter < 256; iter++) {
      st2.resetIter();
      for (SemanticNode r : roots) scanNode(r, false, false, Set.of(), FEnv.EMPTY_UNSAFE, st2);
      if (!st2.chg) { conv = true; break; }
    }
    if (!conv) throw refuse("lazy analysis did not converge", null);
    lazyThunkSyms.addAll(st2.symsUnderFa);
  }

  boolean isLazyParam(FormalParamNode p) { return specHasLazyFcn && lazyFormalParams.containsKey(p) && lazyThunkSyms.contains(p); }
  boolean isLazyLet(OpDefNode d) { return specHasLazyFcn && lazyLetDefs.containsKey(d) && lazyThunkSyms.contains(d); }

  @Override
  boolean exprHasLazyFcn(SemanticNode n) {
    return specHasLazyFcn && exprHasLazyFcnW(n, new HashSet<>(), 0);
  }

  boolean exprHasLazyFcnW(SemanticNode n, Set<OpDefNode> seen, int depth) {
    if (n == null) return false;
    if (depth > 64) return true;
    if (n instanceof AtNode) return true;
    if (n instanceof LabelNode l) return exprHasLazyFcnW(l.getBody(), seen, depth);
    if (n instanceof SubstInNode s) {
      for (Subst u : s.getSubsts()) if (exprHasLazyFcnW(u.getExpr(), seen, depth)) return true;
      return exprHasLazyFcnW(s.getBody(), seen, depth);
    }
    if (n instanceof LetInNode l) {
      for (OpDefNode d : l.getLets()) if (d.getBody() != null && exprHasLazyFcnW(d.getBody(), seen, depth)) return true;
      return exprHasLazyFcnW(l.getBody(), seen, depth);
    }
    if (n instanceof OpArgNode oa) {
      SymbolNode op = oa.getOp();
      if (op instanceof FormalParamNode fp) return lazyFormalParams.containsKey(fp) || fp.getArity() > 0;
      if (op instanceof OpDeclNode cd) {
        if (lazySubstOps.containsKey(cd)) return true;
        if (cd.getKind() == ConstantDeclKind) {
          Object o = tool.lookup(cd, Context.Empty, false);
          OpDefNode od = o instanceof OpDefNode d0 ? d0 : cfgOverrideOp(cd);
          if (od != null && (lazyOps.containsKey(od) || (od.getBody() != null && seen.add(od) && exprHasLazyFcnW(od.getBody(), seen, depth + 1)))) return true;
        }
        return false;
      }
      if (op instanceof OpDefNode od) {
        if (lazyLetDefs.containsKey(od) || lazyOps.containsKey(od)) return true;
        OpDefNode dd = resolveOpDef(od);
        if (lazyOps.containsKey(dd)) return true;
        if (dd.getBody() != null && seen.add(dd) && exprHasLazyFcnW(dd.getBody(), seen, depth + 1)) return true;
      }
      return false;
    }
    if (!(n instanceof OpApplNode a)) return false;
    if (lazyFcs.contains(a)) return true;
    SymbolNode op = a.getOperator();
    if (op instanceof FormalParamNode fp) {
      if (lazyFormalParams.containsKey(fp) || fp.getArity() > 0) return true;
    } else if (op instanceof OpDeclNode cd) {
      if (lazySubstOps.containsKey(cd)) return true;
      if (cd.getKind() == ConstantDeclKind) {
        Object o = tool.lookup(cd, Context.Empty, false);
        OpDefNode od = o instanceof OpDefNode d0 ? d0 : cfgOverrideOp(cd);
        if (od != null && (lazyOps.containsKey(od) || (od.getBody() != null && seen.add(od) && exprHasLazyFcnW(od.getBody(), seen, depth + 1)))) return true;
      }
    } else if (op instanceof OpDefNode d && BuiltInOPs.getOpCode(d.getName()) == 0 && !isStd(d) && d.getKind() == UserDefinedOpKind) {
      if (lazyLetDefs.containsKey(d) || lazyOps.containsKey(d)) return true;
      OpDefNode dd = resolveOpDef(d);
      if (lazyOps.containsKey(dd)) return true;
      if (dd.getBody() != null && seen.add(dd) && exprHasLazyFcnW(dd.getBody(), seen, depth + 1)) return true;
    }
    for (ExprOrOpArgNode g : a.getArgs()) if (g != null && exprHasLazyFcnW(g, seen, depth)) return true;
    ExprNode[] bs = a.getBdedQuantBounds();
    if (bs != null) for (ExprNode b : bs) if (exprHasLazyFcnW(b, seen, depth)) return true;
    return false;
  }

  boolean hasLazyLet(SemanticNode n, Set<OpDefNode> seen, int depth) {
    if (!specHasLazyFcn || n == null) return false;
    if (depth > 64) return true;
    if (n instanceof LabelNode l) return hasLazyLet(l.getBody(), seen, depth);
    if (n instanceof SubstInNode s) return hasLazyLet(s.getBody(), seen, depth);
    if (n instanceof LetInNode l) {
      for (OpDefNode d : l.getLets()) if (d.getArity() == 0 && (lazyLetDefs.containsKey(d) || (d.getBody() != null && exprHasLazyFcn(d.getBody())))) return true;
      return hasLazyLet(l.getBody(), seen, depth);
    }
    if (!(n instanceof OpApplNode a)) return false;
    if (a.getOperator() instanceof OpDefNode od && BuiltInOPs.getOpCode(od.getName()) == 0 && !isStd(od) && od.getKind() == UserDefinedOpKind) {
      OpDefNode dd = resolveOpDef(od);
      if (dd.getBody() != null && !dd.getInRecursive() && seen.add(dd) && hasLazyLet(dd.getBody(), seen, depth + 1)) return true;
    }
    for (ExprOrOpArgNode g : a.getArgs()) if (g != null && hasLazyLet(g, seen, depth)) return true;
    ExprNode[] bs = a.getBdedQuantBounds();
    if (bs != null) for (ExprNode b : bs) if (hasLazyLet(b, seen, depth)) return true;
    return false;
  }

  static boolean directStateLoc(Loc l) {
    return !l.chk && (l.arr.equals("s0") || l.arr.equals("s1")) && l.off.matches("[0-9]+");
  }

  static List<Map.Entry<SymbolNode, Bind>> sortedEnvEntries(Env e) {
    List<Map.Entry<SymbolNode, Bind>> entries = new ArrayList<>(e.m.entrySet());
    entries.sort((a, b) -> {
      int c = a.getKey().getName().toString().compareTo(b.getKey().getName().toString());
      if (c != 0) return c;
      c = Integer.compare(a.getKey().getKind(), b.getKey().getKind());
      if (c != 0) return c;
      String la = a.getKey().getLocation() != null ? a.getKey().getLocation().toString() : "";
      String lb = b.getKey().getLocation() != null ? b.getKey().getLocation().toString() : "";
      return la.compareTo(lb);
    });
    return entries;
  }

  String addLzCap(LinkedHashMap<Object, String> capMap, List<String> capExprs, Object key, String expr) {
    String cn = capMap.get(key);
    if (cn != null) return cn;
    cn = "_c" + capExprs.size();
    capMap.put(key, cn);
    capExprs.add(expr);
    return cn;
  }

  static String lzLiveCapExpr(String lv) {
    if (lv.endsWith("->memo")) return "tl_force(" + lv.substring(0, lv.length() - 6) + ")";
    if (lv.startsWith("tl_val(") && lv.endsWith(")")) return lv.substring(7, lv.length() - 1);
    return lv;
  }

  static List<String> remapLzLive(List<String> live, Map<Object, String> capMap) {
    List<String> nl = new ArrayList<>();
    for (String lv : live) {
      String c = capMap.getOrDefault("LV:" + lv, lv);
      nl.add((lv.endsWith("->memo") || lv.startsWith("tl_val(")) ? "tl_val(" + c + ")" : lv.endsWith("[0]") ? "(&" + c + ")[0]" : c);
    }
    return nl;
  }

  void collectLzCaps(SemanticNode n, Ctx x, Set<SymbolNode> bound, LinkedHashMap<Object, String> capMap, List<String> capExprs, Set<Object> seen) {
    if (n == null) return;
    if (n instanceof AtNode) { if (x.at != null) addLzCap(capMap, capExprs, "AT", x.at); return; }
    if (n instanceof LabelNode l) { collectLzCaps(l.getBody(), x, bound, capMap, capExprs, seen); return; }
    if (n instanceof SubstInNode s) { collectLzCaps(s.getBody(), pushSubst(s, x), bound, capMap, capExprs, seen); return; }
    if (n instanceof LetInNode l) {
      Set<SymbolNode> b2 = new HashSet<>(bound);
      for (OpDefNode d : l.getLets()) {
        if (d.getBody() != null) {
          Set<SymbolNode> db = d.getArity() > 0 ? new HashSet<>(b2) : b2;
          if (d.getArity() > 0) for (FormalParamNode p : d.getParams()) db.add(p);
          if (d.getInRecursive()) db.add(d);
          collectLzCaps(d.getBody(), x, db, capMap, capExprs, seen);
        }
        b2.add(d);
      }
      collectLzCaps(l.getBody(), x, b2, capMap, capExprs, seen);
      return;
    }
    if (n instanceof OpArgNode oa) {
      SymbolNode sop = oa.getOp();
      if (!bound.contains(sop)) {
        Bind b = x.env.get(sop);
        if (b instanceof BLetFn lf && lf.def().getBody() != null && seen.add(b)) {
          Set<SymbolNode> fb = new HashSet<>();
          for (FormalParamNode p : lf.def().getParams()) fb.add(p);
          collectLzCaps(lf.def().getBody(), x.withSubst(lf.env(), lf.subst()), fb, capMap, capExprs, seen);
        } else if (b instanceof BOpArg ia && seen.add(b)) {
          collectLzCaps(ia.arg(), x.withSubst(ia.env(), ia.subst()), Set.of(), capMap, capExprs, seen);
        } else if (sop instanceof OpDefNode od && od.getName().toString().equals("LAMBDA") && od.getBody() != null) {
          Set<SymbolNode> fb = new HashSet<>(bound);
          for (FormalParamNode p : od.getParams()) fb.add(p);
          collectLzCaps(od.getBody(), x, fb, capMap, capExprs, seen);
        } else if (sop instanceof OpDeclNode cd && x.subst != null) {
          Bind sb = lookupSubst(cd, x);
          if (sb instanceof BSubstOp bso && seen.add(sb)) collectLzCaps(bso.arg(), x.withSubst(bso.env(), bso.subst()), Set.of(), capMap, capExprs, seen);
          else if (sb instanceof BSubstOpDef bsd && bsd.def().getBody() != null && seen.add(sb)) {
            Set<SymbolNode> fb = new HashSet<>();
            for (FormalParamNode p : bsd.def().getParams()) fb.add(p);
            collectLzCaps(bsd.def().getBody(), x.withSubst(bsd.env(), bsd.subst()), fb, capMap, capExprs, seen);
          }
        }
      }
      return;
    }
    if (!(n instanceof OpApplNode a)) return;
    ExprNode[] bs = a.getBdedQuantBounds();
    if (bs != null) for (ExprNode bd : bs) collectLzCaps(bd, x, bound, capMap, capExprs, seen);
    Set<SymbolNode> b2 = bound;
    FormalParamNode[][] qps = a.getBdedQuantSymbolLists();
    FormalParamNode[] ups = a.getUnbdedQuantSymbols();
    if ((qps != null && qps.length > 0) || (ups != null && ups.length > 0)) {
      b2 = new HashSet<>(bound);
      if (qps != null) for (FormalParamNode[] grp : qps) for (FormalParamNode fp : grp) b2.add(fp);
      if (ups != null) for (FormalParamNode fp : ups) b2.add(fp);
    }
    SymbolNode op = a.getOperator();
    if (!b2.contains(op)) {
      if (op instanceof OpDeclNode cd && x.subst != null) {
        Bind sb = lookupSubst(cd, x);
        if (sb instanceof BVal v) addLzCap(capMap, capExprs, sb, v.c());
        else if (sb instanceof BSubst s && seen.add(sb)) collectLzCaps(s.e(), x.withSubst(s.env(), s.subst()), Set.of(), capMap, capExprs, seen);
        else if (sb instanceof BSubstOp bso && seen.add(sb)) collectLzCaps(bso.arg(), x.withSubst(bso.env(), bso.subst()), Set.of(), capMap, capExprs, seen);
        else if (sb instanceof BSubstOpDef bsd && bsd.def().getBody() != null && seen.add(sb)) {
          Set<SymbolNode> fb = new HashSet<>();
          for (FormalParamNode p : bsd.def().getParams()) fb.add(p);
          collectLzCaps(bsd.def().getBody(), x.withSubst(bsd.env(), bsd.subst()), fb, capMap, capExprs, seen);
        }
      } else {
        Bind b = x.env.get(op);
        if (b instanceof BVal v) addLzCap(capMap, capExprs, b, v.c());
        else if (b instanceof BLoc l) { if (!directStateLoc(l.l())) addLzCap(capMap, capExprs, b, locBox(l.l())); }
        else if (b instanceof BTyped t) addLzCap(capMap, capExprs, b, boxTx(t.v()));
        else if (b instanceof BLzt z) addLzCap(capMap, capExprs, b, z.v());
        else if (b instanceof BThunk t) addLzCap(capMap, capExprs, b, "tl_force(" + t.p() + ")");
        else if (b instanceof BLet l) {
          if (l.lzt() != null) addLzCap(capMap, capExprs, b, l.lzt());
          else if (l.th() != null && l.env() == null) addLzCap(capMap, capExprs, b, "tl_force(" + l.th() + ")");
          else if (l.env() != null && l.def().getBody() != null && seen.add(b))
            collectLzCaps(l.def().getBody(), x.withSubst(l.env(), l.subst()), Set.of(), capMap, capExprs, seen);
        } else if (b instanceof BExpr be && seen.add(b)) {
          collectLzCaps(be.e(), x.withSubst(be.env(), be.subst()), Set.of(), capMap, capExprs, seen);
        } else if (b instanceof BLetFn lf && lf.def().getBody() != null && seen.add(b)) {
          Set<SymbolNode> fb = new HashSet<>();
          for (FormalParamNode p : lf.def().getParams()) fb.add(p);
          collectLzCaps(lf.def().getBody(), x.withSubst(lf.env(), lf.subst()), fb, capMap, capExprs, seen);
        } else if (b instanceof BOpArg oa && seen.add(b)) {
          collectLzCaps(oa.arg(), x.withSubst(oa.env(), oa.subst()), Set.of(), capMap, capExprs, seen);
        } else if (b instanceof BLetRec lr) {
          for (String lv : lr.live()) addLzCap(capMap, capExprs, "LV:" + lv, lzLiveCapExpr(lv));
        } else if (b instanceof BRecFn rf) {
          for (String lv : rf.live()) addLzCap(capMap, capExprs, "LV:" + lv, lzLiveCapExpr(lv));
        } else if (b instanceof BRecAct ra) {
          for (String lv : ra.capLive()) addLzCap(capMap, capExprs, "LV:" + lv, lzLiveCapExpr(lv));
        }
      }
    }
    for (ExprOrOpArgNode g : a.getArgs()) if (g != null) collectLzCaps(g, x, b2, capMap, capExprs, seen);
  }

  Env remapLzEnv(Env e, Map<Object, String> capMap, IdentityHashMap<Env, Env> memo, List<String> localMemos) {
    if (e == null) return null;
    Env r = memo.get(e);
    if (r != null) return r;
    r = new Env(remapLzEnv(e.up, capMap, memo, localMemos), e.branch);
    memo.put(e, r);
    for (Map.Entry<SymbolNode, Bind> me : sortedEnvEntries(e)) {
      Bind b = me.getValue();
      String cn = capMap.get(b);
      if (b instanceof BLoc l && directStateLoc(l.l())) {
        r.m.put(me.getKey(), b);
      } else if (b instanceof BVal || b instanceof BLoc || b instanceof BTyped || b instanceof BThunk) {
        if (cn != null) r.m.put(me.getKey(), bv(cn));
      } else if (b instanceof BLzt) {
        if (cn != null) r.m.put(me.getKey(), new BLzt(cn));
      } else if (b instanceof BLet l) {
        if (cn != null) r.m.put(me.getKey(), new BLzt(cn));
        else {
          String lm = localMemos != null && l.memo() != null && l.env() != null ? "_lm" + localMemos.size() : null;
          if (lm != null) localMemos.add(lm);
          r.m.put(me.getKey(), new BLet(l.def(), remapLzEnv(l.env(), capMap, memo, localMemos), remapLzEnv(l.subst(), capMap, memo, localMemos), lm));
        }
      } else if (b instanceof BExpr be) {
        r.m.put(me.getKey(), new BExpr(be.e(), remapLzEnv(be.env(), capMap, memo, localMemos), remapLzEnv(be.subst(), capMap, memo, localMemos), null));
      } else if (b instanceof BLetFn lf) {
        r.m.put(me.getKey(), new BLetFn(lf.def(), remapLzEnv(lf.env(), capMap, memo, localMemos), remapLzEnv(lf.subst(), capMap, memo, localMemos)));
      } else if (b instanceof BOpArg oa) {
        r.m.put(me.getKey(), new BOpArg(oa.arg(), remapLzEnv(oa.env(), capMap, memo, localMemos), remapLzEnv(oa.subst(), capMap, memo, localMemos)));
      } else if (b instanceof BSubst bs) {
        r.m.put(me.getKey(), new BSubst(bs.e(), remapLzEnv(bs.env(), capMap, memo, localMemos), remapLzEnv(bs.subst(), capMap, memo, localMemos)));
      } else if (b instanceof BSubstOp bso) {
        r.m.put(me.getKey(), new BSubstOp(bso.arg(), remapLzEnv(bso.env(), capMap, memo, localMemos), remapLzEnv(bso.subst(), capMap, memo, localMemos)));
      } else if (b instanceof BSubstOpDef bsd) {
        r.m.put(me.getKey(), new BSubstOpDef(bsd.def(), remapLzEnv(bsd.env(), capMap, memo, localMemos), remapLzEnv(bsd.subst(), capMap, memo, localMemos)));
      } else if (b instanceof BLetRec lr) {
        r.m.put(me.getKey(), new BLetRec(lr.def(), lr.fn(), remapLzLive(lr.live(), capMap)));
      } else if (b instanceof BRecFn rf) {
        r.m.put(me.getKey(), new BRecFn(rf.def(), rf.fn(), remapLzLive(rf.live(), capMap), rf.np()));
      } else if (b instanceof BRecAct ra) {
        r.m.put(me.getKey(), new BRecAct(ra.def(), ra.fn(), ra.valIdx(), ra.staticIdx(), ra.params(), remapLzLive(ra.capLive(), capMap)));
      } else {
        r.m.put(me.getKey(), b);
      }
    }
    return r;
  }

  String lztFlagsExpr(ExprOrOpArgNode e, Ctx x, String aaVar) {
    if (x.primed || x.en != null) return "1u";
    int lv = levelOfNode(e);
    if (lv >= 2) return "1u";
    if (lv == 1) return aaVar != null ? "(tl_in_init || tl_no_cache || !" + aaVar + " ? 1u : 0u)" : x.init ? "1u" : "(tl_in_init || tl_no_cache ? 1u : 0u)";
    return aaVar != null ? "(tl_no_cache || !" + aaVar + " ? 1u : 0u)" : "(tl_no_cache ? 1u : 0u)";
  }

  String lztExpr(ExprOrOpArgNode e, Ctx x, String flagsExpr) {
    LinkedHashMap<Object, String> capMap = new LinkedHashMap<>();
    List<String> capExprs = new ArrayList<>();
    collectLzCaps(e, x, Set.of(), capMap, capExprs, Collections.newSetFromMap(new IdentityHashMap<>()));
    int svFresh = fresh;
    fresh = 0;
    StringBuilder hdr = new StringBuilder();
    String body;
    try {
      IdentityHashMap<Env, Env> rm = new IdentityHashMap<>();
      List<String> lms = new ArrayList<>();
      Env he = remapLzEnv(x.env, capMap, rm, lms);
      Env hs = remapLzEnv(x.subst, capMap, rm, lms);
      List<String> lv = new ArrayList<>();
      for (int i = 0; i < capExprs.size(); i++) {
        String cn = "_c" + i;
        hdr.append("  V ").append(cn).append(" = lzt_caps(_t)[").append(i).append("];\n");
        lv.add(cn);
      }
      for (String lm : lms) { hdr.append("  V ").append(lm).append(" = VNONE; (void)").append(lm).append(";\n"); lv.add(lm); }
      fresh = maxLiveSuffix(lv);
      String hat = x.at != null ? capMap.get("AT") : null;
      Ctx hx = new Ctx(he, x.primed, x.init, hat, lv, -1L, 0L, ++fnScope, false, Map.of(), Map.of(), hs, x.en);
      body = evFnBody(e, hx);
    } finally {
      fresh = svFresh;
    }
    String lztKey = hdr + "\0" + body;
    boolean hasSelf = lztKey.contains("__SELF_");
    String idSym = hasSelf ? null : lztDedup.get(lztKey);
    if (idSym == null) {
      String fn = canonId(usedUnitNames, "lzt_", "lzt:" + lztKey);
      idSym = "LZT_ID_" + fn.substring(4);
      if (!hasSelf) lztDedup.put(lztKey, idSym);
      if (!lztIdSyms.contains(idSym)) {
        lztFns.add(fn);
        lztIdSyms.add(idSym);
      }
      String sig = "V " + fn + "(V _t)";
      String def = "TL_HOT " + sig + " {\n  V *s0 = lzf_s0(_t), *s1 = lzf_s1(_t); (void)s0; (void)s1;\n" + hdr + "  return " + body + ";\n}\n";
      addUnit(new CodeUnit(fn, fn, UnitKind.OP, sig, def));
    }
    if (capExprs.isEmpty()) return "mk_lzt(" + idSym + ", " + flagsExpr + ", s0, s1, NULL, 0u)";
    String ca = nm("_lc");
    return "({ V " + ca + "[" + capExprs.size() + "] = {" + String.join(", ", capExprs) + "}; mk_lzt(" + idSym + ", " + flagsExpr + ", s0, s1, " + ca + ", " + capExprs.size() + "u); })";
  }

  String lztArg(ExprOrOpArgNode g, Ctx x) { return lztArg(g, x, false); }

  boolean safeForLzt(ExprOrOpArgNode n, Ctx x, int depth) {
    if (depth > 16) return false;
    if (safe(n, x)) return true;
    if (n instanceof LabelNode l) return safeForLzt((ExprOrOpArgNode) l.getBody(), x, depth + 1);
    if (n instanceof SubstInNode s) return safeForLzt(s.getBody(), pushSubst(s, x), depth + 1);
    if (!(n instanceof OpApplNode a)) return false;
    SymbolNode op = a.getOperator();
    ExprOrOpArgNode[] g = a.getArgs();
    if (op instanceof OpDeclNode d && g.length == 0 && x.subst != null) {
      Bind sb = lookupSubst(d, x);
      if (sb instanceof BSubst bs) return safeForLzt(bs.e(), x.withSubst(bs.env(), bs.subst()), depth + 1);
      if (sb instanceof BVal || sb instanceof BLoc || sb instanceof BTyped) return true;
    }
    if (op instanceof FormalParamNode fp && g.length == 0) {
      Bind b = x.env.get(fp);
      if (b instanceof BExpr be) return safeForLzt(be.e(), x.withSubst(be.env(), be.subst()), depth + 1);
      return b instanceof BVal || b instanceof BLoc || b instanceof BTyped;
    }
    if (op instanceof OpDefNode d) {
      int oc = BuiltInOPs.getOpCode(d.getName());
      if (oc == OPCODE_nop) return safeForLzt(g[0], x, depth + 1);
      if (oc == OPCODE_tup || oc == OPCODE_se) {
        for (ExprOrOpArgNode e : g) if (!safeForLzt(e, x, depth + 1)) return false;
        return true;
      }
      if (oc == OPCODE_rc) {
        for (ExprOrOpArgNode p : g) if (!safeForLzt(((OpApplNode) p).getArgs()[1], x, depth + 1)) return false;
        return true;
      }
      if (oc == 0 && g.length == 0 && d.getKind() == UserDefinedOpKind && !isStd(d) && x.env.get(d) == null) {
        OpDefNode dd = resolveOpDef(d);
        if (dd.getBody() != null && !dd.getInRecursive()) return safeForLzt(dd.getBody(), x, depth + 1);
      }
    }
    return false;
  }

  String lztArg(ExprOrOpArgNode g, Ctx x, boolean strictArg) {
    if (g instanceof OpApplNode a && a.getArgs().length == 0) {
      Bind b = x.env.get(a.getOperator());
      if (b instanceof BLzt z) return z.v();
      if (b instanceof BLet l && l.lzt() != null) return l.lzt();
      if (b instanceof BThunk && (strictArg || safeForLzt(g, x, 0)) && !klSensitiveInCtx(g, x, new HashSet<>(), 0)) return ev(g, x);
      if (b instanceof BLet l && l.lzt() == null && l.memo() != null) {
        if ((strictArg || safeForLzt(g, x, 0)) && !klSensitiveInCtx(g, x, new HashSet<>(), 0)) return ev(g, x);
        return "(" + l.memo() + " != VNONE ? " + l.memo() + " : " + lztExpr(g, x, lztFlagsExpr(g, x, null)) + ")";
      }
    }
    if ((safeForLzt(g, x, 0) || strictArg) && !klSensitiveInCtx(g, x, new HashSet<>(), 0)) return ev(g, x);
    return lztExpr(g, x, lztFlagsExpr(g, x, null));
  }

  String emitFcnBuild(OpApplNode n, String[] domExprs, Ctx x) {
    FormalParamNode[][] ps = n.getBdedQuantSymbolLists();
    boolean[] tup = n.isBdedQuantATuple();
    ExprOrOpArgNode body = n.getArgs()[0];
    int total = 0;
    for (int i = 0; i < ps.length; i++) total += tup[i] ? 1 : ps[i].length;
    StringBuilder o = new StringBuilder("({ size_t _mk = tmp_mark(); size_t _cap = 1; ");
    String[] sb = new String[total];
    for (int ci = 0; ci < total; ci++) {
      sb[ci] = nm("_sb");
      o.append("V ").append(sb[ci]).append(" = set_force(").append(domExprs[ci]).append("); _cap *= VN(").append(sb[ci]).append("); ");
    }
    String kb = nm("_k"), vb = nm("_v"), w = nm("_w");
    o.append("V *").append(kb).append(" = tmp_alloc(_cap + 1), *").append(vb).append(" = tmp_alloc(_cap + 1); size_t ").append(w).append(" = 0; ");
    FormalParamNode[][] compPs = new FormalParamNode[total][];
    boolean[] compTup = new boolean[total];
    int ci = 0;
    for (int i = 0; i < ps.length; i++) {
      if (tup[i]) { compPs[ci] = ps[i]; compTup[ci] = true; ci++; }
      else for (int j = 0; j < ps[i].length; j++) { compPs[ci] = new FormalParamNode[] {ps[i][j]}; compTup[ci] = false; ci++; }
    }
    String[] evars = new String[total];
    Ctx cx = x;
    int[] order = new int[total];
    for (int k = 0; k < total; k++) order[k] = total - 1 - k;
    for (int k = 0; k < total; k++) {
      int idx = order[k];
      String iv = nm("_i"), ev = nm("_x");
      evars[idx] = ev;
      o.append("for (uint32_t ").append(iv).append(" = 0; ").append(iv).append(" < VN(").append(sb[idx]).append("); ").append(iv).append("++) { V ").append(ev).append(" = VD(").append(sb[idx]).append(")[").append(iv).append("]; ");
      if (compTup[idx]) {
        FormalParamNode[] t = compPs[idx];
        o.append("if (VLAZYF(").append(ev).append(")) ").append(ev).append(" = fcn_force(").append(ev).append("); ");
        o.append("if (VK(").append(ev).append(") != K_FCN || !(VSEQ(").append(ev).append(") || VN(").append(ev).append(") == 0) || VN(").append(ev).append(") != ").append(t.length).append(") tl_fail(75, \"arg mismatch\"); ");
        cx = cx.live(ev);
        for (int ti = 0; ti < t.length; ti++) {
          String tv = nm("_t");
          o.append("V ").append(tv).append(" = VD(").append(ev).append(")[").append(t.length + ti).append("]; ");
          cx = cx.bindVal(t[ti], tv);
        }
      } else {
        cx = cx.bindVal(compPs[idx][0], ev);
      }
    }
    String rm = nm("_rm");
    o.append("uint64_t ").append(rm).append(" = TL_MARK(); ");
    if (total == 1) {
      o.append(kb).append("[").append(w).append("] = ").append(evars[0]).append("; ");
    } else {
      o.append("{ V _kt[").append(total).append("]; ");
      for (int k = 0; k < total; k++) o.append("_kt[").append(k).append("] = ").append(evars[k]).append("; ");
      o.append(kb).append("[").append(w).append("] = mk_seq(_kt, ").append(total).append("); } ");
    }
    o.append(vb).append("[").append(w).append("++] = ").append(ev(body, cx)).append("; ");
    o.append(rel(rm, cx.live, kb + "[" + w + " - 1]", vb + "[" + w + " - 1]"));
    for (int k = 0; k < total; k++) o.append("} ");
    o.append("V _fr = mk_fcn(").append(kb).append(", ").append(vb).append(", ").append(w).append("); tmp_release(_mk); _fr; })");
    return o.toString();
  }

  String lzfCtor(OpApplNode n, Ctx x) {
    FormalParamNode[][] ps = n.getBdedQuantSymbolLists();
    ExprNode[] bs = n.getBdedQuantBounds();
    boolean[] tup = n.isBdedQuantATuple();
    int total = 0;
    for (int i = 0; i < ps.length; i++) total += tup[i] ? 1 : ps[i].length;
    StringBuilder o = new StringBuilder("({ ");
    String[] dbs = new String[bs.length];
    StringBuilder red = new StringBuilder();
    for (int i = 0; i < bs.length; i++) {
      dbs[i] = nm("_db");
      o.append("V ").append(dbs[i]).append(" = ").append(ev(bs[i], x)).append("; ");
      if (i > 0) red.append(" && ");
      red.append("(VK(").append(dbs[i]).append(") == K_SET || (VK(").append(dbs[i]).append(") == K_LAZY && VSUB(").append(dbs[i]).append(") == L_INTV))");
    }
    String[] domExprs = new String[total];
    int ci = 0;
    for (int i = 0; i < ps.length; i++) {
      int reps = tup[i] ? 1 : ps[i].length;
      for (int k = 0; k < reps; k++) domExprs[ci++] = dbs[i];
    }
    Set<SymbolNode> fbound = new HashSet<>();
    for (FormalParamNode[] grp : ps) for (FormalParamNode fp : grp) fbound.add(fp);
    LinkedHashMap<Object, String> capMap = new LinkedHashMap<>();
    List<String> capExprs = new ArrayList<>();
    collectLzCaps(n.getArgs()[0], x, fbound, capMap, capExprs, Collections.newSetFromMap(new IdentityHashMap<>()));
    boolean lzfPure = !NOFAST && !x.primed && x.en == null && !x.init && x.subst == null &&
        (x.env == null || (x.env.m.isEmpty() && x.env.up == null)) &&
        levelOfNode(n) <= 1 && pure(n.getArgs()[0], new HashSet<>(), SIDE_EFFECTS) &&
        readVars(n.getArgs()[0], new HashSet<>(), new HashSet<>()) && !mayReturnLazy(n.getArgs()[0]);
    int svFresh = fresh;
    fresh = 0;
    StringBuilder hdr = new StringBuilder();
    StringBuilder abBody = new StringBuilder();
    String fbody;
    try {
      IdentityHashMap<Env, Env> rm = new IdentityHashMap<>();
      List<String> lms = new ArrayList<>();
      Env he = remapLzEnv(x.env, capMap, rm, lms);
      Env hs = remapLzEnv(x.subst, capMap, rm, lms);
      List<String> lv = new ArrayList<>();
      for (int i = 0; i < capExprs.size(); i++) {
        String cn = "_c" + i;
        hdr.append("  V ").append(cn).append(" = lzf_caps(_f)[").append(i).append("];\n");
        lv.add(cn);
      }
      for (String lm : lms) { hdr.append("  V ").append(lm).append(" = VNONE; (void)").append(lm).append(";\n"); lv.add(lm); }
      fresh = maxLiveSuffix(lv);
      String hat = x.at != null ? capMap.get("AT") : null;
      Ctx hx = new Ctx(he, x.primed, x.init, hat, lv, -1L, 0L, ++fnScope, false, Map.of(), Map.of(), hs, x.en);
      Ctx[] acx = { hx.live("_arg") };
      if (ps.length == 1 && !tup[0] && ps[0].length == 1) {
        long[] iv = x.subst == null ? constInterval(bs[0], 0) : null;
        if (iv != null) {
          abBody.append("  if (__builtin_expect(VK(_arg) == K_INT, 1)) { int64_t _iv = int_of(_arg); if (_iv < ").append(iv[0]).append("ll || _iv > ").append(iv[1]).append("ll) { if (_sel) return VNONE; tl_fail(75, \"domain\"); } } else if (!set_mem(_dom, _arg)) { if (_sel) return VNONE; tl_fail(75, \"domain\"); }\n");
          acx[0] = acx[0].bindValT(ps[0][0], "_arg", tInt(iv[0], iv[1]));
        } else {
          abBody.append("  if (!set_mem(_dom, _arg)) { if (_sel) return VNONE; tl_fail(75, \"domain\"); }\n");
          acx[0] = acx[0].bindVal(ps[0][0], "_arg");
        }
      } else if (ps.length == 1 && tup[0]) {
        List<long[]> ivs = x.subst == null ? constIntervalProd(bs[0], ps[0].length, 0) : null;
        if (ivs != null) {
          int m = ps[0].length;
          abBody.append("  if (__builtin_expect(VK(_arg) == K_FCN && VSEQ(_arg) && VN(_arg) == ").append(m).append("u && !VLAZYF(_arg), 1)) {\n");
          StringBuilder kc = new StringBuilder(), rc = new StringBuilder();
          for (int k = 0; k < m; k++) {
            abBody.append("    V _tk").append(k).append(" = VD(_arg)[").append(m + k).append("];\n");
            if (k > 0) { kc.append(" && "); rc.append(" || "); }
            kc.append("VK(_tk").append(k).append(") == K_INT");
            rc.append("int_of(_tk").append(k).append(") < ").append(ivs.get(k)[0]).append("ll || int_of(_tk").append(k).append(") > ").append(ivs.get(k)[1]).append("ll");
          }
          abBody.append("    if (__builtin_expect(").append(kc).append(", 1)) { if (").append(rc).append(") { if (_sel) return VNONE; tl_fail(75, \"domain\"); } } else if (!set_mem(_dom, _arg)) { if (_sel) return VNONE; tl_fail(75, \"domain\"); }\n");
          abBody.append("  } else {\n");
          abBody.append("    if (!set_mem(_dom, _arg)) { if (_sel) return VNONE; tl_fail(75, \"domain\"); }\n");
          abBody.append("    if (VLAZYF(_arg)) _arg = fcn_force(_arg);\n");
          abBody.append("    if (VK(_arg) != K_FCN || !(VSEQ(_arg) || VN(_arg) == 0) || VN(_arg) != ").append(m).append(") { if (_sel) return VNONE; tl_fail(75, \"domain\"); }\n");
          abBody.append("  }\n");
          for (int k = 0; k < m; k++) {
            String tv = nm("_t");
            abBody.append("  V ").append(tv).append(" = VD(_arg)[").append(m + k).append("];\n");
            acx[0] = acx[0].bindValT(ps[0][k], tv, tInt(ivs.get(k)[0], ivs.get(k)[1]));
          }
        } else {
          abBody.append("  if (!set_mem(_dom, _arg)) { if (_sel) return VNONE; tl_fail(75, \"domain\"); }\n");
          abBody.append("  if (VLAZYF(_arg)) _arg = fcn_force(_arg);\n");
          abBody.append("  if (VK(_arg) != K_FCN || !(VSEQ(_arg) || VN(_arg) == 0) || VN(_arg) != ").append(ps[0].length).append(") { if (_sel) return VNONE; tl_fail(75, \"domain\"); }\n");
          for (int k = 0; k < ps[0].length; k++) {
            String tv = nm("_t");
            abBody.append("  V ").append(tv).append(" = VD(_arg)[").append(ps[0].length + k).append("];\n");
            acx[0] = acx[0].bindVal(ps[0][k], tv);
          }
        }
      } else {
        abBody.append("  if (VLAZYF(_arg)) _arg = fcn_force(_arg);\n");
        abBody.append("  if (VK(_arg) != K_FCN || !(VSEQ(_arg) || VN(_arg) == 0) || VN(_arg) != ").append(total).append(") { if (_sel) return VNONE; tl_fail(75, \"domain\"); }\n");
        int cci = 0;
        for (int i = 0; i < ps.length; i++) {
          if (tup[i]) {
            String cv = nm("_lc");
            abBody.append("  V ").append(cv).append(" = VD(_arg)[").append(total + cci).append("];\n");
            abBody.append("  if (!set_mem(VD(_dom)[").append(cci).append("], ").append(cv).append(")) { if (_sel) return VNONE; tl_fail(75, \"domain\"); }\n");
            abBody.append("  if (VLAZYF(").append(cv).append(")) ").append(cv).append(" = fcn_force(").append(cv).append(");\n");
            abBody.append("  if (VK(").append(cv).append(") != K_FCN || !(VSEQ(").append(cv).append(") || VN(").append(cv).append(") == 0) || VN(").append(cv).append(") != ").append(ps[i].length).append(") { if (_sel) return VNONE; tl_fail(75, \"domain\"); }\n");
            acx[0] = acx[0].live(cv);
            for (int k = 0; k < ps[i].length; k++) {
              String tv = nm("_t");
              abBody.append("  V ").append(tv).append(" = VD(").append(cv).append(")[").append(ps[i].length + k).append("];\n");
              acx[0] = acx[0].bindVal(ps[i][k], tv);
            }
            cci++;
          } else {
            long[] iv = x.subst == null ? constInterval(bs[i], 0) : null;
            for (FormalParamNode fp : ps[i]) {
              String cv = nm("_lc");
              abBody.append("  V ").append(cv).append(" = VD(_arg)[").append(total + cci).append("];\n");
              if (iv != null) {
                abBody.append("  if (__builtin_expect(VK(").append(cv).append(") == K_INT, 1)) { int64_t _iv = int_of(").append(cv).append("); if (_iv < ").append(iv[0]).append("ll || _iv > ").append(iv[1]).append("ll) { if (_sel) return VNONE; tl_fail(75, \"domain\"); } } else if (!set_mem(VD(_dom)[").append(cci).append("], ").append(cv).append(")) { if (_sel) return VNONE; tl_fail(75, \"domain\"); }\n");
                acx[0] = acx[0].bindValT(fp, cv, tInt(iv[0], iv[1]));
              } else {
                abBody.append("  if (!set_mem(VD(_dom)[").append(cci).append("], ").append(cv).append(")) { if (_sel) return VNONE; tl_fail(75, \"domain\"); }\n");
                acx[0] = acx[0].bindVal(fp, cv);
              }
              cci++;
            }
          }
        }
      }
      abBody.append("  return ").append(evFnBody(n.getArgs()[0], acx[0])).append(";\n}\n");
      String[] fdoms = new String[total];
      if (total == 1) fdoms[0] = "_dom";
      else for (int k = 0; k < total; k++) fdoms[k] = "VD(_dom)[" + k + "]";
      fbody = emitFcnBuild(n, fdoms, hx);
    } finally {
      fresh = svFresh;
    }
    String lzfKey = hdr + "\0" + abBody + "\0" + fbody + "\0" + capExprs.size() + "\0" + lzfPure;
    boolean hasSelf = lzfKey.contains("__SELF_");
    String idSym = hasSelf ? null : lzfDedup.get(lzfKey);
    if (idSym == null) {
      String afn = canonId(usedUnitNames, "lzf_a_", "lzf_a:" + lzfKey);
      String suf = afn.substring(6);
      String ffn = "lzf_f_" + suf;
      usedUnitNames.put(ffn, "lzf_f:" + lzfKey);
      idSym = "LZF_ID_" + suf;
      if (!hasSelf) lzfDedup.put(lzfKey, idSym);
      if (!lzfIdSyms.contains(idSym)) {
        lzfDescs.add("{" + afn + ", " + ffn + ", " + capExprs.size() + "u, " + (lzfPure ? "1u" : "0u") + "}");
        lzfIdSyms.add(idSym);
      }
      String asig = "V " + afn + "(V _f, V _arg, int _sel)";
      String fsig = "V " + ffn + "(V _f)";
      String adef = "TL_HOT " + asig + " {\n  V *s0 = lzf_s0(_f), *s1 = lzf_s1(_f); (void)s0; (void)s1; (void)_sel;\n  V _dom = lzf_dom(_f);\n" + hdr + abBody;
      String fdef = "TL_HOT " + fsig + " {\n  V *s0 = lzf_s0(_f), *s1 = lzf_s1(_f); (void)s0; (void)s1;\n  V _dom = lzf_dom(_f);\n" + hdr + "  return " + fbody + ";\n}\n";
      String bkey = "lzf:" + suf;
      addUnit(new CodeUnit(afn, bkey, UnitKind.OP, asig, adef));
      addUnit(new CodeUnit(ffn, bkey, UnitKind.OP, fsig, fdef));
    }
    String fr = nm("_fr");
    o.append("V ").append(fr).append("; if (!tl_keep_lazy && (").append(red).append(")) { ").append(fr).append(" = ").append(emitFcnBuild(n, domExprs, x)).append("; } else { ");
    String dm = total == 1 ? dbs[0] : nm("_ld");
    if (total > 1) {
      String la = nm("_la");
      o.append("V ").append(la).append("[").append(total).append("] = {").append(String.join(", ", domExprs)).append("}; V ").append(dm).append(" = set_prod(").append(la).append(", ").append(total).append("); ");
    }
    if (capExprs.isEmpty()) {
      o.append(fr).append(" = mk_lzf(").append(idSym).append(", tl_keep_lazy > 0 ? 1 : 0, s0, s1, ").append(dm).append(", NULL, 0u); ");
    } else {
      String ca = nm("_lc");
      o.append("V ").append(ca).append("[").append(capExprs.size()).append("] = {").append(String.join(", ", capExprs)).append("}; ").append(fr).append(" = mk_lzf(").append(idSym).append(", tl_keep_lazy > 0 ? 1 : 0, s0, s1, ").append(dm).append(", ").append(ca).append(", ").append(capExprs.size()).append("u); ");
    }
    return o.append("} ").append(fr).append("; })").toString();
  }

  record InfFcn(OpApplNode fc, Env env, Env subst) {}

  boolean isInfBound(ExprNode b, Env env, Env subst, Set<OpDefNode> seen, int depth) {
    if (b == null || depth > 16) return false;
    if (b instanceof LabelNode l) return isInfBound((ExprNode) unlabel(l), env, subst, seen, depth + 1);
    if (b instanceof SubstInNode s) {
      Env se = new Env(subst);
      for (Subst u : s.getSubsts()) {
        OpDeclNode op = u.getOp();
        ExprOrOpArgNode expr = u.getExpr();
        se.m.put(op, op.getArity() > 0 || expr instanceof OpArgNode ? new BSubstOp(expr, env, subst) : new BSubst(expr, env, subst));
      }
      return isInfBound((ExprNode) s.getBody(), env, se, seen, depth + 1);
    }
    if (b instanceof OpApplNode a) {
      SymbolNode op = a.getOperator();
      ExprOrOpArgNode[] g = a.getArgs();
      if ((op instanceof FormalParamNode || op instanceof OpDefNode) && g.length == 0 && env != null) {
        Bind bd = env.get(op);
        if (bd instanceof BExpr be && be.e() instanceof ExprNode en) return isInfBound(en, be.env(), be.subst(), seen, depth + 1);
        if (bd instanceof BLet bl && bl.def().getBody() != null) return isInfBound(bl.def().getBody(), bl.env(), bl.subst(), seen, depth + 1);
      }
      if (op instanceof OpDeclNode cd && g.length == 0) {
        if (subst != null) {
          Bind sb = subst.get(cd);
          if (sb instanceof BSubst bs && bs.e() instanceof ExprNode en) return isInfBound(en, bs.env(), bs.subst(), seen, depth + 1);
          if (sb != null) return false;
        }
        if (cd.getKind() == ConstantDeclKind) {
          Object o = tool.lookup(cd, Context.Empty, false);
          if (o instanceof tlc2.value.impl.Value v) return !isFinVal(v);
          if (o instanceof OpDefNode od && od.getArity() == 0 && od.getBody() != null && seen.add(od))
            return isInfBound(od.getBody(), null, null, seen, depth + 1);
        }
      }
      if (op instanceof OpDefNode d) {
        int oc = BuiltInOPs.getOpCode(d.getName());
        switch (oc) {
        case OPCODE_nop: case OPCODE_subset: return g[0] instanceof ExprNode e && isInfBound(e, env, subst, seen, depth + 1);
        case OPCODE_cp:
          for (ExprOrOpArgNode y : g) if (y instanceof ExprNode e && isInfBound(e, env, subst, seen, depth + 1)) return true;
          return false;
        case OPCODE_sof: case OPCODE_cup:
          return (g[0] instanceof ExprNode e0 && isInfBound(e0, env, subst, seen, depth + 1))
              || (g[1] instanceof ExprNode e1 && isInfBound(e1, env, subst, seen, depth + 1));
        case OPCODE_setdiff: return g[0] instanceof ExprNode e && isInfBound(e, env, subst, seen, depth + 1);
        case OPCODE_cap:
          return (g[0] instanceof ExprNode e0 && isInfBound(e0, env, subst, seen, depth + 1))
              && (g[1] instanceof ExprNode e1 && isInfBound(e1, env, subst, seen, depth + 1));
        case OPCODE_sso:
          return a.getBdedQuantBounds() != null && a.getBdedQuantBounds().length > 0 && isInfBound(a.getBdedQuantBounds()[0], env, subst, seen, depth + 1);
        case OPCODE_sor:
          for (ExprOrOpArgNode p : g) if (p instanceof OpApplNode pa && pa.getArgs()[1] instanceof ExprNode e && isInfBound(e, env, subst, seen, depth + 1)) return true;
          return false;
        case OPCODE_domain: return resolveInfFcn(g[0], env, subst, depth + 1, true) != null;
        case 0:
          if (d.getKind() == BuiltInKind) return d.getName().toString().equals("STRING");
          if (isStd(d)) { String sn = d.getName().toString(); return sn.equals("Nat") || sn.equals("Int") || sn.equals("Seq"); }
          if (g.length == 0 && d.getKind() == UserDefinedOpKind) {
            Object o = tool.lookup(d, Context.Empty, false);
            if (o instanceof tlc2.value.impl.Value v) return !isFinVal(v);
            OpDefNode dd = o instanceof OpDefNode od ? od : cfgOverrideOp(d);
            if (dd == null) dd = d;
            if (dd.getBody() != null && !dd.getInRecursive() && seen.add(dd)) return isInfBound(dd.getBody(), null, dd == d ? subst : null, seen, depth + 1);
          }
          break;
        default:
        }
      }
    }
    if (subst == null && levelOfNode(b) == 0 && stateFree(b, new HashSet<>()) && pure(b, new HashSet<>())) {
      tlc2.value.impl.Value v = constEval(b);
      if (v != null) return !isFinVal(v);
    }
    return false;
  }

  boolean hasInfBound(OpApplNode fc, Env env, Env subst) {
    for (ExprNode bd : fc.getBdedQuantBounds()) if (isInfBound(bd, env, subst, new HashSet<>(), 0)) return true;
    return false;
  }

  InfFcn resolveInfFcn(SemanticNode n, Env env, Env subst, int depth) {
    return resolveInfFcn(n, env, subst, depth, false);
  }

  InfFcn resolveInfFcn(SemanticNode n, Env env, Env subst, int depth, boolean allowExc) {
    if (n == null || depth > 12) return null;
    if (n instanceof LabelNode l) return resolveInfFcn(l.getBody(), env, subst, depth + 1, allowExc);
    if (n instanceof SubstInNode s) {
      Env se = new Env(subst);
      for (Subst u : s.getSubsts()) {
        OpDeclNode op = u.getOp();
        ExprOrOpArgNode expr = u.getExpr();
        se.m.put(op, op.getArity() > 0 || expr instanceof OpArgNode ? new BSubstOp(expr, env, subst) : new BSubst(expr, env, subst));
      }
      return resolveInfFcn(s.getBody(), env, se, depth + 1, allowExc);
    }
    if (!(n instanceof OpApplNode a)) return null;
    SymbolNode op = a.getOperator();
    ExprOrOpArgNode[] g = a.getArgs();
    if (op instanceof FormalParamNode fp && g.length == 0 && env != null) {
      Bind b = env.get(fp);
      return b instanceof BExpr be ? resolveInfFcn(be.e(), be.env(), be.subst(), depth + 1, allowExc) : null;
    }
    if (op instanceof OpDeclNode cd && g.length == 0) {
      if (subst != null) {
        Bind sb = subst.get(cd);
        if (sb instanceof BSubst bs) return resolveInfFcn(bs.e(), bs.env(), bs.subst(), depth + 1, allowExc);
      }
      if (cd.getKind() == ConstantDeclKind) {
        Object o = tool.lookup(cd, Context.Empty, false);
        if (o instanceof OpDefNode od && od.getArity() == 0 && od.getBody() != null)
          return resolveInfFcn(od.getBody(), new Env(null), null, depth + 1, allowExc);
      }
      return null;
    }
    if (!(op instanceof OpDefNode d)) return null;
    int oc = BuiltInOPs.getOpCode(d.getName());
    if (oc == OPCODE_nop) return resolveInfFcn(g[0], env, subst, depth + 1, allowExc);
    if (oc == OPCODE_fc || oc == OPCODE_nrfs) return hasInfBound(a, env, subst) ? new InfFcn(a, env, subst) : null;
    if (oc == OPCODE_exc) return allowExc ? resolveInfFcn(g[0], env, subst, depth + 1, true) : null;
    if (oc == 0 && g.length == 0 && d.getKind() == UserDefinedOpKind && !isStd(d)) {
      Bind b = env != null ? env.get(d) : null;
      if (b instanceof BLet bl && bl.def().getBody() != null) return resolveInfFcn(bl.def().getBody(), bl.env(), bl.subst(), depth + 1, allowExc);
      if (b instanceof BExpr be) return resolveInfFcn(be.e(), be.env(), be.subst(), depth + 1, allowExc);
      if (b != null) return null;
      Object o = tool.lookup(d, Context.Empty, false);
      OpDefNode dd = o instanceof OpDefNode od ? od : cfgOverrideOp(d);
      if (dd == null) dd = d;
      if (dd.getBody() != null && !dd.getInRecursive() && rfsBody(dd) == null)
        return resolveInfFcn(dd.getBody(), new Env(null), subst, depth + 1, allowExc);
    }
    return null;
  }

  String infFcnDomBase(InfFcn f, Ctx x) {
    FormalParamNode[][] ps = f.fc().getBdedQuantSymbolLists();
    ExprNode[] bs = f.fc().getBdedQuantBounds();
    boolean[] tup = f.fc().isBdedQuantATuple();
    Ctx fx = x.withSubst(f.env(), f.subst());
    int total = 0;
    for (int i = 0; i < ps.length; i++) total += tup[i] ? 1 : ps[i].length;
    if (total == 1) return ev(bs[0], fx);
    StringBuilder o = new StringBuilder("({ ");
    String[] dbs = new String[bs.length];
    for (int i = 0; i < bs.length; i++) {
      dbs[i] = nm("_db");
      o.append("V ").append(dbs[i]).append(" = ").append(ev(bs[i], fx)).append("; ");
    }
    String arr = nm("_la");
    o.append("V ").append(arr).append("[").append(total).append("] = {");
    int ci = 0;
    for (int i = 0; i < ps.length; i++) {
      int reps = tup[i] ? 1 : ps[i].length;
      for (int k = 0; k < reps; k++) { if (ci++ > 0) o.append(", "); o.append(dbs[i]); }
    }
    return o.append("}; set_prod(").append(arr).append(", ").append(total).append("); })").toString();
  }

  String infFcnDom(InfFcn f, Ctx x) { return infFcnDomBase(f, x); }

  String infFcnApply(InfFcn f, ExprOrOpArgNode ae, Ctx x) {
    OpApplNode fc = f.fc();
    String d = nm("_ld"), a = nm("_la");
    StringBuilder o = new StringBuilder("({ V " + d + " = " + infFcnDomBase(f, x) + "; ");
    o.append("V ").append(a).append(" = ").append(ev(ae, x)).append("; ");
    Ctx[] cx = { x.withSubst(f.env(), f.subst()).live(d, a) };
    bindInfParams(o, fc.getBdedQuantSymbolLists(), fc.isBdedQuantATuple(), d, a, cx);
    return o.append(ev(fc.getArgs()[0], cx[0])).append("; })").toString();
  }

  <T extends Bind> T resolveBind(SemanticNode s, Env env, Class<T> k, int depth) {
    if (depth > 8 || s == null) return null;
    if (s instanceof LabelNode l) return resolveBind(l.getBody(), env, k, depth + 1);
    if (!(s instanceof OpApplNode a)) return null;
    SymbolNode op = a.getOperator();
    if (op instanceof OpDefNode d && BuiltInOPs.getOpCode(d.getName()) == OPCODE_nop) return resolveBind(a.getArgs()[0], env, k, depth + 1);
    if (a.getArgs().length == 0) {
      Bind b = env.get(op);
      if (k.isInstance(b)) return k.cast(b);
      if (b instanceof BExpr be) return resolveBind(be.e(), be.env(), k, depth + 1);
    }
    return null;
  }

  String fcnParamsDom(FcnParams params, SemanticNode where) {
    List<tlc2.value.impl.Value> ds = new ArrayList<>();
    for (int i = 0; i < params.domains.length; i++) {
      int reps = params.isTuples[i] ? 1 : params.formals[i].length;
      for (int k = 0; k < reps; k++) ds.add(params.domains[i]);
    }
    if (ds.size() == 1) return constValOf(ds.get(0), where);
    StringBuilder b = new StringBuilder("({ V _e[" + ds.size() + "]; ");
    for (int i = 0; i < ds.size(); i++) b.append("_e[").append(i).append("] = ").append(constValOf(ds.get(i), where)).append("; ");
    return b.append("set_prod(_e, ").append(ds.size()).append("); })").toString();
  }

  void bindTuplePattern(StringBuilder o, FormalParamNode[] t, String e, String msg, Ctx[] cx) {
    if (specHasLazyFcn) o.append("if (VLAZYF(").append(e).append(")) ").append(e).append(" = fcn_force(").append(e).append("); ");
    o.append("if (VK(").append(e).append(") != K_FCN || !(VSEQ(").append(e).append(") || VN(").append(e).append(") == 0) || VN(").append(e).append(") != ").append(t.length).append(") tl_fail(75, \"").append(msg).append("\"); ");
    Ctx c = cx[0].live(e);
    for (int k = 0; k < t.length; k++) {
      String tv = nm("_t");
      o.append("V ").append(tv).append(" = VD(").append(e).append(")[").append(t.length + k).append("]; ");
      c = c.bindVal(t[k], tv);
    }
    cx[0] = c;
  }

  void bindInfParams(StringBuilder o, FormalParamNode[][] ps, boolean[] tup, String d, String a, Ctx[] cx) {
    if (ps.length == 1 && !tup[0] && ps[0].length == 1) {
      o.append("if (!set_mem(").append(d).append(", ").append(a).append(")) tl_fail(75, \"domain\"); ");
      cx[0] = cx[0].bindVal(ps[0][0], a);
    } else if (ps.length == 1 && tup[0]) {
      o.append("if (!set_mem(").append(d).append(", ").append(a).append(")) tl_fail(75, \"domain\"); ");
      bindTuplePattern(o, ps[0], a, "domain", cx);
    } else {
      int total = 0;
      for (int i = 0; i < ps.length; i++) total += tup[i] ? 1 : ps[i].length;
      if (specHasLazyFcn) o.append("if (VLAZYF(").append(a).append(")) ").append(a).append(" = fcn_force(").append(a).append("); ");
      o.append("if (VK(").append(a).append(") != K_FCN || !(VSEQ(").append(a).append(") || VN(").append(a).append(") == 0) || VN(").append(a).append(") != ").append(total).append("u) tl_fail(75, \"domain\"); ");
      int ci = 0;
      for (int i = 0; i < ps.length; i++) {
        if (tup[i]) {
          String cv = nm("_lc");
          o.append("V ").append(cv).append(" = VD(").append(a).append(")[").append(total + ci).append("]; ");
          o.append("if (!set_mem(VD(").append(d).append(")[").append(ci).append("], ").append(cv).append(")) tl_fail(75, \"domain\"); ");
          ci++;
          bindTuplePattern(o, ps[i], cv, "domain", cx);
        } else {
          for (FormalParamNode fp : ps[i]) {
            String cv = nm("_lc");
            o.append("V ").append(cv).append(" = VD(").append(a).append(")[").append(total + ci).append("]; ");
            o.append("if (!set_mem(VD(").append(d).append(")[").append(ci).append("], ").append(cv).append(")) tl_fail(75, \"domain\"); ");
            ci++;
            cx[0] = cx[0].bindVal(fp, cv);
          }
        }
      }
    }
  }

  String bfcnLambdaApply(ExprOrOpArgNode fe, ExprOrOpArgNode ae, Ctx x) {
    BFcnLambda bfl = resolveBind(fe, x.env, BFcnLambda.class, 0);
    if (bfl == null) return null;
    FcnLambdaValue flv = bfl.flv();
    if (flv.excepts != null && flv.excepts.length > 0) throw refuse("lazy infinite FcnLambdaValue with EXCEPT", fe);
    FcnParams params = flv.params;
    String d = nm("_ld"), a = nm("_la");
    StringBuilder o = new StringBuilder("({ V " + d + " = " + fcnParamsDom(params, fe) + "; V " + a + " = " + ev(ae, x) + "; ");
    Ctx[] cx = { x.withSubst(bfl.env(), bfl.subst()).live(a) };
    bindInfParams(o, params.formals, params.isTuples, d, a, cx);
    o.append(ev(flv.body, cx[0])).append("; })");
    return o.toString();
  }

  Object[] litSet(ExprOrOpArgNode s, Env env, int depth) {
    if (depth > 4) return null;
    if (s instanceof LetInNode l) {
      Env e = env;
      for (OpDefNode d : l.getLets()) {
        if (d.getArity() != 0 || d.getBody() == null || d.getInRecursive()) return null;
        e = e.with(d, new BExpr(d.getBody(), e, null));
      }
      return litSet(l.getBody(), e, depth + 1);
    }
    if (!(s instanceof OpApplNode a)) return null;
    SymbolNode op = a.getOperator();
    if ((op instanceof FormalParamNode || op instanceof OpDefNode) && a.getArgs().length == 0 && env.get(op) instanceof BExpr be)
      return litSet(be.e(), be.env(), depth + 1);
    if (!(op instanceof OpDefNode d)) return null;
    int oc = BuiltInOPs.getOpCode(d.getName());
    if (oc == OPCODE_nop) return litSet(a.getArgs()[0], env, depth + 1);
    if (oc == 0 && a.getArgs().length == 0 && d.getKind() == UserDefinedOpKind) {
      if (env.get(d) instanceof BLet bl) return d.getArity() == 0 && bl.env() != null ? litSet(d.getBody(), bl.env(), depth + 1) : null;
      if (env.get(d) != null || !(tool.lookup(d, Context.Empty, false) instanceof OpDefNode dd) || dd.getArity() != 0 || dd.getBody() == null) return null;
      return litSet(dd.getBody(), new Env(null), depth + 1);
    }
    return oc == OPCODE_se && a.getArgs().length > 0 ? new Object[] {a, env} : null;
  }

  String constKind(ExprOrOpArgNode[] g) {
    String k = null;
    for (ExprOrOpArgNode e : g) {
      String ek = null;
      if (e instanceof StringNode) ek = "K_STR";
      else if (e instanceof NumeralNode nn && nn.bigVal() == null) ek = "K_INT";
      else if (e instanceof OpApplNode ea && ea.getArgs().length == 0) {
        if (ea.getOperator() instanceof OpDefNode ed && ed.getKind() == BuiltInKind && (ed.getName().toString().equals("TRUE") || ed.getName().toString().equals("FALSE"))) ek = "K_BOOL";
        else if (ea.getOperator() instanceof OpDeclNode cd && cd.getKind() == ConstantDeclKind) {
          Object o = tool.lookup(cd, Context.Empty, false);
          if (o instanceof ModelValue) ek = "K_MV";
          else if (o instanceof StringValue) ek = "K_STR";
        }
      }
      if (ek == null || (k != null && !k.equals(ek))) return null;
      k = ek;
    }
    return k;
  }

  boolean frRepr(ExprOrOpArgNode e, Env env, int depth) {
    if (depth > 8) return false;
    if (e instanceof LetInNode l) {
      Env le = env;
      for (OpDefNode d : l.getLets()) {
        if (d.getArity() != 0 || d.getBody() == null || d.getInRecursive()) return false;
        le = le.with(d, new BExpr(d.getBody(), le, null));
      }
      return frRepr(l.getBody(), le, depth + 1);
    }
    if (!(e instanceof OpApplNode a)) return false;
    SymbolNode op = a.getOperator();
    if ((op instanceof FormalParamNode || op instanceof OpDefNode) && a.getArgs().length == 0 && env.get(op) instanceof BExpr be)
      return frRepr(be.e(), be.env(), depth + 1);
    if (!(op instanceof OpDefNode d)) return false;
    int oc = BuiltInOPs.getOpCode(d.getName());
    if (oc == OPCODE_nop) return frRepr(a.getArgs()[0], env, depth + 1);
    if (oc == OPCODE_fc || oc == OPCODE_nrfs) return true;
    if (oc == OPCODE_exc) return frRepr(a.getArgs()[0], env, depth + 1);
    if (oc == 0 && isStd(d)) return d.getName().toString().equals(":>") || d.getName().toString().equals("@@");
    if (oc == 0 && a.getArgs().length == 0 && d.getKind() == UserDefinedOpKind) {
      if (env.get(d) instanceof BLet bl) return d.getArity() == 0 && bl.env() != null && frRepr(d.getBody(), bl.env(), depth + 1);
      if (env.get(d) != null || !(tool.lookup(d, Context.Empty, false) instanceof OpDefNode dd) || dd.getArity() != 0 || dd.getBody() == null || dd.getInRecursive()) return false;
      return frRepr(dd.getBody(), new Env(null), depth + 1);
    }
    return false;
  }

  boolean mergeRepr(ExprOrOpArgNode e, Env env, int depth) {
    if (depth > 8 || !(e instanceof OpApplNode a)) return false;
    SymbolNode op = a.getOperator();
    if ((op instanceof FormalParamNode || op instanceof OpDefNode) && a.getArgs().length == 0 && env.get(op) instanceof BExpr be)
      return mergeRepr(be.e(), be.env(), depth + 1);
    if (!(op instanceof OpDefNode d)) return false;
    int oc = BuiltInOPs.getOpCode(d.getName());
    if (oc == OPCODE_nop || oc == OPCODE_exc) return mergeRepr(a.getArgs()[0], env, depth + 1);
    if (oc == 0 && isStd(d)) return d.getName().toString().equals(":>") || d.getName().toString().equals("@@");
    if (oc == 0 && a.getArgs().length == 0 && d.getKind() == UserDefinedOpKind && env.get(d) instanceof BLet bl)
      return d.getArity() == 0 && bl.env() != null && mergeRepr(d.getBody(), bl.env(), depth + 1);
    return false;
  }

  String veqOf(ExprOrOpArgNode a, ExprOrOpArgNode b, Ctx x) {
    String fn = frRepr(a, x.env, 0) ? "veq_fr" : "veq";
    if (seqDom(a, b, x)) return seqVV(fn, a, b, x);
    return fn + "(" + ev(a, x) + ", " + ev(b, x) + ")";
  }

  String memIn(ExprOrOpArgNode e, ExprOrOpArgNode s, Ctx x) {
    BSetPred bsp = resolveBind(s, x.env, BSetPred.class, 0);
    if (bsp != null) {
      SetPredValue spv = bsp.spv();
      String se = nm("_se"), sd = nm("_sd"), ok = nm("_ok");
      StringBuilder o = new StringBuilder("({ V " + se + " = " + ev(e, x) + "; V " + sd + " = " + constValOf(spv.inVal, s) + "; int " + ok + " = set_mem(" + sd + ", " + se + "); if (" + ok + ") { ");
      Ctx[] cx = { x.withSubst(bsp.env(), bsp.subst()) };
      if (spv.vars instanceof FormalParamNode fp) cx[0] = cx[0].bindVal(fp, se);
      else if (spv.vars instanceof FormalParamNode[] fps) { cx[0] = cx[0].live(se); bindTuplePattern(o, fps, se, "arg mismatch", cx); }
      else throw refuse("SetPredValue bound variable kind", s);
      o.append(ok).append(" = ").append(bo(spv.pred, cx[0])).append("; } ").append(ok).append("; })");
      return o.toString();
    }
    if (s instanceof OpApplNode sa && sa.getOperator() instanceof OpDefNode sd && BuiltInOPs.getOpCode(sd.getName()) == OPCODE_sso) {
      FormalParamNode[][] ps = sa.getBdedQuantSymbolLists();
      ExprNode[] bs = sa.getBdedQuantBounds();
      boolean[] tup = sa.isBdedQuantATuple();
      if (ps.length == 1 && (tup[0] || ps[0].length == 1)) {
        String se = nm("_se"), sdm = nm("_sd"), ok = nm("_ok");
        StringBuilder o = new StringBuilder("({ V " + se + " = " + ev(e, x) + "; V " + sdm + " = " + ev(bs[0], x.live(se)) + "; int " + ok + " = set_mem(" + sdm + ", " + se + "); if (" + ok + ") { ");
        Ctx[] cx = { x };
        if (tup[0]) { cx[0] = cx[0].live(se); bindTuplePattern(o, ps[0], se, "arg mismatch", cx); }
        else cx[0] = cx[0].bindVal(ps[0][0], se);
        o.append(ok).append(" = ").append(bo(sa.getArgs()[0], cx[0])).append("; } ").append(ok).append("; })");
        return o.toString();
      }
    }
    if (seqDom(e, s, x)) {
      String o1 = nm("_o"), o2 = nm("_o");
      return "({ V " + o1 + " = " + ev(e, x) + "; V " + o2 + " = " + ev(s, x) + "; set_mem(" + o2 + ", " + o1 + "); })";
    }
    if (s instanceof OpApplNode sa && sa.getArgs().length == 0 && sa.getOperator() instanceof OpDefNode sd && sd.getKind() == BuiltInKind && sd.getName().toString().equals("BOOLEAN"))
      return "set_mem_n(VBOOL_SET, " + ev(e, x) + ")";
    ExprOrOpArgNode sv = s instanceof OpApplNode sp && sp.getOperator() instanceof OpDefNode pd && BuiltInOPs.getOpCode(pd.getName()) == OPCODE_prime ? sp.getArgs()[0] : s;
    if (sv instanceof OpApplNode so && so.getArgs().length == 0 && so.getOperator() instanceof OpDeclNode vd && vd.getKind() == VariableDeclKind) {
      String v = nm("_mx");
      return "({ V " + v + " = " + ev(e, x) + "; set_mem_v(" + ev(s, x) + ", " + v + "); })";
    }
    Object[] ls = litSet(s, x.env, 0);
    if (ls != null) {
      ExprOrOpArgNode[] g = ((OpApplNode) ls[0]).getArgs();
      Env le = (Env) ls[1];
      String v = nm("_mx"), arr = nm("_me"), i = nm("_mi"), r = nm("_mr");
      StringBuilder fr = new StringBuilder();
      for (int j = 0; j < g.length; j++) if (frRepr(g[j], le, 0)) fr.append(fr.length() == 0 ? "" : " || ").append(i).append(" == ").append(j);
      String eq = fr.length() == 0 ? "veq(" : "(" + fr + " ? veq_fr : veq)(";
      String scan = "({ V " + arr + "[" + g.length + "]; " + list(g, x.env(le), arr) + "int " + r + " = 0; for (int " + i + " = 0; " + i + " < " + g.length
          + "; " + i + "++) if (" + eq + arr + "[" + i + "], " + v + ")) { " + r + " = 1; break; } " + r + "; })";
      String ck = fr.length() == 0 && x.subst == null ? constKind(g) : null;
      if (ck != null) return "({ V " + v + " = " + ev(e, x) + "; (" + v + " >> VKSHIFT) == " + ck + " ? set_mem(" + ev(s, x) + ", " + v + ") : " + scan + "; })";
      return "({ V " + v + " = " + ev(e, x) + "; " + scan + "; })";
    }
    int k = enumKind(s, x.env, 0);
    if (k == 1) return "set_mem_u(" + ev(s, x) + ", " + ev(e, x) + ")";
    if (k == 2 && s instanceof OpApplNode a && a.getOperator() instanceof OpDefNode d && BuiltInOPs.getOpCode(d.getName()) == OPCODE_cup) {
      ExprOrOpArgNode[] g = a.getArgs();
      return "set_mem_cup(" + ev(g[0], x) + ", " + ev(g[1], x) + ", " + ev(e, x) + ", " + (enumKind(g[0], x.env, 0) > 0 ? 1 : 0) + ", " + (enumKind(g[1], x.env, 0) > 0 ? 1 : 0) + ")";
    }
    return "set_mem(" + ev(s, x) + ", " + ev(e, x) + ")";
  }

  String smallAtomIn(ExprOrOpArgNode e, ExprOrOpArgNode s, Ctx x) {
    List<String> atoms = NOFAST || x.subst != null || hasTypedMv() ? null : smallAtomElems(s, x.env, 0);
    if (atoms == null) return null;
    Set<String> ks = new HashSet<>();
    for (String t : atoms) if (!t.startsWith("M")) ks.add(t.startsWith("S") ? "K_STR" : "K_BOOL");
    if (ks.size() > 1) return null;
    if (ks.isEmpty() && atoms.size() == 1) return "(" + ev(e, x) + " == " + atoms.get(0) + ")";
    String v = nm("_mi");
    StringBuilder b = new StringBuilder("({ V " + v + " = " + ev(e, x) + "; ");
    for (String k : ks) b.append("(").append(v).append(" >> VKSHIFT) != ").append(k).append(" && (").append(v).append(" >> VKSHIFT) != K_MV ? set_mem_u(").append(ev(s, x)).append(", ").append(v).append(") : ");
    b.append("(");
    for (int i = 0; i < atoms.size(); i++) {
      if (i > 0) b.append(" || ");
      b.append(v).append(" == ").append(atoms.get(i));
    }
    return b.append("); })").toString();
  }

  FilterSpec unwrapFilter(ExprOrOpArgNode e, Ctx x) {
    if (NOFAST || (specHasLazyFcn && (klSensitiveInCtx(e, x, new HashSet<>(), 0) || mayBeLazyInCtx(e, x, new HashSet<>(), 0))) || x.subst != null || inlining >= 4 || !(e instanceof OpApplNode a)) return null;
    SymbolNode op = a.getOperator();
    if (!(op instanceof OpDefNode d)) return null;
    int oc = BuiltInOPs.getOpCode(d.getName());
    if (oc == OPCODE_nop) return unwrapFilter(a.getArgs()[0], x);
    if (oc == OPCODE_sso) {
      FormalParamNode[][] ps = a.getBdedQuantSymbolLists();
      ExprNode[] bs = a.getBdedQuantBounds();
      boolean[] tup = a.isBdedQuantATuple();
      if (ps.length == 1 && !tup[0] && ps[0].length == 1 && !(specHasLazyFcn && mayBeLazyInCtx(bs[0], x, new HashSet<>(), 0)))
        return new FilterSpec("", ps[0][0], bs[0], a.getArgs()[0], x);
      return null;
    }
    if (oc != 0 || d.getKind() != UserDefinedOpKind || isStd(d) || x.env.get(d) != null) return null;
    Object look = tool.lookup(d, Context.Empty, false);
    OpDefNode dd = look instanceof OpDefNode od ? od : d;
    if (dd.getKind() != UserDefinedOpKind || dd.getInRecursive() || dd.getBody() == null) return null;
    if (!(dd.getBody() instanceof OpApplNode ba) || !(ba.getOperator() instanceof OpDefNode bd)
        || BuiltInOPs.getOpCode(bd.getName()) != OPCODE_sso) return null;
    FormalParamNode[][] sps = ba.getBdedQuantSymbolLists();
    ExprNode[] sbs = ba.getBdedQuantBounds();
    boolean[] stup = ba.isBdedQuantATuple();
    if (sps.length != 1 || stup[0] || sps[0].length != 1) return null;
    FormalParamNode[] ps = dd.getParams();
    ExprOrOpArgNode[] g = a.getArgs();
    if (ps.length != g.length) return null;
    for (FormalParamNode p : ps) if (p.getArity() > 0 || isLazyParam(p)) return null;
    boolean[] st = strictParams(dd);
    for (int i = 0; i < ps.length; i++) {
      if (smallAtomElems(g[i], x.env, 0) != null) continue;
      Loc l = loc(g[i], x);
      if (l != null && l.lay.kind != LLEAF && !l.chk && l.off.matches("[0-9]+")) continue;
      if (!st[i] && !safe(g[i], x)) return null;
    }
    StringBuilder pre = new StringBuilder();
    Env en = new Env(null);
    List<String> lv = new ArrayList<>(x.live);
    for (int i = 0; i < ps.length; i++) {
      if (smallAtomElems(g[i], x.env, 0) != null) {
        en.m.put(ps[i], new BExpr(g[i], x.env, null));
        continue;
      }
      Loc l = loc(g[i], x);
      if (l != null && l.lay.kind != LLEAF && !l.chk && l.off.matches("[0-9]+")) { en.m.put(ps[i], new BLoc(l)); continue; }
      String c = nm("_fa");
      pre.append("V ").append(c).append(" = ").append(ev(g[i], x)).append("; ");
      TX tg = tv(g[i], x);
      en.m.put(ps[i], new BVal(c, tg != null && tg.t.k != TS ? tg.t : null));
      lv.add(c);
    }
    Ctx bc = new Ctx(en, x.primed, x.init, null, lv, x.mayAssign, x.mustAssign, x.scope, x.s0Known);
    if (specHasLazyFcn && (klSensitiveInCtx(ba, bc, new HashSet<>(), 0) || mayBeLazyInCtx(sbs[0], bc, new HashSet<>(), 0))) return null;
    return new FilterSpec(pre.toString(), sps[0][0], sbs[0], ba.getArgs()[0], bc);
  }

  String filterEmptyBo(ExprOrOpArgNode a, ExprOrOpArgNode b, Ctx x, boolean isEq) {
    FilterSpec fs = isEmptySetExpr(b) ? unwrapFilter(a, x) : isEmptySetExpr(a) ? unwrapFilter(b, x) : null;
    if (fs == null) return null;
    String r = nm("_q");
    StringBuilder o = new StringBuilder("({ " + fs.prelude() + "int " + r + " = " + (isEq ? "1" : "0") + "; ");
    filterLoop(o, fs, c -> "if (" + bo(fs.pred(), c) + ") " + r + " = " + (isEq ? "0" : "1") + "; ");
    return o.append(r).append("; })").toString();
  }

  String filterCardIv(ExprOrOpArgNode e, Ctx x) {
    FilterSpec fs = unwrapFilter(e, x);
    if (fs == null) return null;
    String c = nm("_fc");
    StringBuilder o = new StringBuilder("({ " + fs.prelude() + "int64_t " + c + " = 0; ");
    filterLoop(o, fs, cx -> "if (" + bo(fs.pred(), cx) + ") " + c + "++; ");
    return o.append("i_chk(").append(c).append("); })").toString();
  }

  interface FBody { String get(Ctx c); }

  void filterLoop(StringBuilder o, FilterSpec fs, FBody body) {
    FormalParamNode[][] fps = {{fs.param()}};
    ExprNode[] fbs = {fs.bound()};
    boolean[] ftup = {false};
    Ctx[] cx = {fs.bodyCtx()};
    inlining++;
    try {
      loops(o, fps, fbs, ftup, 0, 0, cx, null, () -> body.get(cx[0]));
    } finally {
      inlining--;
    }
  }

  boolean filterScan(StringBuilder o, FilterSpec fs) {
    if (!pure(fs.bound(), new HashSet<>(), SIDE_EFFECTS) || !pure(fs.pred(), new HashSet<>(), SIDE_EFFECTS)) return false;
    filterLoop(o, fs, c -> "(void)(" + bo(fs.pred(), c) + "); ");
    return true;
  }

  void tlcLoops(StringBuilder o, FormalParamNode[][] ps, ExprNode[] bs, boolean[] tup, Ctx[] cx, String[] slots, Body body) {
    tlcLoops(o, ps, bs, tup, cx, slots, false, null, body);
  }

  void tlcLoops(StringBuilder o, FormalParamNode[][] ps, ExprNode[] bs, boolean[] tup, Ctx[] cx, String[] slots, boolean enBreak, Body body) {
    tlcLoops(o, ps, bs, tup, cx, slots, enBreak, null, body);
  }

  void tlcLoops(StringBuilder o, FormalParamNode[][] ps, ExprNode[] bs, boolean[] tup, Ctx[] cx, String[] slots, boolean enBreak, PreBounds pb, Body body) {
    int n = 0;
    for (int i = 0; i < ps.length; i++) n += tup[i] ? 1 : ps[i].length;
    if (n <= 1) { loops(o, ps, bs, tup, 0, 0, cx, slots, enBreak, null, pb, null, false, null, body); return; }
    FormalParamNode[][] rp = new FormalParamNode[ps.length][];
    ExprNode[] rb = new ExprNode[ps.length];
    boolean[] rt = new boolean[ps.length];
    for (int i = 0; i < ps.length; i++) {
      int j = ps.length - 1 - i;
      rb[i] = bs[j];
      rt[i] = tup[j];
      rp[i] = ps[j].clone();
      if (!tup[j]) java.util.Collections.reverse(Arrays.asList(rp[i]));
    }
    loops(o, rp, rb, rt, 0, 0, cx, slots, enBreak, null, pb == null ? null : pb.reverse(), null, false, null, body);
  }

  void loops(StringBuilder o, FormalParamNode[][] ps, ExprNode[] bs, boolean[] tup, int gi, int pi, Ctx[] cx, String[] slots, Body body) {
    loops(o, ps, bs, tup, gi, pi, cx, slots, false, null, null, null, false, null, body);
  }

  void loops(StringBuilder o, FormalParamNode[][] ps, ExprNode[] bs, boolean[] tup, int gi, int pi, Ctx[] cx, String[] slots, boolean enBreak, Body body) {
    loops(o, ps, bs, tup, gi, pi, cx, slots, enBreak, null, null, null, false, null, body);
  }

  void loops(StringBuilder o, FormalParamNode[][] ps, ExprNode[] bs, boolean[] tup, int gi, int pi, Ctx[] cx, String[] slots, boolean enBreak, String[] elemVar, Body body) {
    loops(o, ps, bs, tup, gi, pi, cx, slots, enBreak, elemVar, null, null, false, null, body);
  }

  void loops(StringBuilder o, FormalParamNode[][] ps, ExprNode[] bs, boolean[] tup, int gi, int pi, Ctx[] cx, String[] slots, boolean enBreak, String[] elemVar, PreBounds pb, String curBound, boolean curDom, ExprOrOpArgNode curDa, Body body) {
    if (gi == ps.length) { o.append(body.get()); return; }
    if (pi == (tup[gi] ? 1 : ps[gi].length)) { loops(o, ps, bs, tup, gi + 1, 0, cx, slots, enBreak, elemVar, pb, null, false, null, body); return; }
    if (pb == null && curBound == null && !enBreak && slots == null && !tup[gi] && ps[gi].length == 1) {
      FilterSpec fs = unwrapFilter(bs[gi], cx[0]);
      StringBuilder sc = new StringBuilder();
      if (fs != null && filterScan(sc, fs)) {
        Ctx saved = cx[0];
        o.append("{ ").append(fs.prelude()).append(sc);
        filterLoop(o, fs, fc -> {
          StringBuilder t = new StringBuilder("if (" + bo(fs.pred(), fc) + ") { ");
          cx[0] = saved.env(saved.env.with(ps[gi][0], fc.env.get(fs.param()))).merge(fc);
          loops(t, ps, bs, tup, gi + 1, 0, cx, null, false, null, null, null, false, null, body);
          cx[0] = saved;
          return t.append("} ").toString();
        });
        o.append("} ");
        return;
      }
    }
    String s = nm("_s"), i = nm("_i"), e = nm("_x");
    ExprOrOpArgNode da = null;
    String dv = null;
    Univ lu = null, tu = null;
    String nextCurBound = curBound;
    boolean nextCurDom = curDom;
    ExprOrOpArgNode nextCurDa = curDa;
    String boundVar = pb != null ? pb.vars()[gi] : curBound;
    boolean boundIsDom = pb != null ? pb.isDom()[gi] : curDom;
    ExprOrOpArgNode boundDa = pb != null ? pb.domArgs()[gi] : curDa;
    if (boundVar != null) {
      s = boundVar;
      if (boundIsDom) {
        da = boundDa;
        String dk = nm("_dk");
        o.append("{ const V *").append(dk).append(" = tl_fkeys(").append(s).append(")");
        if (!tup[gi] && pure(da, new HashSet<>(), SIDE_EFFECTS)) {
          String dva = nm("_dv");
          dv = nm("_v");
          o.append(", *").append(dva).append(" = tl_fvals(").append(s).append("); for (uint32_t ").append(i).append(" = 0; ")
           .append(i).append(" < VN(").append(s).append("); ").append(i).append("++) { V ").append(e).append(" = ").append(dk).append("[").append(i).append("], ")
           .append(dv).append(" = ").append(dva).append("[").append(i).append("]; ");
        } else {
          o.append("; for (uint32_t ").append(i).append(" = 0; ")
           .append(i).append(" < VN(").append(s).append("); ").append(i).append("++) { V ").append(e).append(" = ").append(dk).append("[").append(i).append("]; ");
        }
      } else {
        o.append("{ for (uint32_t ").append(i).append(" = 0; ")
         .append(i).append(" < VN(").append(s).append("); ").append(i).append("++) { V ").append(e).append(" = VD(").append(s).append(")[").append(i).append("]; ");
      }
    } else if ((da = domArg(bs[gi], cx[0])) != null) {
      String dk = nm("_dk");
      o.append("{ V ").append(s).append(" = ").append(ev(da, cx[0])).append("; if (VK(").append(s).append(") != K_FCN) fcn_domain(").append(s).append("); const V *").append(dk).append(" = tl_fkeys(").append(s).append(")");
      if (!tup[gi] && pure(da, new HashSet<>(), SIDE_EFFECTS)) {
        String dva = nm("_dv");
        dv = nm("_v");
        o.append(", *").append(dva).append(" = tl_fvals(").append(s).append("); for (uint32_t ").append(i).append(" = 0; ")
         .append(i).append(" < VN(").append(s).append("); ").append(i).append("++) { V ").append(e).append(" = ").append(dk).append("[").append(i).append("], ")
         .append(dv).append(" = ").append(dva).append("[").append(i).append("]; ");
      } else {
        o.append("; for (uint32_t ").append(i).append(" = 0; ")
         .append(i).append(" < VN(").append(s).append("); ").append(i).append("++) { V ").append(e).append(" = ").append(dk).append("[").append(i).append("]; ");
      }
      if (!tup[gi] && ps[gi].length > 1) { nextCurBound = s; nextCurDom = true; nextCurDa = da; }
    } else if (elemVar == null && (lu = exactConstUniv(bs[gi], cx[0])) != null) {
      o.append("{ for (uint32_t ").append(i).append(" = 0; ").append(i).append(" < ").append(lu.n).append("u; ").append(i).append("++) { V ").append(e).append(" = ").append(lu.hid).append("v[").append(i).append("]; ");
    } else {
      TX tsb = elemVar == null && hasAnyTyped() ? tv(bs[gi], cx[0]) : null;
      Univ tsu = tsb != null && tsb.t.k == TS ? (tsb.t.fixed != null ? tsb.t.fixed : tsb.t.el) : null;
      String tsm = tsu != null && tsu.n > 0 && tsu.n <= 64 ? tsb.r.apply(tsu) : null;
      if (tsm != null) {
        tu = tsu;
        String tm = nm("_tm");
        o.append("{ for (uint64_t ").append(tm).append(" = ").append(tsm).append("; ").append(tm).append("; ").append(tm).append(" &= ").append(tm).append(" - 1) { uint32_t ").append(i).append(" = (uint32_t)__builtin_ctzll(").append(tm).append("); V ").append(e).append(" = ").append(tu.hid).append("v[").append(i).append("]; ");
      } else {
        String bound = ev(bs[gi], cx[0]);
        o.append("{ V ").append(s).append(" = set_force(").append(bound).append("); for (uint32_t ").append(i).append(" = 0; ")
         .append(i).append(" < VN(").append(s).append("); ").append(i).append("++) { V ").append(e).append(" = VD(").append(s).append(")[").append(i).append("]; ");
        if (!tup[gi] && ps[gi].length > 1) { nextCurBound = s; nextCurDom = false; nextCurDa = null; }
      }
    }
    Ctx saved = cx[0];
    if (tup[gi]) {
      FormalParamNode[] t = ps[gi];
      if (specHasLazyFcn) o.append("if (VLAZYF(").append(e).append(")) ").append(e).append(" = fcn_force(").append(e).append("); ");
      o.append("if (VK(").append(e).append(") != K_FCN || !VSEQ(").append(e).append(") || VN(").append(e).append(") != ").append(t.length).append(") tl_fail(75, \"arg mismatch\"); ");
      Ctx c = cx[0].live(e);
      List<long[]> ivs = !boxedMode && cx[0].subst == null ? constIntervalProd(bs[gi], t.length, 0) : null;
      for (int k = 0; k < t.length; k++) {
        String tv = nm("_t");
        o.append("V ").append(tv).append(" = VD(").append(e).append(")[").append(t.length + k).append("]; ");
        c = ivs != null ? c.bindValT(t[k], tv, tInt(ivs.get(k)[0], ivs.get(k)[1])) : c.bindVal(t[k], tv);
      }
      cx[0] = c;
    } else if (dv != null) {
      cx[0] = saved.env(saved.env.with(ps[gi][pi], new BVal(e, elemTy(bs[gi], saved), da, saved.env, saved.primed, dv))).live(e, dv);
    } else if (lu != null) {
      Ty et = lu.comps != null || lu.vals != null ? null : lu.ints ? tInt(lu.lo, lu.lo + lu.n - 1) : new Ty(TE, 0, 0, lu, null);
      cx[0] = saved.env(saved.env.with(ps[gi][pi], new BVal(e, et, null, null, false, null,
          !saved.init ? bs[gi] : null, saved.env, saved.primed, lu.hid + "s", !saved.init ? i : null, saved.scope,
          lu, i, saved.scope))).live(e);
    } else if (tu != null) {
      Ty et = tu.comps != null || tu.vals != null ? null : tu.ints ? tInt(tu.lo, tu.lo + tu.n - 1) : new Ty(TE, 0, 0, tu, null);
      cx[0] = saved.env(saved.env.with(ps[gi][pi], new BVal(e, et, null, null, false, null,
          null, null, false, null, null, -1, tu, i, saved.scope))).live(e);
    } else if (da == null && !saved.init && levelOfNode(bs[gi]) <= 1 && pure(bs[gi], new HashSet<>(), SIDE_EFFECTS)) {
      cx[0] = saved.env(saved.env.with(ps[gi][pi], new BVal(e, elemTy(bs[gi], saved), null, null, false, null, bs[gi], saved.env, saved.primed, s, i, saved.scope, null, null, -1))).live(e);
    } else {
      cx[0] = cx[0].bindValT(ps[gi][pi], e, elemTy(bs[gi], saved));
    }
    if (nextCurBound != null && boundVar == null) cx[0] = cx[0].live(nextCurBound);
    if (elemVar != null) elemVar[0] = e;
    boolean last = gi == ps.length - 1 && pi + 1 == (tup[gi] ? 1 : ps[gi].length);
    boolean region = slots == null || last;
    String rm = nm("_rm");
    List<String> here = cx[0].live;
    if (region) o.append("uint64_t ").append(rm).append(" = TL_MARK(); ");
    loops(o, ps, bs, tup, gi, pi + 1, cx, slots, enBreak, elemVar, pb, nextCurBound, nextCurDom, nextCurDa, body);
    if (region) o.append(rel(rm, here, slots == null ? new String[0] : slots));
    if (enBreak) o.append("if (tl_en_flag) break; ");
    cx[0] = saved;
    o.append("} } ");
  }

  String evAppl(OpApplNode n, Ctx x) {
    SymbolNode op = n.getOperator();
    ExprOrOpArgNode[] g = n.getArgs();
    if (op instanceof FormalParamNode fp) {
      Bind b = x.env.get(fp);
      if (b == null) throw refuse("unbound parameter " + fp.getName(), n);
      if (g.length == 0) {
        if (b instanceof BSubstOpDef bsd) return applySubstOpDef(bsd, g, x, n);
        return useBind(b, x, n);
      }
      if (b instanceof BOpArg oa) return applyOpArg(oa, g, x, n);
      if (b instanceof BSubstOpDef bsd) return applySubstOpDef(bsd, g, x, n);
      throw refuse("parameter applied with arguments", n);
    }
    if (op instanceof OpDeclNode d) {
      Bind sb = lookupSubst(d, x);
      if (sb != null) {
        if (g.length == 0) {
          if (sb instanceof BVal v) return v.c();
          if (sb instanceof BSubst bs) return ev(bs.e(), x.withSubst(bs.env(), bs.subst()));
          if (sb instanceof BSubstOpDef bsd) return applySubstOpDef(bsd, g, x, n);
          if (sb instanceof BSubstOp bso) return applySubstOp(bso, g, x, n);
        } else {
          if (sb instanceof BSubstOp bso) return applySubstOp(bso, g, x, n);
          if (sb instanceof BSubstOpDef bsd) return applySubstOpDef(bsd, g, x, n);
        }
        throw refuse("INSTANCE substitution for " + d.getName(), n);
      }
      if (d.getKind() == VariableDeclKind) return varRead(d, x, n);
      if (d.getKind() == ConstantDeclKind) {
        if (g.length > 0) {
          Object lo = tool.lookup(d, Context.Empty, false);
          OpDefNode od = lo instanceof OpDefNode o && o.getArity() == g.length ? o : cfgOverrideOp(d);
          if (od != null && od.getArity() == g.length) return evStdOrDef(od, g, x, n);
          throw refuse("constant operator with arguments", n);
        }
        Object lo = tool.lookup(d, Context.Empty, false);
        OpDefNode od = lo instanceof OpDefNode o && o.getArity() == 0 ? o : cfgOverrideOp(d);
        if (od != null && od.getArity() == 0 && !constDef(od)) return evStdOrDef(od, g, x, n);
        return constOf(d, n);
      }
      throw refuse("declaration kind " + d.getKind(), n);
    }
    if (op instanceof ThmOrAssumpDefNode td && g.length == 0) {
      ExprNode tb = thmBody(td);
      if (tb != null) return ev(tb, new Ctx(new Env(null), x.primed, x.init, null, x.live, -1L, 0L, x.scope, false, Map.of(), Map.of(), x.subst, x.en));
    }
    if (!(op instanceof OpDefNode d)) throw refuse("operator kind " + op.getClass().getSimpleName(), n);
    int oc = BuiltInOPs.getOpCode(d.getName());
    if (oc != 0) return builtin(oc, n, x);
    if (d.getKind() == BuiltInKind) {
      switch (d.getName().toString()) {
      case "TRUE": return "VTRUE";
      case "FALSE": return "VFALSE";
      case "BOOLEAN": return "VBOOL_SET";
      case "STRING": return "mk_lazy(L_STRING, NULL, 0)";
      default: throw refuse("builtin " + d.getName(), n);
      }
    }
    Bind lb = x.env.get(d);
    if (lb != null) {
      if (lb instanceof BLoc l && g.length == 0) return locBox(l.l());
      if (lb instanceof BVal v && g.length == 0) return useBind(v, x, n);
      if (lb instanceof BLzt z && g.length == 0) return useBind(z, x, n);
      if (lb instanceof BLet l && g.length == 0) return useBind(l, x, n);
      if (lb instanceof BExpr l && g.length == 0) return useBind(l, x, n);
      if (lb instanceof BLetFn lf) return inlineCall(lf.def(), lf.env(), lf.subst(), g, x, n);
      if (lb instanceof BSubstOpDef bsd) return applySubstOpDef(bsd, g, x, n);
      if (lb instanceof BLetRec lr) {
        List<String> pre = new ArrayList<>(List.of(x.primed ? "s1" : "s0", x.primed ? "NULL" : "s1"));
        for (String v : lr.live()) pre.add(liveArgExpr(v));
        return recCall(lr.fn(), pre, g, x, lr.def().getParams());
      }
      if (lb instanceof BRecFn) throw refuse("recursive function " + d.getName() + " used other than in an application", n);
      throw refuse("LET binding use", n);
    }
    if (isStd(d)) return std(d, g, x, n);
    Object o = tool.lookup(d, Context.Empty, false);
    if ((!(o instanceof tlc2.value.impl.Value) || o instanceof FcnLambdaValue) && rfsBody(o instanceof OpDefNode od ? od : d) != null) throw refuse("recursive function " + d.getName() + " used other than in an application", n);
    if (o instanceof OpDefNode od && od != d) return evStdOrDef(od, g, x, n);
    OpDefNode ov = cfgOverrideOp(d);
    if (ov != null && ov != d && ov.getArity() == g.length) return evStdOrDef(ov, g, x, n);
    if (g.length == 0 && o instanceof tlc2.value.impl.Value && (isCfgValued(d) || (d.getBody() != null && !pure(d.getBody(), new HashSet<>(), PRINT_OPS)))) return constOf(d, n);
    return evApplDef(d, g, x, n);
  }

  String evStdOrDef(OpDefNode od, ExprOrOpArgNode[] g, Ctx x, OpApplNode n) {
    int oc = BuiltInOPs.getOpCode(od.getName());
    if (oc != 0) return builtin(oc, n, x);
    if (isStd(od)) return std(od, g, x, n);
    return evApplDef(od, g, x, n);
  }

  final Map<String, String> substOpFns = new HashMap<>();

  static boolean isEnvEmpty(Env e) {
    for (; e != null; e = e.up) if (!e.m.isEmpty()) return false;
    return true;
  }

  static boolean usesEnv(SemanticNode n, Env env) {
    if (n == null || isEnvEmpty(env)) return false;
    switch (n.getKind()) {
    case LabelKind: return usesEnv(((LabelNode) n).getBody(), env);
    case SubstInKind: {
      SubstInNode s = (SubstInNode) n;
      for (Subst u : s.getSubsts()) if (usesEnv(u.getExpr(), env)) return true;
      return usesEnv(s.getBody(), env);
    }
    case LetInKind: {
      LetInNode l = (LetInNode) n;
      for (OpDefNode d : l.getLets()) if (usesEnv(d.getBody(), env)) return true;
      return usesEnv(l.getBody(), env);
    }
    case OpArgKind: return env.get(((OpArgNode) n).getOp()) != null;
    case OpApplKind: {
      OpApplNode a = (OpApplNode) n;
      if (env.get(a.getOperator()) != null) return true;
      for (ExprOrOpArgNode g : a.getArgs()) if (usesEnv(g, env)) return true;
      ExprNode[] bs = a.getBdedQuantBounds();
      if (bs != null) for (ExprNode b : bs) if (usesEnv(b, env)) return true;
      return false;
    }
    default: return false;
    }
  }

  static boolean usesAt(SemanticNode n) {
    if (n == null) return false;
    if (n.getKind() == AtNodeKind) return true;
    if (n instanceof LabelNode l) return usesAt(l.getBody());
    if (n instanceof SubstInNode s) {
      if (usesAt(s.getBody())) return true;
      for (Subst u : s.getSubsts()) if (usesAt(u.getExpr())) return true;
      return false;
    }
    if (n instanceof OpArgNode oa) {
      return oa.getOp() instanceof OpDefNode od && od.getName().toString().equals("LAMBDA") && usesAt(od.getBody());
    }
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

  static boolean isSubstClosed(Env se) {
    for (; se != null; se = se.up) {
      for (Bind b : se.m.values()) {
        if (b instanceof BVal) continue;
        if (b instanceof BSubst bs) { if (usesAt(bs.e()) || usesEnv(bs.e(), bs.env()) || !isSubstClosed(bs.subst())) return false; }
        else if (b instanceof BSubstOp bso) { if (usesAt(bso.arg()) || usesEnv(bso.arg(), bso.env()) || !isSubstClosed(bso.subst())) return false; }
        else if (b instanceof BSubstOpDef bsd) { if (!isEnvEmpty(bsd.env()) || !isSubstClosed(bsd.subst())) return false; }
        else return false;
      }
    }
    return true;
  }

  static Env closeSubst(Env se) {
    if (se == null) return null;
    Env r = new Env(closeSubst(se.up), se.branch);
    for (Map.Entry<SymbolNode, Bind> me : se.m.entrySet()) {
      Bind b = me.getValue();
      if (b instanceof BSubst bs) r.m.put(me.getKey(), new BSubst(bs.e(), new Env(null), closeSubst(bs.subst())));
      else if (b instanceof BSubstOp bso) r.m.put(me.getKey(), new BSubstOp(bso.arg(), new Env(null), closeSubst(bso.subst())));
      else if (b instanceof BSubstOpDef bsd) r.m.put(me.getKey(), new BSubstOpDef(bsd.def(), new Env(null), closeSubst(bsd.subst())));
      else r.m.put(me.getKey(), b);
    }
    return r;
  }

  static String substKey(Env se) {
    StringBuilder sb = new StringBuilder();
    for (; se != null; se = se.up) {
      if (se.branch) sb.append("B");
      List<SymbolNode> ks = new ArrayList<>(se.m.keySet());
      ks.sort(Comparator.comparingInt(s -> s.myUID));
      for (SymbolNode s : ks) {
        sb.append(s.myUID).append('=');
        Bind b = se.m.get(s);
        if (b instanceof BVal bv) sb.append('v').append(bv.c());
        else if (b instanceof BSubst bs) sb.append('s').append(((SemanticNode) bs.e()).myUID).append('(').append(substKey(bs.subst())).append(')');
        else if (b instanceof BSubstOp bso) sb.append('o').append(((SemanticNode) bso.arg()).myUID).append('(').append(substKey(bso.subst())).append(')');
        else if (b instanceof BSubstOpDef bsd) sb.append('d').append(bsd.def().myUID).append('(').append(substKey(bsd.subst())).append(')');
        sb.append(';');
      }
      sb.append('|');
    }
    return sb.toString();
  }

  static String canonSubstKey(Env se) {
    StringBuilder sb = new StringBuilder();
    for (; se != null; se = se.up) {
      if (se.branch) sb.append("B");
      List<SymbolNode> ks = new ArrayList<>(se.m.keySet());
      ks.sort(Comparator.comparing(s -> s.getName().toString()));
      for (SymbolNode s : ks) {
        sb.append(s.getName()).append('=');
        Bind b = se.m.get(s);
        if (b instanceof BVal bv) sb.append('v').append(bv.c());
        else if (b instanceof BSubst bs) sb.append('s').append(astKey(bs.e())).append('(').append(canonSubstKey(bs.subst())).append(')');
        else if (b instanceof BSubstOp bso) sb.append('o').append(astKey(bso.arg())).append('(').append(canonSubstKey(bso.subst())).append(')');
        else if (b instanceof BSubstOpDef bsd) sb.append('d').append(defKey(bsd.def())).append('(').append(canonSubstKey(bsd.subst())).append(')');
        sb.append(';');
      }
      sb.append('|');
    }
    return sb.toString();
  }

  String opFnSubst(OpDefNode d, Env subst) {
    String key = d.myUID + (boxedMode ? "b:" : "t:") + substKey(subst);
    String f = substOpFns.get(key);
    if (f != null) return f;
    String ckey = "ops:" + (boxedMode ? "B:" : "T:") + defKey(d) + ":" + canonSubstKey(subst);
    f = canonUniqueId(usedUnitNames, "op_" + safeShort(d.getName().toString()) + "_", ckey);
    substOpFns.put(key, f);
    FormalParamNode[] ps = d.getParams();
    boolean[] lz = lazyParams(d);
    StringBuilder sig = new StringBuilder("V " + f + "(V *s0, V *s1");
    Env e = new Env(null);
    List<String> lv = new ArrayList<>();
    for (int i = 0; i < ps.length; i++) {
      if (lz[i]) {
        String c = "_Ap" + i;
        sig.append(", tl_th *").append(c);
        e.m.put(ps[i], new BThunk(c));
        lv.add(c + "->memo");
        continue;
      }
      String c = "p" + i;
      sig.append(", V ").append(c);
      e.m.put(ps[i], isLazyParam(ps[i]) ? new BLzt(c) : bv(c));
      lv.add(c);
    }
    sig.append(")");
    int svFresh = fresh;
    fresh = maxLiveSuffix(lv);
    String body;
    try {
      Ctx x = new Ctx(e, false, false, null, lv, -1L, 0L, 0, false, Map.of(), Map.of(), closeSubst(subst), null);
      body = evFnBody(d.getBody(), x);
    } finally {
      fresh = svFresh;
    }
    String sigStr = sig.toString();
    String def = sigStr + " {\n  (void)s0; (void)s1;\n  TL_ENTER(" + site("operator " + d.getName()) + ");\n  return TL_RET(" + body + ");\n}\n";
    addUnit(new CodeUnit(f, "op:" + defBucketKey(d) + (boxedMode ? ":B" : ":T"), UnitKind.OP, sigStr, def));
    return f;
  }

  String applySubstOp(BSubstOp bso, ExprOrOpArgNode[] g, Ctx x, SemanticNode n) {
    if (!(bso.arg() instanceof OpArgNode on)) throw refuse("INSTANCE operator substitution", n);
    SymbolNode sop = on.getOp();
    if (sop instanceof FormalParamNode fp) {
      Bind b = bso.env().get(fp);
      if (b instanceof BOpArg oa) return applyOpArg(oa, g, x, n);
      if (b instanceof BSubstOpDef bsd) return applySubstOpDef(bsd, g, x, n);
      if (g.length == 0 && b != null) return useBind(b, x.withSubst(bso.env(), bso.subst()), n);
      throw refuse("INSTANCE operator parameter substitution", n);
    }
    if (sop instanceof OpDeclNode sd) {
      Bind sb = lookupSubst(sd, x.withSubst(bso.env(), bso.subst()));
      if (sb instanceof BSubstOp inner) return applySubstOp(inner, g, x, n);
      if (sb instanceof BSubstOpDef bsd) return applySubstOpDef(bsd, g, x, n);
      if (g.length == 0 && sb instanceof BSubst bs) return ev(bs.e(), x.withSubst(bs.env(), bs.subst()));
      if (sd.getKind() == ConstantDeclKind && tool.lookup(sd, Context.Empty, false) instanceof OpDefNode od && od.getArity() == g.length)
        return inlineCall(od, new Env(null), bso.subst(), g, x, n);
      throw refuse("INSTANCE operator declaration substitution " + sd.getName(), n);
    }
    if (!(sop instanceof OpDefNode od)) throw refuse("INSTANCE operator substitution kind", n);
    int oc = BuiltInOPs.getOpCode(od.getName());
    if (oc != 0) return builtin(oc, (OpApplNode) n, x);
    if (isStd(od)) return std(od, g, x, n);
    Bind lfb = bso.env().get(od);
    if (lfb instanceof BLetFn lf) return inlineCall(lf.def(), lf.env(), lf.subst(), g, x, n);
    if (od.getName().toString().equals("LAMBDA")) return inlineCall(od, bso.env(), bso.subst(), g, x, n);
    Object lo = tool.lookup(od, Context.Empty, false);
    OpDefNode dd = lo instanceof OpDefNode ood ? ood : od;
    if (dd.getParams().length != g.length) throw refuse("INSTANCE operator substitution arity", n);
    return inlineCall(dd, new Env(null), bso.subst(), g, x, n);
  }

  String applySubstOpDef(BSubstOpDef bsd, ExprOrOpArgNode[] g, Ctx x, SemanticNode n) {
    OpDefNode od = bsd.def();
    int oc = BuiltInOPs.getOpCode(od.getName());
    if (oc != 0) return builtin(oc, (OpApplNode) n, x);
    if (isStd(od)) return std(od, g, x, n);
    if (od.getParams().length != g.length) throw refuse("operator substitution arity", n);
    return inlineCall(od, bsd.env(), bsd.subst(), g, x, n);
  }

  String evApplDef(OpDefNode d, ExprOrOpArgNode[] g, Ctx x, SemanticNode n) {
    if (d.getKind() == ModuleInstanceKind) throw refuse("module instance", n);
    boolean ho = false;
    for (FormalParamNode p : d.getParams()) if (p.getArity() > 0) ho = true;
    if (ho) {
      if (d.getInRecursive()) throw refuse("recursive higher-order operator " + d.getName(), n);
      return inlineCall(d, new Env(null), x.subst, g, x, n);
    }
    if (x.subst == null && g.length == 0 && constDef(d)) return cdef(d) + "()";
    if (!d.getInRecursive()) for (int i = 0; i < g.length; i++) if (d.getParams()[i].getArity() == 0 && (paramPrimed(d, i) || resolveInfFcn(g[i], x.env, x.subst, 0) != null)) return inlineCall(d, new Env(null), x.subst, g, x, n);
    if (x.subst != null) {
      if (!d.getInRecursive() && (x.en != null || !isSubstClosed(x.subst))) return inlineCall(d, new Env(null), x.subst, g, x, n);
      if (x.en == null && isSubstClosed(x.subst)) {
        String fn = opFnSubst(d, x.subst);
        String[] a = new String[g.length + 2];
        a[0] = x.primed ? "s1" : "s0";
        a[1] = x.primed ? "NULL" : "s1";
        if (d.getInRecursive()) return recCall(fn, List.of(a[0], a[1]), g, x, d.getParams());
        boolean[] lz = lazyParams(d), st = strictParams(d);
        FormalParamNode[] dps = d.getParams();
        StringBuilder o = new StringBuilder("({ ");
        boolean blk = false;
        for (int i = 0; i < g.length; i++) {
          if (isLazyParam(dps[i])) {
            String av = nm("_oa");
            o.append("V ").append(av).append(" = ").append(lztArg(g[i], x, st[i])).append("; ");
            a[i + 2] = av;
            blk = true;
            continue;
          }
          String t = lz[i] && !safe(g[i], x) ? thunk(g[i], x, o) : null;
          if (t != null) { a[i + 2] = t; blk = true; }
          else a[i + 2] = lz[i] ? "tl_val(" + ev(g[i], x) + ")" : ev(g[i], x);
        }
        if (blk) return o.append(fn).append("(").append(args(a)).append("); })").toString();
        return fn + "(" + args(a) + ")";
      }
      throw refuse("recursive operator inside parameterized INSTANCE or ENABLED " + d.getName(), n);
    }
    if (!d.getInRecursive() && !boxedMode && vlay != null && true) {
      boolean anyLoc = false;
      for (ExprOrOpArgNode a : g) { Loc l = loc(a, x); if (l != null && l.lay.kind != LLEAF) anyLoc = true; }
      if (anyLoc && inlining < 12) {
        inlining++;
        try {
          String r = inlineCall(d, new Env(null), null, g, x, n);
          if (r.length() < 16000) return r;
        } finally {
          inlining--;
        }
      }
    }
    String fn = opFn(d);
    String[] a = new String[g.length + 2];
    a[0] = x.primed ? "s1" : "s0";
    a[1] = x.primed ? "NULL" : "s1";
    if (d.getInRecursive()) return recCall(fn, List.of(a[0], a[1]), g, x, d.getParams());
    boolean[] lz = lazyParams(d), st = strictParams(d);
    FormalParamNode[] dps = d.getParams();
    boolean seq = seqDomAny(g, x);
    StringBuilder o = new StringBuilder("({ ");
    boolean blk = false;
    for (int i = 0; i < g.length; i++) {
      if (isLazyParam(dps[i])) {
        String av = nm("_oa");
        o.append("V ").append(av).append(" = ").append(lztArg(g[i], x, st[i])).append("; ");
        a[i + 2] = av;
        blk = true;
        continue;
      }
      String t = lz[i] && !safe(g[i], x) ? thunk(g[i], x, o) : null;
      if (t != null) { a[i + 2] = t; blk = true; }
      else if (seq) {
        String av = nm("_oa");
        o.append("V ").append(av).append(" = ").append(ev(g[i], x)).append("; ");
        a[i + 2] = lz[i] ? "tl_val(" + av + ")" : av;
        blk = true;
      } else a[i + 2] = lz[i] ? "tl_val(" + ev(g[i], x) + ")" : ev(g[i], x);
    }
    if (blk) return o.append(fn).append("(").append(args(a)).append("); })").toString();
    return fn + "(" + args(a) + ")";
  }

  String inlineCall(OpDefNode d, Env base, Env baseSubst, ExprOrOpArgNode[] g, Ctx x, SemanticNode n) {
    FormalParamNode[] ps = d.getParams();
    StringBuilder o = new StringBuilder("({ ");
    Env e = new Env(base);
    List<String> lv = new ArrayList<>(x.live);
    boolean[] st = strictParams(d);
    String t;
    for (int i = 0; i < ps.length; i++) {
      Loc gl;
      if (ps[i].getArity() > 0) {
        e.m.put(ps[i], new BOpArg(g[i], x.env, x.subst));
      } else if ((!d.getInRecursive() && paramPrimed(d, i)) || resolveInfFcn(g[i], x.env, x.subst, 0) != null) {
        e.m.put(ps[i], new BExpr(g[i], x.env, x.subst, null));
      } else if ((gl = loc(g[i], x)) != null && gl.lay.kind != LLEAF && !gl.chk && gl.off.matches("[0-9]+")) {
        e.m.put(ps[i], new BLoc(gl));
      } else if ((isLazyParam(ps[i]) || lazyThunkSyms.contains(ps[i])) && klSensitiveInCtx(g[i], x, new HashSet<>(), 0)) {
        String c = nm("_a");
        o.append("V ").append(c).append(" = ").append(lztArg(g[i], x)).append("; ");
        e.m.put(ps[i], new BLzt(c));
        lv.add(c);
      } else if (!st[i] && !safe(g[i], x) && (t = thunk(g[i], x, o)) != null) {
        e.m.put(ps[i], new BThunk(t));
        if (!lv.contains(t + "->memo")) lv.add(t + "->memo");
      } else if (!st[i] && !safe(g[i], x)) {
        String m = nm("_A");
        o.append("V ").append(m).append(" = VNONE; ");
        e.m.put(ps[i], new BExpr(g[i], x.env, x.subst, m));
        lv.add(m);
      } else {
        String c = nm("_a");
        o.append("V ").append(c).append(" = ").append(ev(g[i], x)).append("; ");
        TX tg = tv(g[i], x);
        e.m.put(ps[i], new BVal(c, tg != null && tg.t.k != TS ? tg.t : null));
        lv.add(c);
      }
    }
    Ctx bx = new Ctx(e, x.primed, x.init, x.at, lv, -1L, 0L, x.scope, false, Map.of(), Map.of(), baseSubst, x.en);
    o.append(ev(d.getBody(), bx)).append("; })");
    return o.toString();
  }

  boolean safe(ExprOrOpArgNode n, Ctx x) {
    if (n.getKind() == NumeralKind) return ((NumeralNode) n).bigVal() == null;
    if (n.getKind() == StringKind) return true;
    if (!(n instanceof OpApplNode a)) return false;
    SymbolNode op = a.getOperator();
    ExprOrOpArgNode[] g = a.getArgs();
    if (op instanceof FormalParamNode fp) return g.length == 0 && x.env.get(fp) instanceof BVal;
    if (op instanceof OpDeclNode d) return g.length == 0 && (x.subst == null || lookupSubst(d, x) == null);
    if (!(op instanceof OpDefNode d)) return false;
    int oc = BuiltInOPs.getOpCode(d.getName());
    if (oc == OPCODE_tup || oc == OPCODE_se) {
      for (ExprOrOpArgNode b : g) if (!safe(b, x)) return false;
      return true;
    }
    if (oc != 0) return false;
    if (d.getKind() == BuiltInKind) return g.length == 0;
    if (x.env.get(d) != null) return false;
    return x.subst == null && g.length == 0 && d.getKind() == UserDefinedOpKind && constDef(d);
  }

  int nth = 0;
  final Map<String, String> thunkFns = new HashMap<>();
  final Map<String, Boolean> thunkS1 = new HashMap<>();
  static final int LETMIN = 400;
  boolean lastS1;
  List<String> lastDeps;

  boolean[] lazyParams(OpDefNode d) {
    FormalParamNode[] ps = d.getParams();
    boolean[] st = strictParams(d), r = new boolean[ps.length];
    if (!d.getInRecursive()) for (int i = 0; i < ps.length; i++) r[i] = !st[i] && ps[i].getArity() == 0 && !isLazyParam(ps[i]);
    return r;
  }

  String thunk(ExprOrOpArgNode g, Ctx x, StringBuilder o) { return thunk(g, x, o, -1); }

  String thunk(ExprOrOpArgNode g, Ctx x, StringBuilder o, int minLen) {
    lastS1 = true;
    lastDeps = List.of();
    if (g instanceof OpApplNode a && a.getArgs().length == 0 && a.getOperator() instanceof FormalParamNode fp && x.env.get(fp) instanceof BThunk bt) return bt.p();
    if (minLen >= 0 && g instanceof OpApplNode a && a.getArgs().length == 0 && a.getOperator() instanceof OpDefNode d && x.env.get(d) instanceof BLet bl && bl.th() != null && bl.pr() == x.primed && bl.in() == x.init) {
      lastS1 = bl.s1();
      lastDeps = new ArrayList<>(bl.deps());
      lastDeps.add(bl.th());
      return bl.th();
    }
    LinkedHashMap<SymbolNode, Bind> caps = new LinkedHashMap<>();
    if (!captures(g, x, caps, minLen >= 0 ? 0 : -1)) return null;
    List<String> cp = new ArrayList<>();
    for (Bind b : caps.values()) if (b instanceof BThunk bt) cp.add(bt.p()); else if (b instanceof BLet bl && bl.th() != null) cp.add(bl.th());
    for (Bind b : caps.values()) if (b instanceof BLet bl && bl.th() != null) for (String dp : bl.deps()) if (!cp.contains(dp)) cp.add(dp);
    StringBuilder key = new StringBuilder(((SemanticNode) g).myUID + (x.primed ? "p" : "u") + (x.init ? "i" : "n") + (boxedMode ? "b" : "t") + (s0Unsure > 0 ? "q" : ""));
    for (Bind b : caps.values()) key.append(b instanceof BVal bv ? "v" + (bv.t() == null ? "" : bv.t().key()) : b instanceof BLet bl ? (bl.th() == null ? "p" : "l" + bl.pr() + bl.in() + bl.s1() + bl.deps().stream().map(dp -> cp.indexOf(dp) + ",").reduce("", String::concat)) : b instanceof BExpr be ? "x" + ((SemanticNode) be.e()).myUID : "t");
    key.append("/").append(cp.size());
    String tn = thunkFns.get(key.toString());
    if ("".equals(tn)) return null;
    boolean gen = tn == null;
    Env e = new Env(null);
    StringBuilder hdr = new StringBuilder();
    List<String> lv = new ArrayList<>(), cv = new ArrayList<>(), loc = new ArrayList<>();
    int svFresh = fresh;
    if (gen) fresh = 0;
    try {
      for (int i = 0; i < cp.size(); i++) {
        String q = gen ? nm("_At") : "_At" + i;
        if (gen) {
          hdr.append("  tl_th *").append(q).append(" = t->p[").append(i).append("];\n");
          lv.add(q + "->memo");
        }
        loc.add(q);
      }
      int ci = 0;
      for (Map.Entry<SymbolNode, Bind> c : caps.entrySet()) {
        if (c.getValue() instanceof BVal v) {
          if (gen) {
            String q = nm("_Ac");
            hdr.append("  V ").append(q).append(" = t->c[").append(cv.size()).append("];\n");
            e.m.put(c.getKey(), new BVal(q, v.t()));
            lv.add(q);
          }
          cv.add(v.c());
        } else if (c.getValue() instanceof BExpr be) {
          if (gen) {
            String q = nm("_A");
            hdr.append("  V ").append(q).append(" = VNONE;\n");
            e.m.put(c.getKey(), new BExpr(be.e(), e, q));
            lv.add(q);
          }
        } else if (NOFAST && c.getValue() instanceof BLet bl && bl.th() == null) {
          if (gen) e.m.put(c.getKey(), new BLet(bl.def(), e, null));
        } else if (c.getValue() instanceof BLet bl && bl.th() == null) {
          if (gen) {
            String q = nm("_L");
            hdr.append("  V ").append(q).append(" = VNONE;\n");
            e.m.put(c.getKey(), new BLet(bl.def(), e, q));
            lv.add(q);
          }
        } else if (c.getValue() instanceof BLet bl) {
          String q = loc.get(ci++);
          if (gen) {
            List<String> ld = new ArrayList<>();
            for (String dp : bl.deps()) ld.add(loc.get(cp.indexOf(dp)));
            e.m.put(c.getKey(), new BLet(bl.def(), null, q + "->memo", q, bl.pr(), bl.in(), bl.s1(), ld));
          }
        } else {
          String q = loc.get(ci++);
          if (gen) e.m.put(c.getKey(), new BThunk(q));
        }
      }
      if (gen) {
        String body = ev(g, new Ctx(e, x.primed, x.init, null, lv));
        if (body.length() < minLen) { thunkFns.put(key.toString(), ""); return null; }
        String thKey = hdr + "\0" + body;
        tn = canonId(usedUnitNames, "th_", "th:" + thKey);
        if (!thKey.contains("__SELF_")) thunkFns.put(key.toString(), tn);
        thunkS1.put(tn, mentions(new StringBuilder(body), "s1") || mentions(new StringBuilder(body), "TL_TH") || mentions(new StringBuilder(body), "TL_THP") || caps.values().stream().anyMatch(b -> b instanceof BThunk || b instanceof BLet bl && bl.s1()));
        String sig = "V " + tn + "(tl_th *t)";
        String def = sig + " {\n  V *s0 = t->s0, *s1 = t->s1; (void)s0; (void)s1;\n" + hdr + "  return " + body + ";\n}\n";
        addUnit(new CodeUnit(tn, tn, UnitKind.OP, sig, def));
      }
    } finally {
      fresh = svFresh;
    }
    lastS1 = thunkS1.get(tn);
    lastDeps = cp;
    String p = nm("_At");
    if (!cp.isEmpty()) o.append("void *").append(p).append("p[] = {").append(String.join(", ", cp)).append("}; ");
    o.append(cp.isEmpty() ? "TL_TH(" : "TL_THP(").append(p).append(", ").append(tn);
    for (String c : cv) o.append(", ").append(c);
    o.append(") ");
    return p;
  }

  boolean captures(SemanticNode n, Ctx x, Map<SymbolNode, Bind> caps, int pr) {
    if (x.subst != null) return false;
    switch (n.getKind()) {
    case NumeralKind: case StringKind: case DecimalKind: return true;
    case LabelKind: return captures(((LabelNode) n).getBody(), x, caps, pr);
    case SubstInKind: {
      SubstInNode s = (SubstInNode) n;
      return isSimpleSubst(s, x) && captures(s.getBody(), x, caps, pr);
    }
    case LetInKind: {
      LetInNode l = (LetInNode) n;
      for (OpDefNode d : l.getLets()) if (d.getBody() == null || !captures(d.getBody(), x, caps, pr)) return false;
      return captures(l.getBody(), x, caps, pr);
    }
    case OpArgKind: {
      SymbolNode op = ((OpArgNode) n).getOp();
      if (op instanceof FormalParamNode fp) return x.env.get(fp) == null;
      return !(op instanceof OpDefNode d) || x.env.get(d) == null;
    }
    case OpApplKind: break;
    default: return false;
    }
    OpApplNode a = (OpApplNode) n;
    SymbolNode op = a.getOperator();
    if (op instanceof FormalParamNode fp) {
      Bind b = x.env.get(fp);
      if (b != null) {
        if (a.getArgs().length > 0) return false;
        if (pr >= 0 && b instanceof BExpr be && be.memo() != null && be.subst() == null) {
          Bind pb = caps.putIfAbsent(fp, b);
          if (pb == null ? !captures(be.e(), x.env(be.env()), caps, pr) : pb != b) return false;
        } else {
          if (!(b instanceof BVal || b instanceof BThunk)) return false;
          Bind pb = caps.putIfAbsent(fp, b);
          if (pb != null && pb != b) return false;
        }
      }
    } else if (op instanceof OpDefNode d && x.env.get(d) != null) {
      if (pr < 0 || a.getArgs().length > 0 || !(x.env.get(d) instanceof BLet bl) || bl.env() == null && bl.th() == null || bl.subst() != null || bl.lzt() != null) return false;
      if (bl.th() != null && (pr > 0 || bl.pr() != x.primed || bl.in() != x.init)) return false;
      Bind pb = caps.putIfAbsent(d, bl);
      if (pb != null) return pb == bl;
      if (bl.th() == null) return captures(bl.def().getBody(), x.env(bl.env()), caps, pr);
    } else if (op instanceof OpDefNode d) {
      int oc = BuiltInOPs.getOpCode(d.getName());
      if (pr == 0 && (oc == OPCODE_prime || oc == OPCODE_enabled || oc == OPCODE_unchanged || oc == OPCODE_sa || oc == OPCODE_aa)) pr = 1;
    }
    for (ExprOrOpArgNode g : a.getArgs()) if (g != null && !captures(g, x, caps, pr)) return false;
    ExprNode[] bs = a.getBdedQuantBounds();
    if (bs != null) for (ExprNode b : bs) if (!captures(b, x, caps, pr)) return false;
    return true;
  }

  final Map<OpDefNode, boolean[]> strictMemo = new HashMap<>();

  boolean[] strictParams(OpDefNode d) {
    boolean[] r = strictMemo.get(d);
    if (r != null) return r;
    FormalParamNode[] ps = d.getParams();
    strictMemo.put(d, new boolean[ps.length]);
    Set<SymbolNode> s = d.getBody() == null ? Set.of() : strict(d.getBody());
    r = new boolean[ps.length];
    for (int i = 0; i < ps.length; i++) r[i] = s.contains(ps[i]);
    strictMemo.put(d, r);
    return r;
  }

  Set<SymbolNode> strict(SemanticNode n) {
    if (n.getKind() == LabelKind) return strict(((LabelNode) n).getBody());
    if (n.getKind() == SubstInKind) return Set.of();
    if (n.getKind() == LetInKind) {
      LetInNode l = (LetInNode) n;
      Set<SymbolNode> r = new HashSet<>(strict(l.getBody()));
      OpDefNode[] ds = l.getLets();
      for (int i = ds.length - 1; i >= 0; i--) {
        if (ds[i].getArity() == 0 && ds[i].getBody() != null && !ds[i].getInRecursive() && rfsBody(ds[i]) == null && r.contains(ds[i]))
          r.addAll(strict(ds[i].getBody()));
      }
      for (OpDefNode d : ds) r.remove(d);
      return r;
    }
    if (!(n instanceof OpApplNode a)) return Set.of();
    SymbolNode op = a.getOperator();
    ExprOrOpArgNode[] g = a.getArgs();
    if (op instanceof FormalParamNode fp) return g.length == 0 ? Set.of(fp) : Set.of();
    if (!(op instanceof OpDefNode d)) return Set.of();
    int oc = BuiltInOPs.getOpCode(d.getName());
    Set<SymbolNode> r = new HashSet<>();
    switch (oc) {
    case OPCODE_ite: {
      Set<SymbolNode> t = new HashSet<>(strict(g[1]));
      t.retainAll(strict(g[2]));
      r.addAll(strict(g[0]));
      r.addAll(t);
      return r;
    }
    case OPCODE_land: case OPCODE_lor: case OPCODE_cl: case OPCODE_dl: case OPCODE_implies:
      return g.length > 0 ? strict(g[0]) : r;
    case OPCODE_case:
      return g.length > 0 && g[0] instanceof OpApplNode p && p.getArgs()[0] != null ? strict(p.getArgs()[0]) : r;
    case OPCODE_exc:
      return g.length > 0 ? strict(g[0]) : r;
    case OPCODE_prime: case OPCODE_enabled: case OPCODE_sa: case OPCODE_aa:
    case OPCODE_sf: case OPCODE_wf: case OPCODE_box: case OPCODE_diamond:
    case OPCODE_leadto: case OPCODE_cdot: case OPCODE_arrow:
      return r;
    case 0: break;
    default: {
      ExprNode[] bs = a.getBdedQuantBounds();
      if (bs != null && bs.length > 0) {
        for (ExprNode b : bs) r.addAll(strict(b));
        return r;
      }
      if (a.getUnbdedQuantSymbols() != null && a.getUnbdedQuantSymbols().length > 0) return r;
      for (ExprOrOpArgNode b : g) r.addAll(strict(b));
      return r;
    }
    }
    if (d.getKind() == BuiltInKind) return r;
    if (isStd(d)) {
      if (STD_LAZY.contains(d.getName().toString())) return r;
      for (ExprOrOpArgNode b : g) r.addAll(strict(b));
      return r;
    }
    if (d.getKind() == UserDefinedOpKind && g.length == 0) r.add(d);
    Object lo = tool.lookup(d, Context.Empty, false);
    OpDefNode dd;
    if (lo instanceof OpDefNode od && od != d) dd = od;
    else if (lo != null && !(lo instanceof OpDefNode)) return r;
    else {
      OpDefNode ov = cfgOverrideOp(d);
      dd = ov != null ? ov : d;
    }
    if (dd.getKind() != UserDefinedOpKind || dd.getParams().length != g.length) return r;
    boolean[] st = strictParams(dd);
    for (int i = 0; i < g.length; i++) if (st[i]) r.addAll(strict(g[i]));
    return r;
  }

  static final Set<String> STD_LAZY = Set.of("SelectSeq", "SortSeq", "Assert", "TLCEval");

  final Map<List<Object>, Boolean> primedParams = new HashMap<>();

  final Map<OpDefNode, Boolean> enabledOps = new HashMap<>();

  boolean hasEnabled(SemanticNode n, int depth) {
    if (n == null || depth > 200) return true;
    if (n instanceof LetInNode l) {
      for (OpDefNode d : l.getLets()) if (d.getBody() != null && hasEnabled(d.getBody(), depth + 1)) return true;
      return hasEnabled(l.getBody(), depth + 1);
    }
    if (n instanceof LabelNode l) return hasEnabled(l.getBody(), depth + 1);
    if (n instanceof SubstInNode s) {
      if (hasEnabled(s.getBody(), depth + 1)) return true;
      for (Subst u : s.getSubsts()) if (hasEnabled(u.getExpr(), depth + 1)) return true;
      return false;
    }
    if (n instanceof OpArgNode oa) return oa.getOp() instanceof OpDefNode od && opHasEnabled(od);
    if (!(n instanceof OpApplNode a)) return false;
    SymbolNode op = a.getOperator();
    if (op instanceof OpDefNode d) {
      int oc = BuiltInOPs.getOpCode(d.getName());
      if (oc == OPCODE_enabled) return true;
      if (oc == 0 && d.getKind() == UserDefinedOpKind && !isStd(d)) {
        Object o = tool.lookup(d, Context.Empty, false);
        OpDefNode dd = o instanceof OpDefNode od ? od : d;
        if (opHasEnabled(dd)) return true;
      }
    }
    for (ExprOrOpArgNode g : a.getArgs()) if (g != null && hasEnabled(g, depth + 1)) return true;
    ExprNode[] bs = a.getBdedQuantBounds();
    if (bs != null) for (ExprNode b : bs) if (hasEnabled(b, depth + 1)) return true;
    return false;
  }

  boolean opHasEnabled(OpDefNode d) {
    Boolean r = enabledOps.get(d);
    if (r != null) return r;
    enabledOps.put(d, false);
    r = d.getBody() != null && hasEnabled(d.getBody(), 0);
    enabledOps.put(d, r);
    return r;
  }

  boolean paramPrimed(OpDefNode d, int i) {
    FormalParamNode p = d.getParams()[i];
    List<Object> key = List.of(d, p);
    Boolean r = primedParams.get(key);
    if (r != null) return r;
    if (!rpStack.isEmpty()) return d.getBody() != null && (levelOf(d) >= 2 || opHasEnabled(d)) && primedUse(d.getBody(), p, false, 0);
    primedParams.put(key, false);
    r = d.getBody() != null && (levelOf(d) >= 2 || opHasEnabled(d)) && primedUse(d.getBody(), p, false, 0);
    primedParams.put(key, r);
    return r;
  }

  boolean refsAliased(SemanticNode n, Env env, Set<Object> seen, int depth) {
    if (depth > 200) return true;
    if (n instanceof SubstInNode || n instanceof LabelNode) return refsAliased(unsub(n), env, seen, depth + 1);
    if (n instanceof LetInNode l) {
      for (OpDefNode d : l.getLets()) if (d.getBody() != null && refsAliased(d.getBody(), env, seen, depth + 1)) return true;
      return refsAliased(l.getBody(), env, seen, depth + 1);
    }
    if (n instanceof OpArgNode oa) return refsAliasedOp(oa.getOp(), env, seen, depth);
    if (!(n instanceof OpApplNode a)) return false;
    if (refsAliasedOp(a.getOperator(), env, seen, depth)) return true;
    for (ExprOrOpArgNode g : a.getArgs()) if (g != null && refsAliased(g, env, seen, depth + 1)) return true;
    ExprNode[] bs = a.getBdedQuantBounds();
    if (bs != null) for (ExprNode b : bs) if (refsAliased(b, env, seen, depth + 1)) return true;
    return false;
  }

  boolean refsAliasedOp(SymbolNode op, Env env, Set<Object> seen, int depth) {
    if (op instanceof OpDeclNode d) return aliasedVars.contains(d);
    if (op instanceof OpDefNode od) return od.getBody() != null && seen.add(od) && refsAliased(od.getBody(), env, seen, depth + 1);
    Bind b = env == null ? null : env.get(op);
    if (b instanceof BOpArg oa) return seen.add(oa.arg()) && refsAliased(oa.arg(), oa.env(), seen, depth + 1);
    if (b instanceof BExpr be) return seen.add(be.e()) && refsAliased(be.e(), be.env(), seen, depth + 1);
    return false;
  }

  boolean refers(SemanticNode n, SymbolNode p, int depth) {
    if (depth > 200) return true;
    if (n instanceof LetInNode l) {
      for (OpDefNode d : l.getLets()) if (d.getBody() != null && refers(d.getBody(), p, depth + 1)) return true;
      return refers(l.getBody(), p, depth + 1);
    }
    if (n instanceof LabelNode l) return refers(l.getBody(), p, depth + 1);
    if (n instanceof SubstInNode s) {
      if (refers(s.getBody(), p, depth + 1)) return true;
      for (Subst u : s.getSubsts()) if (refers(u.getExpr(), p, depth + 1)) return true;
      return false;
    }
    if (n instanceof OpArgNode oa) return oa.getOp() == p || oa.getOp() instanceof OpDefNode od && od.getBody() != null && refers(od.getBody(), p, depth + 1);
    if (!(n instanceof OpApplNode a)) return false;
    if (a.getOperator() == p) return true;
    for (ExprOrOpArgNode g : a.getArgs()) if (g != null && refers(g, p, depth + 1)) return true;
    ExprNode[] bs = a.getBdedQuantBounds();
    if (bs != null) for (ExprNode b : bs) if (refers(b, p, depth + 1)) return true;
    return false;
  }

  boolean primedUse(SemanticNode n, SymbolNode p, boolean pr, int depth) {
    if (depth > 200) return true;
    if (n instanceof LetInNode l) {
      for (OpDefNode d : l.getLets()) {
        if (d.getBody() == null) continue;
        if (primedUse(d.getBody(), p, pr, depth + 1)) return true;
        if (refers(d.getBody(), p, 0) && primedUse(l, d, pr, depth + 1)) return true;
      }
      return primedUse(l.getBody(), p, pr, depth + 1);
    }
    if (n instanceof LabelNode l) return primedUse(l.getBody(), p, pr, depth + 1);
    if (n instanceof SubstInNode s) {
      if (primedUse(s.getBody(), p, pr, depth + 1)) return true;
      for (Subst u : s.getSubsts()) {
        if (primedUse(u.getExpr(), p, pr, depth + 1)) return true;
        if (refers(u.getExpr(), p, 0) && (pr || u.getOp().getKind() == VariableDeclKind || primedUse(s.getBody(), u.getOp(), false, depth + 1))) return true;
      }
      return false;
    }
    if (n instanceof OpArgNode) return refers(n, p, 0);
    if (!(n instanceof OpApplNode a)) return false;
    SymbolNode op = a.getOperator();
    if (op == p) return pr;
    ExprOrOpArgNode[] g = a.getArgs();
    ExprNode[] bs = a.getBdedQuantBounds();
    if (bs != null) for (ExprNode b : bs) if (primedUse(b, p, pr, depth + 1)) return true;
    OpDefNode dd = null;
    if (op instanceof OpDefNode d) {
      int oc = BuiltInOPs.getOpCode(d.getName());
      if (oc == OPCODE_prime || oc == OPCODE_unchanged || oc == OPCODE_enabled) {
        for (ExprOrOpArgNode x : g) if (x != null && primedUse(x, p, true, depth + 1)) return true;
        return false;
      }
      if (oc == OPCODE_sa || oc == OPCODE_aa) return primedUse(g[0], p, pr, depth + 1) || primedUse(g[1], p, true, depth + 1);
      if (oc == 0 && d.getKind() == UserDefinedOpKind && !isStd(d) && g.length > 0) {
        Object o = tool.lookup(d, Context.Empty, false);
        dd = o instanceof OpDefNode od ? od : d;
      }
    }
    for (int i = 0; i < g.length; i++) {
      if (g[i] == null) continue;
      if (primedUse(g[i], p, pr, depth + 1)) return true;
      if ((op instanceof FormalParamNode || dd != null) && refers(g[i], p, 0)) {
        if (dd != null && dd.getBody() != null && levelOf(dd) < 2 && !opHasEnabled(dd)) continue;
        if (dd != null && dd.getInRecursive() && dd.getBody() != null && i < dd.getParams().length && dd.getParams()[i].getArity() == 0 && !pr) {
          if (!rpStack.add(dd)) continue;
          try {
            if (primedUse(dd.getBody(), dd.getParams()[i], false, depth + 1)) return true;
          } finally {
            rpStack.remove(dd);
          }
          continue;
        }
        if (dd == null || dd.getInRecursive() || dd.getBody() == null || i >= dd.getParams().length || dd.getParams()[i].getArity() > 0) return true;
        if (pr || paramPrimed(dd, i)) return true;
      }
    }
    return false;
  }

  boolean letPrimed(LetInNode l, OpDefNode d, Ctx x) {
    return (levelInCtx(l, x) >= 2 || hasEnabled(l, 0)) && primedUse(l, d, false, 0);
  }

  OpDeclNode aliasVar(ExprOrOpArgNode e, Ctx x, int depth) {
    if (depth > 32) return null;
    if (e instanceof LabelNode l) return aliasVar(unlabel(l), x, depth + 1);
    if (e instanceof SubstInNode s) return aliasVar(s.getBody(), pushSubst(s, x), depth + 1);
    if (!(e instanceof OpApplNode a) || a.getArgs().length != 0) return null;
    SymbolNode op = a.getOperator();
    if (op instanceof OpDeclNode d) {
      if (d.getKind() == VariableDeclKind && isEnAbstractVar(d, x)) return d;
      Bind sb = lookupSubst(d, x.prime());
      if (sb instanceof BSubst bs) return aliasVar(bs.e(), x.withSubst(bs.env(), bs.subst()), depth + 1);
      if (sb != null) return null;
      return d.getKind() == VariableDeclKind ? d : null;
    }
    Bind b = x.env.get(op);
    if (b instanceof BExpr be) return aliasVar(be.e(), x.withSubst(be.env(), be.subst()), depth + 1);
    if (b instanceof BLet bl) return bl.env() != null && bl.def().getArity() == 0 ? aliasVar(bl.def().getBody(), x.withSubst(bl.env(), bl.subst()), depth + 1) : null;
    OpDefNode dd = aliasDef(op, b);
    return dd == null ? null : aliasVar(dd.getBody(), x.env(new Env(null)), depth + 1);
  }

  OpDefNode aliasDef(SymbolNode op, Bind b) {
    if (b != null || !(op instanceof OpDefNode d) || d.getKind() != UserDefinedOpKind || BuiltInOPs.getOpCode(d.getName()) != 0 || isStd(d)) return null;
    Object o = tool.lookup(d, Context.Empty, false);
    return o instanceof OpDefNode dd && !dd.getInRecursive() && dd.getBody() != null && dd.getArity() == 0 ? dd : null;
  }

  record ResolvedOpArg(SymbolNode sym, OpDefNode def, MethodValue mv, Env env, Env subst, int oc, boolean isSubstDef, boolean overridden) {}

  ResolvedOpArg resolveOpArg(BOpArg oa, int arity, SemanticNode n, boolean strict) {
    Env env = oa.env(), subst = oa.subst();
    SymbolNode op = null;
    boolean isSubstDef = false, overridden = false, done = false;
    for (int k = 0; k < 64; k++) {
      if (!(oa.arg() instanceof OpArgNode on)) {
        if (strict) throw refuse("operator argument", n);
        return null;
      }
      op = on.getOp();
      if (op instanceof FormalParamNode fp) {
        if (oa.env().get(fp) instanceof BOpArg inner) { oa = inner; env = oa.env(); subst = oa.subst(); continue; }
        if (strict) throw refuse("operator parameter", n);
        return null;
      }
      if (op instanceof OpDeclNode cd && oa.subst() != null) {
        Bind sb = oa.subst().get(cd);
        if (sb instanceof BSubstOp bso) { oa = new BOpArg(bso.arg(), bso.env(), bso.subst()); env = oa.env(); subst = oa.subst(); continue; }
        if (sb instanceof BSubstOpDef bsd && bsd.def().getArity() == arity) {
          op = bsd.def(); env = bsd.env(); subst = bsd.subst(); isSubstDef = true;
        }
      }
      done = true;
      break;
    }
    if (!done) {
      if (strict) throw refuse("operator parameter cycle", n);
      return null;
    }
    if (op instanceof OpDeclNode cd && cd.getKind() == ConstantDeclKind) {
      Object lo = tool.lookup(cd, Context.Empty, false);
      if (lo instanceof MethodValue mv) return new ResolvedOpArg(op, null, mv, env, subst, 0, false, false);
      OpDefNode od = lo instanceof OpDefNode o && o.getArity() == arity ? o : cfgOverrideOp(cd);
      if (od != null && od.getArity() == arity) { op = od; overridden = true; }
    }
    if (!(op instanceof OpDefNode d)) return new ResolvedOpArg(op, null, null, env, subst, 0, false, false);
    int oc = BuiltInOPs.getOpCode(d.getName());
    if (oc != 0) return new ResolvedOpArg(d, d, null, env, subst, oc, isSubstDef, overridden);
    OpDefNode ov = cfgOverrideOp(d);
    if (ov != null && ov != d && ov.getArity() == arity) {
      int ooc = BuiltInOPs.getOpCode(ov.getName());
      if (ooc != 0) return new ResolvedOpArg(ov, ov, null, env, subst, ooc, false, true);
      d = ov; isSubstDef = false; overridden = true;
    }
    MethodValue mv = !(env.get(d) instanceof BLetFn) && !d.getName().toString().equals("LAMBDA")
        && tool.lookup(d, Context.Empty, false) instanceof MethodValue m ? m : null;
    return new ResolvedOpArg(d, d, mv, env, subst, 0, isSubstDef, overridden);
  }

  String applyOpArg(BOpArg oa, ExprOrOpArgNode[] g, Ctx x, SemanticNode n) {
    ResolvedOpArg r = resolveOpArg(oa, g.length, n, true);
    if (r.oc() != 0) {
      if (n instanceof OpApplNode an) return builtin(r.oc(), an, x);
      throw refuse("builtin passed as operator argument", n);
    }
    if (r.def() != null) {
      if (isStd(r.def())) return std(r.def(), g, x, n);
      if (r.overridden() && n instanceof OpApplNode an) return evStdOrDef(r.def(), g, x, an);
    }
    StringBuilder o = new StringBuilder("({ ");
    String[] vals = new String[g.length];
    boolean[] lzs = new boolean[g.length];
    Ctx c = x;
    for (int i = 0; i < g.length; i++) {
      vals[i] = nm("_a");
      lzs[i] = klSensitiveInCtx(g[i], x, new HashSet<>(), 0);
      o.append("V ").append(vals[i]).append(" = ").append(lzs[i] ? lztArg(g[i], x) : ev(g[i], x)).append("; ");
      c = c.live(vals[i]);
    }
    return o.append(applyOpArgVals(r, vals, lzs, c, n)).append("; })").toString();
  }

  String applyBuiltinStdVals(OpDefNode d, String[] vals, SemanticNode n) {
    int oc = BuiltInOPs.getOpCode(d.getName());
    if (oc != 0) {
      String r = switch (oc) {
        case OPCODE_lnot -> "v_bool(!truth(" + vals[0] + "))";
        case OPCODE_land, OPCODE_cl -> "v_bool(truth(" + vals[0] + ") && truth(" + vals[1] + "))";
        case OPCODE_lor, OPCODE_dl -> "v_bool(truth(" + vals[0] + ") || truth(" + vals[1] + "))";
        case OPCODE_implies -> "v_bool(!truth(" + vals[0] + ") || truth(" + vals[1] + "))";
        case OPCODE_equiv -> "v_bool(truth(" + vals[0] + ") == truth(" + vals[1] + "))";
        case OPCODE_eq -> "v_bool(veq(" + vals[0] + ", " + vals[1] + "))";
        case OPCODE_noteq -> "v_bool(!veq(" + vals[0] + ", " + vals[1] + "))";
        case OPCODE_in -> "v_bool(set_mem(" + vals[1] + ", " + vals[0] + "))";
        case OPCODE_notin -> "v_bool(!set_mem(" + vals[1] + ", " + vals[0] + "))";
        case OPCODE_subseteq -> "v_bool(set_subseteq(" + vals[0] + ", " + vals[1] + "))";
        case OPCODE_cup -> "set_union(" + vals[0] + ", " + vals[1] + ")";
        case OPCODE_cap -> "set_inter(" + vals[0] + ", " + vals[1] + ")";
        case OPCODE_setdiff -> "set_diff(" + vals[0] + ", " + vals[1] + ")";
        case OPCODE_subset -> "set_subset(" + vals[0] + ")";
        case OPCODE_union -> "set_bigunion(" + vals[0] + ")";
        case OPCODE_domain -> "fcn_domain(" + vals[0] + ")";
        default -> null;
      };
      if (r != null) return r;
      throw refuse("builtin passed as operator argument " + d.getName(), n);
    }
    String s = d.getName().toString();
    String r = stdCore(s, i -> vals[i], i -> "int_of(" + vals[i] + ")");
    if (r != null) return r;
    throw refuse("builtin passed as operator argument " + d.getName(), n);
  }

  String applyOpArgVals(ResolvedOpArg r, String[] vals, Ctx x, SemanticNode n) { return applyOpArgVals(r, vals, null, x, n); }

  String applyOpArgVals(ResolvedOpArg r, String[] vals, boolean[] lzs, Ctx x, SemanticNode n) {
    if (r.def() == null) throw refuse("operator argument kind", n);
    OpDefNode d = r.def();
    String cache = !x.primed && x.en == null ? "1" : "0";
    if (r.oc() != 0 || isStd(d)) {
      String[] fv = vals;
      if (lzs != null) {
        fv = new String[vals.length];
        for (int i = 0; i < vals.length; i++) fv[i] = lzs[i] ? "tl_lzt_force(" + vals[i] + ", " + cache + ")" : vals[i];
      }
      return applyBuiltinStdVals(d, fv, n);
    }
    FormalParamNode[] ps = d.getParams();
    if (ps.length != vals.length) throw refuse("operator argument arity", n);
    Bind lfb = r.env().get(d);
    if (lfb instanceof BLetFn lf) {
      Env e = new Env(lf.env());
      for (int i = 0; i < ps.length; i++) e.m.put(ps[i], (lzs != null ? lzs[i] : isLazyParam(ps[i])) ? new BLzt(vals[i]) : bv(vals[i]));
      return ev(d.getBody(), new Ctx(e, x.primed, x.init, x.at, x.live, -1L, 0L, x.scope, false, Map.of(), Map.of(), lf.subst(), x.en));
    }
    boolean isLam = d.getName().toString().equals("LAMBDA");
    if (!isLam) for (FormalParamNode p : ps) if (p.getArity() > 0) throw refuse("higher-order operator passed as argument", n);
    if (isLam || r.subst() != null) {
      Env e = new Env(isLam ? r.env() : null);
      for (int i = 0; i < ps.length; i++) e.m.put(ps[i], (lzs != null ? lzs[i] : isLazyParam(ps[i])) ? new BLzt(vals[i]) : bv(vals[i]));
      return ev(d.getBody(), new Ctx(e, x.primed, x.init, x.at, x.live, -1L, 0L, x.scope, false, Map.of(), Map.of(), r.subst(), x.en));
    }
    String[] a = new String[vals.length + 2];
    a[0] = x.primed ? "s1" : "s0";
    a[1] = x.primed ? "NULL" : "s1";
    boolean[] lz = lazyParams(d);
    for (int i = 0; i < vals.length; i++) {
      String v = lzs != null && lzs[i] && !isLazyParam(ps[i]) ? "tl_lzt_force(" + vals[i] + ", " + cache + ")" : vals[i];
      a[i + 2] = lz[i] ? "tl_val(" + v + ")" : v;
    }
    return opFn(d) + "(" + args(a) + ")";
  }

  record MemoCap(String paramType, String paramName, String callArg, String liveEntry) {}

  String addMemoCap(LinkedHashMap<Object, String> capMap, List<MemoCap> caps, Object key, String paramType, String prefix, String callArg, String liveSuffix) {
    String cn = capMap.get(key);
    if (cn != null) return cn;
    cn = prefix + (caps.size() + 1);
    capMap.put(key, cn);
    caps.add(new MemoCap(paramType, cn, callArg, liveSuffix == null ? null : cn + liveSuffix));
    return cn;
  }

  void collectMemoLive(List<String> live, LinkedHashMap<Object, String> capMap, List<MemoCap> caps) {
    for (String lv : live) {
      if (lv.endsWith("->memo")) addMemoCap(capMap, caps, "LV:" + lv, "tl_th *", "_At", lv.substring(0, lv.length() - 6), "->memo");
      else if (lv.startsWith("tl_val(")) addMemoCap(capMap, caps, "LV:" + lv, "tl_th *", "_At", lv, "->memo");
      else if (lv.endsWith("[0]")) addMemoCap(capMap, caps, "LV:" + lv, "V *", "_Lp", lv.substring(0, lv.length() - 3), "[0]");
      else addMemoCap(capMap, caps, "LV:" + lv, "V", "_Lc", lv, "");
    }
  }

  List<String> remapMemoLive(List<String> live, Map<Object, String> capMap) {
    List<String> nl = new ArrayList<>();
    for (String lv : live) {
      String rc = capMap.get("LV:" + lv);
      if (rc != null) nl.add((lv.endsWith("->memo") || lv.startsWith("tl_val(")) ? rc + "->memo" : lv.endsWith("[0]") ? rc + "[0]" : rc);
      else nl.add(lv);
    }
    return nl;
  }

  void collectMemoSubst(Env subst, Ctx x, LinkedHashMap<Object, String> capMap, List<MemoCap> caps, Set<Object> seen) {
    for (Env se = subst; se != null; se = se.up) {
      if (!seen.add(se)) break;
      for (Map.Entry<SymbolNode, Bind> me : sortedEnvEntries(se)) {
        Bind sb = me.getValue();
        if (sb instanceof BVal v) addMemoCap(capMap, caps, sb, "V", "_Lc", v.c(), "");
        else if (sb instanceof BSubst s && seen.add(sb)) collectMemoCaps(s.e(), x.withSubst(s.env(), s.subst()), Set.of(), capMap, caps, seen);
        else if (sb instanceof BSubstOp bso && seen.add(sb)) collectMemoCaps(bso.arg(), x.withSubst(bso.env(), bso.subst()), Set.of(), capMap, caps, seen);
        else if (sb instanceof BSubstOpDef bsd && bsd.def().getBody() != null && seen.add(sb)) {
          Set<SymbolNode> fb = new HashSet<>();
          for (FormalParamNode p : bsd.def().getParams()) fb.add(p);
          collectMemoCaps(bsd.def().getBody(), x.withSubst(bsd.env(), bsd.subst()), fb, capMap, caps, seen);
        }
      }
    }
  }

  void collectMemoCaps(SemanticNode n, Ctx x, Set<SymbolNode> bound, LinkedHashMap<Object, String> capMap, List<MemoCap> caps, Set<Object> seen) {
    if (n == null) return;
    if (x.subst != null) collectMemoSubst(x.subst, x, capMap, caps, seen);
    if (n instanceof AtNode) {
      if (x.at != null) {
        usedAt.add(x.at);
        addMemoCap(capMap, caps, "AT:" + x.at, "V", "_Lc", x.at, "");
      }
      return;
    }
    if (n instanceof LabelNode l) { collectMemoCaps(l.getBody(), x, bound, capMap, caps, seen); return; }
    if (n instanceof SubstInNode s) { collectMemoCaps(s.getBody(), pushSubst(s, x), bound, capMap, caps, seen); return; }
    if (n instanceof LetInNode l) {
      Set<SymbolNode> b2 = new HashSet<>(bound);
      for (OpDefNode d : l.getLets()) {
        if (d.getBody() != null) {
          Set<SymbolNode> db = d.getArity() > 0 ? new HashSet<>(b2) : b2;
          if (d.getArity() > 0) for (FormalParamNode p : d.getParams()) db.add(p);
          if (d.getInRecursive()) db.add(d);
          collectMemoCaps(d.getBody(), x, db, capMap, caps, seen);
        }
        b2.add(d);
      }
      collectMemoCaps(l.getBody(), x, b2, capMap, caps, seen);
      return;
    }
    if (n instanceof OpArgNode oa) {
      SymbolNode sop = oa.getOp();
      if (!bound.contains(sop)) {
        Bind b = x.env.get(sop);
        if (b instanceof BLetFn lf && lf.def().getBody() != null && seen.add(b)) {
          Set<SymbolNode> fb = new HashSet<>();
          for (FormalParamNode p : lf.def().getParams()) fb.add(p);
          collectMemoCaps(lf.def().getBody(), x.withSubst(lf.env(), lf.subst()), fb, capMap, caps, seen);
        } else if (b instanceof BOpArg ia && seen.add(b)) {
          collectMemoCaps(ia.arg(), x.withSubst(ia.env(), ia.subst()), Set.of(), capMap, caps, seen);
        } else if (sop instanceof OpDefNode od && od.getName().toString().equals("LAMBDA") && od.getBody() != null) {
          Set<SymbolNode> fb = new HashSet<>(bound);
          for (FormalParamNode p : od.getParams()) fb.add(p);
          collectMemoCaps(od.getBody(), x, fb, capMap, caps, seen);
        } else if (sop instanceof OpDeclNode cd && x.subst != null) {
          Bind sb = lookupSubst(cd, x);
          if (sb instanceof BSubstOp bso && seen.add(sb)) collectMemoCaps(bso.arg(), x.withSubst(bso.env(), bso.subst()), Set.of(), capMap, caps, seen);
          else if (sb instanceof BSubstOpDef bsd && bsd.def().getBody() != null && seen.add(sb)) {
            Set<SymbolNode> fb = new HashSet<>();
            for (FormalParamNode p : bsd.def().getParams()) fb.add(p);
            collectMemoCaps(bsd.def().getBody(), x.withSubst(bsd.env(), bsd.subst()), fb, capMap, caps, seen);
          }
        }
      }
      return;
    }
    if (!(n instanceof OpApplNode a)) return;
    ExprNode[] bs = a.getBdedQuantBounds();
    if (bs != null) for (ExprNode bd : bs) collectMemoCaps(bd, x, bound, capMap, caps, seen);
    Set<SymbolNode> b2 = bound;
    FormalParamNode[][] qps = a.getBdedQuantSymbolLists();
    FormalParamNode[] ups = a.getUnbdedQuantSymbols();
    if ((qps != null && qps.length > 0) || (ups != null && ups.length > 0)) {
      b2 = new HashSet<>(bound);
      if (qps != null) for (FormalParamNode[] grp : qps) for (FormalParamNode fp : grp) b2.add(fp);
      if (ups != null) for (FormalParamNode fp : ups) b2.add(fp);
    }
    SymbolNode op = a.getOperator();
    if (!b2.contains(op)) {
      if (op instanceof OpDeclNode cd && x.subst != null) {
        Bind sb = lookupSubst(cd, x);
        if (sb instanceof BVal v) addMemoCap(capMap, caps, sb, "V", "_Lc", v.c(), "");
        else if (sb instanceof BSubst s && seen.add(sb)) collectMemoCaps(s.e(), x.withSubst(s.env(), s.subst()), Set.of(), capMap, caps, seen);
        else if (sb instanceof BSubstOp bso && seen.add(sb)) collectMemoCaps(bso.arg(), x.withSubst(bso.env(), bso.subst()), Set.of(), capMap, caps, seen);
        else if (sb instanceof BSubstOpDef bsd && bsd.def().getBody() != null && seen.add(sb)) {
          Set<SymbolNode> fb = new HashSet<>();
          for (FormalParamNode p : bsd.def().getParams()) fb.add(p);
          collectMemoCaps(bsd.def().getBody(), x.withSubst(bsd.env(), bsd.subst()), fb, capMap, caps, seen);
        }
      } else {
        Bind b = x.env.get(op);
        if (b instanceof BVal v) addMemoCap(capMap, caps, b, "V", "_Lc", v.c(), "");
        else if (b instanceof BLoc l) {
          if (!directStateLoc(l.l())) addMemoCap(capMap, caps, b, "V", "_Lc", locBox(l.l()), "");
        } else if (b instanceof BTyped t) addMemoCap(capMap, caps, b, "V", "_Lc", boxTx(t.v()), "");
        else if (b instanceof BLzt z) addMemoCap(capMap, caps, b, "V", "_Lc", z.v(), "");
        else if (b instanceof BThunk t) addMemoCap(capMap, caps, "TH:" + t.p(), "tl_th *", "_At", t.p(), "->memo");
        else if (b instanceof BLet l) {
          if (l.lzt() != null) addMemoCap(capMap, caps, b, "V", "_Lc", l.lzt(), "");
          else {
            if (l.th() != null && l.pr() == x.primed && l.in() == x.init) {
              addMemoCap(capMap, caps, "TH:" + l.th(), "tl_th *", "_At", l.th(), "->memo");
              for (String dp : l.deps()) addMemoCap(capMap, caps, "TH:" + dp, "tl_th *", "_At", dp, "->memo");
            } else if (l.memo() != null && l.th() == null) {
              addMemoCap(capMap, caps, b, "V *", "_Lp", "&" + l.memo(), "[0]");
            }
            if (l.env() != null && l.def().getBody() != null && seen.add(b)) {
              Ctx lx2 = new Ctx(l.env(), x.primed, x.init, l.at() != null ? l.at() : x.at, x.live, -1L, 0L, x.scope, false, Map.of(), Map.of(), l.subst(), x.en);
              collectMemoCaps(l.def().getBody(), lx2, Set.of(), capMap, caps, seen);
            }
          }
        } else if (b instanceof BExpr be) {
          if (be.memo() != null) addMemoCap(capMap, caps, b, "V *", "_Ap", "&" + be.memo(), "[0]");
          if (seen.add(b)) collectMemoCaps(be.e(), x.withSubst(be.env(), be.subst()), Set.of(), capMap, caps, seen);
        } else if (b instanceof BLetFn lf && lf.def().getBody() != null && seen.add(b)) {
          Set<SymbolNode> fb = new HashSet<>();
          for (FormalParamNode p : lf.def().getParams()) fb.add(p);
          collectMemoCaps(lf.def().getBody(), x.withSubst(lf.env(), lf.subst()), fb, capMap, caps, seen);
        } else if (b instanceof BOpArg oa && seen.add(b)) {
          collectMemoCaps(oa.arg(), x.withSubst(oa.env(), oa.subst()), Set.of(), capMap, caps, seen);
        } else if (b instanceof BSetPred sp && seen.add(b)) {
          collectMemoCaps(sp.spv().pred, x.withSubst(sp.env(), sp.subst()), Set.of(), capMap, caps, seen);
        } else if (b instanceof BFcnLambda fl && seen.add(b)) {
          collectMemoCaps(fl.flv().body, x.withSubst(fl.env(), fl.subst()), Set.of(), capMap, caps, seen);
        } else if (b instanceof BLetRec lr) {
          collectMemoLive(lr.live(), capMap, caps);
        } else if (b instanceof BRecFn rf) {
          collectMemoLive(rf.live(), capMap, caps);
        } else if (b instanceof BRecAct ra) {
          collectMemoLive(ra.capLive(), capMap, caps);
        }
      }
    }
    Ctx argCtx = (op instanceof OpDefNode od && BuiltInOPs.getOpCode(od.getName()) == OPCODE_prime) ? x.prime() : x;
    for (ExprOrOpArgNode g : a.getArgs()) if (g != null) collectMemoCaps(g, argCtx, b2, capMap, caps, seen);
  }

  Env remapMemoEnv(Env e, Map<Object, String> capMap, IdentityHashMap<Env, Env> memo, boolean pr, boolean in) {
    if (e == null) return null;
    Env r = memo.get(e);
    if (r != null) return r;
    r = new Env(remapMemoEnv(e.up, capMap, memo, pr, in), e.branch);
    memo.put(e, r);
    for (Map.Entry<SymbolNode, Bind> me : sortedEnvEntries(e)) {
      Bind b = me.getValue();
      String cn = capMap.get(b);
      if (b instanceof BLoc l) {
        if (directStateLoc(l.l())) r.m.put(me.getKey(), b);
        else if (cn != null) r.m.put(me.getKey(), bv(cn));
      } else if (b instanceof BVal v) {
        if (cn != null) r.m.put(me.getKey(), new BVal(cn, v.t()));
      } else if (b instanceof BTyped) {
        if (cn != null) r.m.put(me.getKey(), bv(cn));
      } else if (b instanceof BLzt) {
        if (cn != null) r.m.put(me.getKey(), new BLzt(cn));
      } else if (b instanceof BThunk t) {
        String tc = capMap.get("TH:" + t.p());
        if (tc != null) r.m.put(me.getKey(), new BThunk(tc));
      } else if (b instanceof BLet l) {
        if (l.lzt() != null) {
          if (cn != null) r.m.put(me.getKey(), new BLzt(cn));
        } else if (l.th() != null && l.pr() == pr && l.in() == in && capMap.containsKey("TH:" + l.th())) {
          String tc = capMap.get("TH:" + l.th());
          List<String> ld = new ArrayList<>();
          for (String dp : l.deps()) { String dc = capMap.get("TH:" + dp); if (dc != null) ld.add(dc); }
          Env le = l.env() != null ? remapMemoEnv(l.env(), capMap, memo, pr, in) : null;
          Env ls = l.subst() != null ? remapMemoEnv(l.subst(), capMap, memo, pr, in) : null;
          String hat = l.at() != null ? capMap.get("AT:" + l.at()) : null;
          r.m.put(me.getKey(), new BLet(l.def(), le, ls, tc + "->memo", tc, l.pr(), l.in(), l.s1(), ld, null, hat));
        } else {
          String lm = cn != null ? cn + "[0]" : null;
          String hat = l.at() != null ? capMap.get("AT:" + l.at()) : null;
          r.m.put(me.getKey(), new BLet(l.def(), remapMemoEnv(l.env(), capMap, memo, pr, in), remapMemoEnv(l.subst(), capMap, memo, pr, in), lm, hat));
        }
      } else if (b instanceof BExpr be) {
        String am = cn != null ? cn + "[0]" : null;
        r.m.put(me.getKey(), new BExpr(be.e(), remapMemoEnv(be.env(), capMap, memo, pr, in), remapMemoEnv(be.subst(), capMap, memo, pr, in), am));
      } else if (b instanceof BLetFn lf) {
        r.m.put(me.getKey(), new BLetFn(lf.def(), remapMemoEnv(lf.env(), capMap, memo, pr, in), remapMemoEnv(lf.subst(), capMap, memo, pr, in)));
      } else if (b instanceof BOpArg oa) {
        r.m.put(me.getKey(), new BOpArg(oa.arg(), remapMemoEnv(oa.env(), capMap, memo, pr, in), remapMemoEnv(oa.subst(), capMap, memo, pr, in)));
      } else if (b instanceof BSubst bs) {
        r.m.put(me.getKey(), new BSubst(bs.e(), remapMemoEnv(bs.env(), capMap, memo, pr, in), remapMemoEnv(bs.subst(), capMap, memo, pr, in)));
      } else if (b instanceof BSubstOp bso) {
        r.m.put(me.getKey(), new BSubstOp(bso.arg(), remapMemoEnv(bso.env(), capMap, memo, pr, in), remapMemoEnv(bso.subst(), capMap, memo, pr, in)));
      } else if (b instanceof BSubstOpDef bsd) {
        r.m.put(me.getKey(), new BSubstOpDef(bsd.def(), remapMemoEnv(bsd.env(), capMap, memo, pr, in), remapMemoEnv(bsd.subst(), capMap, memo, pr, in)));
      } else if (b instanceof BSetPred sp) {
        r.m.put(me.getKey(), new BSetPred(sp.spv(), remapMemoEnv(sp.env(), capMap, memo, pr, in), remapMemoEnv(sp.subst(), capMap, memo, pr, in)));
      } else if (b instanceof BFcnLambda fl) {
        r.m.put(me.getKey(), new BFcnLambda(fl.flv(), remapMemoEnv(fl.env(), capMap, memo, pr, in), remapMemoEnv(fl.subst(), capMap, memo, pr, in)));
      } else if (b instanceof BLetRec lr) {
        r.m.put(me.getKey(), new BLetRec(lr.def(), lr.fn(), remapMemoLive(lr.live(), capMap)));
      } else if (b instanceof BRecFn rf) {
        r.m.put(me.getKey(), new BRecFn(rf.def(), rf.fn(), remapMemoLive(rf.live(), capMap), rf.np()));
      } else if (b instanceof BRecAct ra) {
        r.m.put(me.getKey(), new BRecAct(ra.def(), ra.fn(), ra.valIdx(), ra.staticIdx(), ra.params(), remapMemoLive(ra.capLive(), capMap)));
      } else {
        r.m.put(me.getKey(), b);
      }
    }
    return r;
  }

  String memoFn(SemanticNode body, Ctx lx, String memoExpr) {
    LinkedHashMap<Object, String> capMap = new LinkedHashMap<>();
    List<MemoCap> caps = new ArrayList<>();
    collectMemoCaps(body, lx, Set.of(), capMap, caps, Collections.newSetFromMap(new IdentityHashMap<>()));
    boolean mlz = specHasLazyFcn && (mayBeLazyInCtx(body, lx, new HashSet<>(), 0) || klSensitiveInCtx(body, lx, new HashSet<>(), 0));
    int svFresh = fresh;
    StringBuilder sigParams = new StringBuilder("V *s0, V *s1, V *_Lm0");
    List<String> lv = new ArrayList<>();
    lv.add("_Lm0[0]");
    for (MemoCap mc : caps) {
      sigParams.append(", ").append(mc.paramType()).append(mc.paramType().endsWith("*") ? "" : " ").append(mc.paramName());
      if (mc.liveEntry() != null) lv.add(mc.liveEntry());
    }
    String exprC;
    try {
      IdentityHashMap<Env, Env> rm = new IdentityHashMap<>();
      Env he = remapMemoEnv(lx.env, capMap, rm, lx.primed, lx.init);
      Env hs = remapMemoEnv(lx.subst, capMap, rm, lx.primed, lx.init);
      String hat = lx.at != null ? capMap.get("AT:" + lx.at) : null;
      fresh = Math.max(maxLiveSuffix(lv), caps.size() + 1);
      Ctx hx = new Ctx(he, lx.primed, lx.init, hat, lv, -1L, 0L, ++fnScope, false, Map.of(), Map.of(), hs, lx.en);
      exprC = ev(body, hx);
    } finally {
      fresh = svFresh;
    }
    String bodyStmt = mlz
        ? "  if (_Lm0[0] == VNONE) { V _r = " + exprC + "; if (tl_keep_lazy || VHASLAZY(_r)) return _r; _Lm0[0] = _r; }\n"
        : "  if (_Lm0[0] == VNONE) _Lm0[0] = " + exprC + ";\n";
    String key = "mf:" + (boxedMode ? "B:" : "T:") + sigParams + "\0" + bodyStmt;
    String fn = canonId(usedUnitNames, "mf_", key);
    String sig = "V " + fn + "(" + sigParams + ")";
    String def = sig + " {\n  (void)s0; (void)s1;\n" + bodyStmt + "  return _Lm0[0];\n}\n";
    addUnit(new CodeUnit(fn, fn, UnitKind.OP, sig, def, "", null, true));
    StringBuilder call = new StringBuilder(fn).append("(s0, s1, &").append(memoExpr);
    for (MemoCap mc : caps) call.append(", ").append(mc.callArg());
    return call.append(")").toString();
  }

  String useBind(Bind b, Ctx x, SemanticNode n) {
    if (b instanceof BVal v) return v.c();
    if (b instanceof BLoc l) return locBox(l.l());
    if (b instanceof BTyped t) return boxTx(t.v());
    if (b instanceof BThunk t) return "tl_force(" + t.p() + ")";
    if (b instanceof BLzt z) return "tl_lzt_force(" + z.v() + ", " + (!x.primed && x.en == null ? "1" : "0") + ")";
    if (b instanceof BLet l) {
      if (l.lzt() != null) return "tl_lzt_force(" + l.lzt() + ", " + (!x.primed && x.en == null ? "1" : "0") + ")";
      if (l.th() != null && l.pr() == x.primed && l.in() == x.init) return l.s1() ? "((void)s1, tl_force(" + l.th() + "))" : "tl_force(" + l.th() + ")";
      if (l.env() == null) throw refuse("LET definition used at another state level", n);
      Ctx lx = new Ctx(l.env(), x.primed, x.init, l.at() != null ? l.at() : x.at, x.live, -1L, 0L, x.scope, false, Map.of(), Map.of(), l.subst(), x.en);
      if (l.memo() == null || l.th() != null) return "(" + ev(l.def().getBody(), lx) + ")";
      return memoFn(l.def().getBody(), lx, l.memo());
    }
    if (b instanceof BExpr e) {
      Ctx ex = x.withSubst(e.env(), e.subst());
      if (e.memo() == null) return ev(e.e(), ex);
      return memoFn(e.e(), ex, e.memo());
    }
    throw refuse("binding used as value", n);
  }

  int nrec = 0;

  @Override
  void appendRecCtx(StringBuilder sb, EnScope en) {
    super.appendRecCtx(sb, en);
    sb.append(inHoist ? "H1:" : "H0:");
    if (!topRecFns.isEmpty()) {
      List<String> active = null;
      for (Map.Entry<OpDefNode, BRecFn> e : topRecFns.entrySet()) {
        if (e.getValue().fn().contains("__SELF_")) {
          if (active == null) active = new ArrayList<>();
          active.add(defKey(e.getKey()) + "=" + e.getValue().fn());
        }
      }
      if (active != null) {
        Collections.sort(active);
        sb.append("RF[").append(String.join(",", active)).append("]:");
      }
    }
  }

  Ctx letRec(OpDefNode d, Ctx c) {
    if (d.getArity() == 0) throw refuse("recursive LET definition without arguments " + d.getName(), d);
    for (FormalParamNode p : d.getParams()) if (p.getArity() > 0) throw refuse("recursive higher-order LET definition " + d.getName(), d);
    List<String> lv = new ArrayList<>(c.live);
    FormalParamNode[] ps = d.getParams();
    StringBuilder lzBits = new StringBuilder();
    for (FormalParamNode p : ps) lzBits.append(isLazyParam(p) ? '1' : '0');
    String preKey = "lr:" + recContextKey(c.en) + lzBits + ":" + defKey(d) + ":" + String.join(",", lv) + ":" + canonEnvKey(c.env) + ":" + canonEnvKey(c.subst);
    String ph = makeSelfPh(preKey);
    Env e = c.env.with(d, new BLetRec(d, ph, lv));
    StringBuilder sig = new StringBuilder("V " + ph + "(V *s0, V *s1");
    for (String v : lv) sig.append(", ").append(liveParamDecl(v));
    Env be = new Env(e);
    List<String> blv = new ArrayList<>(lv);
    int svFresh = fresh;
    fresh = maxLiveSuffix(lv);
    int unitStart = codeUnits.size();
    String body;
    selfPhDepth++;
    try {
      for (int i = 0; i < ps.length; i++) {
        String pn = "_rp" + (fresh++);
        sig.append(", V ").append(pn);
        be.m.put(ps[i], isLazyParam(ps[i]) ? new BLzt(pn) : bv(pn));
        blv.add(pn);
      }
      sig.append(")");
      body = evFnBody(d.getBody(), new Ctx(be, false, false, null, blv, -1L, 0L, ++fnScope, false, Map.of(), Map.of(), c.subst, c.en));
    } finally {
      selfPhDepth--;
      fresh = svFresh;
    }
    String rawSig = sig.toString();
    String rawDef = rawSig + " {\n  (void)s0; (void)s1;\n  return " + body + ";\n}\n";
    String normKey = "lr:" + (boxedMode ? "B:" : "T:") + rawSig.replace(ph, "__SELF__") + "\0" + rawDef.replace(ph, "__SELF__");
    String fn = canonId(usedUnitNames, "lr_" + safeShort(d.getName().toString()) + "_", normKey);
    patchNestedSelfPh(unitStart, ph, fn);
    String sigStr = rawSig.replace(ph, fn);
    String def = rawDef.replace(ph, fn);
    addUnit(new CodeUnit(fn, "lr:" + defBucketKey(d), UnitKind.OP, sigStr, def));
    return c.env(c.env.with(d, new BLetRec(d, fn, lv)));
  }


  final Map<OpDefNode, BRecFn> topRecFns = new HashMap<>();

  boolean isParamArg(ExprOrOpArgNode e, List<FormalParamNode> own) {
    if (own.size() == 1) return e instanceof OpApplNode a && a.getArgs().length == 0 && a.getOperator() == own.get(0);
    if (!(e instanceof OpApplNode t && t.getOperator() instanceof OpDefNode td && BuiltInOPs.getOpCode(td.getName()) == OPCODE_tup && t.getArgs().length == own.size())) return false;
    for (int i = 0; i < own.size(); i++) if (!(t.getArgs()[i] instanceof OpApplNode a && a.getArgs().length == 0 && a.getOperator() == own.get(i))) return false;
    return true;
  }

  boolean innerFcnRefers(SemanticNode n, Set<SymbolNode> self, List<FormalParamNode> own, boolean inFc, Set<String> seen, int depth) {
    if (depth > 200) return true;
    if (n instanceof LabelNode l) return innerFcnRefers(l.getBody(), self, own, inFc, seen, depth + 1);
    if (n instanceof LetInNode l) {
      for (OpDefNode ld : l.getLets()) if (ld.getBody() != null && innerFcnRefers(ld.getBody(), self, own, inFc, seen, depth + 1)) return true;
      return innerFcnRefers(l.getBody(), self, own, inFc, seen, depth + 1);
    }
    if (n instanceof SubstInNode s) return innerFcnRefers(s.getBody(), self, own, inFc, seen, depth + 1);
    if (!(n instanceof OpApplNode a)) return false;
    SymbolNode op = a.getOperator();
    if (inFc && op instanceof OpDefNode fd && BuiltInOPs.getOpCode(fd.getName()) == OPCODE_fa && a.getArgs()[0] instanceof OpApplNode fa
        && fa.getArgs().length == 0 && self.contains(fa.getOperator()) && isParamArg(a.getArgs()[1], own)) return true;
    boolean fc = inFc || op instanceof OpDefNode od && BuiltInOPs.getOpCode(od.getName()) == OPCODE_fc;
    ExprNode[] bs = a.getBdedQuantBounds();
    if (bs != null) for (ExprNode b : bs) if (innerFcnRefers(b, self, own, inFc, seen, depth + 1)) return true;
    for (ExprOrOpArgNode g : a.getArgs()) if (g != null && innerFcnRefers(g, self, own, fc, seen, depth + 1)) return true;
    if (op instanceof OpDefNode ud && ud.getKind() == UserDefinedOpKind && !isStd(ud) && ud.getBody() != null && seen.add(ud.myUID + ":" + fc))
      return innerFcnRefers(ud.getBody(), self, own, fc, seen, depth + 1);
    return false;
  }

  BRecFn recFn(OpDefNode d, Ctx c) {
    OpApplNode r = rfsBody(d);
    FormalParamNode[][] ps = r.getBdedQuantSymbolLists();
    ExprNode[] bs = r.getBdedQuantBounds();
    boolean[] tup = r.isBdedQuantATuple();
    int np = 0;
    for (int i = 0; i < ps.length; i++) {
      if (tup[i]) throw refuse("recursive function " + d.getName() + " with a tuple parameter pattern", d);
      np += ps[i].length;
    }
    Set<SymbolNode> self = new HashSet<>(List.of(r.getUnbdedQuantSymbols()));
    self.add(d);
    List<FormalParamNode> own = new ArrayList<>();
    for (FormalParamNode[] pl : ps) own.addAll(List.of(pl));
    if (innerFcnRefers(r.getArgs()[0], self, own, false, new HashSet<>(), 0)) throw refuse("recursive function " + d.getName() + " building a function that refers to it", d);
    List<String> lv = new ArrayList<>(c.live);
    String preKey = "rf:" + recContextKey(c.en) + defKey(d) + ":" + String.join(",", lv) + ":" + canonEnvKey(c.env) + ":" + canonEnvKey(c.subst);
    String ph = makeSelfPh(preKey);
    BRecFn phRb = new BRecFn(d, ph, lv, np);
    Env e = c.env.with(d, phRb);
    for (SymbolNode u : r.getUnbdedQuantSymbols()) e.m.put(u, phRb);
    StringBuilder sig = new StringBuilder("V " + ph + "(V *s0, V *s1");
    for (String v : lv) sig.append(", ").append(liveParamDecl(v));
    Env be = new Env(e);
    List<String> blv = new ArrayList<>(lv);
    StringBuilder chk = new StringBuilder();
    int scope = ++fnScope;
    int svFresh = fresh;
    fresh = maxLiveSuffix(lv);
    int unitStart = codeUnits.size();
    String body;
    selfPhDepth++;
    try {
      for (int i = 0; i < ps.length; i++) {
        String dm = nm("_rd");
        chk.append("  V ").append(dm).append(" = ").append(evFnBody(bs[i], new Ctx(new Env(e), false, false, null, lv, -1L, 0L, scope, false, Map.of(), Map.of(), c.subst, c.en))).append(";\n");
        for (FormalParamNode p : ps[i]) {
          String pn = "_rp" + (fresh++);
          sig.append(", V ").append(pn);
          be.m.put(p, bv(pn));
          blv.add(pn);
          chk.append("  if (!set_mem(").append(dm).append(", ").append(pn).append(")) tl_fail(75, \"domain\");\n");
        }
      }
      sig.append(")");
      body = evFnBody(r.getArgs()[0], new Ctx(be, false, false, null, blv, -1L, 0L, scope, false, Map.of(), Map.of(), c.subst, c.en));
    } finally {
      selfPhDepth--;
      fresh = svFresh;
    }
    String rawSig = sig.toString();
    String rawDef = rawSig + " {\n  (void)s0; (void)s1;\n" + chk + "  return " + body + ";\n}\n";
    String normKey = "rf:" + (boxedMode ? "B:" : "T:") + rawSig.replace(ph, "__SELF__") + "\0" + rawDef.replace(ph, "__SELF__");
    String fn = canonId(usedUnitNames, "rf_" + safeShort(d.getName().toString()) + "_", normKey);
    patchNestedSelfPh(unitStart, ph, fn);
    String sigStr = rawSig.replace(ph, fn);
    String def = rawDef.replace(ph, fn);
    addUnit(new CodeUnit(fn, "rf:" + defBucketKey(d), UnitKind.OP, sigStr, def));
    return new BRecFn(d, fn, lv, np);
  }

  OpDefNode recFnOf(ExprOrOpArgNode arg, Ctx x) {
    if (!(arg instanceof OpApplNode fa) || fa.getArgs().length != 0) return null;
    SymbolNode s = fa.getOperator();
    Bind b = x.env.get(s);
    if (b instanceof BRecFn br) return br.def();
    if (b == null && s instanceof OpDefNode d && d.getKind() == UserDefinedOpKind && BuiltInOPs.getOpCode(d.getName()) == 0 && !isStd(d)) {
      Object o = tool.lookup(d, Context.Empty, false);
      OpDefNode dd = o instanceof OpDefNode od ? od : o instanceof tlc2.value.impl.Value && !(o instanceof FcnLambdaValue) ? null : d;
      if (dd != null && rfsBody(dd) != null) return dd;
    }
    return null;
  }

  String recFnDom(ExprOrOpArgNode arg, Ctx x) {
    OpDefNode dd = recFnOf(arg, x);
    if (dd == null) return null;
    OpApplNode r = rfsBody(dd);
    FormalParamNode[][] ps = r.getBdedQuantSymbolLists();
    ExprNode[] bs = r.getBdedQuantBounds();
    Ctx dc = x.env.get(dd) instanceof BRecFn ? x : new Ctx(new Env(null), x.primed, x.init, null, x.live, -1L, 0L, x.scope, false, Map.of(), Map.of(), x.subst, x.en);
    List<String> ds = new ArrayList<>();
    for (int i = 0; i < ps.length; i++) {
      String dv = ev(bs[i], dc);
      for (int j = 0; j < ps[i].length; j++) ds.add(dv);
    }
    if (ds.size() == 1) return ds.get(0);
    String arr = nm("_rd");
    StringBuilder b = new StringBuilder("({ V " + arr + "[" + ds.size() + "]; ");
    for (int i = 0; i < ds.size(); i++) b.append(arr).append("[").append(i).append("] = ").append(ds.get(i)).append("; ");
    return b.append("set_prod(").append(arr).append(", ").append(ds.size()).append("); })").toString();
  }

  String recFnApply(OpApplNode n, Ctx x) {
    ExprOrOpArgNode[] g = n.getArgs();
    if (!(g[0] instanceof OpApplNode fa) || fa.getArgs().length != 0) return null;
    SymbolNode s = fa.getOperator();
    Bind b = x.env.get(s);
    BRecFn r;
    if (b instanceof BRecFn br) r = br;
    else if (b == null && s instanceof OpDefNode d && d.getKind() == UserDefinedOpKind && BuiltInOPs.getOpCode(d.getName()) == 0 && !isStd(d)) {
      Object o = tool.lookup(d, Context.Empty, false);
      OpDefNode dd = o instanceof OpDefNode od ? od : o instanceof tlc2.value.impl.Value && !(o instanceof FcnLambdaValue) ? null : d;
      if (dd == null || rfsBody(dd) == null) return null;
      if (x.subst != null) {
        r = recFn(dd, new Ctx(new Env(null), false, false, null, new ArrayList<>(), -1L, 0L, 0, false, Map.of(), Map.of(), x.subst, x.en));
      } else {
        r = topRecFns.get(dd);
        if (r == null) {
          r = recFn(dd, new Ctx(new Env(null), false, false, null, new ArrayList<>()));
          topRecFns.put(dd, r);
        }
      }
    } else return null;
    ExprOrOpArgNode[] av;
    if (r.np() == 1) av = new ExprOrOpArgNode[] {g[1]};
    else if (g[1] instanceof OpApplNode ta && ta.getOperator() instanceof OpDefNode td && BuiltInOPs.getOpCode(td.getName()) == OPCODE_tup && ta.getArgs().length == r.np()) av = ta.getArgs();
    else throw refuse("recursive function " + r.def().getName() + " applied to an argument that is not a tuple of its arity", n);
    List<String> pre = new ArrayList<>(List.of(x.primed ? "s1" : "s0", x.primed ? "NULL" : "s1"));
    for (String v : r.live()) pre.add(liveArgExpr(v));
    return recCall(r.fn(), pre, av, x);
  }

  Ctx emitLets(LetInNode n, Ctx x, StringBuilder o) {
    Ctx c = x;
    OpDefNode[] lets = n.getLets();
    Set<SymbolNode> stLets = strict(n.getBody());
    boolean bodyPure = pureInCtx(n.getBody(), c);
    for (int li = 0; li < lets.length; li++) {
      OpDefNode d = lets[li];
      if (d.getInRecursive()) { c = letRec(d, c); continue; }
      if (rfsBody(d) != null) { BRecFn rb = recFn(d, c); c = c.env(c.env.with(d, rb)); continue; }
      if (d.getArity() == 0 && d.getBody() != null && letPrimed(n, d, c)) { c = c.env(c.env.with(d, new BExpr(d.getBody(), c.env, c.subst, null))); continue; }
      if (d.getArity() == 0 && d.getBody() != null && resolveInfFcn(d.getBody(), c.env, c.subst, 0) != null) {
        Env e = c.env.with(d, null);
        e.m.put(d, new BLet(d, e, c.subst, null));
        c = c.env(e);
        continue;
      }
      if (d.getArity() == 0 && d.getBody() != null && isLazyLet(d) && klSensitiveInCtx(d.getBody(), c, new HashSet<>(), 0)) {
        String m = nm("_L");
        o.append("V ").append(m).append(" = ").append(lztExpr(d.getBody(), c, lztFlagsExpr(d.getBody(), c, null))).append("; ");
        Env e = c.env.with(d, null);
        e.m.put(d, new BLet(d, e, c.subst, null, null, false, false, false, List.of(), m));
        c = new Ctx(e, c.primed, c.init, c.at, c.live, -1L, 0L, 0, false, Map.of(), Map.of(), c.subst, c.en).live(m);
        continue;
      }
      boolean lzTouch = d.getArity() == 0 && d.getBody() != null && (mayBeLazyInCtx(d.getBody(), c, new HashSet<>(), 0) || klSensitiveInCtx(d.getBody(), c, new HashSet<>(), 0));
      Lay sk = d.getArity() == 0 && stLets.contains(d) && !lzTouch && !exprHasLazyFcn(d.getBody()) && bodyPure && pureInCtx(d.getBody(), c) ? shapeOf(d.getBody(), c, 0) : null;
      if (sk != null) {
        String m = nm("_Lg"), f = m + "f";
        Lay ul = emitAggTmp(sk, m, d.getBody(), c, o, f);
        c = c.env(c.env.with(d, new BLoc(new Loc(ul, m, "0", -1, false))));
        continue;
      }
      String t;
      if (NOFAST && d.getArity() == 0) {
        Env e = c.env.with(d, null);
        e.m.put(d, new BLet(d, e, c.subst, null, c.at));
        c = c.env(e);
      } else if (d.getArity() == 0 && !lzTouch && (t = thunk(d.getBody(), c, o, LETMIN)) != null) {
        Env e = c.env.with(d, null);
        e.m.put(d, new BLet(d, e, c.subst, t + "->memo", t, c.primed, c.init, lastS1, lastDeps));
        c = new Ctx(e, c.primed, c.init, c.at, c.live, -1L, 0L, 0, false, Map.of(), Map.of(), c.subst, c.en).live(t + "->memo");
      } else if (d.getArity() == 0) {
        String m = nm("_L");
        o.append("V ").append(m).append(" = VNONE; ");
        Env e = c.env.with(d, null);
        BLet bl = new BLet(d, e, c.subst, m, c.at);
        e.m.put(d, bl);
        c = new Ctx(e, c.primed, c.init, c.at, c.live, -1L, 0L, 0, false, Map.of(), Map.of(), c.subst, c.en).live(m);
      } else {
        Env e = c.env.with(d, null);
        e.m.put(d, new BLetFn(d, e, c.subst));
        c = c.env(e);
      }
    }
    return c;
  }

  String letIn(LetInNode n, Ctx x, boolean asInt) {
    StringBuilder o = new StringBuilder("({ ");
    Ctx c = emitLets(n, x, o);
    o.append(asInt ? iv(n.getBody(), c) : ev(n.getBody(), c)).append("; })");
    return o.toString();
  }

  final Map<SemanticNode, String> hoisted = new HashMap<>();
  final Map<SemanticNode, Boolean> pureMemo = new HashMap<>();
  boolean inHoist;

  String hoist(OpApplNode n, Ctx x) {
    if (inWork || NOFAST || inHoist || x.subst != null || levelOfNode(n) != 0 || (specHasLazyFcn && exprHasLazyFcn(n))) return null;
    SymbolNode op = n.getOperator();
    if (!(op instanceof OpDefNode d)) return null;
    ExprOrOpArgNode[] g = n.getArgs();
    if (g.length == 0 && (d.getKind() == BuiltInKind || BuiltInOPs.getOpCode(d.getName()) == 0)) return null;
    String c = hoisted.get(n);
    if (c != null) return c + "()";
    LinkedHashMap<SymbolNode, Bind> caps = new LinkedHashMap<>();
    if (!captures(n, x, caps, -1) || !caps.isEmpty()) return null;
    Boolean p = pureMemo.get(n);
    if (p == null) { p = pure(n, new HashSet<>()) && stateFree(n, new HashSet<>()); pureMemo.put(n, p); }
    if (!p) return null;
    int svFresh = fresh;
    fresh = 0;
    inHoist = true;
    String body;
    try {
      body = evAppl(n, new Ctx(new Env(null), false, false, null, new ArrayList<>()));
    } finally {
      inHoist = false;
      fresh = svFresh;
    }
    c = canonId(usedUnitNames, "ch_", "ch:" + body);
    hoisted.put(n, c);
    String sig = "V " + c + "(void)";
    String def = sig + " {\n  static V _m = VNONE;\n  V *s0 = NULL, *s1 = NULL; (void)s0; (void)s1;\n  V m = __atomic_load_n(&_m, __ATOMIC_ACQUIRE);\n  if (m == VNONE) { int sv = tl_transient; tl_transient = 0; m = tl_persist(" + body + "); tl_transient = sv; __atomic_store_n(&_m, m, __ATOMIC_RELEASE); }\n  return m;\n}\n";
    addUnit(new CodeUnit(c, c, UnitKind.OP, sig, def));
    return c + "()";
  }

  int icCount;
  int nop;

  String evFnBody(SemanticNode b, Ctx x) {
    s0Unsure++;
    try {
      return ev(b, x);
    } finally {
      s0Unsure--;
    }
  }

  String opFn(OpDefNode d) {
    String f = opFns.get(d);
    if (f != null) return f;
    String key = "op:" + (boxedMode ? "B:" : "T:") + defKey(d);
    f = canonUniqueId(usedUnitNames, "op_" + safeShort(d.getName().toString()) + "_", key);
    opFns.put(d, f);
    FormalParamNode[] ps = d.getParams();
    boolean[] lz = lazyParams(d);
    boolean ep = epMemo(d);
    List<String> mk = ep ? null : memoKey(d, lz);
    boolean inl = !ep && mk == null && !d.getInRecursive() && d.getBody() != null && work(d.getBody(), new HashSet<>(), 0) <= 4;
    StringBuilder sig = new StringBuilder("V " + f + "(V *s0, V *s1");
    Env e = new Env(null);
    List<String> lv = new ArrayList<>();
    for (int i = 0; i < ps.length; i++) {
      if (lz[i]) {
        String c = "_Ap" + i;
        sig.append(", tl_th *").append(c);
        e.m.put(ps[i], new BThunk(c));
        lv.add(c + "->memo");
        continue;
      }
      String c = "p" + i;
      sig.append(", V ").append(c);
      e.m.put(ps[i], isLazyParam(ps[i]) ? new BLzt(c) : bv(c));
      lv.add(c);
    }
    sig.append(")");
    int svFresh = fresh;
    fresh = maxLiveSuffix(lv);
    String body;
    try {
      Ctx x = new Ctx(e, false, false, null, lv);
      body = evFnBody(d.getBody(), x);
    } finally {
      fresh = svFresh;
    }
    String sigStr = sig.toString();
    StringBuilder def = new StringBuilder();
    def.append(sigStr).append(" {\n  (void)s0; (void)s1;\n  TL_ENTER(").append(site("operator " + d.getName())).append(");\n");
    if (ep) {
      def.append("  static __thread uint64_t _eg = 0;\n  static __thread V _ev = 0;\n");
      boolean lzEp = specHasLazyFcn && (lazyOps.containsKey(d) || exprHasLazyFcn(d.getBody()));
      if (lzEp) {
        def.append("#ifdef TLAC_LAZY_FCN\n  static __thread uint64_t _egl = 0;\n  static __thread V _evl = 0;\n");
        def.append("  if (tl_keep_lazy && tl_transient && tl_phase == PH_NEXT && !tl_no_cache && s0 == tl_ep_s0 && _egl == tl_ep_gen) { if ((_evl & VT) && (tl_ta[(size_t)(_evl & VIDX) << 2] & F_HAS_LAZY)) { tl_any_lazy = 1; tl_lazy_min = 0; } return TL_RET(_evl); }\n#endif\n");
      }
      def.append("  if (").append(lzEp ? "!tl_keep_lazy && " : "").append("tl_transient && tl_phase == PH_NEXT && s0 == tl_ep_s0 && _eg == tl_ep_gen) return TL_RET(_ev);\n");
      def.append("  V _er = ").append(body).append(";\n");
      if (lzEp) {
        def.append("#ifdef TLAC_LAZY_FCN\n  if (tl_keep_lazy && tl_transient && tl_phase == PH_NEXT && !tl_no_cache && s0 == tl_ep_s0) { V _pe = tl_ep_pin_lz(_er); if (_pe != VNONE) { _er = _pe; if ((_er & VT) && (tl_ta[(size_t)(_er & VIDX) << 2] & F_HAS_LAZY)) { tl_any_lazy = 1; tl_lazy_min = 0; } _egl = tl_ep_gen; _evl = _er; } }\n#endif\n");
      }
      def.append("  if (").append(lzEp ? "!tl_keep_lazy && !VHASLAZY(_er) && " : "").append("tl_transient && tl_phase == PH_NEXT && s0 == tl_ep_s0) { _er = tl_ep_pin(_er); _eg = tl_ep_gen; _ev = _er; }\n");
      def.append("  return TL_RET(_er);\n}\n");
    } else if (mk != null) {
      def.append("  static __thread tl_mc _mc = {0};\n");
      int np = work(d.getBody(), new HashSet<>(), 0) >= 32 ? ps.length : 0;
      boolean eagerMemo = false;
      if (specHasLazyFcn && !lazyOps.containsKey(d) && !exprHasLazyFcn(d.getBody())) {
        eagerMemo = true;
        for (FormalParamNode p : ps) if (p.getArity() > 0 || lazyFormalParams.containsKey(p)) { eagerMemo = false; break; }
      }
      String mg = eagerMemo ? "tl_memo_getp_eager" : "tl_memo_getp";
      String mp = eagerMemo ? "tl_memo_put_eager" : "tl_memo_put";
      def.append("  V _mk[] = {").append(String.join(", ", mk)).append("}, *_me, _mr = ").append(mg).append("(&_mc, ").append(mk.size()).append(", ").append(np).append(", _mk, &_me);\n");
      for (int i = 0; i < ps.length; i++) def.append(lz[i] ? "  if (_Ap" + i + "->memo != VNONE) _Ap" + i + "->memo = _mk[" + i + "];\n" : "  p" + i + " = _mk[" + i + "];\n");
      def.append("  if (_mr != VNONE) return TL_RET(_mr);\n");
      def.append("  return TL_RET(").append(mp).append("(&_mc, _me, ").append(mk.size()).append(", _mk, ").append(body).append("));\n}\n");
    } else def.append("  return TL_RET(").append(body).append(");\n}\n");
    addUnit(new CodeUnit(f, "op:" + defBucketKey(d) + (boxedMode ? ":B" : ":T"), UnitKind.OP, sigStr, def.toString(), "", null, inl));
    return f;
  }

  boolean epMemo(OpDefNode d) {
    if (NOFAST || d.getArity() != 0 || d.getBody() == null || vars.length == 0 || !pure(d.getBody(), new HashSet<>(), SIDE_EFFECTS)) return false;
    Set<Integer> rv = new TreeSet<>();
    return readVars(d.getBody(), new HashSet<>(), rv) && rv.size() == vars.length && work(d.getBody(), new HashSet<>(), 0) >= 1;
  }

  void collectRecCallees(SemanticNode n, Set<OpDefNode> out, int depth) {
    if (n == null || depth > 40) return;
    if (n instanceof LabelNode l) { collectRecCallees(l.getBody(), out, depth + 1); return; }
    if (n instanceof SubstInNode s) {
      for (Subst u : s.getSubsts()) collectRecCallees(u.getExpr(), out, depth + 1);
      collectRecCallees(s.getBody(), out, depth + 1);
      return;
    }
    if (n instanceof LetInNode l) {
      for (OpDefNode ld : l.getLets()) if (ld.getBody() != null) collectRecCallees(ld.getBody(), out, depth + 1);
      collectRecCallees(l.getBody(), out, depth + 1);
      return;
    }
    if (n instanceof OpArgNode oa) {
      if (oa.getOp() instanceof OpDefNode od) {
        OpDefNode dd = resolveOpDef(od);
        if (dd.getName().toString().equals("LAMBDA")) collectRecCallees(dd.getBody(), out, depth + 1);
        else if (dd.getKind() == UserDefinedOpKind && !isStd(dd) && dd.getBody() != null) out.add(dd);
      } else if (oa.getOp() instanceof OpDeclNode cd && cd.getKind() == ConstantDeclKind) {
        Object o = tool.lookup(cd, Context.Empty, false);
        OpDefNode dd = o instanceof OpDefNode od ? od : cfgOverrideOp(cd);
        if (dd != null && dd.getBody() != null) out.add(dd);
      }
      return;
    }
    if (!(n instanceof OpApplNode a)) return;
    SymbolNode op = a.getOperator();
    if (op instanceof OpDeclNode cd && cd.getKind() == ConstantDeclKind) {
      Object o = tool.lookup(cd, Context.Empty, false);
      OpDefNode dd = o instanceof OpDefNode od ? od : cfgOverrideOp(cd);
      if (dd != null && dd.getBody() != null) out.add(dd);
    } else if (op instanceof OpDefNode od && BuiltInOPs.getOpCode(od.getName()) == 0 && od.getKind() == UserDefinedOpKind && !isStd(od)) {
      OpDefNode dd = resolveOpDef(od);
      if (dd.getBody() != null) out.add(dd);
    }
    for (ExprOrOpArgNode g : a.getArgs()) if (g != null) collectRecCallees(g, out, depth + 1);
    ExprNode[] bs = a.getBdedQuantBounds();
    if (bs != null) for (ExprNode b : bs) collectRecCallees(b, out, depth + 1);
  }

  int recCallCount(SemanticNode n, Set<OpDefNode> scc, int depth) {
    if (n == null) return 0;
    if (depth > 40) return 2;
    if (n instanceof LabelNode l) return recCallCount(l.getBody(), scc, depth + 1);
    if (n instanceof SubstInNode s) return 2;
    if (n instanceof LetInNode l) {
      int c = 0;
      for (OpDefNode ld : l.getLets()) {
        if (ld.getBody() == null) continue;
        int lc = recCallCount(ld.getBody(), scc, depth + 1);
        if (lc > 0 && (ld.getArity() > 0 || ld.getInRecursive())) return 2;
        c = Math.min(2, c + lc);
      }
      return Math.min(2, c + recCallCount(l.getBody(), scc, depth + 1));
    }
    if (n instanceof OpArgNode oa) {
      if (oa.getOp() instanceof OpDefNode od) {
        OpDefNode dd = resolveOpDef(od);
        if (dd.getName().toString().equals("LAMBDA")) return recCallCount(dd.getBody(), scc, depth + 1) > 0 ? 2 : 0;
        if (scc.contains(dd)) return 2;
      } else if (oa.getOp() instanceof OpDeclNode cd && cd.getKind() == ConstantDeclKind) {
        Object o = tool.lookup(cd, Context.Empty, false);
        OpDefNode dd = o instanceof OpDefNode od ? od : cfgOverrideOp(cd);
        if (dd != null && scc.contains(dd)) return 2;
      }
      return 0;
    }
    if (!(n instanceof OpApplNode a)) return 0;
    SymbolNode op = a.getOperator();
    ExprOrOpArgNode[] g = a.getArgs();
    if (op instanceof FormalParamNode && g.length > 0) return 2;
    int bc = 0;
    ExprNode[] bs = a.getBdedQuantBounds();
    if (bs != null) for (ExprNode b : bs) bc = Math.min(2, bc + recCallCount(b, scc, depth + 1));
    if (bc >= 2) return 2;
    if (op instanceof OpDefNode od) {
      int oc = BuiltInOPs.getOpCode(od.getName());
      if (oc == OPCODE_ite) {
        int c0 = recCallCount(g[0], scc, depth + 1);
        int c1 = recCallCount(g[1], scc, depth + 1);
        int c2 = recCallCount(g[2], scc, depth + 1);
        return Math.min(2, bc + c0 + Math.max(c1, c2));
      }
      if (oc == OPCODE_case) {
        int gs = 0, mx = 0;
        for (ExprOrOpArgNode p : g) {
          ExprOrOpArgNode[] pa = ((OpApplNode) p).getArgs();
          if (pa[0] != null) gs = Math.min(2, gs + recCallCount(pa[0], scc, depth + 1));
          mx = Math.max(mx, recCallCount(pa[1], scc, depth + 1));
        }
        return Math.min(2, bc + gs + mx);
      }
      switch (oc) {
      case OPCODE_be: case OPCODE_bf: case OPCODE_bc: case OPCODE_sso: case OPCODE_soa:
      case OPCODE_fc: case OPCODE_nrfs: case OPCODE_rfs: case OPCODE_ue: case OPCODE_uf: case OPCODE_uc: {
        for (ExprOrOpArgNode x : g) if (recCallCount(x, scc, depth + 1) > 0) return 2;
        return bc;
      }
      default: break;
      }
      int self = 0;
      if (oc == 0 && od.getKind() == UserDefinedOpKind && !isStd(od) && scc.contains(resolveOpDef(od))) self = 1;
      int ac = bc + self;
      for (ExprOrOpArgNode x : g) {
        if (x != null) ac = Math.min(2, ac + recCallCount(x, scc, depth + 1));
        if (ac >= 2) return 2;
      }
      return ac;
    }
    int self = 0;
    if (op instanceof OpDeclNode cd && cd.getKind() == ConstantDeclKind) {
      Object o = tool.lookup(cd, Context.Empty, false);
      OpDefNode dd = o instanceof OpDefNode od ? od : cfgOverrideOp(cd);
      if (dd != null && scc.contains(dd)) self = 1;
    }
    int ac = bc + self;
    for (ExprOrOpArgNode x : g) {
      if (x != null) ac = Math.min(2, ac + recCallCount(x, scc, depth + 1));
      if (ac >= 2) return 2;
    }
    return ac;
  }

  boolean isLinearRec(OpDefNode d) {
    if (!d.getInRecursive() || d.getBody() == null) return false;
    Map<OpDefNode, Set<OpDefNode>> adj = new HashMap<>();
    ArrayDeque<OpDefNode> q = new ArrayDeque<>();
    Set<OpDefNode> reach = new HashSet<>();
    q.add(d);
    reach.add(d);
    while (!q.isEmpty()) {
      OpDefNode u = q.poll();
      Set<OpDefNode> cs = new HashSet<>();
      if (u.getBody() != null) collectRecCallees(u.getBody(), cs, 0);
      adj.put(u, cs);
      for (OpDefNode v : cs) if (reach.add(v)) q.add(v);
    }
    Map<OpDefNode, Set<OpDefNode>> rev = new HashMap<>();
    for (Map.Entry<OpDefNode, Set<OpDefNode>> e : adj.entrySet())
      for (OpDefNode v : e.getValue()) rev.computeIfAbsent(v, k -> new HashSet<>()).add(e.getKey());
    Set<OpDefNode> scc = new HashSet<>();
    boolean cyclic = false;
    ArrayDeque<OpDefNode> rq = new ArrayDeque<>();
    for (OpDefNode p : rev.getOrDefault(d, Set.of())) {
      cyclic = true;
      if (scc.add(p)) rq.add(p);
    }
    if (!cyclic) return false;
    while (!rq.isEmpty()) {
      OpDefNode u = rq.poll();
      for (OpDefNode p : rev.getOrDefault(u, Set.of())) if (scc.add(p)) rq.add(p);
    }
    scc.add(d);
    for (OpDefNode o : scc) {
      for (FormalParamNode p : o.getParams()) if (p.getArity() > 0) return false;
      if (recCallCount(o.getBody(), scc, 0) > 1) return false;
    }
    return true;
  }

  List<String> memoKey(OpDefNode d, boolean[] lz) {
    if (NOFAST || d.getBody() == null || !pure(d.getBody(), new HashSet<>(), SIDE_EFFECTS)) return null;
    if (d.getInRecursive() && isLinearRec(d)) return null;
    Set<Integer> rv = new TreeSet<>();
    if (!readVars(d.getBody(), new HashSet<>(), rv) || (d.getArity() == 0 && rv.isEmpty()) || work(d.getBody(), new HashSet<>(), 0) < (d.getArity() == 0 ? 1 : 4)) return null;
    List<String> k = new ArrayList<>();
    for (int i = 0; i < lz.length; i++) k.add(lz[i] ? "_Ap" + i + "->memo" : "p" + i);
    for (int v : rv) {
      if (boxedMode) { k.add("s0[" + v + "]"); continue; }
      int n = agg(v) ? vlay[v].n : 1;
      for (int j = 0; j < n; j++) k.add("s0[" + (vbase[v] + j) + "]");
    }
    return k.size() <= 16 ? k : null;
  }

  boolean readVars(SemanticNode n, Set<OpDefNode> seen, Set<Integer> out) {
    if (n instanceof LabelNode l) return readVars(l.getBody(), seen, out);
    if (n instanceof SubstInNode s) return isSimpleSubst(s, null) && readVars(s.getBody(), seen, out);
    if (n instanceof LetInNode l) {
      for (OpDefNode d : l.getLets()) if (d.getBody() != null && !readVars(d.getBody(), seen, out)) return false;
      return readVars(l.getBody(), seen, out);
    }
    if (n instanceof OpArgNode oa) return readVarsOpSym(oa.getOp(), seen, out);
    if (!(n instanceof OpApplNode a)) return true;
    SymbolNode op = a.getOperator();
    if (op instanceof FormalParamNode && a.getArgs().length > 0) return false;
    if (op instanceof ThmOrAssumpDefNode td) {
      ExprNode tb = thmBody(td);
      if (tb != null && !readVars(tb, seen, out)) return false;
    }
    if (op instanceof OpDeclNode d) {
      if (d.getKind() == VariableDeclKind) { Integer i = varIndex.get(d); if (i == null) return false; out.add(i); }
      else if (d.getKind() == ConstantDeclKind) {
        Object o = tool.lookup(d, Context.Empty, false);
        OpDefNode dd = o instanceof OpDefNode od ? od : cfgOverrideOp(d);
        if (dd != null && dd.getBody() != null && seen.add(dd) && !readVars(dd.getBody(), seen, out)) return false;
      } else return false;
    }
    if (op instanceof OpDefNode d) {
      int oc = BuiltInOPs.getOpCode(d.getName());
      if (oc == OPCODE_prime || oc == OPCODE_enabled || oc == OPCODE_unchanged || oc == OPCODE_sa || oc == OPCODE_aa) return false;
      if (oc == 0 && d.getKind() == UserDefinedOpKind && !isStd(d)) {
        Object o = tool.lookup(d, Context.Empty, false);
        OpDefNode dd = o instanceof OpDefNode od ? od : cfgOverrideOp(d);
        if (dd == null) dd = d;
        if (dd.getBody() != null && seen.add(dd) && !readVars(dd.getBody(), seen, out)) return false;
      }
    }
    for (ExprOrOpArgNode g : a.getArgs()) if (g != null && !(g instanceof OpArgNode) && !readVars(g, seen, out)) return false;
    for (ExprOrOpArgNode g : a.getArgs()) if (g instanceof OpArgNode oa && !readVarsOpSym(oa.getOp(), seen, out)) return false;
    ExprNode[] bs = a.getBdedQuantBounds();
    if (bs != null) for (ExprNode b : bs) if (!readVars(b, seen, out)) return false;
    return true;
  }

  boolean readVarsOpSym(SymbolNode os, Set<OpDefNode> seen, Set<Integer> out) {
    if (os instanceof FormalParamNode) return false;
    if (os instanceof OpDeclNode cd) {
      if (cd.getKind() == VariableDeclKind) { Integer i = varIndex.get(cd); if (i == null) return false; out.add(i); return true; }
      if (cd.getKind() == ConstantDeclKind) {
        Object o = tool.lookup(cd, Context.Empty, false);
        OpDefNode dd = o instanceof OpDefNode od ? od : cfgOverrideOp(cd);
        return dd == null || dd.getBody() == null || !seen.add(dd) || readVars(dd.getBody(), seen, out);
      }
      return false;
    }
    if (os instanceof OpDefNode od) {
      int oc = BuiltInOPs.getOpCode(od.getName());
      if (oc == OPCODE_prime || oc == OPCODE_enabled || oc == OPCODE_unchanged || oc == OPCODE_sa || oc == OPCODE_aa) return false;
      if (oc == 0 && od.getKind() == UserDefinedOpKind && !isStd(od)) {
        Object o = tool.lookup(od, Context.Empty, false);
        OpDefNode dd = o instanceof OpDefNode ood ? ood : cfgOverrideOp(od);
        if (dd == null) dd = od;
        return dd.getBody() == null || !seen.add(dd) || readVars(dd.getBody(), seen, out);
      }
    }
    return true;
  }

  int work(SemanticNode n, Set<OpDefNode> seen, int depth) {
    if (depth > 40) return 100;
    if (n instanceof LabelNode l) return work(l.getBody(), seen, depth + 1);
    if (n instanceof SubstInNode s) return work(s.getBody(), seen, depth + 1);
    if (n instanceof LetInNode l) {
      int w = work(l.getBody(), seen, depth + 1);
      for (OpDefNode d : l.getLets()) if (d.getBody() != null) w += work(d.getBody(), seen, depth + 1);
      return w;
    }
    if (!(n instanceof OpApplNode a)) return 0;
    int w = 0;
    SymbolNode op = a.getOperator();
    if (op instanceof OpDefNode d) {
      int oc = BuiltInOPs.getOpCode(d.getName());
      switch (oc) {
      case OPCODE_fa: case OPCODE_rs: case OPCODE_domain: w += 1; break;
      case OPCODE_se: case OPCODE_tup: case OPCODE_rc: w += a.getArgs().length > 0 ? 1 : 0; break;
      case 0:
        if (d.getKind() == UserDefinedOpKind && !isStd(d)) {
          Object o = tool.lookup(d, Context.Empty, false);
          OpDefNode dd = o instanceof OpDefNode od ? od : d;
          if (dd.getBody() != null && (dd.getInRecursive() || !seen.add(dd))) w += 4;
          else if (dd.getBody() != null) w += 1 + work(dd.getBody(), seen, depth + 1);
        } else if (isStd(d)) {
          String sn = d.getName().toString();
          w += sn.equals("Len") || sn.equals("Head") ? 1 : IARITH.contains(sn) || sn.equals("<") || sn.equals(">") || sn.equals("\\leq") || sn.equals("\\geq") || sn.equals("..") ? 0 : 3;
        }
        break;
      case OPCODE_cl: case OPCODE_land: case OPCODE_dl: case OPCODE_lor: case OPCODE_lnot: case OPCODE_implies: case OPCODE_equiv:
      case OPCODE_eq: case OPCODE_noteq: case OPCODE_ite: case OPCODE_case: case OPCODE_nop: case OPCODE_in: case OPCODE_notin: break;
      default: w += 4;
      }
    }
    for (ExprOrOpArgNode g : a.getArgs()) if (g != null) w += work(g, seen, depth + 1);
    ExprNode[] bs = a.getBdedQuantBounds();
    if (bs != null) for (ExprNode b : bs) w += work(b, seen, depth + 1);
    return w;
  }

  String list(ExprOrOpArgNode[] g, Ctx x, String arr) {
    StringBuilder b = new StringBuilder();
    for (int i = 0; i < g.length; i++) b.append(arr).append("[").append(i).append("] = ").append(ev(g[i], x)).append("; ");
    return b.toString();
  }

  String stdCore(String s, IntFunction<String> v, IntFunction<String> ivf) {
    String af = arithFn(s);
    if (af != null) return "v_int(" + af + "(" + ivf.apply(0) + ", " + ivf.apply(1) + "))";
    String co = cmpOp(s);
    if (co != null) return "v_bool((" + ivf.apply(0) + " " + co + " " + ivf.apply(1) + "))";
    return switch (s) {
      case "-." -> "v_int(i_neg(" + ivf.apply(0) + "))";
      case ".." -> "v_interval(" + ivf.apply(0) + ", " + ivf.apply(1) + ")";
      case "Seq" -> "set_seqs(" + v.apply(0) + ")";
      case "Len" -> "v_int(seq_len(" + v.apply(0) + "))";
      case "\\o", "\\circ" -> "seq_concat(" + v.apply(0) + ", " + v.apply(1) + ")";
      case "Append" -> "seq_append(" + v.apply(0) + ", " + v.apply(1) + ")";
      case "Head" -> "seq_head(" + v.apply(0) + ")";
      case "Tail" -> "seq_tail(" + v.apply(0) + ")";
      case "Cardinality" -> "v_int(set_card(" + v.apply(0) + "))";
      case "IsFiniteSet" -> "tl_isfinite(" + v.apply(0) + ")";
      case "Permutations" -> "tl_permutations(" + v.apply(0) + ")";
      case ":>" -> "({ V _k = " + v.apply(0) + ", _v = " + v.apply(1) + "; mk_fcn(&_k, &_v, 1); })";
      case "@@" -> "tl_merge(" + v.apply(0) + ", " + v.apply(1) + ")";
      default -> null;
    };
  }

  String std(OpDefNode d, ExprOrOpArgNode[] g, Ctx x, SemanticNode n) {
    String s = d.getName().toString();
    switch (s) {
    case "@@": return seqDom(g[0], g[1], x) ? seqVV("tl_merge", g[0], g[1], x) : "tl_merge(" + ev(g[0], x) + ", " + ev(g[1], x) + ")";
    case "Nat": return "mk_lazy(L_NAT, NULL, 0)";
    case "Int": return "mk_lazy(L_INT, NULL, 0)";
    case "Tail":
      if (!NOFAST && g[0] instanceof OpApplNode ta && ta.getOperator() instanceof OpDefNode td && isStd(td) && td.getName().toString().equals("Append"))
        return seqDom(ta.getArgs()[0], ta.getArgs()[1], x) ? seqVV("seq_tail_append", ta.getArgs()[0], ta.getArgs()[1], x) : "seq_tail_append(" + ev(ta.getArgs()[0], x) + ", " + ev(ta.getArgs()[1], x) + ")";
      break;
    case "SubSeq":
      if (seqDomAny(g, x)) {
        String o0 = nm("_o"), o1 = nm("_o"), o2 = nm("_o");
        return "({ V " + o0 + " = " + ev(g[0], x) + "; int64_t " + o1 + " = " + iv(g[1], x) + "; int64_t " + o2 + " = " + iv(g[2], x) + "; seq_subseq(" + o0 + ", " + o1 + ", " + o2 + "); })";
      }
      return "seq_subseq(" + ev(g[0], x) + ", " + iv(g[1], x) + ", " + iv(g[2], x) + ")";
    case "SelectSeq": {
      String sq = nm("_sq"), i = nm("_i"), w = nm("_w"), buf = nm("_b"), mk = nm("_m"), e = nm("_x");
      ResolvedOpArg roa = resolveOpArg(new BOpArg(g[1], x.env, x.subst), 1, n, true);
      if (roa.oc() != 0 || roa.mv() != null)
        return "({ V " + sq + " = " + ev(g[0], x) + "; if (VK(" + sq + ") == K_STR) " + sq + " = tl_str_tup(" + sq + "); int64_t " + i + "_n = seq_len(" + sq + "); if (" + i + "_n > 0) tl_fail(75, \"SelectSeq\"); VEMPTY_SEQ; })";
      Ctx c = x.live(sq, e);
      String test = "truth(" + applyOpArgVals(roa, new String[] {e}, c, n) + ")";
      String rm = nm("_rm");
      return "({ V " + sq + " = " + ev(g[0], x) + "; if (VK(" + sq + ") == K_STR) " + sq + " = tl_str_tup(" + sq + "); int64_t " + i + "_n = seq_len(" + sq + ");" + (specHasLazyFcn ? " if (VLAZYF(" + sq + ")) " + sq + " = fcn_force(" + sq + ");" : "") + " size_t " + mk + " = tmp_mark(); V *" + buf
          + " = tmp_alloc(" + i + "_n + 1); size_t " + w + " = 0; for (int64_t " + i + " = 0; " + i + " < " + i + "_n; " + i + "++) { V " + e
          + " = VD(" + sq + ")[" + i + "_n + " + i + "]; uint64_t " + rm + " = TL_MARK(); int " + rm + "_t = " + test + "; " + rel(rm, x.live)
          + "if (" + rm + "_t) " + buf + "[" + w + "++] = " + e + "; } V " + sq + "_r = mk_seq(" + buf
          + ", " + w + "); tmp_release(" + mk + "); " + sq + "_r; })";
    }
    case "Cardinality": {
      String fc = filterCardIv(g[0], x);
      if (fc != null) return "v_int(" + fc + ")";
      break;
    }
    case "Assert":
      if (seqDom(g[0], g[1], x)) {
        String o0 = nm("_o"), o1 = nm("_o");
        return "({ V " + o0 + " = " + ev(g[0], x) + "; V " + o1 + " = " + ev(g[1], x) + "; tl_assert(" + o0 + ", " + o1 + "); VTRUE; })";
      }
      return "({ tl_assert(" + ev(g[0], x) + ", " + ev(g[1], x) + "); VTRUE; })";
    case "Print": return "({ V _po = " + ev(g[0], x) + "; V _pv = " + ev(g[1], x) + "; tl_print(stdout, _po); printf(\"  \"); tl_print(stdout, _pv); printf(\"\\n\"); _pv; })";
    case "PrintT": return "({ tl_print(stdout, " + ev(g[0], x) + "); printf(\"\\n\"); VTRUE; })";
    case "TLCEval": return ev(g[0], x);
    case "SortSeq": {
      String sq = nm("_sq"), i = nm("_i"), j = nm("_j"), buf = nm("_b"), mk = nm("_m"), a = nm("_a"), b = nm("_b2"), rm = nm("_rm");
      ResolvedOpArg roa = resolveOpArg(new BOpArg(g[1], x.env, x.subst), 2, n, true);
      Ctx c = x.live(sq, a, b);
      String cmp = roa.oc() != 0 ? "({ tl_fail(75, \"SortSeq\"); 0; })" : "truth(" + applyOpArgVals(roa, new String[] {a, b}, c, n) + ")";
      return "({ V " + sq + " = " + ev(g[0], x) + "; if (VK(" + sq + ") == K_STR) " + sq + " = tl_str_tup(" + sq + "); int64_t " + i + "_n = seq_len(" + sq + ");" + (specHasLazyFcn ? " if (VLAZYF(" + sq + ")) " + sq + " = fcn_force(" + sq + ");" : "") + " V " + sq + "_r = VEMPTY_SEQ; if (" + i + "_n > 0) { size_t " + mk + " = tmp_mark(); V *" + buf + " = tmp_alloc(" + i + "_n); " + buf + "[0] = VD(" + sq + ")[" + i + "_n]; for (int64_t " + i + " = 1; " + i + " < " + i + "_n; " + i + "++) { int64_t " + j + " = " + i + "; V " + a + " = VD(" + sq + ")[" + i + "_n + " + i + "]; while (" + j + " > 0) { V " + b + " = " + buf + "[" + j + " - 1]; uint64_t " + rm + " = TL_MARK(); int " + rm + "_t = " + cmp + "; " + rel(rm, x.live, sq) + "if (!" + rm + "_t) break; " + buf + "[" + j + "] = " + b + "; " + j + "--; } " + buf + "[" + j + "] = " + a + "; } " + sq + "_r = mk_seq(" + buf + ", (size_t)" + i + "_n); tmp_release(" + mk + "); } " + sq + "_r; })";
    }
    case "ToString": {
      if (tsSafe(g[0], x, Map.of(), 0)) return "tl_tostring(" + ev(g[0], x) + ")";
      String rr = toStrRec(g[0], x, 0);
      if (rr != null) return rr;
      throw refuse("ToString of a value whose TLC form tlac cannot determine", n);
    }
    case "Any": return anyVal();
    default:
    }
    if (g.length == 2 && seqDom(g[0], g[1], x)) {
      String af = arithFn(s);
      if (af != null) {
        String o1 = nm("_o"), o2 = nm("_o");
        return "({ int64_t " + o1 + " = " + iv(g[0], x) + "; int64_t " + o2 + " = " + iv(g[1], x) + "; v_int(" + af + "(" + o1 + ", " + o2 + ")); })";
      }
      String co = cmpOp(s);
      if (co != null) {
        String o1 = nm("_o"), o2 = nm("_o");
        return "({ int64_t " + o1 + " = " + iv(g[0], x) + "; int64_t " + o2 + " = " + iv(g[1], x) + "; v_bool(" + o1 + " " + co + " " + o2 + "); })";
      }
      if (s.equals("..")) {
        String o1 = nm("_o"), o2 = nm("_o");
        return "({ int64_t " + o1 + " = " + iv(g[0], x) + "; int64_t " + o2 + " = " + iv(g[1], x) + "; v_interval(" + o1 + ", " + o2 + "); })";
      }
      if (s.equals("\\o") || s.equals("\\circ")) return seqVV("seq_concat", g[0], g[1], x);
      if (s.equals("Append")) return seqVV("seq_append", g[0], g[1], x);
    }
    String r = stdCore(s, i -> ev(g[i], x), i -> iv(g[i], x));
    if (r != null) return r;
    throw refuse("standard operator " + s, n);
  }

  String toStrRec(ExprOrOpArgNode e, Ctx x, int depth) {
    if (depth > 16) return null;
    if (e instanceof LabelNode l) return toStrRec(unlabel(l), x, depth + 1);
    if (e instanceof SubstInNode s) return toStrRec(s.getBody(), pushSubst(s, x), depth + 1);
    if (!(e instanceof OpApplNode a)) return null;
    SymbolNode op = a.getOperator();
    ExprOrOpArgNode[] g = a.getArgs();
    if (op instanceof OpDeclNode od && g.length == 0 && x.subst != null) {
      Bind sb = lookupSubst(od, x);
      if (sb instanceof BSubst bs) return toStrRec(bs.e(), x.withSubst(bs.env(), bs.subst()), depth + 1);
      return null;
    }
    if (!(op instanceof OpDefNode d)) return null;
    int oc = BuiltInOPs.getOpCode(d.getName());
    if (oc == OPCODE_rc && g.length > 0) {
      Set<String> seen = new HashSet<>();
      for (int i = 0; i < g.length; i++) {
        if (!(g[i] instanceof OpApplNode p && p.getArgs().length == 2 && p.getArgs()[0] instanceof StringNode sn)) return null;
        if (!seen.add(sn.getRep().toString()) || !tsSafe(p.getArgs()[1], x, Map.of(), 0)) return null;
      }
      String k = nm("_k"), v = nm("_v");
      StringBuilder o = new StringBuilder("({ V " + k + "[" + g.length + "], " + v + "[" + g.length + "]; ");
      for (int i = 0; i < g.length; i++) {
        ExprOrOpArgNode[] pa = ((OpApplNode) g[i]).getArgs();
        o.append(k).append("[").append(i).append("] = ").append(str(((StringNode) pa[0]).getRep())).append("; ");
        o.append(v).append("[").append(i).append("] = ").append(ev(pa[1], x)).append("; ");
      }
      return o.append("tl_tostring_rec(").append(k).append(", ").append(v).append(", ").append(g.length).append("); })").toString();
    }
    if (oc == 0 && g.length == 0 && d.getKind() == UserDefinedOpKind && !isStd(d) && d.getBody() != null && !d.getInRecursive()
        && levelOf(d) > 0 && x.env.get(d) == null && cfgOverrideName(tool, d) == null) {
      Object lo = tool.lookup(d, Context.Empty, false);
      if (!(lo instanceof OpDefNode od && od != d))
        return toStrRec(d.getBody(), new Ctx(new Env(null), x.primed, x.init, x.at, x.live, -1L, 0L, x.scope, false, Map.of(), Map.of(), x.subst, x.en), depth + 1);
    }
    return null;
  }

  String builtin(int oc, OpApplNode n, Ctx x) {
    ExprOrOpArgNode[] g = n.getArgs();
    String br = boOp(oc, n, g, x);
    if (br != null) return "v_bool(" + br + ")";
    switch (oc) {
    case OPCODE_cup: case OPCODE_cap: case OPCODE_setdiff: {
      if (seqDom(g[0], g[1], x)) return seqVV(oc == OPCODE_cup ? "set_union" : oc == OPCODE_cap ? "set_inter" : "set_diff", g[0], g[1], x);
      TX t = tv(n, x);
      String b = t == null || t.t.fixed == null ? null : boxTx(t);
      if (b != null) return b;
      if (!NOFAST) {
        if (oc == OPCODE_cup) {
          if (g[1] instanceof OpApplNode se && se.getOperator() instanceof OpDefNode sd && BuiltInOPs.getOpCode(sd.getName()) == OPCODE_se && se.getArgs().length == 1)
            return "set_add(" + ev(g[0], x) + ", " + ev(se.getArgs()[0], x) + ")";
          if (g[0] instanceof OpApplNode se && se.getOperator() instanceof OpDefNode sd && BuiltInOPs.getOpCode(sd.getName()) == OPCODE_se && se.getArgs().length == 1) {
            String sv = nm("_se");
            return "({ V " + sv + " = " + ev(se.getArgs()[0], x) + "; set_add_rev(" + sv + ", " + ev(g[1], x) + "); })";
          }
        }
        if (oc == OPCODE_setdiff && g[1] instanceof OpApplNode se && se.getOperator() instanceof OpDefNode sd && BuiltInOPs.getOpCode(sd.getName()) == OPCODE_se && se.getArgs().length == 1) {
          BVal sbv = resolveBVal(se.getArgs()[0], x.env, 0);
          if (sbv != null && sbv.setIdx() != null && sbv.setScope() == x.scope && sbv.setPrimed() == x.primed
              && sameExpr(g[0], sbv.setExpr(), x.env, sbv.setEnv()))
            return "set_del_at(" + sbv.setV() + ", " + sbv.setIdx() + ")";
          ExprNode chs = chooseTrueBound(se.getArgs()[0], x.env);
          if (chs != null && sameExpr(g[0], chs, x.env, chooseTrueEnv(se.getArgs()[0], x.env)))
            return "set_del_first(" + ev(g[0], x) + ")";
          return "set_del(" + ev(g[0], x) + ", " + ev(se.getArgs()[0], x) + ")";
        }
      }
      return (oc == OPCODE_cup ? "set_union(" : oc == OPCODE_cap ? "set_inter(" : "set_diff(") + ev(g[0], x) + ", " + ev(g[1], x) + ")";
    }
    case OPCODE_subset: return "set_subset(" + ev(g[0], x) + ")";
    case OPCODE_union:
      if (g[0] instanceof OpApplNode se && se.getOperator() instanceof OpDefNode sd && BuiltInOPs.getOpCode(sd.getName()) == OPCODE_se && se.getArgs().length == 1)
        return "({ V _bu = " + ev(se.getArgs()[0], x) + "; if (VK(_bu) != K_SET && VK(_bu) != K_LAZY) set_bigunion(mk_set(&_bu, 1)); _bu; })";
      return "set_bigunion(" + ev(g[0], x) + ")";
    case OPCODE_domain: {
      BFcnLambda bfl = resolveBind(g[0], x.env, BFcnLambda.class, 0);
      if (bfl != null) return fcnParamsDom(bfl.flv().params, n);
      String rd = recFnDom(g[0], x);
      if (rd != null) return rd;
      InfFcn inf = resolveInfFcn(g[0], x.env, x.subst, 0);
      if (inf != null) return infFcnDom(inf, x);
      Loc l = loc(g[0], x);
      if (l != null && l.lay.kind == LFCN) return l.lay.dom.hid + "s";
      return "fcn_domain(" + ev(g[0], x) + ")";
    }
    case OPCODE_ite: return "(" + bo(g[0], x) + " ? " + ev(g[1], x) + " : " + ev(g[2], x) + ")";
    case OPCODE_case: {
      StringBuilder b = new StringBuilder();
      String other = null;
      int open = 0;
      for (ExprOrOpArgNode p : g) {
        ExprOrOpArgNode[] pa = ((OpApplNode) p).getArgs();
        if (pa[0] == null) { other = ev(pa[1], x); continue; }
        b.append("(").append(bo(pa[0], x)).append(" ? ").append(ev(pa[1], x)).append(" : ");
        open++;
      }
      b.append(other != null ? other : "({ tl_fail(75, \"CASE\"); VNONE; })");
      for (int i = 0; i < open; i++) b.append(")");
      return b.toString();
    }
    case OPCODE_uc: return "({ tl_fail(75, \"unbounded CHOOSE\"); VNONE; })";
    case OPCODE_ue: return "({ tl_fail(75, \"unbounded E\"); VFALSE; })";
    case OPCODE_uf: return "({ tl_fail(75, \"unbounded A\"); VFALSE; })";
    case OPCODE_cdot: return "({ tl_fail(75, \"action composition\"); VFALSE; })";
    case OPCODE_box: case OPCODE_diamond: case OPCODE_leadto: case OPCODE_arrow:
    case OPCODE_wf: case OPCODE_sf: case OPCODE_te: case OPCODE_tf:
      return "({ tl_fail(75, \"temporal\"); VFALSE; })";
    case OPCODE_bc: {
      FormalParamNode[][] ps = n.getBdedQuantSymbolLists();
      ExprNode[] bs = n.getBdedQuantBounds();
      boolean[] tup = n.isBdedQuantATuple();
      if (ps.length != 1 || (!tup[0] && ps[0].length != 1)) throw refuse("CHOOSE with several bound variables", n);
      if (!tup[0]) {
        FilterSpec fs = unwrapFilter(bs[0], x);
        boolean ct = isConstTrue(g[0]);
        StringBuilder sc = new StringBuilder();
        if (fs != null && (ct || filterScan(sc, fs))) {
          String r = nm("_c");
          StringBuilder o = new StringBuilder("({ " + fs.prelude() + "V " + r + " = VNONE; ").append(sc);
          filterLoop(o, fs, fc -> {
            Bind fb = fc.env.get(fs.param());
            String evar = ((BVal) fb).c();
            if (ct) return "if (" + bo(fs.pred(), fc) + " && " + r + " == VNONE) " + r + " = " + evar + "; ";
            Ctx qc = x.env(x.env.with(ps[0][0], fb)).merge(fc);
            return "if (" + bo(fs.pred(), fc) + " && " + bo(g[0], qc) + ") { " + r + " = " + evar + "; goto " + r + "_d; } ";
          });
          o.append(r).append("_d: if (").append(r).append(" == VNONE) tl_fail(75, \"CHOOSE\"); ").append(r).append("; })");
          return o.toString();
        }
        if (!NOFAST && isConstTrue(g[0])) return "set_first(set_force(" + ev(bs[0], x) + "))";
      }
      String r = nm("_c");
      StringBuilder o = new StringBuilder("({ V " + r + " = VNONE; ");
      Ctx[] cx = {x};
      String[] elemVar = new String[1];
      loops(o, ps, bs, tup, 0, 0, cx, new String[0], false, elemVar, () -> "if (" + bo(g[0], cx[0]) + ") { " + r + " = " + elemVar[0] + "; goto " + r + "_d; } ");
      o.append(r).append("_d: if (").append(r).append(" == VNONE) tl_fail(75, \"CHOOSE\"); ").append(r).append("; })");
      return o.toString();
    }
    case OPCODE_soa: {
      FormalParamNode[][] ps = n.getBdedQuantSymbolLists();
      ExprNode[] bs = n.getBdedQuantBounds();
      boolean[] tup = n.isBdedQuantATuple();
      String buf = nm("_b"), w = nm("_w"), mk = nm("_m"), cap = nm("_n");
      StringBuilder o = new StringBuilder("({ size_t " + cap + " = 1; ");
      PreBounds pb = evalBounds(o, ps, bs, tup, x, cap);
      o.append("size_t ").append(mk).append(" = tmp_mark(); V *").append(buf).append(" = tmp_alloc(").append(cap).append(" + 1); size_t ").append(w).append(" = 0; ");
      Ctx[] cx = {pb.ctx()};
      tlcLoops(o, ps, bs, tup, cx, new String[] {buf + "[" + w + " - 1]"}, false, pb, () -> buf + "[" + w + "++] = " + ev(g[0], cx[0]) + "; ");
      o.append("V ").append(buf).append("_r = mk_set(").append(buf).append(", ").append(w).append("); tmp_release(").append(mk).append("); ").append(buf).append("_r; })");
      return o.toString();
    }
    case OPCODE_sso: {
      FormalParamNode[][] ps = n.getBdedQuantSymbolLists();
      ExprNode[] bs = n.getBdedQuantBounds();
      boolean[] tup = n.isBdedQuantATuple();
      if (ps.length != 1 || (!tup[0] && ps[0].length != 1)) throw refuse("set filter with several bound variables", n);
      String buf = nm("_b"), w = nm("_w"), mk = nm("_m");
      StringBuilder o = new StringBuilder("({ ");
      PreBounds pb = evalBounds(o, ps, bs, tup, x, null);
      o.append("size_t ").append(mk).append(" = tmp_mark(); V *").append(buf).append(" = tmp_alloc(VN(").append(pb.vars()[0]).append(") + 1); size_t ").append(w).append(" = 0; ");
      Ctx[] cx = {pb.ctx()};
      String[] elemVar = new String[1];
      loops(o, ps, bs, tup, 0, 0, cx, new String[0], false, elemVar, pb, null, false, null, () -> "if (" + bo(g[0], cx[0]) + ") " + buf + "[" + w + "++] = " + elemVar[0] + "; ");
      o.append("V ").append(buf).append("_r = mk_set_sorted(").append(buf).append(", ").append(w).append("); tmp_release(").append(mk).append("); ").append(buf).append("_r; })");
      return o.toString();
    }
    case OPCODE_se: {
      if (g.length == 0) return "VEMPTY_SET";
      String a = nm("_e");
      return "({ V " + a + "[" + g.length + "]; " + list(g, x, a) + "mk_set(" + a + ", " + g.length + "); })";
    }
    case OPCODE_tup: {
      if (g.length == 0) return "VEMPTY_SEQ";
      String a = nm("_e");
      return "({ V " + a + "[" + g.length + "]; " + list(g, x, a) + "mk_seq(" + a + ", " + g.length + "); })";
    }
    case OPCODE_rc: {
      boolean allStr = !NOFAST && g.length > 0;
      Set<String> seen = new HashSet<>();
      for (int i = 0; i < g.length && allStr; i++) {
        ExprOrOpArgNode[] pa = ((OpApplNode) g[i]).getArgs();
        if (!(pa[0] instanceof StringNode sn) || !seen.add(sn.getRep().toString())) allStr = false;
      }
      if (allStr) {
        Integer[] ord = new Integer[g.length];
        for (int i = 0; i < g.length; i++) ord[i] = i;
        Arrays.sort(ord, Comparator.comparingInt(i -> ((StringNode) ((OpApplNode) g[i]).getArgs()[0]).getRep().getTok()));
        int[] pos = new int[g.length];
        List<String> keys = new ArrayList<>(g.length);
        for (int s = 0; s < g.length; s++) {
          pos[ord[s]] = s;
          keys.add(str(((StringNode) ((OpApplNode) g[ord[s]]).getArgs()[0]).getRep()));
        }
        String sh = recShape(keys), v = nm("_v");
        StringBuilder o = new StringBuilder("({ V " + v + "[" + g.length + "]; ");
        for (int i = 0; i < g.length; i++) {
          ExprOrOpArgNode[] pa = ((OpApplNode) g[i]).getArgs();
          o.append(v).append("[").append(pos[i]).append("] = ").append(ev(pa[1], x)).append("; ");
        }
        return o.append("mk_rec_v(").append(sh).append(", ").append(v).append(", ").append(g.length).append("); })").toString();
      }
      String k = nm("_k"), v = nm("_v");
      StringBuilder o = new StringBuilder("({ V " + k + "[" + g.length + "], " + v + "[" + g.length + "]; ");
      for (int i = 0; i < g.length; i++) {
        ExprOrOpArgNode[] pa = ((OpApplNode) g[i]).getArgs();
        o.append(k).append("[").append(i).append("] = ").append(ev(pa[0], x)).append("; ");
        o.append(v).append("[").append(i).append("] = ").append(ev(pa[1], x)).append("; ");
      }
      return o.append("mk_rec_kv(").append(k).append(", ").append(v).append(", ").append(g.length).append("); })").toString();
    }
    case OPCODE_sor: {
      String k = nm("_k"), v = nm("_v");
      StringBuilder o = new StringBuilder("({ V " + k + "[" + g.length + "], " + v + "[" + g.length + "]; ");
      for (int i = 0; i < g.length; i++) {
        ExprOrOpArgNode[] pa = ((OpApplNode) g[i]).getArgs();
        o.append(k).append("[").append(i).append("] = ").append(ev(pa[0], x)).append("; ");
        o.append(v).append("[").append(i).append("] = ").append(ev(pa[1], x)).append("; ");
      }
      return o.append("set_rcds(").append(k).append(", ").append(v).append(", ").append(g.length).append("); })").toString();
    }
    case OPCODE_rs: {
      if (seqDom(g[0], g[1], x)) {
        String o1 = nm("_o"), o2 = nm("_o");
        return "({ V " + o1 + " = " + ev(g[0], x) + "; V " + o2 + " = " + ev(g[1], x) + "; rec_get(" + o1 + ", " + o2 + "); })";
      }
      Loc l = loc(n, x);
      if (l != null) return locBox(l);
      String rhit = recCseHit(g[0], g[1], x);
      if (rhit != null) return rhit;
      if (NOFAST) return "rec_get(" + ev(g[0], x) + ", " + ev(g[1], x) + ")";
      return "({ static __thread uint64_t _ic = 0; rec_get_c(" + ev(g[0], x) + ", " + ev(g[1], x) + ", &_ic); })";
    }
    case OPCODE_fa: {
      String rfa = recFnApply(n, x);
      if (rfa != null) return rfa;
      String bfl = bfcnLambdaApply(g[0], g[1], x);
      if (bfl != null) return bfl;
      InfFcn inf = resolveInfFcn(g[0], x.env, x.subst, 0);
      if (inf != null) return infFcnApply(inf, g[1], x);
      if (!NOFAST && g[1] instanceof OpApplNode ga && ga.getOperator() instanceof FormalParamNode fp && ga.getArgs().length == 0
          && x.env.get(fp) instanceof BVal bv && bv.domV() != null && bv.domPrimed() == x.primed
          && sameExpr(g[0], bv.domFn(), x.env, bv.domEnv()))
        return bv.domV();
      Loc l = loc(n, x);
      if (l != null) return locBox(l);
      String[] fhit = fcnCseHit(g[0], g[1], x);
      if (fhit != null) return fhit[0];
      if (klSensitiveInCtx(g[0], x, new HashSet<>(), 0)) {
        String fv = nm("_lf");
        if (mergeRepr(g[0], x.env, 0)) {
          String av = nm("_la");
          return "({ tl_keep_lazy++; V " + fv + " = " + ev(g[0], x) + "; tl_keep_lazy--; V " + av + " = " + ev(g[1], x) + "; fcn_apply_fr(" + fv + ", " + av + "); })";
        }
        if (!NOFAST && g[1] instanceof OpApplNode ka && ka.getOperator() instanceof OpDefNode kd
            && BuiltInOPs.getOpCode(kd.getName()) == OPCODE_tup && ka.getArgs().length == 2) {
          String a1 = nm("_la"), a2 = nm("_la");
          return "({ tl_keep_lazy++; V " + fv + " = " + ev(g[0], x) + "; tl_keep_lazy--; V " + a1 + " = " + ev(ka.getArgs()[0], x) + "; V " + a2 + " = " + ev(ka.getArgs()[1], x) + "; fcn_apply2(" + fv + ", " + a1 + ", " + a2 + "); })";
        }
        String av = nm("_la");
        return "({ tl_keep_lazy++; V " + fv + " = " + ev(g[0], x) + "; tl_keep_lazy--; V " + av + " = " + ev(g[1], x) + "; fcn_apply(" + fv + ", " + av + "); })";
      }
      if (mergeRepr(g[0], x.env, 0)) return "fcn_apply_fr(" + ev(g[0], x) + ", " + ev(g[1], x) + ")";
      String f = ev(g[0], x);
      if (seqDom(g[0], g[1], x)) {
        String fv = nm("_o"), av = nm("_o");
        return "({ V " + fv + " = " + f + "; V " + av + " = " + ev(g[1], x) + "; fcn_apply(" + fv + ", " + av + "); })";
      }
      if (!NOFAST && g[1] instanceof OpApplNode ka && ka.getOperator() instanceof OpDefNode kd
          && BuiltInOPs.getOpCode(kd.getName()) == OPCODE_tup && ka.getArgs().length == 2)
        return "fcn_apply2(" + f + ", " + ev(ka.getArgs()[0], x) + ", " + ev(ka.getArgs()[1], x) + ")";
      return "fcn_apply(" + f + ", " + ev(g[1], x) + ")";
    }
    case OPCODE_sof: return seqDom(g[0], g[1], x) ? seqVV("set_fcns", g[0], g[1], x) : "set_fcns(" + ev(g[0], x) + ", " + ev(g[1], x) + ")";
    case OPCODE_cp: {
      String a = nm("_e");
      return "({ V " + a + "[" + g.length + "]; " + list(g, x, a) + "set_prod(" + a + ", " + g.length + "); })";
    }
    case OPCODE_fc: case OPCODE_nrfs: {
      if (specHasLazyFcn && lazyFcs.contains(n) && mayBeLazyInCtx(n, x, new HashSet<>(), 0)) return lzfCtor(n, x);
      FormalParamNode[][] ps = n.getBdedQuantSymbolLists();
      ExprNode[] bs = n.getBdedQuantBounds();
      boolean[] tup = n.isBdedQuantATuple();
      boolean single = ps.length == 1 && (tup[0] || ps[0].length == 1);
      String kb = nm("_k"), vb = nm("_v"), w = nm("_w"), mk = nm("_m"), cap = nm("_n");
      StringBuilder o = new StringBuilder("({ size_t " + cap + " = 1; ");
      PreBounds pb = evalBounds(o, ps, bs, tup, x, cap);
      o.append("size_t ").append(mk).append(" = tmp_mark(); V *").append(kb).append(" = tmp_alloc(").append(cap).append(" + 1), *").append(vb).append(" = tmp_alloc(").append(cap).append(" + 1); size_t ").append(w).append(" = 0; ");
      Ctx[] cx = {pb.ctx()};
      if (single) {
        String[] elemVar = new String[1];
        loops(o, ps, bs, tup, 0, 0, cx, new String[] {vb + "[" + w + " - 1]"}, false, elemVar, pb, null, false, null, () -> kb + "[" + w + "] = " + elemVar[0] + "; " + vb + "[" + w + "++] = " + ev(g[0], cx[0]) + "; ");
      } else {
        int ncomp = 0;
        for (int i = 0; i < ps.length; i++) ncomp += tup[i] ? 1 : ps[i].length;
        int fncomp = ncomp;
        Body fb = () -> {
          StringBuilder t = new StringBuilder("{ V _kt[" + fncomp + "]; ");
          int ci = 0;
          for (int i = 0; i < ps.length; i++) {
            if (tup[i]) {
              String st = nm("_st");
              t.append("{ V ").append(st).append("[").append(ps[i].length).append("]; ");
              for (int j = 0; j < ps[i].length; j++) t.append(st).append("[").append(j).append("] = ").append(((BVal) cx[0].env.get(ps[i][j])).c()).append("; ");
              t.append("_kt[").append(ci++).append("] = mk_seq(").append(st).append(", ").append(ps[i].length).append("); } ");
            } else {
              for (int j = 0; j < ps[i].length; j++) t.append("_kt[").append(ci++).append("] = ").append(((BVal) cx[0].env.get(ps[i][j])).c()).append("; ");
            }
          }
          t.append(kb).append("[").append(w).append("] = mk_seq(_kt, ").append(fncomp).append("); ").append(vb).append("[").append(w).append("++] = ").append(ev(g[0], cx[0])).append("; } ");
          return t.toString();
        };
        String[] fsl = {kb + "[" + w + " - 1]", vb + "[" + w + " - 1]"};
        if (pure(g[0], new HashSet<>())) loops(o, ps, bs, tup, 0, 0, cx, fsl, false, null, pb, null, false, null, fb);
        else tlcLoops(o, ps, bs, tup, cx, fsl, false, pb, fb);
      }
      o.append("V ").append(kb).append("_r = mk_fcn(").append(kb).append(", ").append(vb).append(", ").append(w).append("); tmp_release(").append(mk).append("); ").append(kb).append("_r; })");
      return o.toString();
    }
    case OPCODE_exc: {
      String r = nm("_r");
      boolean fresh = !NOFAST && g[0] instanceof OpApplNode ga && ga.getOperator() instanceof OpDefNode gd && BuiltInOPs.getOpCode(gd.getName()) == OPCODE_rc;
      StringBuilder o = new StringBuilder("({ V " + r + "_0 = " + ev(g[0], x) + ", " + r + " = " + r + "_0; ");
      for (int i = 1; i < g.length; i++) {
        ExprOrOpArgNode[] pa = ((OpApplNode) g[i]).getArgs();
        ExprOrOpArgNode[] path = ((OpApplNode) pa[0]).getArgs();
        String at = nm("_at");
        String atKey = x.scope + ":" + at;
        TX prevAtTx = atTx.remove(atKey);
        Ctx ax = x.at(at).live(at, r);
        try {
          if (path.length == 1) {
            String[] ce = i == 1 ? fcnCseHit(g[0], path[0], x) : null;
            if (ce != null) {
              o.append("{ V ").append(at).append(" = ").append(ce[0]).append("; ");
              o.append(r).append(" = fcn_update1_pos(").append(r).append(", ").append(ce[1]).append(", ").append(ev(pa[1], ax)).append("); } ");
            } else if (mayReturnLazy(g[0])) {
              String pos = nm("_pos"), ek = nm("_ek"), ilz = nm("_ilz"), nv = nm("_nv");
              o.append("{ V ").append(ek).append(" = ").append(ev(path[0], x)).append("; uint32_t ").append(pos).append(" = 0; int ").append(ilz).append(" = VLAZYF(").append(r).append("); V ").append(at).append(" = ").append(ilz).append(" ? fcn_select(").append(r).append(", &").append(ek).append(", 1) : fcn_select1_pos(").append(r).append(", ").append(ek).append(", &").append(pos).append("); ");
              o.append("if (").append(at).append(" != VNONE) { V ").append(nv).append(" = ").append(ev(pa[1], ax)).append("; ").append(r).append(" = ").append(ilz).append(" ? fcn_update(").append(r).append(", &").append(ek).append(", 1, ").append(nv).append(") : (").append(fresh ? "1" : NOFAST ? "0" : r + " != " + r + "_0").append(" ? fcn_update1_own_pos : fcn_update1_pos)(").append(r).append(", ").append(pos).append(", ").append(nv).append("); } } ");
            } else {
              String pos = nm("_pos");
              o.append("{ uint32_t ").append(pos).append("; V ").append(at).append(" = fcn_select1_pos(").append(r).append(", ").append(ev(path[0], x)).append(", &").append(pos).append("); ");
              o.append("if (").append(at).append(" != VNONE) ").append(r).append(" = (").append(fresh ? "1" : NOFAST ? "0" : r + " != " + r + "_0").append(" ? fcn_update1_own_pos : fcn_update1_pos)(").append(r).append(", ").append(pos).append(", ").append(ev(pa[1], ax)).append("); } ");
            }
          } else {
            String p = nm("_p");
            o.append("{ V ").append(p).append("[").append(path.length).append("]; ").append(list(path, x, p));
            o.append("V ").append(at).append(" = fcn_select(").append(r).append(", ").append(p).append(", ").append(path.length).append("); ");
            o.append("if (").append(at).append(" != VNONE) ").append(r).append(" = (").append(fresh ? "1" : NOFAST ? "0" : r + " != " + r + "_0").append(" ? fcn_update_own : fcn_update)(").append(r).append(", ").append(p).append(", ")
             .append(path.length).append(", ").append(ev(pa[1], ax)).append("); } ");
          }
        } finally {
          if (prevAtTx != null) atTx.put(atKey, prevAtTx);
        }
      }
      return o.append(r).append("; })").toString();
    }
    case OPCODE_prime: {
      if (x.primed) throw refuse("double prime", n);
      if (x.init) throw refuse("prime in initial predicate", n);
      return ev(g[0], x.prime());
    }
    case OPCODE_nop: return ev(g[0], x);
    case OPCODE_enabled: {
      List<String> lv = new ArrayList<>(x.live);
      StringBuilder params = new StringBuilder("(V *s0");
      for (String v : lv) params.append(", ").append(liveParamDecl(v));
      params.append(")");
      StringBuilder b = new StringBuilder();
      EnScope en = new EnScope();
      s0Unsure++;
      int rad = recActDepth;
      recActDepth = 0;
      String svSite = curSite, enSite = site("ENABLED");
      curSite = enSite;
      int svFresh = fresh;
      fresh = maxLiveSuffix(lv);
      try {
        act(g[0], new Ctx(x.env, false, false, null, lv, 0L, 0L, ++fnScope, false, Map.of(), Map.of(), Env.branch(x.subst), en), simpleK((o, y) -> o.append("tl_en_flag = 1;\n")), b);
      } finally {
        fresh = svFresh;
        curSite = svSite;
        s0Unsure--;
        recActDepth = rad;
      }
      int ne = en.slots.size();
      String s1decl = ne == 0 ? "V s1b[2 * NS]; V *s1 = s1b; tl_unassigned(s1, NS);" : "V s1b[2 * NS + " + ne + "]; V *s1 = s1b; tl_unassigned(s1, NS); for (int _j = 0; _j < " + ne + "; _j++) s1[2 * NS + _j] = VNONE;";
      String enKey = params + "\0" + s1decl + "\0" + b;
      String f = canonId(usedUnitNames, "en_", "en:" + enKey);
      String sig = "int " + f + params;
      String def = sig + " {\n  TL_ENTER(" + enSite + ");\n  " + s1decl + "\n  int saved = tl_en_flag; tl_en_flag = 0;\n" + b + "  int r = tl_en_flag; tl_en_flag = saved; TL_LEAVE(); return r;\n}\n";
      addUnit(new CodeUnit(f, f, UnitKind.OP, sig, def));
      StringBuilder c = new StringBuilder("v_bool(" + f + "(" + (x.primed ? "s1" : "s0"));
      for (String v : lv) c.append(", ").append(liveArgExpr(v));
      return c.append("))").toString();
    }
    default:
      throw refuse("builtin " + n.getOperator().getName(), n);
    }
  }

  int nk = 0;
  int nen = 0;
  int fnScope = 0;

  BVal resolveBVal(ExprOrOpArgNode e, Env env, int depth) {
    if (depth > 8 || !(e instanceof OpApplNode a) || a.getArgs().length != 0) return null;
    if (!(a.getOperator() instanceof FormalParamNode fp)) return null;
    Bind b = env.get(fp);
    if (b instanceof BVal bv) return bv;
    if (b instanceof BExpr be) return resolveBVal(be.e(), be.env(), depth + 1);
    return null;
  }

  static boolean isConstTrue(SemanticNode n) {
    return n instanceof OpApplNode a && a.getArgs().length == 0 && a.getOperator() instanceof OpDefNode d
        && d.getKind() == BuiltInKind && d.getName().toString().equals("TRUE");
  }

  ExprNode chooseTrueBound(ExprOrOpArgNode e, Env env) {
    if (e instanceof OpApplNode a && a.getArgs().length == 0 && a.getOperator() instanceof OpDefNode d && env.get(d) instanceof BLet bl)
      return chooseTrueBound(bl.def().getBody(), bl.env());
    if (e instanceof OpApplNode a && a.getOperator() instanceof OpDefNode d && BuiltInOPs.getOpCode(d.getName()) == OPCODE_bc) {
      boolean[] tup = a.isBdedQuantATuple();
      ExprNode[] bs = a.getBdedQuantBounds();
      if (bs.length == 1 && !tup[0] && isConstTrue(a.getArgs()[0])) return bs[0];
    }
    return null;
  }

  Env chooseTrueEnv(ExprOrOpArgNode e, Env env) {
    if (e instanceof OpApplNode a && a.getArgs().length == 0 && a.getOperator() instanceof OpDefNode d && env.get(d) instanceof BLet bl)
      return chooseTrueEnv(bl.def().getBody(), bl.env());
    return env;
  }

  int boxedS0Var(SemanticNode n, Ctx x) {
    if (x.primed || x.init || boxedMode || !(n instanceof OpApplNode a) || a.getArgs().length != 0) return -1;
    if (!(a.getOperator() instanceof OpDeclNode d) || d.getKind() != VariableDeclKind || lookupSubst(d, x) != null) return -1;
    Integer vi = varIndex.get(d);
    if (vi == null || typed(vi) || agg(vi)) return -1;
    return vi;
  }

  String localBValC(SemanticNode n, Ctx x) {
    if (!(n instanceof OpApplNode a) || a.getArgs().length != 0) return null;
    SymbolNode op = a.getOperator();
    if (op instanceof FormalParamNode fp && x.env.get(fp) instanceof BVal bv) return bv.c();
    if (op instanceof OpDefNode od && x.env.get(od) instanceof BVal bv) return bv.c();
    return null;
  }

  String[] fcnCseHit(SemanticNode fn, SemanticNode key, Ctx x) {
    if (x.fcnCse.isEmpty()) return null;
    int vi = boxedS0Var(fn, x);
    if (vi < 0) return null;
    String kc = localBValC(key, x);
    return kc != null ? x.fcnCse.get(vi + ":" + kc) : null;
  }

  String recCseHit(SemanticNode rec, SemanticNode fld, Ctx x) {
    if (x.recCse.isEmpty() || !(fld instanceof StringNode sn)) return null;
    String rc = localBValC(rec, x);
    return rc != null ? x.recCse.get(rc + ":" + sn.getRep().toString()) : null;
  }

  String unchangedBo(ExprOrOpArgNode e, Ctx x, int depth) {
    if (x.primed) throw refuse("double prime", e);
    if (x.init) throw refuse("prime in initial predicate", e);
    if (depth < 16 && e instanceof LabelNode l) return unchangedBo(unlabel(l), x, depth + 1);
    if (depth < 16 && e instanceof SubstInNode s) return unchangedBo(s.getBody(), pushSubst(s, x), depth + 1);
    if (depth < 16 && e instanceof OpApplNode a) {
      SymbolNode op = a.getOperator();
      if (op instanceof OpDeclNode d && d.getKind() == VariableDeclKind && a.getArgs().length == 0) {
        if (isEnAbstractVar(d, x)) return "veq(" + enSlotRead(d, x) + ", " + ev(e, x) + ")";
        Bind sb = lookupSubst(d, x);
        if (sb instanceof BSubst bs) return unchangedBo(bs.e(), x.withSubst(bs.env(), bs.subst()), depth + 1);
        if (sb != null) return "veq(" + ev(e, x.prime()) + ", " + ev(e, x) + ")";
        Integer vio = varIndex.get(d);
        if (vio != null) {
          int vi = vio;
          if (boxedMode) return "veq(RV(s1, " + vi + "), RV(s0, " + vi + "))";
          if (agg(vi)) return "({ (void)RV(s1, " + vbase[vi] + "); GQ" + vi + "(s1 + " + vbase[vi] + ", s1[NS + " + vbase[vi] + "], s0 + " + vbase[vi] + ", VNONE); })";
          if (typed(vi)) return "TQ" + vi + "(RV(s1, " + vbase[vi] + "), s1[NS + " + vbase[vi] + "], RV(s0, " + vbase[vi] + "), VNONE)";
          return "veq(RV(s1, " + vbase[vi] + "), RV(s0, " + vbase[vi] + "))";
        }
      }
      if (op instanceof OpDefNode d) {
        int oc = BuiltInOPs.getOpCode(d.getName());
        if (oc == OPCODE_nop) return unchangedBo(a.getArgs()[0], x, depth + 1);
        if (oc == OPCODE_tup) {
          ExprOrOpArgNode[] g = a.getArgs();
          if (g.length == 0) return "1";
          StringBuilder b = new StringBuilder("(");
          for (int i = 0; i < g.length; i++) {
            if (i > 0) b.append(" && ");
            b.append(unchangedBo(g[i], x, depth + 1));
          }
          return b.append(")").toString();
        }
        if (oc == 0 && a.getArgs().length == 0 && !isStd(d) && x.env.get(d) == null) {
          Object look = tool.lookup(d, Context.Empty, false);
          OpDefNode dd = look instanceof OpDefNode od ? od : d;
          if (dd.getKind() == UserDefinedOpKind && !dd.getInRecursive() && dd.getBody() != null)
            return unchangedBo(dd.getBody(), x.env(new Env(null)), depth + 1);
        }
      }
      if (op instanceof FormalParamNode fp && a.getArgs().length == 0 && x.env.get(fp) instanceof BExpr be)
        return unchangedBo(be.e(), x.withSubst(be.env(), be.subst()), depth + 1);
    }
    return "veq(" + ev(e, x.prime()) + ", " + ev(e, x) + ")";
  }

}
