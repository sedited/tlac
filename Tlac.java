import tla2sany.semantic.*;
import tlc2.tool.Action;
import tlc2.tool.BuiltInOPs;
import tlc2.tool.EvalControl;
import tlc2.tool.IContextEnumerator;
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

public class Tlac implements ToolGlobals, ASTConstants {

  static final class Refuse extends RuntimeException {
    Refuse(String m) { super(m); }
  }

  static Refuse refuse(String what, SemanticNode n) {
    return new Refuse(what + (n != null && n.getLocation() != null ? " at " + n.getLocation() : ""));
  }

  interface Bind {}
  record BVal(String c, Ty t) implements Bind {}
  static BVal bv(String c) { return new BVal(c, null); }
  record BLet(OpDefNode def, Env env, String memo) implements Bind {}
  record BLetFn(OpDefNode def, Env env) implements Bind {}
  record BOpArg(ExprOrOpArgNode arg, Env env) implements Bind {}
  record BExpr(ExprOrOpArgNode e, Env env, String memo) implements Bind {}
  record BLetRec(OpDefNode def, String fn, List<String> live) implements Bind {}
  record BThunk(String p) implements Bind {}

  static final class Env {
    final Map<SymbolNode, Bind> m;
    final Env up;
    Env(Env up) { this.up = up; this.m = new HashMap<>(); }
    Bind get(SymbolNode s) {
      for (Env e = this; e != null; e = e.up) {
        Bind b = e.m.get(s);
        if (b != null) return b;
      }
      return null;
    }
    Env with(SymbolNode s, Bind b) { Env e = new Env(this); e.m.put(s, b); return e; }
  }

  static final class Ctx {
    final Env env;
    final boolean primed;
    final boolean init;
    final String at;
    final List<String> live;
    Ctx(Env env, boolean primed, boolean init, String at, List<String> live) {
      this.env = env; this.primed = primed; this.init = init; this.at = at; this.live = live;
    }
    Ctx env(Env e) { return new Ctx(e, primed, init, at, live); }
    Ctx prime() { return new Ctx(env, true, init, at, live); }
    Ctx at(String a) { return new Ctx(env, primed, init, a, live); }
    Ctx live(String... vs) {
      List<String> l = new ArrayList<>(live);
      l.addAll(Arrays.asList(vs));
      return new Ctx(env, primed, init, at, l);
    }
    Ctx bindVal(SymbolNode s, String c) { return bindValT(s, c, null); }
    Ctx bindValT(SymbolNode s, String c, Ty t) { return new Ctx(env.with(s, new BVal(c, t)), primed, init, at, live).live(c); }
  }

  interface K { void emit(StringBuilder o, Ctx x); }

  final FastTool tool;
  final OpDeclNode[] vars;
  final Map<OpDeclNode, Integer> varIndex = new HashMap<>();
  final StringBuilder protos = new StringBuilder();
  final StringBuilder bodies = new StringBuilder();
  final StringBuilder consts = new StringBuilder();
  final Map<String, String> strVars = new LinkedHashMap<>();
  final Map<OpDefNode, String> opFns = new HashMap<>();
  final Map<OpDefNode, String> cdefs = new HashMap<>();
  final Map<SymbolNode, String> constVals = new HashMap<>();
  final Set<String> strings = new TreeSet<>();
  final Map<String, String> mvVars = new LinkedHashMap<>();
  int fresh = 0;

  static final Set<String> STD = Set.of("Naturals", "Integers", "Sequences", "FiniteSets", "TLC");

  Tlac(FastTool tool) throws Exception {
    this.tool = tool;
    java.lang.reflect.Field f = tlc2.tool.TLCState.class.getDeclaredField("vars");
    f.setAccessible(true);
    this.vars = (OpDeclNode[]) f.get(null);
    for (int i = 0; i < vars.length; i++) varIndex.put(vars[i], i);
  }

  String nm(String p) { return p + (fresh++); }

  String str(UniqueString s) {
    String k = s.toString();
    strings.add(k);
    return strVars.computeIfAbsent(k, kk -> "S" + strVars.size());
  }

  String cstr(String s) {
    StringBuilder b = new StringBuilder("\"");
    for (char ch : s.toCharArray()) {
      if (ch == '"' || ch == '\\') b.append('\\');
      if (ch == '\n') { b.append("\\n"); continue; }
      b.append(ch);
    }
    return b.append('"').toString();
  }

  String value(tlc2.value.impl.Value v, SemanticNode where) {
    if (v instanceof BoolValue bv) return bv.val ? "VTRUE" : "VFALSE";
    if (v instanceof IntValue iv) return "v_int(" + iv.val + ")";
    if (v instanceof StringValue sv) return str(sv.getVal());
    if (v instanceof ModelValue mv) {
      String k = mv.val.toString();
      return mvVars.computeIfAbsent(k, kk -> "M" + mvVars.size());
    }
    if (v instanceof IntervalValue in) return "v_interval(" + in.low + ", " + in.high + ")";
    if (v instanceof TupleValue tv) {
      StringBuilder b = new StringBuilder("({ V _e[" + Math.max(1, tv.elems.length) + "]; ");
      for (int i = 0; i < tv.elems.length; i++) b.append("_e[").append(i).append("] = ").append(value(tv.elems[i], where)).append("; ");
      return b.append("mk_seq(_e, ").append(tv.elems.length).append("); })").toString();
    }
    if (v instanceof RecordValue rv) {
      int n = rv.names.length;
      StringBuilder b = new StringBuilder("({ V _k[" + Math.max(1, n) + "], _v[" + Math.max(1, n) + "]; ");
      for (int i = 0; i < n; i++) {
        b.append("_k[").append(i).append("] = ").append(str(rv.names[i])).append("; ");
        b.append("_v[").append(i).append("] = ").append(value(rv.values[i], where)).append("; ");
      }
      return b.append("mk_fcn(_k, _v, ").append(n).append("); })").toString();
    }
    if (v instanceof SetEnumValue se) {
      se.normalize();
      int n = se.elems.size();
      StringBuilder b = new StringBuilder("({ V _e[" + Math.max(1, n) + "]; ");
      for (int i = 0; i < n; i++) b.append("_e[").append(i).append("] = ").append(value(se.elems.elementAt(i), where)).append("; ");
      return b.append("mk_set(_e, ").append(n).append("); })").toString();
    }
    if (v instanceof FcnRcdValue fv) {
      fv.normalize();
      int n = fv.values.length;
      StringBuilder b = new StringBuilder("({ V _k[" + Math.max(1, n) + "], _v[" + Math.max(1, n) + "]; ");
      for (int i = 0; i < n; i++) {
        String key = fv.intv != null ? "v_int(" + (fv.intv.low + i) + ")" : value(fv.domain[i], where);
        b.append("_k[").append(i).append("] = ").append(key).append("; ");
        b.append("_v[").append(i).append("] = ").append(value(fv.values[i], where)).append("; ");
      }
      return b.append("mk_fcn(_k, _v, ").append(n).append("); })").toString();
    }
    if (v instanceof Enumerable) return value((tlc2.value.impl.Value) v.toSetEnum(), where);
    throw refuse("constant value of kind " + v.getClass().getSimpleName(), where);
  }

  String constOf(SymbolNode s, SemanticNode where) {
    String c = constVals.get(s);
    if (c != null) return c;
    Object o = tool.lookup(s, Context.Empty, false);
    if (o instanceof OpDefNode od && od.getArity() == 0) return cdef(od) + "()";
    if (!(o instanceof tlc2.value.impl.Value)) throw refuse("constant " + s.getName() + " has no value", where);
    c = "K" + constVals.size();
    constVals.put(s, c);
    protos.append("static V ").append(c).append(";\n");
    consts.append("  ").append(c).append(" = ").append(value((tlc2.value.impl.Value) o, where)).append(";\n");
    return c;
  }

  String varRead(OpDeclNode d, Ctx x, SemanticNode where) {
    Integer i = varIndex.get(d);
    if (i == null) throw refuse("unknown variable " + d.getName(), where);
    String s = x.primed ? "s1" : "s0";
    if (boxedMode) return "RVB(" + s + ", " + i + ")";
    if (typed(i)) return "BXV(" + s + ", " + i + ", " + boxRaw(i, "_v") + ")";
    return "RV(" + s + ", " + i + ")";
  }

  String args(String[] a) { return String.join(", ", a); }

  String ev(SemanticNode n, Ctx x) {
    switch (n.getKind()) {
    case NumeralKind: {
      NumeralNode nn = (NumeralNode) n;
      if (nn.bigVal() != null) throw refuse("big integer literal", n);
      return "v_int(" + nn.val() + ")";
    }
    case StringKind: return str(((StringNode) n).getRep());
    case OpApplKind: {
      String h = hoist((OpApplNode) n, x);
      return h != null ? h : evAppl((OpApplNode) n, x);
    }
    case LetInKind: return letIn((LetInNode) n, x, false);
    case AtNodeKind:
      if (x.at == null) throw refuse("@ outside EXCEPT", n);
      return x.at;
    case OpArgKind: throw refuse("operator argument used as a value", n);
    default: throw refuse("expression kind " + n.getKind(), n);
    }
  }

  String bo(SemanticNode n, Ctx x) {
    if (n.getKind() == OpApplKind) {
      OpApplNode a = (OpApplNode) n;
      SymbolNode op = a.getOperator();
      ExprOrOpArgNode[] g = a.getArgs();
      int oc = op instanceof OpDefNode ? BuiltInOPs.getOpCode(op.getName()) : 0;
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
      case OPCODE_equiv: return "(" + bo(g[0], x) + " == " + bo(g[1], x) + ")";
      case OPCODE_eq: {
        String t = tvEq(g[0], g[1], x);
        if (t != null) return t;
        if (isInt(g[0], x) && isInt(g[1], x)) return "(" + iv(g[0], x) + " == " + iv(g[1], x) + ")";
        return "veq(" + ev(g[0], x) + ", " + ev(g[1], x) + ")";
      }
      case OPCODE_noteq: {
        String t = tvEq(g[0], g[1], x);
        if (t != null) return "(!" + t + ")";
        if (isInt(g[0], x) && isInt(g[1], x)) return "(" + iv(g[0], x) + " != " + iv(g[1], x) + ")";
        return "(!veq(" + ev(g[0], x) + ", " + ev(g[1], x) + "))";
      }
      case OPCODE_in: { String t = tvIn(g[0], g[1], x); return t != null ? t : "set_mem(" + ev(g[1], x) + ", " + ev(g[0], x) + ")"; }
      case OPCODE_notin: { String t = tvIn(g[0], g[1], x); return t != null ? "(!" + t + ")" : "(!set_mem(" + ev(g[1], x) + ", " + ev(g[0], x) + "))"; }
      case OPCODE_subseteq: { TX t = tv(n, x); return t != null ? t.c : "set_subseteq(" + ev(g[0], x) + ", " + ev(g[1], x) + ")"; }
      case OPCODE_be: return quant(a, x, true);
      case OPCODE_bf: return quant(a, x, false);
      default:
      }
      if (op instanceof OpDefNode d && oc == 0 && isStd(d)) {
        String nmS = d.getName().toString();
        switch (nmS) {
        case "<": return "(" + iv(g[0], x) + " < " + iv(g[1], x) + ")";
        case ">": return "(" + iv(g[0], x) + " > " + iv(g[1], x) + ")";
        case "\\leq": case "=<": case "<=": return "(" + iv(g[0], x) + " <= " + iv(g[1], x) + ")";
        case "\\geq": case ">=": return "(" + iv(g[0], x) + " >= " + iv(g[1], x) + ")";
        default:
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
    return tool.lookup(d, Context.Empty, false) instanceof tlc2.value.impl.IntValue v ? v : null;
  }

  boolean isInt(SemanticNode n, Ctx x) {
    TX t = tv(n, x);
    return t != null ? t.t.k == TI : isInt(n);
  }

  boolean isInt(SemanticNode n) {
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
    if (n.getKind() == NumeralKind && ((NumeralNode) n).bigVal() == null) return Integer.toString(((NumeralNode) n).val());
    if (n.getKind() == LetInKind) return letIn((LetInNode) n, x, true);
    if (n.getKind() != OpApplKind) return "int_of(" + ev(n, x) + ")";
    ExprOrOpArgNode[] g = ((OpApplNode) n).getArgs();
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
      switch (d.getName().toString()) {
      case "+": return "i_add(" + iv(g[0], x) + ", " + iv(g[1], x) + ")";
      case "-": return "i_sub(" + iv(g[0], x) + ", " + iv(g[1], x) + ")";
      case "*": return "i_mul(" + iv(g[0], x) + ", " + iv(g[1], x) + ")";
      case "\\div": return "i_div(" + iv(g[0], x) + ", " + iv(g[1], x) + ")";
      case "%": return "i_mod(" + iv(g[0], x) + ", " + iv(g[1], x) + ")";
      case "^": return "i_pow(" + iv(g[0], x) + ", " + iv(g[1], x) + ")";
      case "-.": return "i_neg(" + iv(g[0], x) + ")";
      case "Len": return "seq_len(" + ev(g[0], x) + ")";
      case "Cardinality": { TX t = tv(n, x); return t != null ? t.c : "i_chk(set_card(" + ev(g[0], x) + "))"; }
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
    loops(o, ps, bs, tup, 0, 0, cx, null, () -> {
      String test = bo(a.getArgs()[0], cx[0]);
      return exists ? "if (" + test + ") { " + r + " = 1; goto " + r + "_d; } " : "if (!(" + test + ")) { " + r + " = 0; goto " + r + "_d; } ";
    });
    o.append(r).append("_d: ; ").append(r).append("; })");
    return o.toString();
  }

  interface Body { String get(); }

  String recCall(String fn, List<String> pre, ExprOrOpArgNode[] g, Ctx x) {
    String rm = nm("_rm");
    StringBuilder o = new StringBuilder("({ uint64_t " + rm + " = TL_MARK(); ");
    StringBuilder c = new StringBuilder(fn + "(");
    c.append(String.join(", ", pre));
    String[] av = new String[g.length];
    for (int i = 0; i < g.length; i++) {
      av[i] = nm("_a");
      o.append("V ").append(av[i]).append(" = ").append(ev(g[i], x)).append("; ");
      c.append(", ").append(av[i]);
    }
    o.append(rel(rm, x.live, av));
    return o.append("uint64_t ").append(rm).append("k = TL_MARK(); TL_KEEP(").append(rm).append("k, ").append(c).append(")); })").toString();
  }

  static String rel(String m, List<String> live, String... extra) {
    LinkedHashSet<String> s = new LinkedHashSet<>();
    for (String v : live) if (v.startsWith("_L") || v.startsWith("_A")) s.add(v);
    List<String> ex = Arrays.asList(extra);
    if (s.isEmpty() && ex.isEmpty()) return "TL_REL0(" + m + "); ";
    StringBuilder b = new StringBuilder("TL_REL(" + m + ", " + (s.size() + ex.size()));
    for (String v : s) b.append(", &").append(v);
    for (String v : ex) b.append(", &(").append(v).append(")");
    return b.append("); ").toString();
  }

  void loops(StringBuilder o, FormalParamNode[][] ps, ExprNode[] bs, boolean[] tup, int gi, int pi, Ctx[] cx, String[] slots, Body body) {
    if (gi == ps.length) { o.append(body.get()); return; }
    if (pi == (tup[gi] ? 1 : ps[gi].length)) { loops(o, ps, bs, tup, gi + 1, 0, cx, slots, body); return; }
    String s = nm("_s"), i = nm("_i"), e = nm("_x");
    String bound = ev(bs[gi], cx[0]);
    o.append("{ V ").append(s).append(" = set_force(").append(bound).append("); for (uint32_t ").append(i).append(" = 0; ")
     .append(i).append(" < VN(").append(s).append("); ").append(i).append("++) { V ").append(e).append(" = VD(").append(s).append(")[").append(i).append("]; ");
    Ctx saved = cx[0];
    if (tup[gi]) {
      FormalParamNode[] t = ps[gi];
      o.append("if (VK(").append(e).append(") != K_FCN || !VSEQ(").append(e).append(") || VN(").append(e).append(") != ").append(t.length).append(") tl_fail(75, \"tuple pattern mismatch\"); ");
      Ctx c = cx[0].live(e);
      for (int k = 0; k < t.length; k++) {
        String tv = nm("_t");
        o.append("V ").append(tv).append(" = VD(").append(e).append(")[").append(t.length + k).append("]; ");
        c = c.bindVal(t[k], tv);
      }
      cx[0] = c;
    } else {
      cx[0] = cx[0].bindValT(ps[gi][pi], e, elemTy(bs[gi], saved));
    }
    boolean last = gi == ps.length - 1 && pi + 1 == (tup[gi] ? 1 : ps[gi].length);
    boolean region = slots == null || last;
    String rm = nm("_rm");
    List<String> here = cx[0].live;
    if (region) o.append("uint64_t ").append(rm).append(" = TL_MARK(); ");
    loops(o, ps, bs, tup, gi, pi + 1, cx, slots, body);
    if (region) o.append(rel(rm, here, slots == null ? new String[0] : slots));
    cx[0] = saved;
    o.append("} } ");
  }

  boolean isStd(OpDefNode d) {
    ModuleNode m = d.getOriginallyDefinedInModuleNode();
    return m != null && STD.contains(m.getName().toString());
  }

  String evAppl(OpApplNode n, Ctx x) {
    SymbolNode op = n.getOperator();
    ExprOrOpArgNode[] g = n.getArgs();
    if (op instanceof FormalParamNode fp) {
      Bind b = x.env.get(fp);
      if (b == null) throw refuse("unbound parameter " + fp.getName(), n);
      if (g.length == 0) return useBind(b, x, n);
      if (b instanceof BOpArg oa) return applyOpArg(oa, g, x, n);
      throw refuse("parameter applied with arguments", n);
    }
    if (op instanceof OpDeclNode d) {
      if (d.getKind() == VariableDeclKind) return varRead(d, x, n);
      if (d.getKind() == ConstantDeclKind) {
        if (g.length > 0) throw refuse("constant operator with arguments", n);
        return constOf(d, n);
      }
      throw refuse("declaration kind " + d.getKind(), n);
    }
    if (!(op instanceof OpDefNode d)) throw refuse("operator kind " + op.getClass().getSimpleName(), n);
    int oc = BuiltInOPs.getOpCode(d.getName());
    if (oc != 0) return builtin(oc, n, x);
    if (d.getKind() == BuiltInKind) {
      switch (d.getName().toString()) {
      case "TRUE": return "VTRUE";
      case "FALSE": return "VFALSE";
      case "BOOLEAN": return "({ V _bb[2] = {VFALSE, VTRUE}; mk_set_sorted(_bb, 2); })";
      case "STRING": return "mk_lazy(L_STRING, NULL, 0)";
      default: throw refuse("builtin " + d.getName(), n);
      }
    }
    Bind lb = x.env.get(d);
    if (lb != null) {
      if (lb instanceof BLet l && g.length == 0) return useBind(l, x, n);
      if (lb instanceof BLetFn lf) return inlineCall(lf.def(), lf.env(), g, x, n);
      if (lb instanceof BLetRec lr) {
        List<String> pre = new ArrayList<>(List.of(x.primed ? "s1" : "s0", x.primed ? "NULL" : "s1"));
        pre.addAll(lr.live());
        return recCall(lr.fn(), pre, g, x);
      }
      throw refuse("LET binding use", n);
    }
    if (isStd(d)) return std(d, g, x, n);
    Object o = tool.lookup(d, Context.Empty, false);
    if (o instanceof OpDefNode od && od != d) return evApplDef(od, g, x, n);
    return evApplDef(d, g, x, n);
  }

  String evApplDef(OpDefNode d, ExprOrOpArgNode[] g, Ctx x, SemanticNode n) {
    if (d.getKind() == ModuleInstanceKind) throw refuse("module instance", n);
    boolean ho = false;
    for (FormalParamNode p : d.getParams()) if (p.getArity() > 0) ho = true;
    if (ho) {
      if (d.getInRecursive()) throw refuse("recursive higher-order operator " + d.getName(), n);
      return inlineCall(d, new Env(null), g, x, n);
    }
    if (g.length == 0 && d.getLevel() == 0) return cdef(d) + "()";
    String fn = opFn(d);
    String[] a = new String[g.length + 2];
    a[0] = x.primed ? "s1" : "s0";
    a[1] = x.primed ? "NULL" : "s1";
    if (d.getInRecursive()) return recCall(fn, List.of(a[0], a[1]), g, x);
    boolean[] lz = lazyParams(d);
    StringBuilder o = new StringBuilder("({ ");
    boolean blk = false;
    for (int i = 0; i < g.length; i++) {
      String t = lz[i] && !safe(g[i], x) ? thunk(g[i], x, o) : null;
      if (t != null) { a[i + 2] = t; blk = true; }
      else a[i + 2] = lz[i] ? "tl_val(" + ev(g[i], x) + ")" : ev(g[i], x);
    }
    if (blk) return o.append(fn).append("(").append(args(a)).append("); })").toString();
    return fn + "(" + args(a) + ")";
  }

  String inlineCall(OpDefNode d, Env base, ExprOrOpArgNode[] g, Ctx x, SemanticNode n) {
    FormalParamNode[] ps = d.getParams();
    StringBuilder o = new StringBuilder("({ ");
    Env e = new Env(base);
    List<String> lv = new ArrayList<>(x.live);
    boolean[] st = strictParams(d);
    String t;
    for (int i = 0; i < ps.length; i++) {
      if (ps[i].getArity() > 0) {
        e.m.put(ps[i], new BOpArg(g[i], x.env));
      } else if (!st[i] && !safe(g[i], x) && (t = thunk(g[i], x, o)) != null) {
        e.m.put(ps[i], new BThunk(t));
        lv.add(t + "->memo");
      } else {
        String c = nm("_a");
        o.append("V ").append(c).append(" = ").append(ev(g[i], x)).append("; ");
        TX tg = tv(g[i], x);
        e.m.put(ps[i], new BVal(c, tg != null && tg.t.k != TS ? tg.t : null));
        lv.add(c);
      }
    }
    Ctx bx = new Ctx(e, x.primed, x.init, x.at, lv);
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
    if (op instanceof OpDeclNode) return g.length == 0;
    if (!(op instanceof OpDefNode d)) return false;
    int oc = BuiltInOPs.getOpCode(d.getName());
    if (oc == OPCODE_tup || oc == OPCODE_se) {
      for (ExprOrOpArgNode b : g) if (!safe(b, x)) return false;
      return true;
    }
    if (oc != 0) return false;
    if (d.getKind() == BuiltInKind) return g.length == 0;
    if (x.env.get(d) != null) return false;
    return g.length == 0 && d.getLevel() == 0 && d.getKind() == UserDefinedOpKind;
  }

  int nth = 0;
  final Map<String, String> thunkFns = new HashMap<>();

  boolean[] lazyParams(OpDefNode d) {
    FormalParamNode[] ps = d.getParams();
    boolean[] st = strictParams(d), r = new boolean[ps.length];
    if (!d.getInRecursive()) for (int i = 0; i < ps.length; i++) r[i] = !st[i] && ps[i].getArity() == 0;
    return r;
  }

  String thunk(ExprOrOpArgNode g, Ctx x, StringBuilder o) {
    if (g instanceof OpApplNode a && a.getArgs().length == 0 && a.getOperator() instanceof FormalParamNode fp && x.env.get(fp) instanceof BThunk bt) return bt.p();
    LinkedHashMap<FormalParamNode, Bind> caps = new LinkedHashMap<>();
    if (!captures(g, x, caps)) return null;
    StringBuilder key = new StringBuilder(((SemanticNode) g).myUID + (x.primed ? "p" : "u") + (x.init ? "i" : "n") + (boxedMode ? "b" : "t"));
    for (Bind b : caps.values()) key.append(b instanceof BVal bv ? "v" + (bv.t() == null ? "" : bv.t().key()) : "t");
    String tn = thunkFns.get(key.toString());
    boolean gen = tn == null;
    if (gen) { tn = "th" + (nth++); thunkFns.put(key.toString(), tn); }
    Env e = new Env(null);
    StringBuilder hdr = new StringBuilder();
    List<String> lv = new ArrayList<>(), cv = new ArrayList<>(), cp = new ArrayList<>();
    for (Map.Entry<FormalParamNode, Bind> c : caps.entrySet()) {
      if (c.getValue() instanceof BVal v) {
        e.m.put(c.getKey(), new BVal("t->c[" + cv.size() + "]", v.t()));
        cv.add(v.c());
      } else {
        String q = nm("_At");
        hdr.append("  tl_th *").append(q).append(" = t->p[").append(cp.size()).append("];\n");
        e.m.put(c.getKey(), new BThunk(q));
        lv.add(q + "->memo");
        cp.add(((BThunk) c.getValue()).p());
      }
    }
    if (gen) {
      protos.append("static V ").append(tn).append("(tl_th *t);\n");
      String body = ev(g, new Ctx(e, x.primed, x.init, null, lv));
      bodies.append("static V ").append(tn).append("(tl_th *t) {\n  V *s0 = t->s0, *s1 = t->s1; (void)s0; (void)s1;\n").append(hdr).append("  return ").append(body).append(";\n}\n");
    }
    String p = nm("_At");
    if (!cp.isEmpty()) o.append("void *").append(p).append("p[] = {").append(String.join(", ", cp)).append("}; ");
    o.append(cp.isEmpty() ? "TL_TH(" : "TL_THP(").append(p).append(", ").append(tn);
    for (String c : cv) o.append(", ").append(c);
    o.append(") ");
    return p;
  }

  boolean captures(SemanticNode n, Ctx x, Map<FormalParamNode, Bind> caps) {
    switch (n.getKind()) {
    case NumeralKind: case StringKind: case DecimalKind: return true;
    case LetInKind: {
      LetInNode l = (LetInNode) n;
      for (OpDefNode d : l.getLets()) if (d.getBody() == null || !captures(d.getBody(), x, caps)) return false;
      return captures(l.getBody(), x, caps);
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
        if (a.getArgs().length > 0 || !(b instanceof BVal || b instanceof BThunk)) return false;
        caps.put(fp, b);
      }
    } else if (op instanceof OpDefNode d && x.env.get(d) != null) return false;
    for (ExprOrOpArgNode g : a.getArgs()) if (g != null && !captures(g, x, caps)) return false;
    ExprNode[] bs = a.getBdedQuantBounds();
    if (bs != null) for (ExprNode b : bs) if (!captures(b, x, caps)) return false;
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
    if (n.getKind() == LetInKind) return strict(((LetInNode) n).getBody());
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
    if (d.getKind() != UserDefinedOpKind || d.getParams().length != g.length) return r;
    boolean[] st = strictParams(d);
    for (int i = 0; i < g.length; i++) if (st[i]) r.addAll(strict(g[i]));
    return r;
  }

  static final Set<String> STD_LAZY = Set.of("SelectSeq", "Assert", "TLCEval");

  String applyOpArg(BOpArg oa, ExprOrOpArgNode[] g, Ctx x, SemanticNode n) {
    StringBuilder o = new StringBuilder("({ ");
    String[] vals = new String[g.length];
    Ctx c = x;
    for (int i = 0; i < g.length; i++) {
      vals[i] = nm("_a");
      o.append("V ").append(vals[i]).append(" = ").append(ev(g[i], x)).append("; ");
      c = c.live(vals[i]);
    }
    return o.append(applyOpArgVals(oa, vals, c, n)).append("; })").toString();
  }

  String applyOpArgVals(BOpArg oa, String[] vals, Ctx x, SemanticNode n) {
    if (!(oa.arg() instanceof OpArgNode on)) throw refuse("operator argument", n);
    SymbolNode op = on.getOp();
    if (op instanceof FormalParamNode fp) {
      Bind b = oa.env().get(fp);
      if (b instanceof BOpArg inner) return applyOpArgVals(inner, vals, x, n);
      throw refuse("operator parameter", n);
    }
    if (!(op instanceof OpDefNode d)) throw refuse("operator argument kind", n);
    if (BuiltInOPs.getOpCode(d.getName()) != 0 || isStd(d)) throw refuse("builtin passed as operator argument " + d.getName(), n);
    FormalParamNode[] ps = d.getParams();
    if (ps.length != vals.length) throw refuse("operator argument arity", n);
    Bind lfb = oa.env().get(d);
    if (lfb instanceof BLetFn lf) {
      Env e = new Env(lf.env());
      for (int i = 0; i < ps.length; i++) e.m.put(ps[i], bv(vals[i]));
      return ev(d.getBody(), new Ctx(e, x.primed, x.init, x.at, x.live));
    }
    if (d.getName().toString().equals("LAMBDA")) {
      Env e = new Env(oa.env());
      for (int i = 0; i < ps.length; i++) e.m.put(ps[i], bv(vals[i]));
      return ev(d.getBody(), new Ctx(e, x.primed, x.init, x.at, x.live));
    }
    for (FormalParamNode p : ps) if (p.getArity() > 0) throw refuse("higher-order operator passed as argument", n);
    String[] a = new String[vals.length + 2];
    a[0] = x.primed ? "s1" : "s0";
    a[1] = x.primed ? "NULL" : "s1";
    boolean[] lz = lazyParams(d);
    for (int i = 0; i < vals.length; i++) a[i + 2] = lz[i] ? "tl_val(" + vals[i] + ")" : vals[i];
    return opFn(d) + "(" + args(a) + ")";
  }

  String useBind(Bind b, Ctx x, SemanticNode n) {
    if (b instanceof BVal v) return v.c();
    if (b instanceof BThunk t) return "tl_force(" + t.p() + ")";
    if (b instanceof BLet l) {
      Ctx lx = new Ctx(l.env(), x.primed, x.init, null, x.live);
      return "(" + l.memo() + " != VNONE ? " + l.memo() + " : (" + l.memo() + " = " + ev(l.def().getBody(), lx) + "))";
    }
    if (b instanceof BExpr e) {
      String v = ev(e.e(), x.env(e.env()));
      if (e.memo() == null) return v;
      return "(" + e.memo() + " != VNONE ? " + e.memo() + " : (" + e.memo() + " = " + v + "))";
    }
    throw refuse("binding used as value", n);
  }

  int nrec = 0;

  Ctx letRec(OpDefNode d, Ctx c) {
    if (d.getArity() == 0) throw refuse("recursive LET definition without arguments " + d.getName(), d);
    for (FormalParamNode p : d.getParams()) if (p.getArity() > 0) throw refuse("recursive higher-order LET definition " + d.getName(), d);
    String fn = "lr" + (nrec++) + "_" + safe(d.getName().toString());
    List<String> lv = new ArrayList<>(c.live);
    Env e = c.env.with(d, new BLetRec(d, fn, lv));
    StringBuilder sig = new StringBuilder("static V " + fn + "(V *s0, V *s1");
    for (String v : lv) sig.append(", V ").append(v);
    Env be = new Env(e);
    List<String> blv = new ArrayList<>(lv);
    FormalParamNode[] ps = d.getParams();
    for (int i = 0; i < ps.length; i++) {
      String pn = "_rp" + (fresh++);
      sig.append(", V ").append(pn);
      be.m.put(ps[i], bv(pn));
      blv.add(pn);
    }
    sig.append(")");
    protos.append(sig).append(";\n");
    String body = ev(d.getBody(), new Ctx(be, false, false, null, blv));
    bodies.append(sig).append(" {\n  (void)s0; (void)s1;\n  return ").append(body).append(";\n}\n");
    return c.env(e);
  }

  String letIn(LetInNode n, Ctx x, boolean asInt) {
    StringBuilder o = new StringBuilder("({ ");
    Ctx c = x;
    for (OpDefNode d : n.getLets()) {
      if (d.getInRecursive()) { c = letRec(d, c); continue; }
      if (d.getArity() == 0) {
        String m = nm("_L");
        o.append("V ").append(m).append(" = VNONE; ");
        Env e = c.env.with(d, null);
        BLet bl = new BLet(d, e, m);
        e.m.put(d, bl);
        c = new Ctx(e, c.primed, c.init, c.at, c.live).live(m);
      } else {
        Env e = c.env.with(d, null);
        e.m.put(d, new BLetFn(d, e));
        c = c.env(e);
      }
    }
    o.append(asInt ? iv(n.getBody(), c) : ev(n.getBody(), c)).append("; })");
    return o.toString();
  }

  final Map<SemanticNode, String> hoisted = new HashMap<>();
  final Map<SemanticNode, Boolean> pureMemo = new HashMap<>();
  boolean inHoist;

  String hoist(OpApplNode n, Ctx x) {
    if (inHoist || n.getLevel() != 0) return null;
    SymbolNode op = n.getOperator();
    if (!(op instanceof OpDefNode d)) return null;
    ExprOrOpArgNode[] g = n.getArgs();
    if (g.length == 0 && (d.getKind() == BuiltInKind || BuiltInOPs.getOpCode(d.getName()) == 0)) return null;
    String c = hoisted.get(n);
    if (c != null) return c + "()";
    LinkedHashMap<FormalParamNode, Bind> caps = new LinkedHashMap<>();
    if (!captures(n, x, caps) || !caps.isEmpty()) return null;
    Boolean p = pureMemo.get(n);
    if (p == null) { p = pure(n, new HashSet<>()) && stateFree(n, new HashSet<>()); pureMemo.put(n, p); }
    if (!p) return null;
    c = "ch" + hoisted.size();
    hoisted.put(n, c);
    protos.append("static V ").append(c).append("(void);\n");
    inHoist = true;
    String body;
    try {
      body = evAppl(n, new Ctx(new Env(null), false, false, null, new ArrayList<>()));
    } finally {
      inHoist = false;
    }
    bodies.append("static V ").append(c).append("_m = VNONE;\nstatic V ").append(c).append("(void) {\n  V *s0 = NULL, *s1 = NULL; (void)s0; (void)s1;\n  V m = __atomic_load_n(&").append(c).append("_m, __ATOMIC_ACQUIRE);\n  if (m == VNONE) { int sv = tl_transient; tl_transient = 0; m = tl_persist(").append(body).append("); tl_transient = sv; __atomic_store_n(&").append(c).append("_m, m, __ATOMIC_RELEASE); }\n  return m;\n}\n");
    return c + "()";
  }

  boolean stateFree(SemanticNode n, Set<OpDefNode> seen) {
    if (n instanceof LetInNode l) {
      for (OpDefNode d : l.getLets()) if (d.getBody() != null && !stateFree(d.getBody(), seen)) return false;
      return stateFree(l.getBody(), seen);
    }
    if (n instanceof AtNode) return false;
    if (!(n instanceof OpApplNode a)) return true;
    SymbolNode op = a.getOperator();
    if (op instanceof OpDeclNode d && d.getKind() != ConstantDeclKind) return false;
    if (op instanceof OpDefNode d) {
      int oc = BuiltInOPs.getOpCode(d.getName());
      if (oc == OPCODE_prime || oc == OPCODE_enabled || oc == OPCODE_unchanged || oc == OPCODE_sa || oc == OPCODE_aa) return false;
      if (oc == 0 && d.getKind() == UserDefinedOpKind && !isStd(d)) {
        Object o = tool.lookup(d, Context.Empty, false);
        OpDefNode dd = o instanceof OpDefNode od ? od : d;
        if (dd.getBody() != null && seen.add(dd) && !stateFree(dd.getBody(), seen)) return false;
      }
    }
    for (ExprOrOpArgNode g : a.getArgs()) if (g != null && !(g instanceof OpArgNode) && !stateFree(g, seen)) return false;
    for (ExprOrOpArgNode g : a.getArgs()) if (g instanceof OpArgNode oa && oa.getOp() instanceof OpDefNode od && od.getBody() != null && seen.add(od) && !stateFree(od.getBody(), seen)) return false;
    ExprNode[] bs = a.getBdedQuantBounds();
    if (bs != null) for (ExprNode b : bs) if (!stateFree(b, seen)) return false;
    return true;
  }

  String cdef(OpDefNode d) {
    String c = cdefs.get(d);
    if (c != null) return c;
    c = "cd" + cdefs.size() + "_" + safe(d.getName().toString());
    if (System.getenv("TLAC_DEBUG") != null) System.err.println("cdef " + d.getName() + " " + d.getLocation());
    cdefs.put(d, c);
    protos.append("static V ").append(c).append("(void);\n");
    Ctx x = new Ctx(new Env(null), false, false, null, new ArrayList<>());
    String body = ev(d.getBody(), x);
    bodies.append("static V ").append(c).append("_m = VNONE;\nstatic V ").append(c).append("(void) {\n  V *s0 = NULL, *s1 = NULL; (void)s0; (void)s1;\n  V m = __atomic_load_n(&").append(c).append("_m, __ATOMIC_ACQUIRE);\n  if (m == VNONE) { m = tl_persist(").append(body).append("); __atomic_store_n(&").append(c).append("_m, m, __ATOMIC_RELEASE); }\n  return m;\n}\n");
    return c;
  }

  static String safe(String s) {
    StringBuilder b = new StringBuilder();
    for (char ch : s.toCharArray()) b.append(Character.isLetterOrDigit(ch) ? ch : '_');
    return b.toString();
  }

  int icCount;
  int nop;

  String opFn(OpDefNode d) {
    String f = opFns.get(d);
    if (f != null) return f;
    f = "op" + (nop++) + "_" + safe(d.getName().toString());
    opFns.put(d, f);
    FormalParamNode[] ps = d.getParams();
    boolean[] lz = lazyParams(d);
    StringBuilder sig = new StringBuilder("static V " + f + "(V *s0, V *s1");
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
      e.m.put(ps[i], bv(c));
      lv.add(c);
    }
    sig.append(")");
    protos.append(sig).append(";\n");
    Ctx x = new Ctx(e, false, false, null, lv);
    String body = ev(d.getBody(), x);
    bodies.append(sig).append(" {\n  (void)s0; (void)s1;\n  return ").append(body).append(";\n}\n");
    return f;
  }

  String list(ExprOrOpArgNode[] g, Ctx x, String arr) {
    StringBuilder b = new StringBuilder();
    for (int i = 0; i < g.length; i++) b.append(arr).append("[").append(i).append("] = ").append(ev(g[i], x)).append("; ");
    return b.toString();
  }

  String std(OpDefNode d, ExprOrOpArgNode[] g, Ctx x, SemanticNode n) {
    String s = d.getName().toString();
    switch (s) {
    case "+": case "-": case "*": case "\\div": case "%": case "^": case "-.": return "v_int(" + iv(n, x) + ")";
    case "<": case ">": case "\\leq": case "=<": case "<=": case "\\geq": case ">=": return "v_bool(" + bo(n, x) + ")";
    case "..": return "v_interval(" + iv(g[0], x) + ", " + iv(g[1], x) + ")";
    case "Nat": return "mk_lazy(L_NAT, NULL, 0)";
    case "Int": return "mk_lazy(L_INT, NULL, 0)";
    case "Seq": return "set_seqs(" + ev(g[0], x) + ")";
    case "Len": return "v_int(seq_len(" + ev(g[0], x) + "))";
    case "\\o": case "\\circ": return "seq_concat(" + ev(g[0], x) + ", " + ev(g[1], x) + ")";
    case "Append": return "seq_append(" + ev(g[0], x) + ", " + ev(g[1], x) + ")";
    case "Head": return "seq_head(" + ev(g[0], x) + ")";
    case "Tail": return "seq_tail(" + ev(g[0], x) + ")";
    case "SubSeq": return "seq_subseq(" + ev(g[0], x) + ", " + iv(g[1], x) + ", " + iv(g[2], x) + ")";
    case "SelectSeq": {
      String sq = nm("_sq"), i = nm("_i"), w = nm("_w"), buf = nm("_b"), mk = nm("_m"), e = nm("_x");
      BOpArg oa = new BOpArg(g[1], x.env);
      Ctx c = x.live(sq, e);
      String test = "truth(" + applyOpArgVals(oa, new String[] {e}, c, n) + ")";
      String rm = nm("_rm");
      return "({ V " + sq + " = " + ev(g[0], x) + "; int64_t " + i + "_n = seq_len(" + sq + "); size_t " + mk + " = tmp_mark(); V *" + buf
          + " = tmp_alloc(" + i + "_n + 1); size_t " + w + " = 0; for (int64_t " + i + " = 0; " + i + " < " + i + "_n; " + i + "++) { V " + e
          + " = VD(" + sq + ")[" + i + "_n + " + i + "]; uint64_t " + rm + " = TL_MARK(); int " + rm + "_t = " + test + "; " + rel(rm, x.live)
          + "if (" + rm + "_t) " + buf + "[" + w + "++] = " + e + "; } V " + sq + "_r = mk_seq(" + buf
          + ", " + w + "); tmp_release(" + mk + "); " + sq + "_r; })";
    }
    case "Cardinality": return "v_int(set_card(" + ev(g[0], x) + "))";
    case "IsFiniteSet": return "({ (void)set_force(" + ev(g[0], x) + "); VTRUE; })";
    case "Assert": return "({ tl_assert(" + ev(g[0], x) + ", " + ev(g[1], x) + "); VTRUE; })";
    case "Print": return "({ V _pv = " + ev(g[1], x) + "; tl_print(stdout, " + ev(g[0], x) + "); printf(\"\\n\"); _pv; })";
    case "PrintT": return "({ tl_print(stdout, " + ev(g[0], x) + "); printf(\"\\n\"); VTRUE; })";
    case "TLCEval": return ev(g[0], x);
    case "Permutations": return "tl_permutations(" + ev(g[0], x) + ")";
    case ":>": return "({ V _k = " + ev(g[0], x) + ", _v = " + ev(g[1], x) + "; mk_fcn(&_k, &_v, 1); })";
    case "@@": return "tl_merge(" + ev(g[0], x) + ", " + ev(g[1], x) + ")";
    default:
      throw refuse("standard operator " + s, n);
    }
  }

  String builtin(int oc, OpApplNode n, Ctx x) {
    ExprOrOpArgNode[] g = n.getArgs();
    switch (oc) {
    case OPCODE_cl: case OPCODE_land: case OPCODE_dl: case OPCODE_lor: case OPCODE_lnot: case OPCODE_implies: case OPCODE_equiv:
    case OPCODE_eq: case OPCODE_noteq: case OPCODE_in: case OPCODE_notin: case OPCODE_subseteq: case OPCODE_be: case OPCODE_bf:
      return "v_bool(" + bo(n, x) + ")";
    case OPCODE_cup: case OPCODE_cap: case OPCODE_setdiff: {
      TX t = tv(n, x);
      String b = t == null || t.t.fixed == null ? null : boxTx(t);
      if (b != null) return b;
      return (oc == OPCODE_cup ? "set_union(" : oc == OPCODE_cap ? "set_inter(" : "set_diff(") + ev(g[0], x) + ", " + ev(g[1], x) + ")";
    }
    case OPCODE_subset: return "set_subset(" + ev(g[0], x) + ")";
    case OPCODE_union: return "set_bigunion(" + ev(g[0], x) + ")";
    case OPCODE_domain: return "fcn_domain(" + ev(g[0], x) + ")";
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
      b.append(other != null ? other : "({ tl_fail(75, \"CASE with no conditions true\"); VNONE; })");
      for (int i = 0; i < open; i++) b.append(")");
      return b.toString();
    }
    case OPCODE_bc: {
      FormalParamNode[][] ps = n.getBdedQuantSymbolLists();
      ExprNode[] bs = n.getBdedQuantBounds();
      boolean[] tup = n.isBdedQuantATuple();
      if (ps.length != 1 || (!tup[0] && ps[0].length != 1)) throw refuse("CHOOSE with several bound variables", n);
      String r = nm("_c");
      StringBuilder o = new StringBuilder("({ V " + r + " = VNONE; ");
      Ctx[] cx = {x};
      String[] elemVar = new String[1];
      loopsCapture(o, ps, bs, tup, cx, elemVar, new String[0], () -> "if (" + bo(g[0], cx[0]) + ") { " + r + " = " + elemVar[0] + "; goto " + r + "_d; } ");
      o.append(r).append("_d: if (").append(r).append(" == VNONE) tl_fail(75, \"Attempted to compute the value of an expression of form CHOOSE x \\\\in S: P, but no element of S satisfied P\"); ").append(r).append("; })");
      return o.toString();
    }
    case OPCODE_soa: {
      FormalParamNode[][] ps = n.getBdedQuantSymbolLists();
      ExprNode[] bs = n.getBdedQuantBounds();
      boolean[] tup = n.isBdedQuantATuple();
      String buf = nm("_b"), w = nm("_w"), mk = nm("_m"), cap = nm("_n");
      StringBuilder o = new StringBuilder("({ size_t " + mk + " = tmp_mark(); size_t " + cap + " = 1; ");
      for (int i = 0; i < bs.length; i++) {
        int reps = tup[i] ? 1 : ps[i].length;
        for (int k = 0; k < reps; k++) o.append(cap).append(" *= VN(set_force(").append(ev(bs[i], x)).append(")); ");
      }
      o.append("V *").append(buf).append(" = tmp_alloc(").append(cap).append(" + 1); size_t ").append(w).append(" = 0; ");
      Ctx[] cx = {x};
      loops(o, ps, bs, tup, 0, 0, cx, new String[] {buf + "[" + w + " - 1]"}, () -> buf + "[" + w + "++] = " + ev(g[0], cx[0]) + "; ");
      o.append("V ").append(buf).append("_r = mk_set(").append(buf).append(", ").append(w).append("); tmp_release(").append(mk).append("); ").append(buf).append("_r; })");
      return o.toString();
    }
    case OPCODE_sso: {
      FormalParamNode[][] ps = n.getBdedQuantSymbolLists();
      ExprNode[] bs = n.getBdedQuantBounds();
      boolean[] tup = n.isBdedQuantATuple();
      if (ps.length != 1 || (!tup[0] && ps[0].length != 1)) throw refuse("set filter with several bound variables", n);
      String buf = nm("_b"), w = nm("_w"), mk = nm("_m");
      StringBuilder o = new StringBuilder("({ size_t " + mk + " = tmp_mark(); V *" + buf + " = tmp_alloc(VN(set_force(" + ev(bs[0], x) + ")) + 1); size_t " + w + " = 0; ");
      Ctx[] cx = {x};
      String[] elemVar = new String[1];
      loopsCapture(o, ps, bs, tup, cx, elemVar, new String[0], () -> "if (" + bo(g[0], cx[0]) + ") " + buf + "[" + w + "++] = " + elemVar[0] + "; ");
      o.append("V ").append(buf).append("_r = mk_set_sorted(").append(buf).append(", ").append(w).append("); tmp_release(").append(mk).append("); ").append(buf).append("_r; })");
      return o.toString();
    }
    case OPCODE_se: {
      String a = nm("_e");
      return "({ V " + a + "[" + Math.max(1, g.length) + "]; " + list(g, x, a) + "mk_set(" + a + ", " + g.length + "); })";
    }
    case OPCODE_tup: {
      String a = nm("_e");
      return "({ V " + a + "[" + Math.max(1, g.length) + "]; " + list(g, x, a) + "mk_seq(" + a + ", " + g.length + "); })";
    }
    case OPCODE_rc: {
      String k = nm("_k"), v = nm("_v");
      StringBuilder o = new StringBuilder("({ V " + k + "[" + g.length + "], " + v + "[" + g.length + "]; ");
      for (int i = 0; i < g.length; i++) {
        ExprOrOpArgNode[] pa = ((OpApplNode) g[i]).getArgs();
        o.append(k).append("[").append(i).append("] = ").append(ev(pa[0], x)).append("; ");
        o.append(v).append("[").append(i).append("] = ").append(ev(pa[1], x)).append("; ");
      }
      return o.append("mk_fcn(").append(k).append(", ").append(v).append(", ").append(g.length).append("); })").toString();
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
      String ic = "_ic" + (icCount++);
      protos.append("static uint64_t ").append(ic).append(";\n");
      return "rec_get_c(" + ev(g[0], x) + ", " + ev(g[1], x) + ", &" + ic + ")";
    }
    case OPCODE_fa: {
      String f = ev(g[0], x);
      return "fcn_apply(" + f + ", " + ev(g[1], x) + ")";
    }
    case OPCODE_sof: return "set_fcns(" + ev(g[0], x) + ", " + ev(g[1], x) + ")";
    case OPCODE_cp: {
      String a = nm("_e");
      return "({ V " + a + "[" + g.length + "]; " + list(g, x, a) + "set_prod(" + a + ", " + g.length + "); })";
    }
    case OPCODE_fc: case OPCODE_nrfs: {
      FormalParamNode[][] ps = n.getBdedQuantSymbolLists();
      ExprNode[] bs = n.getBdedQuantBounds();
      boolean[] tup = n.isBdedQuantATuple();
      boolean single = ps.length == 1 && !tup[0] && ps[0].length == 1;
      String kb = nm("_k"), vb = nm("_v"), w = nm("_w"), mk = nm("_m"), cap = nm("_n");
      StringBuilder o = new StringBuilder("({ size_t " + mk + " = tmp_mark(); size_t " + cap + " = 1; ");
      for (int i = 0; i < bs.length; i++) {
        int reps = tup[i] ? 1 : ps[i].length;
        for (int k = 0; k < reps; k++) o.append(cap).append(" *= VN(set_force(").append(ev(bs[i], x)).append(")); ");
      }
      o.append("V *").append(kb).append(" = tmp_alloc(").append(cap).append(" + 1), *").append(vb).append(" = tmp_alloc(").append(cap).append(" + 1); size_t ").append(w).append(" = 0; ");
      Ctx[] cx = {x};
      if (single) {
        String[] elemVar = new String[1];
        loopsCapture(o, ps, bs, tup, cx, elemVar, new String[] {vb + "[" + w + " - 1]"}, () -> kb + "[" + w + "] = " + elemVar[0] + "; " + vb + "[" + w + "++] = " + ev(g[0], cx[0]) + "; ");
      } else {
        List<FormalParamNode> flat = new ArrayList<>();
        for (int i = 0; i < ps.length; i++) {
          if (tup[i]) throw refuse("function constructor with tuple pattern and several domains", n);
          flat.addAll(Arrays.asList(ps[i]));
        }
        loops(o, ps, bs, tup, 0, 0, cx, new String[] {kb + "[" + w + " - 1]", vb + "[" + w + " - 1]"}, () -> {
          StringBuilder t = new StringBuilder("{ V _kt[" + flat.size() + "]; ");
          for (int i = 0; i < flat.size(); i++) t.append("_kt[").append(i).append("] = ").append(((BVal) cx[0].env.get(flat.get(i))).c()).append("; ");
          t.append(kb).append("[").append(w).append("] = mk_seq(_kt, ").append(flat.size()).append("); ").append(vb).append("[").append(w).append("++] = ").append(ev(g[0], cx[0])).append("; } ");
          return t.toString();
        });
      }
      o.append("V ").append(kb).append("_r = mk_fcn(").append(kb).append(", ").append(vb).append(", ").append(w).append("); tmp_release(").append(mk).append("); ").append(kb).append("_r; })");
      return o.toString();
    }
    case OPCODE_exc: {
      String r = nm("_r");
      boolean fresh = g[0] instanceof OpApplNode ga && ga.getOperator() instanceof OpDefNode gd && BuiltInOPs.getOpCode(gd.getName()) == OPCODE_rc;
      StringBuilder o = new StringBuilder("({ V " + r + "_0 = " + ev(g[0], x) + ", " + r + " = " + r + "_0; ");
      for (int i = 1; i < g.length; i++) {
        ExprOrOpArgNode[] pa = ((OpApplNode) g[i]).getArgs();
        ExprOrOpArgNode[] path = ((OpApplNode) pa[0]).getArgs();
        String p = nm("_p"), at = nm("_at");
        o.append("{ V ").append(p).append("[").append(path.length).append("]; ").append(list(path, x, p));
        o.append("V ").append(at).append(" = fcn_select(").append(r).append(", ").append(p).append(", ").append(path.length).append("); ");
        Ctx ax = x.at(at).live(at, r);
        o.append("if (").append(at).append(" != VNONE) ").append(r).append(" = (").append(fresh ? "1" : r + " != " + r + "_0").append(" ? fcn_update_own : fcn_update)(").append(r).append(", ").append(p).append(", ")
         .append(path.length).append(", ").append(ev(pa[1], ax)).append("); } ");
      }
      return o.append(r).append("; })").toString();
    }
    case OPCODE_prime: {
      if (x.primed) throw refuse("double prime", n);
      if (x.init) throw refuse("prime in initial predicate", n);
      return ev(g[0], x.prime());
    }
    case OPCODE_unchanged: return "v_bool(veq(" + ev(g[0], x.prime()) + ", " + ev(g[0], x) + "))";
    case OPCODE_sa: return "v_bool(" + bo(g[0], x) + " || veq(" + ev(g[1], x.prime()) + ", " + ev(g[1], x) + "))";
    case OPCODE_aa: return "v_bool(" + bo(g[0], x) + " && !veq(" + ev(g[1], x.prime()) + ", " + ev(g[1], x) + "))";
    case OPCODE_nop: return ev(g[0], x);
    case OPCODE_enabled: {
      if (x.primed || x.init) throw refuse("ENABLED inside a primed or initial context", n);
      String f = "en" + (nen++);
      List<String> lv = new ArrayList<>(x.live);
      StringBuilder sig = new StringBuilder("static int " + f + "(V *s0");
      for (String v : lv) sig.append(", V ").append(v);
      sig.append(")");
      protos.append(sig).append(";\n");
      StringBuilder b = new StringBuilder();
      act(g[0], new Ctx(x.env, false, false, null, lv), (o, y) -> o.append("tl_en_flag = 1;\n"), b);
      bodies.append(sig).append(" {\n  V s1b[2 * NS]; V *s1 = s1b; tl_unassigned(s1, NS);\n  int saved = tl_en_flag; tl_en_flag = 0;\n").append(b).append("  int r = tl_en_flag; tl_en_flag = saved; return r;\n}\n");
      StringBuilder c = new StringBuilder("v_bool(" + f + "(s0");
      for (String v : lv) c.append(", ").append(v);
      return c.append("))").toString();
    }
    default:
      throw refuse("builtin " + n.getOperator().getName(), n);
    }
  }

  void loopsCapture(StringBuilder o, FormalParamNode[][] ps, ExprNode[] bs, boolean[] tup, Ctx[] cx, String[] elemVar, String[] slots, Body body) {
    String s = nm("_s"), i = nm("_i"), e = nm("_x");
    o.append("{ V ").append(s).append(" = set_force(").append(ev(bs[0], cx[0])).append("); for (uint32_t ").append(i).append(" = 0; ")
     .append(i).append(" < VN(").append(s).append("); ").append(i).append("++) { V ").append(e).append(" = VD(").append(s).append(")[").append(i).append("]; ");
    Ctx saved = cx[0];
    if (tup[0]) {
      FormalParamNode[] t = ps[0];
      o.append("if (VK(").append(e).append(") != K_FCN || !VSEQ(").append(e).append(") || VN(").append(e).append(") != ").append(t.length).append(") tl_fail(75, \"tuple pattern mismatch\"); ");
      Ctx c = cx[0].live(e);
      for (int k = 0; k < t.length; k++) {
        String tv = nm("_t");
        o.append("V ").append(tv).append(" = VD(").append(e).append(")[").append(t.length + k).append("]; ");
        c = c.bindVal(t[k], tv);
      }
      cx[0] = c;
    } else {
      cx[0] = cx[0].bindValT(ps[0][0], e, elemTy(bs[0], saved));
    }
    elemVar[0] = e;
    String rm = nm("_rm");
    List<String> here = cx[0].live;
    o.append("uint64_t ").append(rm).append(" = TL_MARK(); ");
    o.append(body.get());
    o.append(rel(rm, here, slots));
    cx[0] = saved;
    o.append("} } ");
  }

  int nk = 0;
  int nen = 0;

  K lift(K k, Ctx x) {
    String f = "k" + (nk++);
    StringBuilder sig = new StringBuilder("static void " + f + "(V *s0, V *s1");
    for (String v : x.live) sig.append(", V ").append(v);
    sig.append(")");
    protos.append(sig).append(";\n");
    StringBuilder b = new StringBuilder();
    k.emit(b, x);
    bodies.append(sig).append(" {\n").append(b).append("}\n");
    final List<String> captured = new ArrayList<>(x.live);
    return (o, y) -> {
      o.append(f).append("(s0, s1");
      for (String v : captured) o.append(", ").append(v);
      o.append(");\n");
    };
  }

  OpDeclNode assignTarget(ExprOrOpArgNode lhs, Ctx x) {
    if (!(lhs instanceof OpApplNode a)) return null;
    if (x.init) {
      if (a.getOperator() instanceof OpDeclNode d && d.getKind() == VariableDeclKind && a.getArgs().length == 0) return d;
      return null;
    }
    if (a.getOperator() instanceof OpDefNode od && BuiltInOPs.getOpCode(od.getName()) == OPCODE_prime) {
      ExprOrOpArgNode in = a.getArgs()[0];
      if (in instanceof OpApplNode b && b.getOperator() instanceof OpDeclNode d && d.getKind() == VariableDeclKind) return d;
    }
    return null;
  }

  String target(Ctx x) { return x.init ? "s0" : "s1"; }

  void act(SemanticNode n, Ctx x, K k, StringBuilder o) {
    if (n.getKind() == LetInKind) {
      LetInNode l = (LetInNode) n;
      Ctx c = x;
      o.append("{\n");
      for (OpDefNode d : l.getLets()) {
        if (d.getInRecursive()) { c = letRec(d, c); continue; }
        if (d.getArity() == 0) {
          String m = nm("_L");
          o.append("V ").append(m).append(" = VNONE;\n");
          Env e = c.env.with(d, null);
          e.m.put(d, new BLet(d, e, m));
          c = new Ctx(e, c.primed, c.init, c.at, c.live).live(m);
        } else {
          Env e = c.env.with(d, null);
          e.m.put(d, new BLetFn(d, e));
          c = c.env(e);
        }
      }
      act(l.getBody(), c, k, o);
      o.append("}\n");
      return;
    }
    if (n.getKind() != OpApplKind) { guard(n, x, k, o); return; }
    OpApplNode a = (OpApplNode) n;
    SymbolNode op = a.getOperator();
    ExprOrOpArgNode[] g = a.getArgs();
    if (op instanceof FormalParamNode fp && g.length == 0) {
      Bind b = x.env.get(fp);
      if (b instanceof BExpr e) { act(e.e(), x.env(e.env()), k, o); return; }
      guard(n, x, k, o);
      return;
    }
    if (!(op instanceof OpDefNode d)) { guard(n, x, k, o); return; }
    int oc = BuiltInOPs.getOpCode(d.getName());
    if (oc == 0) {
      Bind lb = x.env.get(d);
      if (lb instanceof BLetFn lf && levelOf(lf.def()) >= (x.init ? 1 : 2)) { inlineAct(lf.def(), lf.env(), g, x, k, o, n); return; }
      if (lb != null || isStd(d)) { guard(n, x, k, o); return; }
      Object look = tool.lookup(d, Context.Empty, false);
      OpDefNode dd = look instanceof OpDefNode od ? od : d;
      if (levelOf(dd) >= (x.init ? 1 : 2) && dd.getKind() == UserDefinedOpKind) {
        if (dd.getInRecursive()) throw refuse("recursive action operator " + dd.getName(), n);
        inlineAct(dd, new Env(null), g, x, k, o, n);
        return;
      }
      guard(n, x, k, o);
      return;
    }
    switch (oc) {
    case OPCODE_cl: case OPCODE_land: conj(g, 0, x, k, o); return;
    case OPCODE_dl: case OPCODE_lor: {
      K kk = g.length > 1 ? lift(k, x) : k;
      for (ExprOrOpArgNode b : g) {
        String rm = nm("_rm");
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
      loops(inner, ps, bs, tup, 0, 0, cx, null, () -> {
        StringBuilder t = new StringBuilder("\n");
        act(g[0], cx[0], k, t);
        return t.toString();
      });
      o.append(inner).append("\n");
      return;
    }
    case OPCODE_ite: {
      K kk = lift(k, x);
      o.append("if (").append(bo(g[0], x)).append(") {\n");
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
        o.append(first ? "if (" : "else if (").append(bo(pa[0], x)).append(") {\n");
        act(pa[1], x, kk, o);
        o.append("}\n");
        first = false;
      }
      o.append(first ? "{\n" : "else {\n");
      if (other != null) act(other, x, kk, o);
      else o.append("tl_fail(75, \"In computing next states, TLC encountered a CASE with no conditions true.\");\n");
      o.append("}\n");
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
      int i = varIndex.get(v);
      String t = target(x), r = nm("_r"), as = nm("_as");
      if (typed(i)) {
        String rs = r + "s", ti = t + "[" + i + "]";
        o.append("{ V ").append(rs).append(" = VNONE; V ").append(r).append(" = ").append(rawOf(i, g[1], x, rs)).append(";\n");
        o.append("int ").append(as).append(" = ").append(ti).append(" == VNONE;\n");
        o.append("if (").append(as).append(" || TQ").append(i).append("(").append(ti).append(", ").append(t).append("[NS + ").append(i).append("], ").append(r).append(", ").append(rs).append(")) {\n");
        o.append("if (").append(as).append(") { ").append(ti).append(" = ").append(r).append("; ").append(t).append("[NS + ").append(i).append("] = ").append(rs).append("; }\n");
        k.emit(o, x);
        o.append("if (").append(as).append(") ").append(ti).append(" = VNONE;\n} }\n");
        return;
      }
      o.append("{ V ").append(r).append(" = ").append(ev(g[1], x)).append("; if (VK(").append(r).append(") == K_LAZY) ").append(r).append(" = v_norm(").append(r).append(");\n");
      o.append("int ").append(as).append(" = ").append(t).append("[").append(i).append("] == VNONE;\n");
      o.append("if (").append(as).append(" || veq(").append(t).append("[").append(i).append("], ").append(r).append(")) {\n");
      o.append("if (").append(as).append(") ").append(t).append("[").append(i).append("] = ").append(r).append(";\n");
      k.emit(o, x.live(r));
      o.append("if (").append(as).append(") ").append(t).append("[").append(i).append("] = VNONE;\n} }\n");
      return;
    }
    case OPCODE_in: {
      OpDeclNode v = assignTarget(g[0], x);
      if (v == null) { guard(n, x, k, o); return; }
      int i = varIndex.get(v);
      String t = target(x), S = nm("_S"), as = nm("_as"), e = nm("_e"), cnt = nm("_n"), one = nm("_o"), j = nm("_j");
      o.append("{ V ").append(S).append(" = ").append(ev(g[1], x)).append("; int ").append(as).append(" = ").append(t).append("[").append(i).append("] == VNONE;\n");
      o.append("const V *").append(e).append("; uint32_t ").append(cnt).append("; V ").append(one).append(";\n");
      o.append("if (").append(as).append(") { V _f = set_force(").append(S).append("); ").append(cnt).append(" = VN(_f); ").append(e).append(" = VD(_f); } else { ")
       .append(one).append(" = ").append(typed(i) ? "BXV(" + t + ", " + i + ", " + boxRaw(i, "_v") + ")" : t + "[" + i + "]").append("; ").append(cnt).append(" = set_mem(").append(S).append(", ").append(one).append("); ")
       .append(e).append(" = &").append(one).append("; }\n");
      o.append("for (uint32_t ").append(j).append(" = 0; ").append(j).append(" < ").append(cnt).append("; ").append(j).append("++) {\n");
      if (typed(i)) o.append("if (").append(as).append(") { V _rs = VNONE; ").append(t).append("[").append(i).append("] = ").append(unboxTo(i, e + "[" + j + "]", "_rs")).append("; ").append(t).append("[NS + ").append(i).append("] = _rs; }\n");
      else o.append("if (").append(as).append(") ").append(t).append("[").append(i).append("] = ").append(e).append("[").append(j).append("];\n");
      String rm = nm("_rm");
      o.append("{ uint64_t ").append(rm).append(" = TL_MARK();\n");
      k.emit(o, x);
      o.append(rel(rm, x.live)).append("}\n");
      o.append("}\nif (").append(as).append(") ").append(t).append("[").append(i).append("] = VNONE; }\n");
      return;
    }
    case OPCODE_unchanged: unchanged(g[0], x, k, o); return;
    case OPCODE_sa: {
      K kk = lift(k, x);
      o.append("{\n");
      act(g[0], x, kk, o);
      o.append("}\n{\n");
      unchanged(g[1], x, kk, o);
      o.append("}\n");
      return;
    }
    case OPCODE_nop: act(g[0], x, k, o); return;
    case OPCODE_bf:
      if (levelOfNode(g[0]) >= 2) throw refuse("\\A over an action", n);
      guard(n, x, k, o);
      return;
    case OPCODE_aa: throw refuse("<A>_v in an action", n);
    default:
      guard(n, x, k, o);
    }
  }

  static int levelOf(OpDefNode d) { return d.getBody() == null ? 0 : d.getBody().getLevel(); }
  static int levelOfNode(ExprOrOpArgNode e) { return e instanceof LevelNode l ? l.getLevel() : 0; }

  void conj(ExprOrOpArgNode[] g, int i, Ctx x, K k, StringBuilder o) {
    if (i == g.length) { k.emit(o, x); return; }
    act(g[i], x, (oo, y) -> conj(g, i + 1, new Ctx(x.env, x.primed, x.init, x.at, y.live), k, oo), o);
  }

  void inlineAct(OpDefNode d, Env base, ExprOrOpArgNode[] g, Ctx x, K k, StringBuilder o, SemanticNode n) {
    FormalParamNode[] ps = d.getParams();
    Env e = new Env(base);
    Ctx c = x;
    o.append("{\n");
    for (int i = 0; i < ps.length; i++) {
      if (ps[i].getArity() > 0) { e.m.put(ps[i], new BOpArg(g[i], x.env)); continue; }
      String memo = null;
      if (levelOfNode(g[i]) < 2) {
        memo = nm("_A");
        o.append("V ").append(memo).append(" = VNONE;\n");
        c = c.live(memo);
      }
      e.m.put(ps[i], new BExpr(g[i], x.env, memo));
    }
    act(d.getBody(), c.env(e), k, o);
    o.append("}\n");
  }

  void unchanged(ExprOrOpArgNode e, Ctx x, K k, StringBuilder o) {
    if (e instanceof OpApplNode a) {
      SymbolNode op = a.getOperator();
      if (op instanceof OpDeclNode d && d.getKind() == VariableDeclKind) {
        int i = varIndex.get(d);
        String t = target(x), r = nm("_r"), as = nm("_as");
        if (x.init) throw refuse("UNCHANGED in initial predicate", e);
        o.append("{ V ").append(r).append(" = s0[").append(i).append("]; int ").append(as).append(" = s1[").append(i).append("] == VNONE;\n");
        String eq = typed(i) ? "TQ" + i + "(s1[" + i + "], s1[NS + " + i + "], " + r + ", VNONE)" : "veq(s1[" + i + "], " + r + ")";
        o.append("if (").append(as).append(" || ").append(eq).append(") {\nif (").append(as).append(") s1[").append(i).append("] = ").append(r).append(";\n");
        k.emit(o, x);
        o.append("if (").append(as).append(") s1[").append(i).append("] = VNONE;\n} }\n");
        return;
      }
      if (op instanceof OpDefNode d) {
        int oc = BuiltInOPs.getOpCode(d.getName());
        if (oc == OPCODE_tup) { unchangedList(a.getArgs(), 0, x, k, o); return; }
        if (oc == 0 && a.getArgs().length == 0 && !isStd(d) && x.env.get(d) == null) {
          Object look = tool.lookup(d, Context.Empty, false);
          OpDefNode dd = look instanceof OpDefNode od ? od : d;
          if (dd.getKind() == UserDefinedOpKind) { unchanged(dd.getBody(), x, k, o); return; }
        }
      }
      if (op instanceof FormalParamNode fp && a.getArgs().length == 0 && x.env.get(fp) instanceof BExpr be) {
        unchanged(be.e(), x.env(be.env()), k, o);
        return;
      }
    }
    o.append("if (veq(").append(ev(e, x.prime())).append(", ").append(ev(e, x)).append(")) {\n");
    k.emit(o, x);
    o.append("}\n");
  }

  void unchangedList(ExprOrOpArgNode[] g, int i, Ctx x, K k, StringBuilder o) {
    if (i == g.length) { k.emit(o, x); return; }
    unchanged(g[i], x, (oo, y) -> unchangedList(g, i + 1, new Ctx(x.env, x.primed, x.init, x.at, y.live), k, oo), o);
  }

  void guard(SemanticNode n, Ctx x, K k, StringBuilder o) {
    o.append("if (").append(bo(n, x)).append(") {\n");
    k.emit(o, x);
    o.append("}\n");
  }

  static final int TB = 0, TI = 1, TE = 2, TS = 3;

  final class Univ {
    final int id;
    final boolean ints;
    final long lo;
    final List<String> at;
    final int n;
    Univ(int id, boolean ints, long lo, int n, List<String> at) { this.id = id; this.ints = ints; this.lo = lo; this.n = n; this.at = at; }
    boolean has(Univ o) {
      if (o.ints != ints) return false;
      if (ints) return o.n == 0 || (o.lo >= lo && o.lo + o.n <= lo + n);
      return at.containsAll(o.at);
    }
    int pos(String a) { return at.indexOf(a); }
    String elem(int k) { return ints ? "v_int(" + (lo + k) + ")" : a2v(at.get(k)); }
  }

  static final class Ty {
    final int k;
    final long lo, hi;
    final Univ el, fixed;
    Ty(int k, long lo, long hi, Univ el, Univ fixed) { this.k = k; this.lo = lo; this.hi = hi; this.el = el; this.fixed = fixed; }
    String key() { return k + ":" + lo + ":" + hi + ":" + (el == null ? "-" : el.id) + ":" + (fixed == null ? "-" : fixed.id); }
  }

  static final Ty T_BOOL = new Ty(TB, 0, 1, null, null);
  static Ty tInt(long lo, long hi) { return new Ty(TI, lo, hi, null, null); }
  static final Ty T_INT = tInt(Long.MIN_VALUE, Long.MAX_VALUE);

  static final class TX {
    final Ty t;
    final String c;
    final java.util.function.Function<Univ, String> r;
    TX(Ty t, String c, java.util.function.Function<Univ, String> r) { this.t = t; this.c = c; this.r = r; }
  }

  record BTyped(TX v) implements Bind {}

  final List<Univ> univs = new ArrayList<>();
  final Map<String, Univ> univByKey = new HashMap<>();
  final Map<String, String> atomText = new HashMap<>();
  Ty[] vty;
  boolean boxedMode;
  int nslots;

  String a2v(String a) { return a; }

  int atomCmp(String a, String b) {
    boolean ma = a.startsWith("M"), mb = b.startsWith("M");
    if (ma != mb) return ma ? -1 : 1;
    return Integer.compare(UniqueString.uniqueStringOf(atomText.get(a)).getTok(), UniqueString.uniqueStringOf(atomText.get(b)).getTok());
  }

  Univ univAtoms(Collection<String> names) {
    List<String> l = new ArrayList<>(new TreeSet<>(names));
    l.sort(this::atomCmp);
    String k = "a" + l;
    Univ u = univByKey.get(k);
    if (u == null) { u = new Univ(univs.size(), false, 0, l.size(), l); univs.add(u); univByKey.put(k, u); }
    return u;
  }

  Univ univInts(long lo, long hi) {
    String k = "i" + lo + ":" + hi;
    Univ u = univByKey.get(k);
    if (u == null) { u = new Univ(univs.size(), true, lo, (int) (hi - lo + 1), null); univs.add(u); univByKey.put(k, u); }
    return u;
  }

  String atomOf(tlc2.value.impl.Value v) {
    if (v instanceof StringValue sv) { String n = str(sv.getVal()); atomText.put(n, sv.getVal().toString()); return n; }
    if (v instanceof ModelValue mv) { String n = value(mv, null); atomText.put(n, mv.val.toString()); return n; }
    return null;
  }

  static final int MAXU = 63, MAXVU = 31;

  Univ setUniv(tlc2.value.impl.Value v, int max) {
    if (v instanceof IntervalValue iv) {
      if ((long) iv.high - iv.low + 1 > max || iv.high < iv.low) return null;
      return univInts(iv.low, iv.high);
    }
    if (!(v instanceof SetEnumValue se)) return null;
    se.normalize();
    int n = se.elems.size();
    if (n == 0 || n > max) return null;
    boolean ints = true, atoms = true;
    long lo = Long.MAX_VALUE, hi = Long.MIN_VALUE;
    List<String> at = new ArrayList<>();
    for (int i = 0; i < n; i++) {
      tlc2.value.impl.Value e = se.elems.elementAt(i);
      if (e instanceof IntValue x) { atoms = false; lo = Math.min(lo, x.val); hi = Math.max(hi, x.val); }
      else { ints = false; String a = atomOf(e); if (a == null) return null; at.add(a); }
    }
    if (ints && hi - lo + 1 <= max) return univInts(lo, hi);
    if (atoms) return univAtoms(at);
    return null;
  }

  tlc2.value.impl.Value constEval(SemanticNode e) {
    try {
      Object o = tool.eval(e, Context.Empty, TLCState.Empty);
      return o instanceof tlc2.value.impl.Value v ? v : null;
    } catch (Throwable t) {
      return null;
    }
  }

  void deriveTypes() {
    vty = new Ty[vars.length];
    nslots = vars.length;
    String[] st = tool.getModelConfig().getSymmetry() == null || tool.getModelConfig().getSymmetry().isEmpty() ? null : new String[0];
    Action[] invs = tool.getInvariants();
    if (tool.getImpliedTemporals().length > 0 && st != null) return;
    for (Action a : invs) if (a.con == Context.Empty) collectTypes(a.pred, new HashSet<>());
    if (st != null) {
      Set<String> dom = symDomain();
      for (int i = 0; i < vty.length; i++) {
        Ty t = vty[i];
        if (t == null || dom == null) { if (dom == null) vty[i] = null; continue; }
        Univ u = t.k == TE || t.k == TS ? t.fixed : null;
        if (u == null || u.ints) continue;
        boolean any = false, all = true;
        for (String d : dom) { if (u.at.contains(d)) any = true; else all = false; }
        if (any && !all) vty[i] = null;
      }
    }
  }

  Set<String> symDomain() {
    String sym = tool.getModelConfig().getSymmetry();
    for (OpDefNode od : tool.getSpecProcessor().getRootModule().getOpDefs()) {
      if (!od.getName().toString().equals(sym) || od.getArity() != 0) continue;
      tlc2.value.impl.Value v = constEval(od.getBody());
      if (!(v instanceof Enumerable en)) return null;
      Set<String> d = new HashSet<>();
      ValueEnumeration it = en.elements();
      for (tlc2.value.impl.Value f; (f = it.nextElement()) != null;) {
        if (!(f instanceof FcnRcdValue fr)) return null;
        for (tlc2.value.impl.Value k : fr.domain) { String a = atomOf(k); if (a == null) return null; d.add(a); }
      }
      return d;
    }
    return null;
  }

  void collectTypes(SemanticNode n, Set<OpDefNode> seen) {
    if (!(n instanceof OpApplNode a)) return;
    SymbolNode op = a.getOperator();
    ExprOrOpArgNode[] g = a.getArgs();
    if (!(op instanceof OpDefNode d)) return;
    int oc = BuiltInOPs.getOpCode(d.getName());
    if (oc == OPCODE_cl || oc == OPCODE_land) { for (ExprOrOpArgNode x : g) collectTypes(x, seen); return; }
    if (oc == OPCODE_in || oc == OPCODE_subseteq) {
      if (!(g[0] instanceof OpApplNode l) || !(l.getOperator() instanceof OpDeclNode v) || v.getKind() != VariableDeclKind || l.getArgs().length > 0) return;
      int i = varIndex.get(v);
      if (vty[i] != null || levelOfNode(g[1]) != 0) return;
      boolean sub = oc == OPCODE_subseteq;
      ExprOrOpArgNode s = g[1];
      if (!sub && s instanceof OpApplNode sa && sa.getOperator() instanceof OpDefNode sd && BuiltInOPs.getOpCode(sd.getName()) == OPCODE_subset) { sub = true; s = sa.getArgs()[0]; }
      tlc2.value.impl.Value val = constEval(s);
      if (val == null) return;
      if (sub) {
        Univ u = setUniv(val, MAXVU);
        if (u != null) vty[i] = new Ty(TS, 0, 0, u, u);
        return;
      }
      if (val instanceof SetEnumValue se) {
        se.normalize();
        if (se.elems.size() == 2 && se.elems.elementAt(0) instanceof BoolValue && se.elems.elementAt(1) instanceof BoolValue) { vty[i] = T_BOOL; return; }
      }
      Univ u = setUniv(val, 1 << 16);
      if (u == null) return;
      if (u.ints) { if (u.lo >= Integer.MIN_VALUE && u.lo + u.n - 1 <= Integer.MAX_VALUE) vty[i] = new Ty(TI, u.lo, u.lo + u.n - 1, null, null); }
      else vty[i] = new Ty(TE, 0, 0, u, u);
      return;
    }
    if (oc != 0 || g.length > 0 || d.getKind() != UserDefinedOpKind || isStd(d)) return;
    Object o = tool.lookup(d, Context.Empty, false);
    OpDefNode dd = o instanceof OpDefNode od ? od : d;
    if (dd.getBody() == null || dd.getArity() != 0 || !seen.add(dd)) return;
    collectTypes(dd.getBody(), seen);
  }

  boolean typed(int i) { return vty != null && vty[i] != null; }

  String rawType(int i) {
    Ty t = vty[i];
    return t.k == TS ? "uint64_t" : t.k == TI ? "int64_t" : t.k == TB ? "int" : "uint32_t";
  }

  String readTyped(int i, Ctx x) {
    Ty t = vty[i];
    String s = x.primed ? "s1" : "s0";
    boolean chk = x.primed || x.init;
    switch (t.k) {
    case TB: return chk ? "TRB(" + s + ", " + i + ")" : "((int)RV(" + s + ", " + i + "))";
    case TI: return chk ? "TRI(" + s + ", " + i + ", " + t.lo + "ll)" : "((int64_t)RV(" + s + ", " + i + ") + " + t.lo + "ll)";
    default: return chk ? "((" + rawType(i) + ")TRC(" + s + ", " + i + "))" : "((" + rawType(i) + ")RV(" + s + ", " + i + "))";
    }
  }

  String boxRaw(int i, String r) {
    Ty t = vty[i];
    switch (t.k) {
    case TB: return r;
    case TI: return "v_int((int64_t)" + r + " + " + t.lo + "ll)";
    case TE: return "AT[" + r + "]";
    default: return mbox(t.fixed, r);
    }
  }

  String mbox(Univ u, String m) {
    return u.n <= 8 ? "U" + u.id + "b[" + m + "]" : "tl_mbox(" + m + ", U" + u.id + "v, " + u.n + ")";
  }

  String unboxTo(int i, String v, String side) {
    Ty t = vty[i];
    switch (t.k) {
    case TB: return "tl_ubb(" + v + ", &" + side + ")";
    case TI: return "tl_ubi(" + v + ", " + t.lo + "ll, &" + side + ")";
    case TE: return "tl_ube(" + v + ", &" + side + ")";
    default: return "tl_ubm(" + v + ", U" + t.fixed.id + "v, " + t.fixed.n + ", &" + side + ")";
    }
  }

  String rawOf(int i, SemanticNode e, Ctx x, String side) {
    Ty t = vty[i];
    TX v = tv(e, x);
    if (v != null) {
      if (t.k == TB && v.t.k == TB) return "(V)(" + v.c + ")";
      if (t.k == TI && v.t.k == TI) return "tl_rawi(" + v.c + ", " + t.lo + "ll, &" + side + ")";
      if (t.k == TE && v.t.k == TE) return "(V)(" + v.c + ")";
      if (t.k == TS && v.t.k == TS) { String m = v.r.apply(t.fixed); if (m != null) return "(V)(" + m + ")"; }
    }
    if (t.k == TI && isInt(e, x)) return "tl_rawi(" + iv(e, x) + ", " + t.lo + "ll, &" + side + ")";
    if (t.k == TB && isBoolish(e)) return "(V)(" + bo(e, x) + ")";
    return unboxTo(i, ev(e, x), side);
  }

  boolean isBoolish(SemanticNode n) {
    if (!(n instanceof OpApplNode a) || !(a.getOperator() instanceof OpDefNode d)) return false;
    switch (BuiltInOPs.getOpCode(d.getName())) {
    case OPCODE_cl: case OPCODE_land: case OPCODE_dl: case OPCODE_lor: case OPCODE_lnot: case OPCODE_implies: case OPCODE_equiv:
    case OPCODE_eq: case OPCODE_noteq: case OPCODE_in: case OPCODE_notin: case OPCODE_subseteq: case OPCODE_be: case OPCODE_bf:
      return true;
    case 0: {
      String s = d.getName().toString();
      return isStd(d) && (s.equals("<") || s.equals(">") || s.equals("\\leq") || s.equals("=<") || s.equals("<=") || s.equals("\\geq") || s.equals(">="));
    }
    default: return false;
    }
  }

  TX txBool(String c) { return new TX(T_BOOL, c, null); }
  TX txInt(String c, long lo, long hi) { return new TX(tInt(lo, hi), c, null); }
  TX txEnum(String c, Univ el) { return new TX(new Ty(TE, 0, 0, el, null), c, null); }

  TX constTx(tlc2.value.impl.Value v) {
    if (v instanceof BoolValue b) return txBool(b.val ? "1" : "0");
    if (v instanceof IntValue i) return txInt("((int64_t)" + i.val + ")", i.val, i.val);
    String a = atomOf(v);
    if (a != null) return txEnum("AT_" + a, univAtoms(List.of(a)));
    if (v instanceof IntervalValue || v instanceof SetEnumValue) {
      if (v instanceof SetEnumValue se) { se.normalize(); if (se.elems.size() == 0) return emptySet(); }
      Univ el = setUniv(v, MAXU);
      if (el == null) return null;
      List<String> at = new ArrayList<>();
      List<Long> is = new ArrayList<>();
      tlc2.value.impl.Value sv = v instanceof IntervalValue ? (tlc2.value.impl.Value) ((IntervalValue) v).toSetEnum() : v;
      SetEnumValue se = (SetEnumValue) sv;
      se.normalize();
      for (int k = 0; k < se.elems.size(); k++) {
        tlc2.value.impl.Value e = se.elems.elementAt(k);
        if (e instanceof IntValue x) is.add((long) x.val); else at.add(atomOf(e));
      }
      return new TX(new Ty(TS, 0, 0, el, null), null, u -> {
        if (!u.has(el)) return null;
        long m = 0;
        if (u.ints) for (long x : is) m |= 1L << (x - u.lo);
        else for (String x : at) m |= 1L << u.pos(x);
        return "((uint64_t)" + Long.toUnsignedString(m) + "ull)";
      });
    }
    return null;
  }

  TX emptySet() { return new TX(new Ty(TS, 0, 0, null, null), null, u -> "((uint64_t)0)"); }

  final Map<OpDefNode, Optional<tlc2.value.impl.Value>> foldMemo = new HashMap<>();
  static final Set<String> IMPURE = Set.of("Print", "PrintT", "Assert", "TLCSet", "TLCGet", "RandomElement", "JavaTime", "TLCEval");

  boolean pure(SemanticNode n, Set<OpDefNode> seen) {
    if (n instanceof LetInNode l) {
      for (OpDefNode d : l.getLets()) if (d.getBody() != null && !pure(d.getBody(), seen)) return false;
      return pure(l.getBody(), seen);
    }
    if (!(n instanceof OpApplNode a)) return true;
    SymbolNode op = a.getOperator();
    if (IMPURE.contains(op.getName().toString())) return false;
    if (op instanceof OpDefNode d && d.getKind() == UserDefinedOpKind && d.getBody() != null && seen.add(d) && !pure(d.getBody(), seen)) return false;
    for (ExprOrOpArgNode g : a.getArgs()) if (g != null && !pure(g, seen)) return false;
    ExprNode[] bs = a.getBdedQuantBounds();
    if (bs != null) for (ExprNode b : bs) if (!pure(b, seen)) return false;
    return true;
  }

  tlc2.value.impl.Value fold(OpDefNode d) {
    Optional<tlc2.value.impl.Value> m = foldMemo.get(d);
    if (m != null) return m.orElse(null);
    tlc2.value.impl.Value v = null;
    if (d.getBody() != null && pure(d.getBody(), new HashSet<>())) v = constEval(d.getBody());
    if (v instanceof Enumerable en && !(v instanceof SetEnumValue) && !(v instanceof IntervalValue)) v = null;
    foldMemo.put(d, Optional.ofNullable(v));
    return v;
  }

  TX tvBind(Bind b, Ctx x) {
    if (b instanceof BTyped t) return t.v();
    if (b instanceof BVal v && v.t() != null) {
      Ty t = v.t();
      switch (t.k) {
      case TB: return txBool("((int)(" + v.c() + "))");
      case TI: return txInt("int_of(" + v.c() + ")", t.lo, t.hi);
      case TE: return txEnum("AIX(" + v.c() + ")", t.el);
      default: return null;
      }
    }
    if (b instanceof BExpr e) { TX r = tv(e.e(), x.env(e.env())); return r == null || (r.c != null && r.c.length() > 300) ? null : r; }
    return null;
  }

  TX tv(SemanticNode n, Ctx x) {
    if (boxedMode) return null;
    switch (n.getKind()) {
    case NumeralKind: {
      NumeralNode nn = (NumeralNode) n;
      if (nn.bigVal() != null) return null;
      return txInt("((int64_t)" + nn.val() + ")", nn.val(), nn.val());
    }
    case StringKind: return constTx(new StringValue(((StringNode) n).getRep()));
    case OpApplKind: return tvAppl((OpApplNode) n, x);
    default: return null;
    }
  }

  TX tvAppl(OpApplNode n, Ctx x) {
    SymbolNode op = n.getOperator();
    ExprOrOpArgNode[] g = n.getArgs();
    if (op instanceof FormalParamNode fp) {
      if (g.length > 0) return null;
      Bind b = x.env.get(fp);
      return b == null ? null : tvBind(b, x);
    }
    if (op instanceof OpDeclNode d) {
      if (g.length > 0) return null;
      if (d.getKind() == VariableDeclKind) {
        int i = varIndex.get(d);
        if (!typed(i)) return null;
        Ty t = vty[i];
        String c = readTyped(i, x);
        switch (t.k) {
        case TB: return txBool(c);
        case TI: return txInt(c, t.lo, t.hi);
        case TE: return txEnum(c, t.fixed);
        default: { Univ u = t.fixed; return new TX(new Ty(TS, 0, 0, u, u), null, w -> w == u ? c : null); }
        }
      }
      if (d.getKind() == ConstantDeclKind) {
        Object o = tool.lookup(d, Context.Empty, false);
        if (o instanceof tlc2.value.impl.Value v) return constTx(v);
        if (o instanceof OpDefNode od && od.getArity() == 0 && od.getLevel() == 0) { tlc2.value.impl.Value v = fold(od); return v == null ? null : constTx(v); }
      }
      return null;
    }
    if (!(op instanceof OpDefNode d)) return null;
    int oc = BuiltInOPs.getOpCode(d.getName());
    if (oc != 0) return tvBuiltin(oc, n, x);
    if (d.getKind() == BuiltInKind) {
      switch (d.getName().toString()) {
      case "TRUE": return txBool("1");
      case "FALSE": return txBool("0");
      default: return null;
      }
    }
    if (x.env.get(d) != null) return null;
    if (isStd(d)) return tvStd(d, g, x);
    Object o = tool.lookup(d, Context.Empty, false);
    OpDefNode dd = o instanceof OpDefNode od ? od : d;
    if (o instanceof tlc2.value.impl.Value v) return g.length == 0 ? constTx(v) : null;
    if (dd.getKind() != UserDefinedOpKind || dd.getInRecursive() || dd.getBody() == null) return null;
    if (g.length == 0 && dd.getLevel() == 0) { tlc2.value.impl.Value v = fold(dd); return v == null ? null : constTx(v); }
    FormalParamNode[] ps = dd.getParams();
    if (ps.length != g.length) return null;
    Env e = new Env(null);
    for (int i = 0; i < ps.length; i++) {
      if (ps[i].getArity() > 0) return null;
      TX a = tv(g[i], x);
      if (a == null || (a.c != null && a.c.length() > 300)) return null;
      e.m.put(ps[i], new BTyped(a));
    }
    if (inlining > 8) return null;
    inlining++;
    try {
      TX r = tv(dd.getBody(), new Ctx(e, x.primed, x.init, null, x.live));
      return r == null || (r.c != null && r.c.length() > 3000) ? null : r;
    } finally {
      inlining--;
    }
  }

  int inlining;

  TX tvStd(OpDefNode d, ExprOrOpArgNode[] g, Ctx x) {
    String s = d.getName().toString();
    switch (s) {
    case "+": case "-": case "*": case "\\div": case "%": {
      TX a = tv(g[0], x), b = tv(g[1], x);
      if (a == null || b == null || a.t.k != TI || b.t.k != TI) return null;
      String f = s.equals("+") ? "i_add" : s.equals("-") ? "i_sub" : s.equals("*") ? "i_mul" : s.equals("%") ? "i_mod" : "i_div";
      return txInt(f + "(" + a.c + ", " + b.c + ")", Long.MIN_VALUE, Long.MAX_VALUE);
    }
    case "-.": {
      TX a = tv(g[0], x);
      if (a == null || a.t.k != TI) return null;
      return txInt("i_neg(" + a.c + ")", Long.MIN_VALUE, Long.MAX_VALUE);
    }
    case "<": case ">": case "\\leq": case "=<": case "<=": case "\\geq": case ">=": {
      TX a = tv(g[0], x), b = tv(g[1], x);
      if (a == null || b == null || a.t.k != TI || b.t.k != TI) return null;
      String o = s.equals("<") ? "<" : s.equals(">") ? ">" : s.equals("\\geq") || s.equals(">=") ? ">=" : "<=";
      return txBool("(" + a.c + " " + o + " " + b.c + ")");
    }
    case "..": {
      TX a = tv(g[0], x), b = tv(g[1], x);
      if (a == null || b == null || a.t.k != TI || b.t.k != TI || !a.c.matches("\\(\\(int64_t\\)-?\\d+\\)") || !b.c.matches("\\(\\(int64_t\\)-?\\d+\\)")) return null;
      if (a.t.lo > b.t.lo) return emptySet();
      if (b.t.lo - a.t.lo >= MAXU) return null;
      return constTx(new IntervalValue((int) a.t.lo, (int) b.t.lo));
    }
    case "Cardinality": {
      TX a = tv(g[0], x);
      if (a == null || a.t.k != TS) return null;
      Univ u = pickU(a, null);
      if (u == null) return null;
      String m = a.r.apply(u);
      return m == null ? null : txInt("((int64_t)__builtin_popcountll(" + m + "))", 0, u.n);
    }
    default: return null;
    }
  }

  Univ pickU(TX a, TX b) {
    Univ f = a.t.fixed;
    if (b != null && b.t.fixed != null) { if (f != null && f != b.t.fixed) return null; f = b.t.fixed; }
    if (f != null) return f;
    Univ ea = a.t.el, eb = b == null ? null : b.t.el;
    if (ea == null) return eb != null ? eb : univAtoms(List.of());
    if (eb == null || ea.has(eb)) return ea;
    if (eb.has(ea)) return eb;
    if (ea.ints != eb.ints) return null;
    if (ea.ints) {
      long lo = Math.min(ea.lo, eb.lo), hi = Math.max(ea.lo + ea.n, eb.lo + eb.n) - 1;
      return hi - lo + 1 <= MAXU ? univInts(lo, hi) : null;
    }
    Set<String> s = new HashSet<>(ea.at);
    s.addAll(eb.at);
    return s.size() <= MAXU ? univAtoms(s) : null;
  }

  Univ joinEl(Univ a, Univ b) {
    if (a == null || b == null) return null;
    if (a.has(b)) return a;
    if (b.has(a)) return b;
    if (a.ints != b.ints) return null;
    if (a.ints) { long lo = Math.min(a.lo, b.lo), hi = Math.max(a.lo + a.n, b.lo + b.n) - 1; return hi - lo + 1 <= MAXU ? univInts(lo, hi) : null; }
    Set<String> s = new HashSet<>(a.at);
    s.addAll(b.at);
    return s.size() <= MAXU ? univAtoms(s) : null;
  }

  TX tvSetOp(int oc, TX a, TX b) {
    if (a == null || b == null || a.t.k != TS || b.t.k != TS) return null;
    if (a.t.fixed != null && b.t.fixed != null && a.t.fixed != b.t.fixed) return null;
    Univ fx = a.t.fixed != null ? a.t.fixed : b.t.fixed;
    Univ el = a.t.el;
    if (oc == OPCODE_cup && b.t.el != null) {
      el = a.t.el == null ? b.t.el : joinEl(a.t.el, b.t.el);
      if (el == null) return null;
    }
    String op = oc == OPCODE_cup ? " | " : oc == OPCODE_cap ? " & " : " & ~";
    return new TX(new Ty(TS, 0, 0, el, fx), null, u -> {
      String ma = a.r.apply(u), mb = b.r.apply(u);
      return ma == null || mb == null ? null : "(" + ma + op + mb + ")";
    });
  }

  TX tvBuiltin(int oc, OpApplNode n, Ctx x) {
    ExprOrOpArgNode[] g = n.getArgs();
    switch (oc) {
    case OPCODE_cl: case OPCODE_land: case OPCODE_dl: case OPCODE_lor: {
      StringBuilder b = new StringBuilder("(");
      for (int i = 0; i < g.length; i++) {
        TX a = tv(g[i], x);
        if (a == null || a.t.k != TB) return null;
        if (i > 0) b.append(oc == OPCODE_cl || oc == OPCODE_land ? " && " : " || ");
        b.append(a.c);
      }
      return txBool(b.append(")").toString());
    }
    case OPCODE_lnot: { TX a = tv(g[0], x); return a == null || a.t.k != TB ? null : txBool("(!" + a.c + ")"); }
    case OPCODE_implies: case OPCODE_equiv: {
      TX a = tv(g[0], x), b = tv(g[1], x);
      if (a == null || b == null || a.t.k != TB || b.t.k != TB) return null;
      return txBool(oc == OPCODE_implies ? "(!" + a.c + " || " + b.c + ")" : "(" + a.c + " == " + b.c + ")");
    }
    case OPCODE_eq: case OPCODE_noteq: {
      String c = tvEq(g[0], g[1], x);
      return c == null ? null : txBool(oc == OPCODE_eq ? c : "(!" + c + ")");
    }
    case OPCODE_in: case OPCODE_notin: {
      String c = tvIn(g[0], g[1], x);
      return c == null ? null : txBool(oc == OPCODE_in ? c : "(!" + c + ")");
    }
    case OPCODE_subseteq: {
      TX a = tv(g[0], x), b = tv(g[1], x);
      if (a == null || b == null || a.t.k != TS || b.t.k != TS) return null;
      Univ u = pickU(a, b);
      if (u == null) return null;
      String ma = a.r.apply(u), mb = b.r.apply(u);
      return ma == null || mb == null ? null : txBool("((" + ma + " & ~" + mb + ") == 0)");
    }
    case OPCODE_cup: case OPCODE_cap: case OPCODE_setdiff: return tvSetOp(oc, tv(g[0], x), tv(g[1], x));
    case OPCODE_se: {
      if (g.length == 0) return emptySet();
      List<TX> es = new ArrayList<>();
      Univ el = null;
      for (ExprOrOpArgNode e : g) {
        TX t = tv(e, x);
        if (t == null) return null;
        Univ te;
        if (t.t.k == TE && t.t.el != null) te = t.t.el;
        else if (t.t.k == TI && t.t.lo > Long.MIN_VALUE && t.t.hi < Long.MAX_VALUE && t.t.hi - t.t.lo < MAXU) te = univInts(t.t.lo, t.t.hi);
        else return null;
        el = el == null ? te : joinEl(el, te);
        if (el == null) return null;
        es.add(t);
      }
      Univ fel = el;
      return new TX(new Ty(TS, 0, 0, fel, null), null, u -> {
        if (!u.has(fel)) return null;
        StringBuilder b = new StringBuilder("(0");
        for (TX t : es) {
          if (u.ints) b.append(" | (1ull << (").append(t.c).append(" - ").append(u.lo).append("ll))");
          else if (t.c.startsWith("AT_")) b.append(" | (1ull << ").append(u.pos(t.c.substring(3))).append(")");
          else b.append(" | (1ull << U").append(u.id).append("p[").append(t.c).append("])");
        }
        return b.append(")").toString();
      });
    }
    case OPCODE_ite: {
      TX c = tv(g[0], x), a = tv(g[1], x), b = tv(g[2], x);
      if (c == null || a == null || b == null || c.t.k != TB) return null;
      return tvJoin(c.c, a, b);
    }
    default: return null;
    }
  }

  TX tvJoin(String c, TX a, TX b) {
    if (a.t.k != b.t.k) return null;
    switch (a.t.k) {
    case TB: return txBool("(" + c + " ? " + a.c + " : " + b.c + ")");
    case TI: return txInt("(" + c + " ? " + a.c + " : " + b.c + ")", Math.min(a.t.lo, b.t.lo), Math.max(a.t.hi, b.t.hi));
    case TE: return txEnum("(" + c + " ? " + a.c + " : " + b.c + ")", joinEl(a.t.el, b.t.el));
    default: {
      if (a.t.fixed != null && b.t.fixed != null && a.t.fixed != b.t.fixed) return null;
      Univ el = a.t.el == null ? b.t.el : b.t.el == null ? a.t.el : joinEl(a.t.el, b.t.el);
      if (a.t.el != null && b.t.el != null && el == null) return null;
      return new TX(new Ty(TS, 0, 0, el, a.t.fixed != null ? a.t.fixed : b.t.fixed), null, u -> {
        String ma = a.r.apply(u), mb = b.r.apply(u);
        return ma == null || mb == null ? null : "(" + c + " ? " + ma + " : " + mb + ")";
      });
    }
    }
  }

  String tvEq(ExprOrOpArgNode l, ExprOrOpArgNode r, Ctx x) {
    TX a = tv(l, x);
    if (a == null) return null;
    TX b = tv(r, x);
    if (b == null || a.t.k != b.t.k) return null;
    if (a.t.k != TS) return "(" + a.c + " == " + b.c + ")";
    Univ u = pickU(a, b);
    if (u == null) return null;
    String ma = a.r.apply(u), mb = b.r.apply(u);
    return ma == null || mb == null ? null : "(" + ma + " == " + mb + ")";
  }

  String tvIn(ExprOrOpArgNode e, ExprOrOpArgNode s, Ctx x) {
    TX a = tv(e, x);
    if (a == null) return null;
    if (s instanceof OpApplNode sa && sa.getOperator() instanceof OpDefNode sd) {
      String nm = sd.getName().toString();
      if (a.t.k == TI && isStd(sd) && nm.equals("..")) {
        TX lo = tv(sa.getArgs()[0], x), hi = tv(sa.getArgs()[1], x);
        if (lo == null || hi == null || lo.t.k != TI || hi.t.k != TI) return null;
        return "({ int64_t _ie = " + a.c + "; _ie >= " + lo.c + " && _ie <= " + hi.c + "; })";
      }
      if (a.t.k == TI && isStd(sd) && nm.equals("Nat")) return "(" + a.c + " >= 0)";
      if (a.t.k == TI && isStd(sd) && nm.equals("Int")) return "({ (void)" + a.c + "; 1; })";
      if (a.t.k == TB && sd.getKind() == BuiltInKind && nm.equals("BOOLEAN")) return "({ (void)" + a.c + "; 1; })";
    }
    TX b = tv(s, x);
    if (b == null || b.t.k != TS) return null;
    if (a.t.k == TE) {
      Univ u = pickU(b, null);
      if (u == null || u.ints) return null;
      String m = b.r.apply(u);
      if (m == null) return null;
      if (a.c.startsWith("AT_")) { int p = u.pos(a.c.substring(3)); return p < 0 ? "({ (void)" + m + "; 0; })" : "((" + m + " >> " + p + ") & 1)"; }
      return "({ int _ip = U" + u.id + "p[" + a.c + "]; _ip >= 0 && ((" + m + " >> _ip) & 1); })";
    }
    if (a.t.k == TI) {
      Univ u = pickU(b, null);
      if (u == null || !u.ints) return null;
      String m = b.r.apply(u);
      if (m == null) return null;
      return "({ int64_t _ie = " + a.c + " - " + u.lo + "ll; _ie >= 0 && _ie < " + u.n + " && ((" + m + " >> _ie) & 1); })";
    }
    return null;
  }

  String boxTx(TX t) {
    switch (t.t.k) {
    case TB: return "v_bool(" + t.c + ")";
    case TI: return "v_int(" + t.c + ")";
    case TE: return "AT[" + t.c + "]";
    default: {
      Univ u = pickU(t, null);
      if (u == null) return null;
      String m = t.r.apply(u);
      return m == null ? null : mbox(u, m);
    }
    }
  }

  Ty elemTy(ExprNode s, Ctx x) {
    if (boxedMode) return null;
    if (s instanceof OpApplNode sa && sa.getOperator() instanceof OpDefNode sd && sd.getKind() == BuiltInKind && sd.getName().toString().equals("BOOLEAN")) return T_BOOL;
    TX t = tv(s, x);
    if (t != null && t.t.k == TS && t.t.el != null) {
      Univ u = t.t.el;
      return u.ints ? tInt(u.lo, u.lo + u.n - 1) : new Ty(TE, 0, 0, u, null);
    }
    if (s instanceof OpApplNode sa && sa.getOperator() instanceof OpDefNode sd && isStd(sd) && sd.getName().toString().equals("..")) return T_INT;
    return null;
  }

  String typedPre(List<String> sorted, List<String> mvs, StringBuilder tc) {
    StringBuilder o = new StringBuilder();
    o.append("#define NS ").append(nslots).append("\n");
    Map<String, Integer> ax = new HashMap<>();
    for (int r = 0; r < mvs.size(); r++) ax.put(mvVars.get(mvs.get(r)), r);
    for (int r = 0; r < sorted.size(); r++) ax.put(strVars.get(sorted.get(r)), mvs.size() + r);
    int na = ax.size();
    o.append("enum { NATOMS = ").append(na);
    for (Map.Entry<String, Integer> e : ax.entrySet()) o.append(", AT_").append(e.getKey()).append(" = ").append(e.getValue());
    o.append(" };\n#define NMV ").append(mvs.size()).append("u\n");
    o.append("static V AT[NATOMS + 1];\nstatic uint32_t AT_mv0, AT_str0;\n");
    o.append("#define AIX(v) ((uint32_t)(((v) >> VKSHIFT) == K_MV ? ((v) & VIDX) - AT_mv0 : NMV + ((v) & VIDX) - AT_str0))\n");
    o.append("#define TRB(s, i) ({ V _tv = RV(s, i); _tv == VOOT ? truth((s)[NS + (i)]) : (int)_tv; })\n");
    o.append("#define TRI(s, i, lo) ({ V _tv = RV(s, i); _tv == VOOT ? int_of((s)[NS + (i)]) : (int64_t)_tv + (lo); })\n");
    o.append("#define TRC(s, i) ({ V _tv = RV(s, i); if (_tv == VOOT) tl_oot(tl_spec.slotnames[i]); _tv; })\n");
    o.append("#define BXV(s, i, e) ({ V _v = RV(s, i); _v == VOOT ? (s)[NS + (i)] : (e); })\n");
    o.append("static inline V tl_ubb(V v, V *sd) { if (v == VTRUE || v == VFALSE) return v; *sd = v; return VOOT; }\n");
    o.append("static inline V tl_rawi(int64_t x, int64_t lo, V *sd) { int64_t d = x - lo; if (d >= 0 && d < 0x7FFFFFFFll) return (V)d; *sd = v_int(x); return VOOT; }\n");
    o.append("static inline V tl_ubi(V v, int64_t lo, V *sd) { if (VK(v) == K_INT) { int64_t d = int_of(v) - lo; if (d >= 0 && d < 0x7FFFFFFFll) return (V)d; } *sd = v; return VOOT; }\n");
    o.append("static inline V tl_ube(V v, V *sd) { uint32_t k = VK(v); if (k == K_STR || k == K_MV) return AIX(v); *sd = v; return VOOT; }\n");
    o.append("static inline V tl_ubm(V v, const V *u, uint32_t n, V *sd) { V r = tl_munbox(v, u, n); if (r == VOOT) *sd = v; return r; }\n");
    for (Map.Entry<String, Integer> e : ax.entrySet()) tc.append("  AT[AT_").append(e.getKey()).append("] = ").append(e.getKey()).append(";\n");
    if (!mvs.isEmpty()) tc.append("  AT_mv0 = AT[0] & VIDX;\n");
    if (!sorted.isEmpty()) tc.append("  AT_str0 = AT[NMV] & VIDX;\n");
    tc.append("  for (uint32_t i = 0; i < NATOMS; i++) if (AIX(AT[i]) != i) tl_fail(75, \"string and model value identifiers are not contiguous\");\n");
    for (Univ u : univs) {
      String id = "U" + u.id;
      o.append("static V ").append(id).append("v[").append(Math.max(1, u.n)).append("];\n");
      for (int k = 0; k < u.n; k++) tc.append("  ").append(id).append("v[").append(k).append("] = ").append(u.elem(k)).append(";\n");
      if (!u.ints) {
        o.append("static int ").append(id).append("p[NATOMS + 1];\nstatic const uint32_t ").append(id).append("a[] = {");
        for (int k = 0; k < u.n; k++) o.append(k > 0 ? ", " : "").append("AT_").append(u.at.get(k));
        o.append(u.n == 0 ? "0" : "").append("};\n");
        tc.append("  for (int k = 0; k <= NATOMS; k++) ").append(id).append("p[k] = -1;\n");
        for (int k = 0; k < u.n; k++) tc.append("  ").append(id).append("p[AT_").append(u.at.get(k)).append("] = ").append(k).append(";\n");
      }
      if (u.n <= 8) {
        o.append("static V ").append(id).append("b[").append(1 << u.n).append("];\n");
        tc.append("  for (uint32_t m = 0; m < ").append(1 << u.n).append("u; m++) ").append(id).append("b[m] = tl_mbox(m, ").append(id).append("v, ").append(u.n).append(");\n");
      }
    }
    for (int i = 0; i < vars.length; i++) {
      if (!typed(i)) continue;
      o.append("static inline int TQ").append(i).append("(V a, V sa, V b, V sb) { if (a != VOOT && b != VOOT) return a == b; return veq(a == VOOT ? sa : ")
       .append(boxRaw(i, "a")).append(", b == VOOT ? sb : ").append(boxRaw(i, "b")).append("); }\n");
    }
    return o.toString();
  }

  String typedPost(StringBuilder invbB, boolean sym, StringBuilder o) {
    int nb = 0;
    for (int i = 0; i < vars.length; i++) if (!typed(i)) nb++;
    int[] wi = new int[vars.length], sh = new int[vars.length], bits = new int[vars.length];
    int w = nb, used = 0;
    boolean any = false;
    for (int i = 0; i < vars.length; i++) {
      if (!typed(i)) continue;
      Ty t = vty[i];
      long span = t.k == TB ? 1 : t.k == TI ? t.hi - t.lo : t.k == TE ? t.fixed.n - 1 : -1;
      int b = t.k == TS ? t.fixed.n : span <= 0 ? 0 : 64 - Long.numberOfLeadingZeros(span);
      if (!any) { any = true; used = 0; }
      if (used + b > 32) { w++; used = 0; }
      wi[i] = w; sh[i] = used; bits[i] = b;
      used += b;
    }
    int nw = any ? w + 1 : nb;
    StringBuilder pk = new StringBuilder("static int tl_pack(const V *s, uint32_t *w) {\n");
    StringBuilder up = new StringBuilder("static void tl_unpack(const uint32_t *w, V *s) {\n");
    StringBuilder bx = new StringBuilder("static void tl_boxall(const V *s, V *b) {\n");
    StringBuilder cn = new StringBuilder("static void tl_canon_t(V *s) {\n  V b[").append(vars.length).append("];\n  tl_boxall(s, b);\n  tl_sym_canon(b);\n");
    for (int k = nb; k < nw; k++) pk.append("  w[").append(k).append("] = 0;\n");
    int bw = 0;
    for (int i = 0; i < vars.length; i++) {
      if (!typed(i)) {
        pk.append("  w[").append(bw).append("] = s[").append(i).append("];\n");
        up.append("  s[").append(i).append("] = w[").append(bw).append("];\n");
        bx.append("  b[").append(i).append("] = s[").append(i).append("];\n");
        cn.append("  s[").append(i).append("] = b[").append(i).append("];\n");
        bw++;
        continue;
      }
      Ty t = vty[i];
      String m = Long.toString((1L << bits[i]) - 1) + "u", word = "w[" + wi[i] + "]";
      pk.append("  { V r = s[").append(i).append("]; ");
      switch (t.k) {
      case TB: pk.append("if (r > 1u) return 0; "); break;
      case TI: pk.append("if (r > ").append(t.hi - t.lo).append("u) return 0; "); break;
      case TE: pk.append("if (r >= NATOMS) return 0; r = (V)U").append(t.fixed.id).append("p[r]; if (r == VNONE) return 0; "); break;
      default: pk.append("if (r >> ").append(t.fixed.n).append(") return 0; ");
      }
      if (bits[i] > 0) pk.append(word).append(" |= r << ").append(sh[i]).append("; ");
      pk.append("}\n");
      String fld = bits[i] > 0 ? "((" + word + " >> " + sh[i] + ") & " + m + ")" : "0u";
      up.append("  s[").append(i).append("] = ").append(t.k == TE ? "U" + t.fixed.id + "a[" + fld + "]" : fld).append(";\n");
      bx.append("  b[").append(i).append("] = BXV(s, ").append(i).append(", ").append(boxRaw(i, "_v")).append(");\n");
      cn.append("  { V sd = VNONE; s[").append(i).append("] = ").append(unboxTo(i, "b[" + i + "]", "sd")).append("; if (s[").append(i)
        .append("] == VOOT) tl_fail(75, \"a symmetry permutation leaves the type of %s\", tl_spec.varnames[").append(i).append("]); }\n");
    }
    o.append(pk).append("  return 1;\n}\n").append(up).append("}\n").append(bx).append("}\n");
    if (sym) o.append(cn).append("}\n");
    o.append("static int tl_invb(V *s0) {\n  V *s1 = NULL; (void)s1;\n").append(invbB).append("  return -1;\n}\n");
    o.append("static const unsigned char tl_typed[] = {");
    for (int i = 0; i < vars.length; i++) o.append(typed(i) ? "1, " : "0, ");
    o.append("};\n");
    return nslots + ", " + nw + ", tl_slotnames_, tl_typed, tl_pack, tl_unpack, tl_boxall, tl_invb";
  }

  record Leaf(ExprNode e, Context c) {}
  record Fair(boolean strong, Leaf act, Leaf sub) {}
  record Live(int kind, Leaf p, Leaf q, List<Leaf> init, String name) {}
  static final int EV = 0, LEADSTO = 1, EVALW = 2, ALW = 3, INFOFTEN = 4;
  final List<Fair> fairs = new ArrayList<>();
  final List<Live> lives = new ArrayList<>();
  int nkl = 0;

  static Object field(Context c, String f) throws ReflectiveOperationException {
    java.lang.reflect.Field fl = Context.class.getDeclaredField(f);
    fl.setAccessible(true);
    return fl.get(c);
  }

  Env envOf(Context c, SemanticNode where) {
    Env e = new Env(null);
    try {
      for (Context k = c; k != null; k = (Context) field(k, "next")) {
        SymbolNode s = (SymbolNode) field(k, "name");
        if (s == null || e.m.containsKey(s)) continue;
        Object v = field(k, "value");
        if (!(v instanceof tlc2.value.impl.Value tv)) throw refuse("temporal formula binding " + s.getName() + " to a non-value", where);
        String kc = "KL" + (nkl++);
        protos.append("static V ").append(kc).append(";\n");
        consts.append("  ").append(kc).append(" = ").append(value(tv, where)).append(";\n");
        e.m.put(s, bv(kc));
      }
    } catch (ReflectiveOperationException ex) {
      throw new RuntimeException(ex);
    }
    return e;
  }

  boolean constBool(ExprNode e, Context c) {
    Object v = tool.eval(e, c, TLCState.Empty);
    if (!(v instanceof BoolValue b)) throw refuse("constant condition in a temporal formula is not a Boolean", e);
    return b.val;
  }

  int opcode(ExprNode n) {
    return n instanceof OpApplNode a && a.getOperator() instanceof OpDefNode d ? BuiltInOPs.getOpCode(d.getName()) : -1;
  }

  Leaf unfold(ExprNode n, Context c) {
    for (;;) {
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
      if (levelOfNode(g[0]) == 0) { if (constBool((ExprNode) g[0], c)) prop((ExprNode) g[1], c, init, name, top); return; }
      Leaf p = state(g[0], c);
      if (p == null || !top) throw refuse("implication in temporal property " + name, n);
      List<Leaf> i2 = new ArrayList<>(init);
      i2.add(p);
      prop((ExprNode) g[1], c, i2, name, true);
      return;
    }
    case OPCODE_diamond: {
      Leaf p = state(g[0], c);
      if (p != null) { lives.add(new Live(EV, p, null, init, name)); return; }
      Leaf b = unfold((ExprNode) g[0], c);
      if (opcode(b.e()) == OPCODE_box && (p = state(((OpApplNode) b.e()).getArgs()[0], b.c())) != null) { lives.add(new Live(EVALW, p, null, init, name)); return; }
      throw refuse("<> over a formula that is neither a state predicate nor []P in temporal property " + name, n);
    }
    case OPCODE_leadto: {
      Leaf p = state(g[0], c), q = state(g[1], c);
      if (p == null || q == null) throw refuse("~> between temporal formulas in temporal property " + name, n);
      lives.add(new Live(LEADSTO, p, q, init, name));
      return;
    }
    case OPCODE_box: {
      Leaf p = state(g[0], c);
      if (p != null) { lives.add(new Live(ALW, p, null, init, name)); return; }
      Leaf b = unfold((ExprNode) g[0], c);
      ExprOrOpArgNode[] h = b.e() instanceof OpApplNode ba ? ba.getArgs() : null;
      int bo = opcode(b.e());
      if (bo == OPCODE_diamond) {
        if ((p = state(h[0], b.c())) == null) throw refuse("[]<> over a formula that is not a state predicate in temporal property " + name, n);
        lives.add(new Live(INFOFTEN, p, null, init, name));
        return;
      }
      if (bo == OPCODE_leadto) { prop(b.e(), b.c(), init, name, false); return; }
      if (bo == OPCODE_implies && (p = state(h[0], b.c())) != null) {
        Leaf d = unfold((ExprNode) h[1], b.c()), q;
        if (opcode(d.e()) == OPCODE_diamond && (q = state(((OpApplNode) d.e()).getArgs()[0], d.c())) != null) { lives.add(new Live(LEADSTO, p, q, init, name)); return; }
      }
      throw refuse("[] over a formula other than a state predicate, <>P, P ~> Q or P => <>Q in temporal property " + name, n);
    }
    default:
      throw refuse("temporal operator " + a.getOperator().getName() + " in temporal property " + name, n);
    }
  }

  String statePred(Leaf l) {
    String f = "lp" + (nk++);
    Ctx x = new Ctx(envOf(l.c(), l.e()), false, false, null, new ArrayList<>());
    protos.append("static int ").append(f).append("(V *s0);\n");
    String b = bo(l.e(), x);
    bodies.append("static int ").append(f).append("(V *s0) {\n  V *s1 = NULL; (void)s1;\n  return ").append(b).append(";\n}\n");
    return f;
  }

  String liveB() {
    StringBuilder o = new StringBuilder();
    List<String> fe = new ArrayList<>(), fs = new ArrayList<>(), st = new ArrayList<>();
    for (Fair f : fairs) {
      Env e = envOf(f.act().c(), f.act().e());
      String en = "fe" + (nk++), sp = "fs" + (nk++);
      StringBuilder b = new StringBuilder();
      act(f.act().e(), new Ctx(e, false, false, null, new ArrayList<>()), (oo, y) -> {
        Ctx s0 = new Ctx(e, false, false, null, y.live);
        oo.append("if (!veq(").append(ev(f.sub().e(), s0.prime())).append(", ").append(ev(f.sub().e(), s0)).append(")) tl_en_flag = 1;\n");
      }, b);
      protos.append("static int ").append(en).append("(V *s0);\nstatic int ").append(sp).append("(V *s0, V *s1);\n");
      bodies.append("static int ").append(en).append("(V *s0) {\n  V s1b[2 * NS]; V *s1 = s1b; tl_unassigned(s1, NS);\n  int saved = tl_en_flag; tl_en_flag = 0;\n").append(b).append("  int r = tl_en_flag; tl_en_flag = saved; return r;\n}\n");
      Ctx x = new Ctx(e, false, false, null, new ArrayList<>());
      String chg = "!veq(" + ev(f.sub().e(), x.prime()) + ", " + ev(f.sub().e(), x) + ")", ab = bo(f.act().e(), x);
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

  String gen(String specName) {
    tlc2.tool.impl.ModelConfig mc = tool.getModelConfig();
    if (mc.getConstraints().size() > 0 || mc.getActionConstraints().size() > 0) throw new Refuse("CONSTRAINT or ACTION_CONSTRAINT in the config");
    if (mc.getView() != null && !mc.getView().isEmpty()) throw new Refuse("VIEW in the config");
    deriveTypes();
    String sym = mc.getSymmetry();
    String symInit = "";
    if (sym != null && !sym.isEmpty()) {
      OpDefNode sd = null;
      for (OpDefNode od : tool.getSpecProcessor().getRootModule().getOpDefs()) if (od.getName().toString().equals(sym)) sd = od;
      if (sd == null || sd.getArity() != 0) throw new Refuse("SYMMETRY " + sym + " is not a definition without arguments");
      symInit = "  tl_sym_init(" + cdef(sd) + "());\n";
    }
    Action[] its = tool.getImpliedTemporals();
    if (its.length > 0) {
      if (!symInit.isEmpty()) throw new Refuse("SYMMETRY with temporal properties");
      for (Action f : tool.getTemporals()) fairness((ExprNode) f.pred, f.con);
      String[] names = tool.getImpliedTemporalNames();
      for (int i = 0; i < its.length; i++) prop((ExprNode) its[i].pred, its[i].con, List.of(), names[i], true);
      if (lives.isEmpty()) throw new Refuse("temporal properties that are all TRUE");
    }

    StringBuilder initB = new StringBuilder();
    Vect<Action> inits = tool.getInitStateSpec();
    ExprOrOpArgNode[] ig = new ExprOrOpArgNode[inits.size()];
    for (int i = 0; i < ig.length; i++) {
      Action ac = inits.elementAt(i);
      if (ac.con != Context.Empty) throw refuse("initial predicate with a context", ac.pred);
      ig[i] = (ExprOrOpArgNode) ac.pred;
    }
    Ctx ix = new Ctx(new Env(null), false, true, null, new ArrayList<>());
    conj(ig, 0, ix, (o, y) -> o.append("tl_emit_init(s0);\n"), initB);

    Action next = tool.getNextStateSpec();
    StringBuilder nextB = new StringBuilder();
    Ctx nx = new Ctx(new Env(null), false, false, null, new ArrayList<>());
    if (next.con != Context.Empty) throw refuse("next-state action with a context", next.pred);
    act(next.pred, nx, (o, y) -> o.append("tl_emit(s0, s1);\n"), nextB);

    StringBuilder invB = new StringBuilder();
    Action[] invs = tool.getInvariants();
    for (int i = 0; i < invs.length; i++) {
      Ctx c = new Ctx(new Env(null), false, false, null, new ArrayList<>());
      invB.append("  if (!(").append(bo(invs[i].pred, c)).append(")) return ").append(i).append(";\n");
    }
    StringBuilder actB = new StringBuilder();
    Action[] acts = tool.getImpliedActions();
    for (int i = 0; i < acts.length; i++) {
      Ctx c = new Ctx(new Env(null), false, false, null, new ArrayList<>());
      actB.append("  if (!(").append(bo(acts[i].pred, c)).append(")) return ").append(i).append(";\n");
    }
    StringBuilder ipB = new StringBuilder();
    Action[] ips = tool.getImpliedInits();
    for (int i = 0; i < ips.length; i++) {
      Ctx c = new Ctx(new Env(null), false, false, null, new ArrayList<>());
      ipB.append("  if (!(").append(bo(ips[i].pred, c)).append(")) return ").append(i).append(";\n");
    }

    String liveDefs = liveB();
    boolean anyTyped = false;
    for (int i = 0; i < vars.length; i++) anyTyped |= typed(i);
    StringBuilder invbB = new StringBuilder();
    if (anyTyped) {
      Map<OpDefNode, String> saveOps = new HashMap<>(opFns);
      opFns.clear();
      boxedMode = true;
      for (int i = 0; i < invs.length; i++) {
        Ctx c = new Ctx(new Env(null), false, false, null, new ArrayList<>());
        invbB.append("  if (!(").append(bo(invs[i].pred, c)).append(")) return ").append(i).append(";\n");
      }
      boxedMode = false;
      opFns.clear();
      opFns.putAll(saveOps);
    }
    List<String> sorted = new ArrayList<>(strings);
    sorted.sort(Comparator.comparingInt(s -> UniqueString.uniqueStringOf(s).getTok()));
    StringBuilder strInit = new StringBuilder();
    for (int r = 0; r < sorted.size(); r++)
      strInit.append("  ").append(strVars.get(sorted.get(r))).append(" = v_str(").append(r).append(", ").append(cstr(sorted.get(r))).append(");\n");
    List<String> mvs = new ArrayList<>(mvVars.keySet());
    mvs.sort(Comparator.comparingInt(s -> UniqueString.uniqueStringOf(s).getTok()));
    for (int r = 0; r < mvs.size(); r++)
      strInit.append("  ").append(mvVars.get(mvs.get(r))).append(" = v_mv(").append(r).append(", ").append(cstr(mvs.get(r))).append(");\n");

    StringBuilder out = new StringBuilder();
    out.append("#include \"tlac.h\"\n#include <stdlib.h>\n#include <string.h>\n");
    out.append("#define RV(s, i) ({ V _rv = (s)[i]; if (__builtin_expect(_rv == VNONE, 0)) tl_fail(75, \"variable %s is not assigned\", tl_spec.slotnames[i]); _rv; })\n");
    out.append("#define RVB(s, i) ({ V _rv = (s)[i]; if (__builtin_expect(_rv == VNONE, 0)) tl_fail(75, \"variable %s is not assigned\", tl_spec.varnames[i]); _rv; })\n");
    out.append("V tl_merge(V f, V g);\nstatic __thread int tl_en_flag;\n");
    for (String s : strVars.values()) out.append("static V ").append(s).append(";\n");
    for (String s : mvVars.values()) out.append("static V ").append(s).append(";\n");
    StringBuilder tcon = new StringBuilder();
    out.append(typedPre(sorted, mvs, tcon));
    out.append(protos);
    out.append("static void tl_consts(void) {\n").append(strInit).append(tcon).append(consts).append(symInit).append("}\n");
    out.append(bodies);
    out.append("static void tl_init(V *s0) {\n  V *s1 = NULL; (void)s1;\n").append(initB).append("}\n");
    out.append("static void tl_next(V *s0, V *s1) {\n").append(nextB).append("}\n");
    out.append("static int tl_inv(V *s0) {\n  V *s1 = NULL; (void)s1;\n").append(invB).append("  return -1;\n}\n");
    out.append("static int tl_act(V *s0, V *s1) {\n").append(actB).append("  return -1;\n}\n");
    out.append("static int tl_initprop(V *s0) {\n  V *s1 = NULL; (void)s1;\n").append(ipB).append("  return -1;\n}\n");
    out.append(liveDefs);
    out.append("static const char *const tl_varnames[] = {");
    for (OpDeclNode v : vars) out.append(cstr(v.getName().toString())).append(", ");
    out.append("NULL};\n");
    String layout = anyTyped ? typedPost(invbB, !symInit.isEmpty(), out) : null;
    out.append("static const char *const tl_slotnames_[] = {");
    for (OpDeclNode v : vars) out.append(cstr(v.getName().toString())).append(", ");
    out.append("NULL};\nstatic const char *const tl_invnames[] = {");
    for (String s : tool.getInvNames()) out.append(cstr(s)).append(", ");
    out.append("NULL};\nstatic const char *const tl_actnames[] = {");
    for (String s : tool.getImpliedActNames()) out.append(cstr(s)).append(", ");
    out.append("NULL};\nstatic const char *const tl_initnames[] = {");
    for (String s : tool.getImpliedInitNames()) out.append(cstr(s)).append(", ");
    out.append("NULL};\n");
    out.append("const tl_model tl_spec = {").append(vars.length).append(", tl_varnames, ").append(invs.length).append(", ").append(acts.length).append(", ")
       .append(ips.length).append(", tl_invnames, tl_actnames, tl_initnames, ").append(mc.getCheckDeadlock() ? 1 : 0)
       .append(", tl_consts, tl_init, tl_next, tl_inv, tl_act, tl_initprop, ").append(symInit.isEmpty() ? "0, NULL" : anyTyped ? "1, tl_canon_t" : "1, tl_sym_canon").append(", ").append(fairs.size())
       .append(", tl_fstrong, tl_fen, tl_fstep, ").append(lives.size()).append(", tl_lives, ")
       .append(layout != null ? layout : nslots + ", " + nslots + ", tl_slotnames_, NULL, NULL, NULL, NULL, tl_inv").append("};\n");
    return out.toString();
  }

  public static void main(String[] a) throws Exception {
    if (a.length != 4) {
      System.err.println("usage: Tlac SPECDIR MODULE CFG OUT.c");
      System.exit(2);
    }
    PrintStream realOut = System.out;
    System.setOut(new PrintStream(new ByteArrayOutputStream()));
    FastTool tool;
    try {
      tool = new FastTool(a[0], a[1], a[2], new SimpleFilenameToStream(a[0]));
    } catch (Throwable t) {
      System.setOut(realOut);
      System.err.println("tlac: TLC front end failed: " + t);
      System.exit(3);
      return;
    }
    System.setOut(realOut);
    Tlac t = new Tlac(tool);
    try {
      String c = t.gen(a[1]);
      try (Writer w = new FileWriter(a[3])) { w.write(c); }
    } catch (Refuse r) {
      System.err.println("tlac: refused: " + r.getMessage());
      if (System.getenv("TLAC_DEBUG") != null) r.printStackTrace();
      System.exit(4);
    }
  }
}
