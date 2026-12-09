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
  record BVal(String c) implements Bind {}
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
    Ctx bindVal(SymbolNode s, String c) { return new Ctx(env.with(s, new BVal(c)), primed, init, at, live).live(c); }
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
    return "RV(" + (x.primed ? "s1" : "s0") + ", " + i + ")";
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
    case OpApplKind: return evAppl((OpApplNode) n, x);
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
      case OPCODE_eq:
        if (isInt(g[0]) && isInt(g[1])) return "(" + iv(g[0], x) + " == " + iv(g[1], x) + ")";
        return "veq(" + ev(g[0], x) + ", " + ev(g[1], x) + ")";
      case OPCODE_noteq:
        if (isInt(g[0]) && isInt(g[1])) return "(" + iv(g[0], x) + " != " + iv(g[1], x) + ")";
        return "(!veq(" + ev(g[0], x) + ", " + ev(g[1], x) + "))";
      case OPCODE_in: return "set_mem(" + ev(g[1], x) + ", " + ev(g[0], x) + ")";
      case OPCODE_notin: return "(!set_mem(" + ev(g[1], x) + ", " + ev(g[0], x) + "))";
      case OPCODE_subseteq: return "set_subseteq(" + ev(g[0], x) + ", " + ev(g[1], x) + ")";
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
      case "Cardinality": return "i_chk(set_card(" + ev(g[0], x) + "))";
      default:
      }
    }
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
      cx[0] = cx[0].bindVal(ps[gi][pi], e);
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
        e.m.put(ps[i], new BVal(c));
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
    StringBuilder key = new StringBuilder(((SemanticNode) g).myUID + (x.primed ? "p" : "u") + (x.init ? "i" : "n"));
    for (Bind b : caps.values()) key.append(b instanceof BVal ? 'v' : 't');
    String tn = thunkFns.get(key.toString());
    boolean gen = tn == null;
    if (gen) { tn = "th" + (nth++); thunkFns.put(key.toString(), tn); }
    Env e = new Env(null);
    StringBuilder hdr = new StringBuilder();
    List<String> lv = new ArrayList<>(), cv = new ArrayList<>(), cp = new ArrayList<>();
    for (Map.Entry<FormalParamNode, Bind> c : caps.entrySet()) {
      if (c.getValue() instanceof BVal v) {
        e.m.put(c.getKey(), new BVal("t->c[" + cv.size() + "]"));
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
      for (int i = 0; i < ps.length; i++) e.m.put(ps[i], new BVal(vals[i]));
      return ev(d.getBody(), new Ctx(e, x.primed, x.init, x.at, x.live));
    }
    if (d.getName().toString().equals("LAMBDA")) {
      Env e = new Env(oa.env());
      for (int i = 0; i < ps.length; i++) e.m.put(ps[i], new BVal(vals[i]));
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
      be.m.put(ps[i], new BVal(pn));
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

  String opFn(OpDefNode d) {
    String f = opFns.get(d);
    if (f != null) return f;
    f = "op" + opFns.size() + "_" + safe(d.getName().toString());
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
      e.m.put(ps[i], new BVal(c));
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
    case OPCODE_cup: return "set_union(" + ev(g[0], x) + ", " + ev(g[1], x) + ")";
    case OPCODE_cap: return "set_inter(" + ev(g[0], x) + ", " + ev(g[1], x) + ")";
    case OPCODE_setdiff: return "set_diff(" + ev(g[0], x) + ", " + ev(g[1], x) + ")";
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
      bodies.append(sig).append(" {\n  V s1b[").append(Math.max(1, vars.length)).append("]; V *s1 = s1b; tl_unassigned(s1, ").append(vars.length)
            .append(");\n  int saved = tl_en_flag; tl_en_flag = 0;\n").append(b).append("  int r = tl_en_flag; tl_en_flag = saved; return r;\n}\n");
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
      cx[0] = cx[0].bindVal(ps[0][0], e);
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
       .append(one).append(" = ").append(t).append("[").append(i).append("]; ").append(cnt).append(" = set_mem(").append(S).append(", ").append(one).append("); ")
       .append(e).append(" = &").append(one).append("; }\n");
      o.append("for (uint32_t ").append(j).append(" = 0; ").append(j).append(" < ").append(cnt).append("; ").append(j).append("++) {\n");
      o.append("if (").append(as).append(") ").append(t).append("[").append(i).append("] = ").append(e).append("[").append(j).append("];\n");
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
        o.append("if (").append(as).append(" || veq(s1[").append(i).append("], ").append(r).append(")) {\nif (").append(as).append(") s1[").append(i).append("] = ").append(r).append(";\n");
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
        e.m.put(s, new BVal(kc));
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
      bodies.append("static int ").append(en).append("(V *s0) {\n  V s1b[").append(Math.max(1, vars.length)).append("]; V *s1 = s1b; tl_unassigned(s1, ").append(vars.length)
            .append(");\n  int saved = tl_en_flag; tl_en_flag = 0;\n").append(b).append("  int r = tl_en_flag; tl_en_flag = saved; return r;\n}\n");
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
    out.append("#include \"tlac.h\"\n#include <stdlib.h>\n");
    out.append("#define RV(s, i) ({ V _rv = (s)[i]; if (__builtin_expect(_rv == VNONE, 0)) tl_fail(75, \"variable %s is not assigned\", tl_spec.varnames[i]); _rv; })\n");
    out.append("V tl_merge(V f, V g);\nstatic __thread int tl_en_flag;\n");
    for (String s : strVars.values()) out.append("static V ").append(s).append(";\n");
    for (String s : mvVars.values()) out.append("static V ").append(s).append(";\n");
    out.append(protos);
    out.append("static void tl_consts(void) {\n").append(strInit).append(consts).append(symInit).append("}\n");
    out.append(bodies);
    out.append("static void tl_init(V *s0) {\n  V *s1 = NULL; (void)s1;\n").append(initB).append("}\n");
    out.append("static void tl_next(V *s0, V *s1) {\n").append(nextB).append("}\n");
    out.append("static int tl_inv(V *s0) {\n  V *s1 = NULL; (void)s1;\n").append(invB).append("  return -1;\n}\n");
    out.append("static int tl_act(V *s0, V *s1) {\n").append(actB).append("  return -1;\n}\n");
    out.append("static int tl_initprop(V *s0) {\n  V *s1 = NULL; (void)s1;\n").append(ipB).append("  return -1;\n}\n");
    out.append(liveDefs);
    out.append("static const char *const tl_varnames[] = {");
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
       .append(", tl_consts, tl_init, tl_next, tl_inv, tl_act, tl_initprop, ").append(symInit.isEmpty() ? "0, NULL" : "1, tl_sym_canon").append(", ").append(fairs.size())
       .append(", tl_fstrong, tl_fen, tl_fstep, ").append(lives.size()).append(", tl_lives};\n");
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
