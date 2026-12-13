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

public class Tlac implements ToolGlobals, ASTConstants {

  static final class Refuse extends RuntimeException {
    Refuse(String m) { super(m); }
  }

  static Refuse refuse(String what, SemanticNode n) {
    return new Refuse(what + (n != null && n.getLocation() != null ? " at " + n.getLocation() : ""));
  }

  interface Bind {}
  record BVal(String c, Ty t, ExprOrOpArgNode domFn, Env domEnv, boolean domPrimed, String domV,
      ExprOrOpArgNode setExpr, Env setEnv, boolean setPrimed, String setV, String setIdx, int setScope,
      Univ idxUniv, String idxVar, int idxScope) implements Bind {
    BVal(String c, Ty t) { this(c, t, null, null, false, null, null, null, false, null, null, -1, null, null, -1); }
    BVal(String c, Ty t, ExprOrOpArgNode domFn, Env domEnv, boolean domPrimed, String domV) {
      this(c, t, domFn, domEnv, domPrimed, domV, null, null, false, null, null, -1, null, null, -1);
    }
  }
  static BVal bv(String c) { return new BVal(c, null); }
  record BLet(OpDefNode def, Env env, Env subst, String memo, String th, boolean pr, boolean in, boolean s1, List<String> deps, String dom) implements Bind {
    BLet(OpDefNode def, Env env, String memo) { this(def, env, null, memo, null, false, false, false, List.of(), null); }
    BLet(OpDefNode def, Env env, Env subst, String memo) { this(def, env, subst, memo, null, false, false, false, List.of(), null); }
    BLet(OpDefNode def, Env env, String memo, String th, boolean pr, boolean in, boolean s1, List<String> deps) {
      this(def, env, null, memo, th, pr, in, s1, deps, null);
    }
    BLet(OpDefNode def, Env env, Env subst, String memo, String th, boolean pr, boolean in, boolean s1, List<String> deps) {
      this(def, env, subst, memo, th, pr, in, s1, deps, null);
    }
  }
  record BLetFn(OpDefNode def, Env env, Env subst) implements Bind {
    BLetFn(OpDefNode def, Env env) { this(def, env, null); }
  }
  record BOpArg(ExprOrOpArgNode arg, Env env, Env subst) implements Bind {
    BOpArg(ExprOrOpArgNode arg, Env env) { this(arg, env, null); }
  }
  record BExpr(ExprOrOpArgNode e, Env env, Env subst, String memo, String dom) implements Bind {
    BExpr(ExprOrOpArgNode e, Env env, String memo) { this(e, env, null, memo, null); }
    BExpr(ExprOrOpArgNode e, Env env, Env subst, String memo) { this(e, env, subst, memo, null); }
  }
  record BSubst(ExprOrOpArgNode e, Env env, Env subst) implements Bind {}
  record BSubstOp(ExprOrOpArgNode arg, Env env, Env subst) implements Bind {}
  record BSubstOpDef(OpDefNode def, Env env, Env subst) implements Bind {}
  record BLetRec(OpDefNode def, String fn, List<String> live) implements Bind {}
  record BRecFn(OpDefNode def, String fn, List<String> live, int np) implements Bind {}
  record BThunk(String p) implements Bind {}
  record BSetPred(SetPredValue spv, Env env, Env subst) implements Bind {}
  record BFcnLambda(FcnLambdaValue flv, Env env, Env subst) implements Bind {}
  record BRecAct(OpDefNode def, String fn, int[] valIdx, int[] staticIdx, FormalParamNode[] params, List<String> capLive) implements Bind {}

  static final class EnScope {
    final Map<OpDeclNode, Integer> slots = new LinkedHashMap<>();
    int slot(OpDeclNode d) { return slots.computeIfAbsent(d, k -> slots.size()); }
  }

  static final class Env {
    final Map<SymbolNode, Bind> m;
    final Env up;
    final boolean branch;
    Env(Env up) { this(up, false); }
    Env(Env up, boolean branch) { this.up = up; this.m = new HashMap<>(); this.branch = branch; }
    static Env branch(Env up) { return up == null ? null : new Env(up, true); }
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
    final long mayAssign;
    final long mustAssign;
    final int scope;
    final boolean s0Known;
    final Map<String, String[]> fcnCse;
    final Map<String, String> recCse;
    final Env subst;
    final EnScope en;
    Ctx(Env env, boolean primed, boolean init, String at, List<String> live) {
      this(env, primed, init, at, live, -1L, 0L, 0, false, Map.of(), Map.of(), null, null);
    }
    Ctx(Env env, boolean primed, boolean init, String at, List<String> live, long mayAssign, long mustAssign) {
      this(env, primed, init, at, live, mayAssign, mustAssign, 0, false, Map.of(), Map.of(), null, null);
    }
    Ctx(Env env, boolean primed, boolean init, String at, List<String> live, long mayAssign, long mustAssign, int scope) {
      this(env, primed, init, at, live, mayAssign, mustAssign, scope, false, Map.of(), Map.of(), null, null);
    }
    Ctx(Env env, boolean primed, boolean init, String at, List<String> live, long mayAssign, long mustAssign, int scope, boolean s0Known) {
      this(env, primed, init, at, live, mayAssign, mustAssign, scope, s0Known, Map.of(), Map.of(), null, null);
    }
    Ctx(Env env, boolean primed, boolean init, String at, List<String> live, long mayAssign, long mustAssign, int scope, boolean s0Known,
        Map<String, String[]> fcnCse, Map<String, String> recCse) {
      this(env, primed, init, at, live, mayAssign, mustAssign, scope, s0Known, fcnCse, recCse, null, null);
    }
    Ctx(Env env, boolean primed, boolean init, String at, List<String> live, long mayAssign, long mustAssign, int scope, boolean s0Known,
        Map<String, String[]> fcnCse, Map<String, String> recCse, Env subst, EnScope en) {
      this.env = env; this.primed = primed; this.init = init; this.at = at; this.live = live;
      this.mayAssign = mayAssign; this.mustAssign = mustAssign; this.scope = scope; this.s0Known = s0Known;
      this.fcnCse = fcnCse; this.recCse = recCse; this.subst = subst; this.en = en;
    }
    Ctx env(Env e) { return new Ctx(e, primed, init, at, live, mayAssign, mustAssign, scope, s0Known, fcnCse, recCse, subst, en); }
    Ctx withSubst(Env e, Env s) {
      boolean same = s == subst;
      return new Ctx(e, primed, init, at, live, mayAssign, mustAssign, scope, s0Known, same ? fcnCse : Map.of(), same ? recCse : Map.of(), s, en);
    }
    Ctx withSubstEn(Env s, EnScope e) {
      return new Ctx(env, primed, init, at, live, mayAssign, mustAssign, scope, s0Known, Map.of(), Map.of(), s, e);
    }
    Ctx prime() { return new Ctx(env, true, init, at, live, mayAssign, mustAssign, scope, s0Known, fcnCse, recCse, subst, en); }
    Ctx at(String a) { return new Ctx(env, primed, init, a, live, mayAssign, mustAssign, scope, s0Known, fcnCse, recCse, subst, en); }
    Ctx live(String... vs) {
      List<String> l = new ArrayList<>(live);
      l.addAll(Arrays.asList(vs));
      return new Ctx(env, primed, init, at, l, mayAssign, mustAssign, scope, s0Known, fcnCse, recCse, subst, en);
    }
    Ctx bindVal(SymbolNode s, String c) { return bindValT(s, c, null); }
    Ctx bindValT(SymbolNode s, String c, Ty t) { return new Ctx(env.with(s, new BVal(c, t)), primed, init, at, live, mayAssign, mustAssign, scope, s0Known, fcnCse, recCse, subst, en).live(c); }
    Ctx assign(int vi) {
      if (vi < 0 || vi >= 63) return this;
      long b = 1L << vi;
      return new Ctx(env, primed, init, at, live, mayAssign | b, mustAssign | b, scope, s0Known, fcnCse, recCse, subst, en);
    }
    Ctx withScope(int sc) { return new Ctx(env, primed, init, at, live, mayAssign, mustAssign, sc, s0Known, sc == scope ? fcnCse : Map.of(), sc == scope ? recCse : Map.of(), subst, en); }
    Ctx unknownAssign(int sc) { return new Ctx(env, primed, init, at, live, -1L, mustAssign, sc, s0Known, Map.of(), Map.of(), subst, en); }
    Ctx merge(Ctx y) {
      boolean same = y.scope == scope;
      return new Ctx(env, primed, init, at, y.live, y.mayAssign, y.mustAssign, y.scope, s0Known, same ? fcnCse : Map.of(), same ? recCse : Map.of(), subst, en);
    }
    Ctx knownS0() { return new Ctx(env, primed, init, at, live, mayAssign, mustAssign, scope, true, fcnCse, recCse, subst, en); }
    Ctx withFcnCse(String key, String val, String pos) {
      Map<String, String[]> m = new HashMap<>(fcnCse);
      m.put(key, new String[] {val, pos});
      return new Ctx(env, primed, init, at, live, mayAssign, mustAssign, scope, s0Known, m, recCse, subst, en);
    }
    Ctx withRecCse(String key, String val) {
      Map<String, String> m = new HashMap<>(recCse);
      m.put(key, val);
      return new Ctx(env, primed, init, at, live, mayAssign, mustAssign, scope, s0Known, fcnCse, m, subst, en);
    }
  }

  interface K {
    void emit(StringBuilder o, Ctx x);
    default boolean isSimple() { return false; }
  }

  static K simpleK(K k) {
    return new K() {
      public void emit(StringBuilder o, Ctx x) { k.emit(o, x); }
      public boolean isSimple() { return true; }
    };
  }

  boolean isFresh(int vi, Ctx x) { return !NOFAST && vars.length <= 63 && vi >= 0 && vi < 63 && (x.mayAssign & (1L << vi)) == 0; }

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
  final Map<List<String>, String> recShapes = new LinkedHashMap<>();
  final Set<String> usedAt = new HashSet<>();
  int fresh = 0;

  String recShape(List<String> keys) {
    String r = recShapes.get(keys);
    if (r != null) return r;
    r = "RS" + recShapes.size();
    recShapes.put(keys, r);
    protos.append("static V ").append(r).append(";\n");
    consts.append("  { V _rk[] = {").append(String.join(", ", keys)).append("}; ").append(r).append(" = mk_rec_shape(_rk, ").append(keys.size()).append("); }\n");
    return r;
  }

  static boolean mentions(StringBuilder b, String id) {
    for (int i = b.indexOf(id); i >= 0; i = b.indexOf(id, i + 1)) {
      int j = i + id.length();
      boolean lb = i == 0 || !(Character.isLetterOrDigit(b.charAt(i - 1)) || b.charAt(i - 1) == '_');
      boolean rb = j == b.length() || !(Character.isLetterOrDigit(b.charAt(j)) || b.charAt(j) == '_');
      if (lb && rb) return true;
    }
    return false;
  }
  final Map<String, Integer> sites = new LinkedHashMap<>(Map.of("(runtime)", 0));
  int curSite = 0;

  int site(String name) {
    Integer k = sites.get(name);
    if (k == null) { k = sites.size(); sites.put(name, k); }
    return k;
  }

  static final Set<String> STD = Set.of("Naturals", "Integers", "Sequences", "FiniteSets", "TLC");
  static final boolean NOFAST = System.getenv("TLAC_NOFAST") != null;

  Tlac(FastTool tool) throws Exception {
    this.tool = tool;
    java.lang.reflect.Field f = tlc2.tool.TLCState.class.getDeclaredField("vars");
    f.setAccessible(true);
    this.vars = (OpDeclNode[]) f.get(null);
    for (int i = 0; i < vars.length; i++) varIndex.put(vars[i], i);
    for (OpDeclNode d : substs.keySet()) {
      if (d.getKind() != VariableDeclKind) continue;
      OpDeclNode r = d;
      for (int k = 0; k < 64 && r != null && !varIndex.containsKey(r); k++) r = substVar(r);
      if (r != null && varIndex.containsKey(r)) varIndex.put(d, varIndex.get(r));
    }
  }

  static final Map<OpDeclNode, ExprOrOpArgNode> substs = new HashMap<>();
  static final Set<OpDeclNode> badSubsts = new HashSet<>();
  static final Set<OpDeclNode> aliasedVars = new HashSet<>();

  static OpDeclNode substVar(OpDeclNode d) {
    if (badSubsts.contains(d)) return null;
    return substs.get(d) instanceof OpApplNode a && a.getArgs().length == 0 && a.getOperator() instanceof OpDeclNode v && v.getKind() == VariableDeclKind ? v : null;
  }

  static ExprNode unlabel(SemanticNode n) {
    while (n instanceof LabelNode l) n = l.getBody();
    return (ExprNode) n;
  }

  static ExprNode unsub(SemanticNode n) {
    while (n instanceof SubstInNode || n instanceof LabelNode)
      n = n instanceof SubstInNode s ? s.getBody() : ((LabelNode) n).getBody();
    return (ExprNode) n;
  }

  static boolean sameSubst(ExprOrOpArgNode a, ExprOrOpArgNode b) {
    return a == b || a instanceof OpApplNode x && b instanceof OpApplNode y && x.getArgs().length == 0 && y.getArgs().length == 0 && x.getOperator() == y.getOperator();
  }

  static boolean canStripSubst(SubstInNode s, int id, Set<OpDeclNode> rootVars) {
    for (Subst u : s.getSubsts()) {
      OpDeclNode op = u.getOp();
      if (badSubsts.contains(op) || aliasedVars.contains(op)) return false;
      if (op.getKind() == VariableDeclKind) {
        OpDeclNode r = op;
        for (int k = 0; k < 64 && r != null && !rootVars.contains(r); k++) r = substVar(r);
        if (r == null || !rootVars.contains(r)) return false;
      } else if (op.getKind() == ConstantDeclKind) {
        if (op.getToolObject(id) == null) return false;
      } else return false;
    }
    return true;
  }

  static void instances(FastTool tool) throws Exception {
    substs.clear();
    badSubsts.clear();
    aliasedVars.clear();
    int id = tool.getId();
    java.lang.reflect.Field vf = tlc2.tool.TLCState.class.getDeclaredField("vars");
    vf.setAccessible(true);
    Set<OpDeclNode> rootVars = new HashSet<>(Arrays.asList((OpDeclNode[]) vf.get(null)));
    List<OpDefNode> defs = new ArrayList<>();
    for (ModuleNode m : tool.getSpecProcessor().getModuleTbl().getModuleNodes())
      for (OpDefNode d : m.getOpDefs()) {
        if (!(d.getBody() instanceof SubstInNode)) continue;
        boolean tagged = false;
        for (ExprNode e = d.getBody(); e instanceof SubstInNode s; e = s.getBody()) {
          tagged |= s.getToolObject(id) != null;
          for (Subst u : s.getSubsts()) {
            if (d.getArity() > 0) badSubsts.add(u.getOp());
            ExprOrOpArgNode o = substs.putIfAbsent(u.getOp(), u.getExpr());
            if (o != null && !sameSubst(o, u.getExpr())) badSubsts.add(u.getOp());
          }
        }
        if (!tagged && d.getArity() == 0) defs.add(d);
      }
    boolean ch = true;
    while (ch) {
      ch = false;
      for (OpDeclNode d : substs.keySet()) {
        if (d.getKind() != VariableDeclKind || badSubsts.contains(d)) continue;
        OpDeclNode r = d;
        for (int k = 0; k < 64 && r != null && !rootVars.contains(r); k++) r = substVar(r);
        if (r == null || !rootVars.contains(r)) { badSubsts.add(d); ch = true; }
      }
    }
    Map<OpDeclNode, List<OpDeclNode>> by = new HashMap<>();
    for (OpDeclNode d : substs.keySet()) {
      if (d.getKind() != VariableDeclKind || badSubsts.contains(d)) continue;
      OpDeclNode r = d;
      for (int k = 0; k < 64 && r != null && !rootVars.contains(r); k++) r = substVar(r);
      if (r != null && rootVars.contains(r)) by.computeIfAbsent(r, k -> new ArrayList<>()).add(d);
    }
    for (List<OpDeclNode> l : by.values()) if (l.size() > 1) aliasedVars.addAll(l);
    Set<OpDeclNode> done = new HashSet<>();
    for (OpDeclNode d : substs.keySet()) substConst(tool, id, d, done);
    for (OpDefNode d : defs) {
      boolean ok = true;
      for (ExprNode e = d.getBody(); e instanceof SubstInNode s; e = s.getBody()) ok &= canStripSubst(s, id, rootVars);
      if (ok) d.setBody(unsub(d.getBody()));
    }
  }

  boolean isSimpleSubst(SubstInNode s, Ctx x) {
    if (x != null && (x.subst != null || x.en != null)) return false;
    int id = tool.getId();
    for (Subst u : s.getSubsts()) {
      OpDeclNode op = u.getOp();
      if (badSubsts.contains(op) || aliasedVars.contains(op)) return false;
      if (op.getKind() == VariableDeclKind) { if (!varIndex.containsKey(op)) return false; }
      else if (op.getKind() == ConstantDeclKind) { if (op.getToolObject(id) == null) return false; }
      else return false;
    }
    return true;
  }

  Ctx pushSubst(SubstInNode s, Ctx x) {
    if (isSimpleSubst(s, x)) return x;
    Env se = new Env(x.subst);
    for (Subst u : s.getSubsts()) {
      OpDeclNode op = u.getOp();
      ExprOrOpArgNode expr = u.getExpr();
      se.m.put(op, op.getArity() > 0 || expr instanceof OpArgNode ? new BSubstOp(expr, x.env, x.subst) : new BSubst(expr, x.env, x.subst));
    }
    return x.withSubst(x.env, se);
  }

  Bind lookupSubst(OpDeclNode d, Ctx x) {
    if (x.subst == null) return null;
    boolean cutoff = x.primed && x.en != null && d.getKind() == VariableDeclKind;
    for (Env e = x.subst; e != null; e = e.up) {
      if (cutoff && e.branch) return null;
      Bind b = e.m.get(d);
      if (b != null) return b;
    }
    return null;
  }

  boolean isEnAbstractVar(OpDeclNode d, Ctx x) {
    if (x.en == null || d.getKind() != VariableDeclKind) return false;
    boolean sawBranch = false;
    for (Env e = x.subst; e != null; e = e.up) {
      if (e.branch) { sawBranch = true; continue; }
      if (e.m.containsKey(d)) return sawBranch;
    }
    return !varIndex.containsKey(d);
  }

  String enSlotExpr(OpDeclNode d, Ctx x) {
    return isEnAbstractVar(d, x) ? "s1[2 * NS + " + x.en.slot(d) + "]" : null;
  }

  String enSlotRead(OpDeclNode d, Ctx x) {
    int idx = x.en.slot(d);
    return "({ V _rv = s1[2 * NS + " + idx + "]; if (__builtin_expect(_rv == VNONE, 0)) tl_fail(75, tl_msgs[TL_MSG_UNDEF_ID], " + cstr(d.getName().toString()) + "); _rv; })";
  }

  static void substConst(FastTool tool, int id, OpDeclNode d, Set<OpDeclNode> done) {
    if (d.getKind() != ConstantDeclKind || badSubsts.contains(d) || !done.add(d) || d.getToolObject(id) != null) return;
    ExprOrOpArgNode e = substs.get(d);
    if (d.getArity() > 0 || !(e instanceof ExprNode x) || x.getLevel() > 0) { badSubsts.add(d); return; }
    if (e instanceof OpApplNode a && a.getArgs().length == 0) {
      if (a.getOperator() instanceof OpDeclNode c) {
        substConst(tool, id, c, done);
        if (badSubsts.contains(c)) { badSubsts.add(d); return; }
      }
      Object v = tool.lookup(a.getOperator(), Context.Empty, false);
      if (v instanceof OpDefNode || v instanceof tlc2.value.impl.Value) { d.setToolObject(id, v); return; }
    }
    try {
      d.setToolObject(id, tool.eval(x, Context.Empty, TLCState.Empty));
    } catch (RuntimeException ex) {
      badSubsts.add(d);
    }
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
      if (tv.elems.length == 0) return "VEMPTY_SEQ";
      StringBuilder b = new StringBuilder("({ V _e[" + tv.elems.length + "]; ");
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
      if (n == 0) return "VEMPTY_SET";
      StringBuilder b = new StringBuilder("({ V _e[" + n + "]; ");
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
    if (v instanceof UserValue uv) {
      if (uv.userObj instanceof tlc2.module.AnySet) return anyVal();
      if (uv.userObj instanceof tlc2.module.Naturals) return "mk_lazy(L_NAT, NULL, 0)";
      if (uv.userObj instanceof tlc2.module.Integers) return "mk_lazy(L_INT, NULL, 0)";
      if (uv.userObj instanceof tlc2.module.Strings) return "mk_lazy(L_STRING, NULL, 0)";
      if (uv.userObj instanceof tlc2.module.Sequences) return "set_seqs(" + value((tlc2.value.impl.Value) rf(uv.userObj, "range"), where) + ")";
    }
    if (v instanceof FcnLambdaValue flv) {
      tlc2.value.impl.Value fr = flv.fcnRcd != null ? flv.fcnRcd : (tlc2.value.impl.Value) flv.toFcnRcd();
      if (fr != null) return value(fr, where);
    }
    if (!isFinVal(v)) {
      if (v instanceof SubsetValue sv) return "set_subset(" + value(sv.set, where) + ")";
      if (v instanceof SetCupValue sc) return "set_union(" + value(sc.set1, where) + ", " + value(sc.set2, where) + ")";
      if (v instanceof SetCapValue sc) return "set_inter(" + value(sc.set1, where) + ", " + value(sc.set2, where) + ")";
      if (v instanceof SetDiffValue sd) return "set_diff(" + value(sd.set1, where) + ", " + value(sd.set2, where) + ")";
      if (v instanceof SetOfFcnsValue sf) return "set_fcns(" + value(sf.domain, where) + ", " + value(sf.range, where) + ")";
      if (v instanceof SetOfTuplesValue st) {
        StringBuilder b = new StringBuilder("({ V _e[" + st.sets.length + "]; ");
        for (int i = 0; i < st.sets.length; i++) b.append("_e[").append(i).append("] = ").append(value(st.sets[i], where)).append("; ");
        return b.append("set_prod(_e, ").append(st.sets.length).append("); })").toString();
      }
      if (v instanceof SetOfRcdsValue sr) {
        int n = sr.names.length;
        StringBuilder b = new StringBuilder("({ V _k[" + Math.max(1, n) + "], _v[" + Math.max(1, n) + "]; ");
        for (int i = 0; i < n; i++) {
          b.append("_k[").append(i).append("] = ").append(str(sr.names[i])).append("; ");
          b.append("_v[").append(i).append("] = ").append(value(sr.values[i], where)).append("; ");
        }
        return b.append("set_rcds(_k, _v, ").append(n).append("); })").toString();
      }
    }
    if (v instanceof Enumerable) return value((tlc2.value.impl.Value) v.toSetEnum(), where);
    throw refuse("constant value of kind " + v.getClass().getSimpleName(), where);
  }

  static boolean safeNormalize(SetEnumValue se) {
    try { se.normalize(); return true; } catch (RuntimeException e) { return false; }
  }

  static final Set<String> NON_CONST = Set.of("TLCSet", "TLCGet", "RandomElement", "JavaTime");
  static final int MAX_CONST_NODES = 64;
  static final int MAX_CONST_STR = 4096;
  static final Object PROBE_OK = new Object();
  final Map<SemanticNode, Boolean> anyMentionMemo = new IdentityHashMap<>();
  final Map<SemanticNode, Object> constProbeMemo = new IdentityHashMap<>();

  record EvalRes(tlc2.value.impl.Value val, RuntimeException err, String printed) {}

  EvalRes evalConstCap(SemanticNode n) {
    PrintStream savedOut = util.ToolIO.out;
    ByteArrayOutputStream cap = new ByteArrayOutputStream();
    util.ToolIO.out = new PrintStream(cap);
    tlc2.value.impl.Value val = null;
    RuntimeException err = null;
    try {
      Object o = tool.eval(n, Context.Empty, TLCState.Empty);
      if (o instanceof tlc2.value.impl.Value v) val = v;
    } catch (RuntimeException ex) {
      err = ex;
    } finally {
      util.ToolIO.out.flush();
      util.ToolIO.out = savedOut;
    }
    return new EvalRes(val, err, cap.toString());
  }

  String deferredFail(RuntimeException ex, String printed, boolean isBool) {
    int code;
    String msg;
    if (ex instanceof tlc2.tool.EvalException ee) {
      if (ee.getErrorCode() == EC.TLC_VALUE_ASSERT_FAILED && ee.hasParameters() && ee.getParameters().length > 0) {
        code = 14;
        msg = ee.getParameters()[0];
      } else {
        code = 255;
        msg = ee.getMessage() != null ? ee.getMessage() : ee.toString();
      }
    } else {
      code = 75;
      msg = ex.getMessage() != null ? ex.getMessage() : ex.toString();
    }
    msg = trimNl(msg);
    StringBuilder b = new StringBuilder("({ ");
    if (printed != null && !printed.isEmpty()) b.append("fputs(").append(cq(printed)).append(", stdout); ");
    b.append("tl_fail(").append(code).append(", \"%s\", ").append(cq(msg)).append("); ");
    b.append(isBool ? "0; })" : "VNONE; })");
    return b.toString();
  }

  boolean isClosedConst(SemanticNode n, Ctx x) {
    if (x.subst != null) return false;
    if (n instanceof ExprOrOpArgNode e && levelOfNode(e) != 0) return false;
    if (!stateFree(n, new HashSet<>())) return false;
    LinkedHashMap<SymbolNode, Bind> caps = new LinkedHashMap<>();
    return captures(n, x, caps, -1) && caps.isEmpty();
  }

  static long fastFinSize(tlc2.value.impl.Value v) {
    if (v instanceof IntervalValue iv) return iv.high < iv.low ? 0L : (long) iv.high - iv.low + 1L;
    if (v instanceof SetEnumValue se) return se.elems.size();
    if (v instanceof SubsetValue sv) {
      long s = fastFinSize(sv.set);
      return s < 0 || s > 20 ? -1L : 1L << s;
    }
    if (v instanceof SetOfFcnsValue sf) {
      long d = fastFinSize(sf.domain), r = fastFinSize(sf.range);
      if (d < 0 || r < 0) return -1L;
      if (d == 0 || r == 1) return 1L;
      if (r == 0) return 0L;
      if (d > 20 || r > 1000) return -1L;
      long p = 1;
      for (int i = 0; i < d; i++) { p *= r; if (p > 100000L) return -1L; }
      return p;
    }
    if (v instanceof SetOfTuplesValue st) {
      long p = 1;
      for (tlc2.value.impl.Value s : st.sets) {
        long sz = fastFinSize(s);
        if (sz < 0) return -1L;
        if (sz == 0) return 0L;
        if (p > 100000L / sz) return -1L;
        p *= sz;
      }
      return p;
    }
    if (v instanceof SetOfRcdsValue sr) {
      long p = 1;
      for (tlc2.value.impl.Value s : sr.values) {
        long sz = fastFinSize(s);
        if (sz < 0) return -1L;
        if (sz == 0) return 0L;
        if (p > 100000L / sz) return -1L;
        p *= sz;
      }
      return p;
    }
    if (v instanceof SetPredValue spv) return fastFinSize(spv.inVal);
    if (v instanceof SetCupValue sc) {
      long a = fastFinSize(sc.set1), b = fastFinSize(sc.set2);
      return a < 0 || b < 0 ? -1L : Math.min(1000000L, a + b);
    }
    if (v instanceof SetCapValue sc) {
      long a = fastFinSize(sc.set1), b = fastFinSize(sc.set2);
      return a >= 0 && b >= 0 ? Math.min(a, b) : a >= 0 ? a : b;
    }
    if (v instanceof SetDiffValue sd) return fastFinSize(sd.set1);
    return -1L;
  }

  static long fastDomSize(FcnLambdaValue flv) {
    if (flv.fcnRcd != null) return flv.fcnRcd.values.length;
    if (flv.params == null) return -1L;
    long p = 1;
    for (tlc2.value.impl.Value dv : flv.params.domains) {
      long sz = fastFinSize(dv);
      if (sz < 0) return -1L;
      if (sz == 0) return 0L;
      if (p > 100000L / sz) return -1L;
      p *= sz;
    }
    return p;
  }

  static int constNodes(tlc2.value.impl.Value v, int limit) {
    if (limit <= 0 || v == null) return -1;
    if (v instanceof BoolValue || v instanceof IntValue || v instanceof ModelValue || v instanceof IntervalValue) return 1;
    if (v instanceof StringValue sv) return sv.getVal().length() <= MAX_CONST_STR ? 1 : -1;
    if (v instanceof UserValue uv) {
      if (uv.userObj instanceof tlc2.module.AnySet || uv.userObj instanceof tlc2.module.Naturals
          || uv.userObj instanceof tlc2.module.Integers || uv.userObj instanceof tlc2.module.Strings) return 1;
      if (uv.userObj instanceof tlc2.module.Sequences) {
        int r = constNodes((tlc2.value.impl.Value) rf(uv.userObj, "range"), limit - 1);
        return r < 0 ? -1 : 1 + r;
      }
      return -1;
    }
    if (v instanceof TupleValue tv) {
      if (tv.elems.length > limit) return -1;
      int c = 1;
      for (tlc2.value.impl.Value e : tv.elems) { int r = constNodes(e, limit - c); if (r < 0) return -1; c += r; }
      return c;
    }
    if (v instanceof RecordValue rv) {
      if (rv.names.length > limit) return -1;
      int c = 1;
      for (tlc2.value.impl.Value e : rv.values) { int r = constNodes(e, limit - c); if (r < 0) return -1; c += r; }
      return c;
    }
    if (v instanceof SetEnumValue se) {
      if (se.elems.size() > limit) return -1;
      se.normalize();
      if (se.elems.size() > limit) return -1;
      int c = 1;
      for (int i = 0; i < se.elems.size(); i++) { int r = constNodes(se.elems.elementAt(i), limit - c); if (r < 0) return -1; c += r; }
      return c;
    }
    if (v instanceof FcnRcdValue fv) {
      if (fv.values.length > limit) return -1;
      fv.normalize();
      int c = 1;
      for (int i = 0; i < fv.values.length; i++) {
        if (fv.intv == null) { int rk = constNodes(fv.domain[i], limit - c); if (rk < 0) return -1; c += rk; }
        int rv = constNodes(fv.values[i], limit - c); if (rv < 0) return -1; c += rv;
      }
      return c;
    }
    if (v instanceof FcnLambdaValue flv) {
      if (flv.fcnRcd != null) return constNodes(flv.fcnRcd, limit);
      long sz = fastDomSize(flv);
      if (sz < 0 || sz > limit) return -1;
      tlc2.value.impl.Value fr = (tlc2.value.impl.Value) flv.toFcnRcd();
      return fr == null ? -1 : constNodes(fr, limit);
    }
    if (!isFinVal(v)) {
      if (v instanceof SubsetValue sv) { int r = constNodes(sv.set, limit - 1); return r < 0 ? -1 : 1 + r; }
      if (v instanceof SetCupValue sc) { int r1 = constNodes(sc.set1, limit - 1); if (r1 < 0) return -1; int r2 = constNodes(sc.set2, limit - 1 - r1); return r2 < 0 ? -1 : 1 + r1 + r2; }
      if (v instanceof SetCapValue sc) { int r1 = constNodes(sc.set1, limit - 1); if (r1 < 0) return -1; int r2 = constNodes(sc.set2, limit - 1 - r1); return r2 < 0 ? -1 : 1 + r1 + r2; }
      if (v instanceof SetDiffValue sd) { int r1 = constNodes(sd.set1, limit - 1); if (r1 < 0) return -1; int r2 = constNodes(sd.set2, limit - 1 - r1); return r2 < 0 ? -1 : 1 + r1 + r2; }
      if (v instanceof SetOfFcnsValue sf) { int r1 = constNodes(sf.domain, limit - 1); if (r1 < 0) return -1; int r2 = constNodes(sf.range, limit - 1 - r1); return r2 < 0 ? -1 : 1 + r1 + r2; }
      if (v instanceof SetOfTuplesValue st) {
        int c = 1;
        for (tlc2.value.impl.Value s : st.sets) { int r = constNodes(s, limit - c); if (r < 0) return -1; c += r; }
        return c;
      }
      if (v instanceof SetOfRcdsValue sr) {
        int c = 1;
        for (tlc2.value.impl.Value s : sr.values) { int r = constNodes(s, limit - c); if (r < 0) return -1; c += r; }
        return c;
      }
      return -1;
    }
    if (v instanceof Enumerable) {
      long sz = fastFinSize(v);
      if (sz < 0 || sz > limit) return -1;
      tlc2.value.impl.Value se = (tlc2.value.impl.Value) v.toSetEnum();
      return se == null ? -1 : constNodes(se, limit);
    }
    return -1;
  }

  static boolean constToStrOk(tlc2.value.impl.Value v, int limit) {
    if (limit <= 0 || v == null) return false;
    if (v instanceof BoolValue || v instanceof IntValue || v instanceof ModelValue || v instanceof IntervalValue) return true;
    if (v instanceof StringValue sv) return sv.getVal().length() <= MAX_CONST_STR;
    if (v instanceof UserValue uv) {
      if (uv.userObj instanceof tlc2.module.Sequences) return constToStrOk((tlc2.value.impl.Value) rf(uv.userObj, "range"), limit - 1);
      return true;
    }
    if (v instanceof TupleValue tv) {
      if (tv.elems.length > limit) return false;
      for (tlc2.value.impl.Value e : tv.elems) if (!constToStrOk(e, limit - 1)) return false;
      return true;
    }
    if (v instanceof RecordValue rv) {
      if (rv.names.length > limit) return false;
      for (tlc2.value.impl.Value e : rv.values) if (!constToStrOk(e, limit - 1)) return false;
      return true;
    }
    if (v instanceof SetEnumValue se) {
      if (se.elems.size() > limit) return false;
      for (int i = 0; i < se.elems.size(); i++) if (!constToStrOk(se.elems.elementAt(i), limit - 1)) return false;
      return true;
    }
    if (v instanceof FcnRcdValue fv) {
      if (fv.values.length > limit) return false;
      for (int i = 0; i < fv.values.length; i++) {
        if (fv.intv == null && !constToStrOk(fv.domain[i], limit - 1)) return false;
        if (!constToStrOk(fv.values[i], limit - 1)) return false;
      }
      return true;
    }
    if (v instanceof FcnLambdaValue flv) {
      if (flv.fcnRcd != null) return constToStrOk(flv.fcnRcd, limit);
      if (flv.params == null) return false;
      for (tlc2.value.impl.Value dv : flv.params.domains) if (!isFinVal(dv)) return true;
      long sz = fastDomSize(flv);
      return sz >= 0 && sz <= limit;
    }
    if (!isFinVal(v)) return true;
    long sz = fastFinSize(v);
    return sz >= 0 && sz <= limit;
  }

  static boolean valHasAny(tlc2.value.impl.Value v) {
    if (v instanceof UserValue uv) {
      if (uv.userObj instanceof tlc2.module.AnySet) return true;
      if (uv.userObj instanceof tlc2.module.Sequences) return valHasAny((tlc2.value.impl.Value) rf(uv.userObj, "range"));
      return false;
    }
    if (v instanceof TupleValue tv) { for (tlc2.value.impl.Value e : tv.elems) if (valHasAny(e)) return true; return false; }
    if (v instanceof RecordValue rv) { for (tlc2.value.impl.Value e : rv.values) if (valHasAny(e)) return true; return false; }
    if (v instanceof SetEnumValue se) { for (int i = 0; i < se.elems.size(); i++) if (valHasAny(se.elems.elementAt(i))) return true; return false; }
    if (v instanceof FcnRcdValue fv) {
      if (fv.domain != null) for (tlc2.value.impl.Value k : fv.domain) if (valHasAny(k)) return true;
      for (tlc2.value.impl.Value e : fv.values) if (valHasAny(e)) return true;
      return false;
    }
    if (v instanceof SubsetValue sv) return valHasAny(sv.set);
    if (v instanceof SetCupValue sc) return valHasAny(sc.set1) || valHasAny(sc.set2);
    if (v instanceof SetCapValue sc) return valHasAny(sc.set1) || valHasAny(sc.set2);
    if (v instanceof SetDiffValue sd) return valHasAny(sd.set1) || valHasAny(sd.set2);
    if (v instanceof SetOfFcnsValue sf) return valHasAny(sf.domain) || valHasAny(sf.range);
    if (v instanceof SetOfTuplesValue st) { for (tlc2.value.impl.Value s : st.sets) if (valHasAny(s)) return true; return false; }
    if (v instanceof SetOfRcdsValue sr) { for (tlc2.value.impl.Value s : sr.values) if (valHasAny(s)) return true; return false; }
    return false;
  }

  boolean mentionsAny(SemanticNode n) {
    Boolean r = anyMentionMemo.get(n);
    if (r != null) return r;
    boolean v = mentionsAnyWalk(n, new HashSet<>());
    anyMentionMemo.put(n, v);
    return v;
  }

  boolean mentionsAnyWalk(SemanticNode n, Set<OpDefNode> seen) {
    if (n instanceof LabelNode l) return mentionsAnyWalk(l.getBody(), seen);
    if (n instanceof SubstInNode s) {
      for (Subst u : s.getSubsts()) if (mentionsAnyWalk(u.getExpr(), seen)) return true;
      return mentionsAnyWalk(s.getBody(), seen);
    }
    if (n instanceof LetInNode l) {
      for (OpDefNode d : l.getLets()) if (d.getBody() != null && mentionsAnyWalk(d.getBody(), seen)) return true;
      return mentionsAnyWalk(l.getBody(), seen);
    }
    if (n instanceof OpArgNode oa) {
      if (oa.getOp() instanceof OpDefNode d) {
        if (isStd(d) && d.getName().toString().equals("Any")) return true;
        if (BuiltInOPs.getOpCode(d.getName()) == 0 && d.getKind() == UserDefinedOpKind && !isStd(d) && d.getBody() != null && seen.add(d))
          return mentionsAnyWalk(d.getBody(), seen);
      }
      return false;
    }
    if (!(n instanceof OpApplNode a)) return false;
    SymbolNode op = a.getOperator();
    if (op instanceof OpDefNode d) {
      if (isStd(d) && d.getName().toString().equals("Any")) return true;
      if (BuiltInOPs.getOpCode(d.getName()) == 0 && d.getKind() == UserDefinedOpKind && !isStd(d)) {
        Object o = tool.lookup(d, Context.Empty, false);
        if (o instanceof tlc2.value.impl.Value cv && valHasAny(cv)) return true;
        OpDefNode dd = o instanceof OpDefNode od ? od : d;
        if (dd.getBody() != null && seen.add(dd) && mentionsAnyWalk(dd.getBody(), seen)) return true;
      }
    } else if (op instanceof OpDeclNode cd && cd.getKind() == ConstantDeclKind) {
      Object o = tool.lookup(cd, Context.Empty, false);
      if (o instanceof tlc2.value.impl.Value cv && valHasAny(cv)) return true;
      if (o instanceof OpDefNode od && od.getBody() != null && seen.add(od) && mentionsAnyWalk(od.getBody(), seen)) return true;
    }
    for (ExprOrOpArgNode g : a.getArgs()) if (g != null && mentionsAnyWalk(g, seen)) return true;
    ExprNode[] bs = a.getBdedQuantBounds();
    if (bs != null) for (ExprNode b : bs) if (mentionsAnyWalk(b, seen)) return true;
    return false;
  }

  boolean argSmallForForce(ExprOrOpArgNode e) {
    EvalRes r = evalConstCap(e);
    if (r.err != null || r.val == null) return true;
    tlc2.value.impl.Value v = r.val;
    if (v instanceof BoolValue || v instanceof IntValue || v instanceof StringValue || v instanceof ModelValue || v instanceof UserValue) return true;
    if (v instanceof TupleValue tv) return tv.elems.length <= MAX_CONST_NODES;
    if (v instanceof RecordValue rv) return rv.names.length <= MAX_CONST_NODES;
    if (v instanceof FcnRcdValue fv) return fv.values.length <= MAX_CONST_NODES;
    if (v instanceof FcnLambdaValue flv) {
      if (flv.fcnRcd != null) return flv.fcnRcd.values.length <= MAX_CONST_NODES;
      if (flv.params == null) return false;
      for (tlc2.value.impl.Value dv : flv.params.domains) if (!isFinVal(dv)) return true;
      long sz = fastDomSize(flv);
      return sz >= 0 && sz <= MAX_CONST_NODES;
    }
    if (!isFinVal(v)) return true;
    long sz = fastFinSize(v);
    return sz >= 0 && sz <= MAX_CONST_NODES;
  }

  boolean probeSafe(SemanticNode n, Set<OpDefNode> seen, int depth) {
    if (depth > 32) return false;
    if (n instanceof NumeralNode nn) return nn.bigVal() == null;
    if (n instanceof StringNode) return true;
    if (n instanceof LabelNode l) return probeSafe(l.getBody(), seen, depth + 1);
    if (n instanceof SubstInNode s) return probeSafe(s.getBody(), seen, depth + 1);
    if (n instanceof LetInNode l) {
      for (OpDefNode d : l.getLets()) if (d.getInRecursive() || d.getBody() == null || !probeSafe(d.getBody(), seen, depth + 1)) return false;
      return probeSafe(l.getBody(), seen, depth + 1);
    }
    if (n instanceof OpArgNode oa) {
      if (oa.getOp() instanceof OpDefNode d && BuiltInOPs.getOpCode(d.getName()) == 0 && d.getKind() == UserDefinedOpKind && !isStd(d)) {
        if (d.getInRecursive() || rfsBody(d) != null) return false;
        if (d.getBody() != null) {
          if (!seen.add(d)) return false;
          try { if (!probeSafe(d.getBody(), seen, depth + 1)) return false; } finally { seen.remove(d); }
        }
      }
      return true;
    }
    if (!(n instanceof OpApplNode a)) return false;
    SymbolNode op = a.getOperator();
    if (op instanceof OpDefNode d && BuiltInOPs.getOpCode(d.getName()) == OPCODE_rfs) return false;
    ExprOrOpArgNode[] g = a.getArgs();
    for (ExprOrOpArgNode y : g) if (y != null && !probeSafe(y, seen, depth + 1)) return false;
    ExprNode[] bs = a.getBdedQuantBounds();
    if (bs != null) for (ExprNode b : bs) if (!probeSafe(b, seen, depth + 1)) return false;
    if (op instanceof OpDefNode d) {
      int oc = BuiltInOPs.getOpCode(d.getName());
      if ((oc == OPCODE_be || oc == OPCODE_bf || oc == OPCODE_bc || oc == OPCODE_soa) && bs != null) {
        for (ExprNode b : bs) {
          EvalRes r = evalConstCap(b);
          if (r.err == null && r.val != null && isFinVal(r.val)) {
            long sz = fastFinSize(r.val);
            if (sz < 0 || sz > MAX_CONST_NODES) return false;
          }
        }
      } else if (oc == OPCODE_eq || oc == OPCODE_noteq || oc == OPCODE_subseteq || oc == OPCODE_union) {
        for (ExprOrOpArgNode y : g) if (y != null && !argSmallForForce(y)) return false;
      } else if (isStd(d)) {
        String sn = d.getName().toString();
        if (sn.equals("Permutations")) {
          EvalRes r = evalConstCap(g[0]);
          if (r.err == null && r.val != null && isFinVal(r.val)) {
            long sz = fastFinSize(r.val);
            if (sz < 0 || sz > 5) return false;
          }
        } else if (sn.equals("TLCEval") || sn.equals("Cardinality") || sn.equals("IsFiniteSet") || sn.equals("SortSeq") || sn.equals("SelectSeq")) {
          if (!argSmallForForce(g[0])) return false;
        }
      } else if (oc == 0 && d.getKind() == UserDefinedOpKind) {
        Object o = tool.lookup(d, Context.Empty, false);
        OpDefNode dd = o instanceof OpDefNode od ? od : d;
        if (dd.getInRecursive() || rfsBody(dd) != null) return false;
        if (o instanceof tlc2.value.impl.Value) return true;
        if (dd.getBody() != null) {
          if (!seen.add(dd)) return false;
          try { if (!probeSafe(dd.getBody(), seen, depth + 1)) return false; } finally { seen.remove(dd); }
        }
      }
    }
    return true;
  }

  String emitConstVal(tlc2.value.impl.Value v, SemanticNode where, boolean isBool) {
    if (isBool) return v instanceof BoolValue bv ? (bv.val ? "1" : "0") : null;
    int nodes;
    try {
      nodes = constNodes(v, MAX_CONST_NODES);
    } catch (RuntimeException ex) {
      return deferredFail(ex, null, false);
    }
    if (nodes < 0) return null;
    if (v instanceof BoolValue || v instanceof IntValue || v instanceof StringValue || v instanceof ModelValue || v instanceof IntervalValue)
      return value(v, where);
    if (v instanceof UserValue uv && (uv.userObj instanceof tlc2.module.AnySet || uv.userObj instanceof tlc2.module.Naturals
        || uv.userObj instanceof tlc2.module.Integers || uv.userObj instanceof tlc2.module.Strings))
      return value(v, where);
    try {
      return klConst(v, where);
    } catch (Refuse r) {
      return null;
    }
  }

  String narrowStdConst(String s, ExprOrOpArgNode[] g, Ctx x, SemanticNode n, boolean isBool) {
    switch (s) {
    case "ToString": {
      if (isBool || !isClosedConst(g[0], x) || !pure(g[0], new HashSet<>(), SIDE_EFFECTS) || !probeSafe(g[0], new HashSet<>(), 0)) return null;
      EvalRes r0 = evalConstCap(g[0]);
      if (r0.err != null) return deferredFail(r0.err, null, false);
      if (r0.val == null || !constToStrOk(r0.val, MAX_CONST_NODES)) return null;
      EvalRes rn = evalConstCap(n);
      if (rn.err != null) return deferredFail(rn.err, null, false);
      if (rn.val instanceof StringValue sv && sv.getVal().length() <= MAX_CONST_STR) return str(sv.getVal());
      return null;
    }
    case "PrintT": {
      if (!isClosedConst(g[0], x) || !pure(g[0], new HashSet<>(), NON_CONST) || !probeSafe(g[0], new HashSet<>(), 0)) return null;
      EvalRes r0 = evalConstCap(g[0]);
      if (r0.err != null) return deferredFail(r0.err, r0.printed, isBool);
      if (r0.val == null || !constToStrOk(r0.val, MAX_CONST_NODES)) return null;
      EvalRes rn = evalConstCap(n);
      if (rn.err != null) return deferredFail(rn.err, rn.printed, isBool);
      if (rn.printed.length() > MAX_CONST_STR) return null;
      return "({ fputs(" + cq(rn.printed) + ", stdout); " + (isBool ? "1" : "VTRUE") + "; })";
    }
    case "Print": {
      if (!isClosedConst(g[0], x) || !isClosedConst(g[1], x)
          || !pure(g[0], new HashSet<>(), NON_CONST) || !pure(g[1], new HashSet<>(), NON_CONST)
          || !probeSafe(g[0], new HashSet<>(), 0) || !probeSafe(g[1], new HashSet<>(), 0)) return null;
      EvalRes r0 = evalConstCap(g[0]);
      if (r0.err != null) return deferredFail(r0.err, r0.printed, isBool);
      if (r0.val == null || !constToStrOk(r0.val, MAX_CONST_NODES)) return null;
      EvalRes r1 = evalConstCap(g[1]);
      if (r1.err != null) return deferredFail(r1.err, r0.printed + r1.printed, isBool);
      if (r1.val == null || !constToStrOk(r1.val, MAX_CONST_NODES)) return null;
      EvalRes rn = evalConstCap(n);
      if (rn.err != null) return deferredFail(rn.err, rn.printed, isBool);
      if (rn.val == null || rn.printed.length() > MAX_CONST_STR) return null;
      if (isBool && rn.val instanceof BoolValue bv) return "({ fputs(" + cq(rn.printed) + ", stdout); " + (bv.val ? "1" : "0") + "; })";
      String vc = emitConstVal(rn.val, n, false);
      if (vc == null) return null;
      if (isBool) return "({ fputs(" + cq(rn.printed) + ", stdout); " + (boolCtx == null ? "truth(" + vc + ")" : "truth_m(" + vc + ", " + cq(boolCtx) + ")") + "; })";
      return "({ fputs(" + cq(rn.printed) + ", stdout); " + vc + "; })";
    }
    default: return null;
    }
  }

  String narrowConst(OpApplNode n, Ctx x, boolean isBool) {
    SymbolNode op = n.getOperator();
    ExprOrOpArgNode[] g = n.getArgs();
    if (op instanceof OpDefNode d && x.env.get(d) == null) {
      if (isStd(d)) {
        String r = narrowStdConst(d.getName().toString(), g, x, n, isBool);
        if (r != null) return r;
      } else if (g.length == 0 && d.getKind() == BuiltInKind) {
        return null;
      }
    } else if (op instanceof OpDeclNode cd && g.length == 0 && cd.getKind() == ConstantDeclKind) {
      return null;
    }
    if (!isClosedConst(n, x) || !pure(n, new HashSet<>(), SIDE_EFFECTS)) return null;
    if (mentionsAny(n)) {
      if (!probeSafe(n, new HashSet<>(), 0)) return null;
      EvalRes r = evalConstCap(n);
      if (r.err != null) return deferredFail(r.err, null, isBool);
      return r.val == null ? null : emitConstVal(r.val, n, isBool);
    }
    Object m = constProbeMemo.get(n);
    if (m == PROBE_OK) return null;
    if (m instanceof RuntimeException ex) return deferredFail(ex, null, isBool);
    if (!probeSafe(n, new HashSet<>(), 0)) { constProbeMemo.put(n, PROBE_OK); return null; }
    EvalRes r = evalConstCap(n);
    if (r.err != null) { constProbeMemo.put(n, r.err); return deferredFail(r.err, null, isBool); }
    constProbeMemo.put(n, PROBE_OK);
    return null;
  }

  static boolean isFinVal(tlc2.value.impl.Value v) {
    try { return v.isFinite(); } catch (RuntimeException e) { return false; }
  }

  String constValOf(tlc2.value.impl.Value v, SemanticNode where) {
    if (v instanceof UserValue uv) {
      if (uv.userObj instanceof tlc2.module.AnySet) return anyVal();
      if (uv.userObj instanceof tlc2.module.Naturals) return "mk_lazy(L_NAT, NULL, 0)";
      if (uv.userObj instanceof tlc2.module.Integers) return "mk_lazy(L_INT, NULL, 0)";
      if (uv.userObj instanceof tlc2.module.Strings) return "mk_lazy(L_STRING, NULL, 0)";
    }
    return klConst(v, where);
  }

  String klConst(tlc2.value.impl.Value v, SemanticNode where) {
    String valC;
    try {
      valC = value(v, where);
    } catch (Refuse r) {
      throw r;
    } catch (RuntimeException ex) {
      return deferredFail(ex, null, false);
    }
    String kc = "KL" + (nkl++);
    protos.append("static V ").append(kc).append(";\n");
    consts.append("  ").append(kc).append(" = ").append(valC).append(";\n");
    return kc;
  }

  String constOf(SymbolNode s, SemanticNode where) {
    String c = constVals.get(s);
    if (c != null) return c;
    Object o = tool.lookup(s, Context.Empty, false);
    if (o instanceof OpDefNode od && od.getArity() == 0) return cdef(od) + "()";
    if (!(o instanceof tlc2.value.impl.Value v)) throw refuse("constant " + s.getName() + " has no value", where);
    String valC;
    try {
      valC = value(v, where);
    } catch (Refuse r) {
      throw r;
    } catch (RuntimeException ex) {
      return deferredFail(ex, null, false);
    }
    c = "K" + constVals.size();
    constVals.put(s, c);
    protos.append("static V ").append(c).append(";\n");
    consts.append("  ").append(c).append(" = ").append(valC).append(";\n");
    return c;
  }

  String varRead(OpDeclNode d, Ctx x, SemanticNode where) {
    if (x.primed && isEnAbstractVar(d, x)) return enSlotRead(d, x);
    Integer i = varIndex.get(d);
    if (i == null) throw refuse((substs.containsKey(d) ? "INSTANCE substitution for variable " : "unknown variable ") + d.getName(), where);
    if (!x.primed && x.s0Known) {
      if (boxedMode) return "s0[" + i + "]";
      if (agg(i)) { if (failDepth == 0) boxCount[i]++; return lb(vlay[i]) + "(s0 + " + vbase[i] + ")"; }
      if (typed(i)) return boxRaw(i, "s0[" + vbase[i] + "]");
      return "s0[" + vbase[i] + "]";
    }
    String s = x.primed ? "s1" : "s0";
    if (boxedMode) return "RVB(" + s + ", " + i + ")";
    if (agg(i)) { if (failDepth == 0) boxCount[i]++; return "BXG(" + s + ", " + vbase[i] + ", " + lb(vlay[i]) + ")"; }
    if (typed(i)) return "BXV(" + s + ", " + vbase[i] + ", " + boxRaw(i, "_v") + ")";
    return "RV(" + s + ", " + vbase[i] + ")";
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
      String ce = narrowConst((OpApplNode) n, x, false);
      if (ce != null) return ce;
      String h = hoist((OpApplNode) n, x);
      return h != null ? h : evAppl((OpApplNode) n, x);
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
      switch (oc) {
      case OPCODE_cl: case OPCODE_land: {
        StringBuilder b = new StringBuilder("(");
        for (int i = 0; i < g.length; i++) { if (i > 0) b.append(" && "); b.append(bc(g[i], x, i == 0 ? NB_AND_P : NB_AND_Q)); }
        return b.append(")").toString();
      }
      case OPCODE_dl: case OPCODE_lor: {
        StringBuilder b = new StringBuilder("(");
        for (int i = 0; i < g.length; i++) { if (i > 0) b.append(" || "); b.append(bc(g[i], x, i == 0 ? NB_OR_P : NB_OR_Q)); }
        return b.append(")").toString();
      }
      case OPCODE_lnot: return "(!" + bc(g[0], x, "Attempted to apply the operator ~ to a non-boolean\n(%s)") + ")";
      case OPCODE_implies: return "(!" + bc(g[0], x, NB_IMP_P) + " || " + bc(g[1], x, NB_IMP_Q) + ")";
      case OPCODE_equiv: return "(" + bc(g[0], x, NB_EQUIV) + " == " + bc(g[1], x, NB_EQUIV) + ")";
      case OPCODE_eq: {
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
        String t = tvIn(g[0], g[1], x);
        if (t != null) return t;
        String sa = smallAtomIn(g[0], g[1], x);
        return sa != null ? sa : memIn(g[0], g[1], x);
      }
      case OPCODE_notin: {
        String t = tvIn(g[0], g[1], x);
        if (t != null) return "(!" + t + ")";
        String sa = smallAtomIn(g[0], g[1], x);
        return "(!" + (sa != null ? sa : memIn(g[0], g[1], x)) + ")";
      }
      case OPCODE_subseteq: { TX t = tv(n, x); return t != null ? t.c : "set_subseteq(" + ev(g[0], x) + ", " + ev(g[1], x) + ")"; }
      case OPCODE_be: return quant(a, x, true);
      case OPCODE_bf: return quant(a, x, false);
      case OPCODE_unchanged: return unchangedBo(g[0], x, 0);
      case OPCODE_sa: return "(" + bo(g[0], x) + " || " + unchangedBo(g[1], x, 0) + ")";
      case OPCODE_aa: return "(" + bo(g[0], x) + " && !(" + unchangedBo(g[1], x, 0) + "))";
      default:
      }
      if (op instanceof OpDefNode d && oc == 0 && isStd(d)) {
        String nmS = d.getName().toString();
        switch (nmS) {
        case "<": return cmpIv(g, x, "<", "<");
        case ">": return cmpIv(g, x, ">", ">");
        case "\\leq": case "=<": case "<=": return cmpIv(g, x, "<=", "<=");
        case "\\geq": case ">=": return cmpIv(g, x, ">=", ">=");
        default:
        }
      }
    }
    TX t = tv(n, x);
    if (t != null && t.t.k == TB) return t.c;
    return boolCtx == null ? "truth(" + ev(n, x) + ")" : "truth_m(" + ev(n, x) + ", " + cq(boolCtx) + ")";
  }

  String boolCtx;
  static final String NB_AND_P = "Attempted to evaluate an expression of form P /\\ Q when P was\n%s.", NB_AND_Q = "Attempted to evaluate an expression of form P /\\ Q when Q was\n%s.";
  static final String NB_OR_P = "Attempted to evaluate an expression of form P \\/ Q when P was\n%s.", NB_OR_Q = "Attempted to evaluate an expression of form P \\/ Q when Q was\n%s.";
  static final String NB_IMP_P = "Attempted to evaluate an expression of form P => Q when P was\n%s.", NB_IMP_Q = "Attempted to evaluate an expression of form P => Q when Q was\n%s.";
  static final String NB_IF = "A non-boolean expression (%s) was used as the condition of an IF.", NB_CASE = "A non-boolean expression (%s) was used as a condition of a CASE. ";
  static final String NB_EQUIV = "Attempted to evaluate an expression of form P <=> Q when P or Q was not a boolean.";

  static String cFmtEscape(String s) { return s.replace("%", "%%"); }

  static String trimNl(String s) { return s.endsWith("\n") ? s.substring(0, s.length() - 1) : s; }

  static String mpFmt(boolean err, int code, String... specs) {
    String[] toks = new String[specs.length];
    for (int i = 0; i < specs.length; i++) toks[i] = "\u0001" + i + "\u0002";
    String s = err ? MP.getError(code, toks) : MP.getMessage(code, toks);
    s = s.replace("%", "%%");
    for (int i = 0; i < specs.length; i++) s = s.replace(toks[i], specs[i]);
    return s;
  }

  static String mpFirstLine(int code, String... p) {
    String s = MP.getMessage(code, p);
    int nl = s.indexOf('\n');
    return nl >= 0 ? s.substring(0, nl) : s;
  }

  static String argErr(boolean an, String ord, String op, String exp) {
    return trimNl(MP.getMessage(an ? EC.TLC_MODULE_ARGUMENT_ERROR_AN : EC.TLC_MODULE_ARGUMENT_ERROR,
        new String[]{ord, op, exp, ""}));
  }

  static String mpUnexpected() {
    String s = MP.getError(EC.GENERAL, MP.ECGeneralMsg("", new RuntimeException("")));
    int p = s.lastIndexOf("\n: ");
    if (p >= 0) s = s.substring(0, p + 1);
    return s.replace("%", "%%").replace(RuntimeException.class.getName(), "%s");
  }

  static String nbAt(SemanticNode n) { return mpFmt(false, EC.TLC_EXPECTED_VALUE, "boolean", cFmtEscape(n.toString())); }

  String bc(SemanticNode n, Ctx x, String ctx) {
    String sv = boolCtx;
    boolCtx = ctx;
    try { return bo(n, x); } finally { boolCtx = sv; }
  }

  static final String JAVA_OV = mpFirstLine(EC.TLC_MODULE_VALUE_JAVA_METHOD_OVERRIDE, "", "");
  static final String NB_SSO = "Attempted to evaluate an expression of form {x \\in S : P(x)} when P was %s.";

  static String cq(String m) { return "\"" + m.replace("\\", "\\\\").replace("\"", "\\\"").replace("\n", "\\n").replace("\r", "\\r") + "\""; }

  static String emitMsgs() {
    StringBuilder b = new StringBuilder("const char *const tl_msgs[TL_MSG_COUNT] = {\n");
    String[][] ms = {
      {"TL_MSG_UNDEF_ID", trimNl(mpFmt(false, EC.TLC_CONFIG_UNDEFINED_OR_NO_OPERATOR, "%s", ""))},
      {"TL_MSG_ARG_MISMATCH", mpFmt(false, EC.TLC_ARGUMENT_MISMATCH)},
      {"TL_MSG_ASSERT_PRE", MP.getMessage(EC.TLC_VALUE_ASSERT_FAILED, "")},
      {"TL_MSG_UNEXPECTED", mpUnexpected()},
      {"TL_MSG_INV_EVAL_FAIL", mpFmt(true, EC.TLC_INVARIANT_EVALUATION_FAILED, "%s", "%s%s") + "\n"},
      {"TL_MSG_ACT_EVAL_FAIL", mpFmt(true, EC.TLC_ACTION_PROPERTY_EVALUATION_FAILED, "%s", "%s%s") + "\n"},
      {"TL_MSG_OVF_UNARY", mpFmt(false, EC.TLC_MODULE_OVERFLOW, "-%lld")},
      {"TL_MSG_OVF_BIN", mpFmt(false, EC.TLC_MODULE_OVERFLOW, "%lld%s%lld")},
      {"TL_MSG_CMP_VAL", mpFmt(false, EC.TLC_MODULE_COMPARE_VALUE, "%s", "%s")},
      {"TL_MSG_JAVA_OV_HEAD", JAVA_OV},
      {"TL_MSG_JAVA_OV", mpFmt(false, EC.TLC_MODULE_VALUE_JAVA_METHOD_OVERRIDE, "%s", "%s")},
      {"TL_MSG_CHECK_MEM", mpFmt(false, EC.TLC_MODULE_CHECK_MEMBER_OF, "%s", "%s")},
      {"TL_MSG_CARD_VAL", mpFmt(false, EC.TLC_MODULE_COMPUTING_CARDINALITY, "%s")},
      {"TL_MSG_ARG_LEN", trimNl(MP.getMessage(EC.TLC_MODULE_ONE_ARGUMENT_ERROR, new String[]{"Len", "sequence", ""}))},
      {"TL_MSG_ARG_HEAD", trimNl(MP.getMessage(EC.TLC_MODULE_ONE_ARGUMENT_ERROR, new String[]{"Head", "sequence", ""}))},
      {"TL_MSG_ARG_TAIL", trimNl(MP.getMessage(EC.TLC_MODULE_ONE_ARGUMENT_ERROR, new String[]{"Tail", "sequence", ""}))},
      {"TL_MSG_EMPTY_SEQ", mpFmt(false, EC.TLC_MODULE_APPLY_EMPTY_SEQ, "%s")},
      {"TL_MSG_EVAL_NOT_STR", mpFmt(false, EC.TLC_MODULE_EVALUATING, "%s", "string", "%s")},
      {"TL_MSG_EVAL_APPEND", trimNl(MP.getMessage(EC.TLC_MODULE_EVALUATING, new String[]{"Append(v, s)", "sequence", ""}))},
      {"TL_MSG_EVAL_CAT1", trimNl(MP.getMessage(EC.TLC_MODULE_EVALUATING, new String[]{"s \\o t", "sequence", ""}))},
      {"TL_MSG_EVAL_CAT2", trimNl(MP.getMessage(EC.TLC_MODULE_EVALUATING, new String[]{"t \\o s", "sequence", ""}))},
      {"TL_MSG_ARG_SUBSEQ1", argErr(false, "first", "SubSeq", "sequence")},
      {"TL_MSG_ARG_NOT_IN_DOM", mpFmt(false, EC.TLC_MODULE_ARGUMENT_NOT_IN_DOMAIN, "%s", "SubSeq", "first", "%s", "%lld")},
      {"TL_MSG_ARG_MERGE1", argErr(false, "first", "@@", "function")},
      {"TL_MSG_ARG_MERGE2", argErr(false, "second", "@@", "function")},
      {"TL_MSG_APPLY_WRONG", mpFmt(false, EC.TLC_MODULE_APPLYING_TO_WRONG_VALUE, "%s", "%s", "%s")},
      {"TL_MSG_DIV_ZERO", mpFmt(false, EC.TLC_MODULE_DIVISION_BY_ZERO)},
      {"TL_MSG_MOD_ARG", mpFmt(false, EC.TLC_MODULE_ARGUMENT_ERROR, "second", "%%", "positive number", "%lld")},
      {"TL_MSG_POW_ARG", mpFmt(false, EC.TLC_MODULE_ARGUMENT_ERROR, "second", "^", "natural number", "%lld")},
      {"TL_MSG_NULL_POW", mpFmt(false, EC.TLC_MODULE_NULL_POWER_NULL)},
      {"TL_MSG_STATS", mpFmt(false, EC.TLC_STATS, "%llu", "%llu", "%llu") + "\n"},
      {"TL_MSG_BEHAVIOR", MP.getError(EC.TLC_BEHAVIOR_UP_TO_THIS_POINT) + "\n"},
      {"TL_MSG_INV_VIOL", mpFmt(true, EC.TLC_INVARIANT_VIOLATED_BEHAVIOR, "%s") + "\n"},
      {"TL_MSG_ACT_VIOL", mpFmt(true, EC.TLC_ACTION_PROPERTY_VIOLATED_BEHAVIOR, "%s") + "\n"},
      {"TL_MSG_INV_INIT", mpFmt(true, EC.TLC_INVARIANT_VIOLATED_INITIAL, "%s", "")},
      {"TL_MSG_PROP_INIT", mpFmt(true, EC.TLC_PROPERTY_VIOLATED_INITIAL, "%s", "")},
      {"TL_MSG_INCOMP_ACT", trimNl(mpFmt(false, EC.TLC_STATE_NOT_COMPLETELY_SPECIFIED_NEXT, "%s", "%s", "%s"))},
      {"TL_MSG_INCOMP_NEXT", trimNl(mpFmt(false, EC.TLC_STATE_NOT_COMPLETELY_SPECIFIED_NEXT, "%s", "%s"))},
      {"TL_MSG_WHILE_INIT", MP.getMessage(EC.TLC_INITIAL_STATE, new String[]{"", ""}).substring(1)},
      {"TL_MSG_DEADLOCK", MP.getError(EC.TLC_DEADLOCK_REACHED) + "\n"},
      {"TL_MSG_STACK_OVF", MP.getError(EC.SYSTEM_STACK_OVERFLOW) + "\n"},
      {"TL_MSG_TEMPORAL", MP.getError(EC.TLC_TEMPORAL_PROPERTY_VIOLATED) + "\n" + MP.getError(EC.TLC_COUNTER_EXAMPLE) + "\n"},
      {"TL_MSG_STUTTER", mpFmt(false, EC.TLC_STATE_PRINT3, "State %d") + "\n\n"},
      {"TL_MSG_BACK_ULL", mpFmt(false, EC.TLC_BACK_TO_STATE, "%llu") + "\n"},
      {"TL_MSG_BACK_INT", mpFmt(false, EC.TLC_BACK_TO_STATE, "%d") + "\n"},
      {"TL_MSG_NO_NEXT", mpFmt(false, EC.TLC_STATES_AND_NO_NEXT_ACTION)},
      {"TL_MSG_SUCCESS", mpFirstLine(EC.TLC_SUCCESS, "", "") + "\n"}
    };
    for (String[] m : ms) b.append("  [").append(m[0]).append("] = ").append(cq(m[1])).append(",\n");
    return b.append("};\n").toString();
  }

  String ivm(SemanticNode n, Ctx x, String msg) {
    String r = iv(n, x);
    if (!r.startsWith("int_of(") || !r.endsWith(")")) return r;
    int d = 0;
    for (int i = 6; i < r.length(); i++) {
      char c = r.charAt(i);
      if (c == '(') d++;
      else if (c == ')' && --d == 0 && i != r.length() - 1) return r;
    }
    return "int_of_m(" + r.substring(7, r.length() - 1) + ", " + cq(msg) + ")";
  }

  String cmpIv(ExprOrOpArgNode[] g, Ctx x, String op, String shown) {
    return "(" + ivm(g[0], x, argErr(true, "first", shown, "integer")) + " " + op + " "
        + ivm(g[1], x, argErr(true, "second", shown, "integer")) + ")";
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
    return t != null ? t.t.k == TI : isInt(n);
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
    if (n.getKind() == NumeralKind && ((NumeralNode) n).bigVal() == null) return Integer.toString(((NumeralNode) n).val());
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
      switch (d.getName().toString()) {
      case "+": return "i_add(" + ivm(g[0], x, JAVA_OV) + ", " + ivm(g[1], x, JAVA_OV) + ")";
      case "-": return "i_sub(" + ivm(g[0], x, JAVA_OV) + ", " + ivm(g[1], x, JAVA_OV) + ")";
      case "*": return "i_mul(" + ivm(g[0], x, JAVA_OV) + ", " + ivm(g[1], x, JAVA_OV) + ")";
      case "\\div": return "i_div(" + ivm(g[0], x, JAVA_OV) + ", " + ivm(g[1], x, JAVA_OV) + ")";
      case "%": return "i_mod(" + ivm(g[0], x, JAVA_OV) + ", " + ivm(g[1], x, JAVA_OV) + ")";
      case "^": return "i_pow(" + ivm(g[0], x, JAVA_OV) + ", " + ivm(g[1], x, JAVA_OV) + ")";
      case "-.": return "i_neg(" + ivm(g[0], x, JAVA_OV) + ")";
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
      String test = bc(a.getArgs()[0], cx[0], nbAt(a));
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

  ExprOrOpArgNode domArg(ExprNode b, Ctx x) {
    if (!NOFAST && b instanceof OpApplNode a && a.getOperator() instanceof OpDefNode d && BuiltInOPs.getOpCode(d.getName()) == OPCODE_domain) {
      if (recFnOf(a.getArgs()[0], x) != null) return null;
      if (hasLzDomOrBranch(a.getArgs()[0], x.env, 0)) return null;
      return a.getArgs()[0];
    }
    return null;
  }

  String boundCard(ExprNode b, Ctx x, int c) {
    ExprOrOpArgNode da = domArg(b, x);
    if (da != null) return "({ V _df = " + ev(da, x) + "; if (VK(_df) != K_FCN) fcn_domain(_df); VN(_df); })";
    return "VN(set_bound(" + ev(b, x) + ", " + c + "))";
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

  boolean hasAnyTyped() {
    if (vty == null && vlay == null && vpack == null) return false;
    for (int i = 0; i < vars.length; i++) if (typed(i) || agg(i) || (vpack != null && vpack[i] != null)) return true;
    return false;
  }

  Univ exactConstUniv(ExprNode b) {
    if (boxedMode || !hasAnyTyped() || levelOfNode(b) != 0 || !stateFree(b, new HashSet<>()) || !pure(b, new HashSet<>())) return null;
    tlc2.value.impl.Value v = constEval(b);
    if (v == null) return null;
    Univ u = setUniv(v, 64);
    if (u != null && (u.at != null || u.ints)) {
      if (v instanceof SetEnumValue se) { if (!safeNormalize(se) || se.elems.size() != u.n) return null; }
      return u;
    }
    Univ du = domUniv(v);
    return du != null && du.n <= 64 ? du : null;
  }

  String directPos(Univ dom, ExprOrOpArgNode k, Ctx x) {
    BVal bv = resolveBVal(k, x.env, 0);
    return bv != null && bv.idxUniv() == dom && bv.idxScope() == x.scope ? bv.idxVar() : null;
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

  record LzLet(String dom, int excIdx) {}
  record LzF(OpApplNode fc, Env env, List<Object[]> exc, List<LzLet> lets) {}

  LzF lzRes(ExprOrOpArgNode e, Env env, int depth) {
    return lzRes(e, env, depth, false);
  }

  LzF lzRes(ExprOrOpArgNode e, Env env, int depth, boolean multi) {
    if (depth > 8) return null;
    if (e instanceof LabelNode l) return lzRes(unlabel(l), env, depth + 1, multi);
    if (e instanceof LetInNode l) {
      Env le = env;
      for (OpDefNode d : l.getLets()) {
        if (d.getArity() != 0 || d.getBody() == null || d.getInRecursive()) return null;
        le = le.with(d, new BExpr(d.getBody(), le, null));
      }
      return lzRes(l.getBody(), le, depth + 1, multi);
    }
    if (!(e instanceof OpApplNode a)) return null;
    SymbolNode op = a.getOperator();
    if ((op instanceof FormalParamNode || op instanceof OpDefNode) && a.getArgs().length == 0 && env.get(op) instanceof BExpr be) {
      LzF r = lzRes(be.e(), be.env(), depth + 1, multi || be.dom() != null);
      if (r != null && be.dom() != null) r.lets().add(new LzLet(be.dom(), r.exc().size()));
      return r;
    }
    if (!(op instanceof OpDefNode d)) return null;
    int oc = BuiltInOPs.getOpCode(d.getName());
    if (oc == OPCODE_nop) return lzRes(a.getArgs()[0], env, depth + 1, multi);
    if (oc == 0 && a.getArgs().length == 0 && d.getKind() == UserDefinedOpKind) {
      if (env.get(d) instanceof BLet bl) {
        if (d.getArity() != 0 || bl.env() == null) return null;
        LzF r = lzRes(d.getBody(), bl.env(), depth + 1, multi || bl.dom() != null);
        if (r != null && bl.dom() != null) r.lets().add(new LzLet(bl.dom(), r.exc().size()));
        return r;
      }
      if (env.get(d) != null) return null;
      Object lk = tool.lookup(d, Context.Empty, false);
      OpDefNode dd = lk instanceof OpDefNode od ? od : constDef(d) ? d : null;
      if (dd == null || dd.getArity() != 0 || dd.getBody() == null || dd.getInRecursive()) return null;
      LzF r = lzRes(dd.getBody(), new Env(null), depth + 1, multi);
      if (r == null || !constDef(d)) return r;
      for (ExprNode b : r.fc().getBdedQuantBounds()) {
        tlc2.value.impl.Value dv = constEval(b);
        if (dv != null && !isFinVal(dv)) return r;
      }
      return null;
    }
    if (oc == OPCODE_fc || oc == OPCODE_nrfs) {
      FormalParamNode[][] ps = a.getBdedQuantSymbolLists();
      boolean[] tup = a.isBdedQuantATuple();
      boolean single = ps.length == 1 && !tup[0] && ps[0].length == 1;
      return single || multi ? new LzF(a, env, new ArrayList<>(), new ArrayList<>()) : null;
    }
    if (oc == OPCODE_exc) {
      ExprOrOpArgNode[] g = a.getArgs();
      for (int i = 1; i < g.length; i++) if (((OpApplNode) ((OpApplNode) g[i]).getArgs()[0]).getArgs().length != 1) return null;
      LzF b = lzRes(g[0], env, depth + 1, multi);
      if (b != null) b.exc().add(new Object[] {a, env});
      return b;
    }
    return null;
  }

  boolean envHasDom(Env env) {
    for (Env e = env; e != null; e = e.up)
      for (Bind b : e.m.values())
        if (b instanceof BLet bl && bl.dom() != null || b instanceof BExpr be && be.dom() != null) return true;
    return false;
  }

  boolean hasLzDom(ExprOrOpArgNode e, Env env) {
    if (!envHasDom(env)) return false;
    LzF lf = lzRes(e, env, 0, false);
    return lf != null && !lf.lets().isEmpty();
  }

  boolean hasLzDomOrBranch(ExprOrOpArgNode e, Env env, int depth) {
    if (e == null || depth > 8 || !envHasDom(env)) return false;
    LzF lf = lzRes(e, env, 0, false);
    if (lf != null && !lf.lets().isEmpty()) return true;
    if (e instanceof LabelNode l) return hasLzDomOrBranch(unlabel(l), env, depth + 1);
    if (!(e instanceof OpApplNode a)) return false;
    SymbolNode op = a.getOperator();
    ExprOrOpArgNode[] g = a.getArgs();
    if (g.length == 0 && env.get(op) instanceof BExpr be) return hasLzDomOrBranch(be.e(), be.env(), depth + 1);
    if (g.length == 0 && op instanceof OpDefNode od && env.get(od) instanceof BLet bl && bl.env() != null)
      return hasLzDomOrBranch(od.getBody(), bl.env(), depth + 1);
    if (!(op instanceof OpDefNode od)) return false;
    int oc = BuiltInOPs.getOpCode(od.getName());
    if (oc == OPCODE_nop) return hasLzDomOrBranch(g[0], env, depth + 1);
    if (oc == OPCODE_ite) return hasLzDomOrBranch(g[1], env, depth + 1) || hasLzDomOrBranch(g[2], env, depth + 1);
    if (oc == OPCODE_case) {
      for (ExprOrOpArgNode p : g) if (hasLzDomOrBranch(((OpApplNode) p).getArgs()[1], env, depth + 1)) return true;
    }
    return false;
  }

  boolean mentionsDomLet(SemanticNode n, Env env) {
    if (n == null || !envHasDom(env)) return false;
    return mentionsDomLetWalk(n, env, 0);
  }

  boolean mentionsDomLetWalk(SemanticNode n, Env env, int depth) {
    if (n == null || depth > 16) return false;
    if (n instanceof LabelNode l) return mentionsDomLetWalk(l.getBody(), env, depth + 1);
    if (n instanceof SubstInNode s) return mentionsDomLetWalk(s.getBody(), env, depth + 1);
    if (n instanceof LetInNode l) {
      for (OpDefNode d : l.getLets()) if (d.getBody() != null && mentionsDomLetWalk(d.getBody(), env, depth + 1)) return true;
      return mentionsDomLetWalk(l.getBody(), env, depth + 1);
    }
    if (!(n instanceof OpApplNode a)) return false;
    SymbolNode op = a.getOperator();
    if (a.getArgs().length == 0) {
      Bind b = env.get(op);
      if (b instanceof BLet bl && bl.dom() != null) return true;
      if (b instanceof BExpr be && be.dom() != null) return true;
    }
    for (ExprOrOpArgNode g : a.getArgs()) if (g != null && mentionsDomLetWalk(g, env, depth + 1)) return true;
    ExprNode[] bs = a.getBdedQuantBounds();
    if (bs != null) for (ExprNode b : bs) if (mentionsDomLetWalk(b, env, depth + 1)) return true;
    return false;
  }

  boolean lzTargetExpr(ExprOrOpArgNode e, Set<SymbolNode> syms, int depth) {
    if (e == null || depth > 8) return false;
    if (e instanceof LabelNode l) return lzTargetExpr(unlabel(l), syms, depth + 1);
    if (e instanceof LetInNode l) {
      Set<SymbolNode> sy = new HashSet<>(syms);
      for (OpDefNode ld : l.getLets()) if (ld.getArity() == 0 && ld.getBody() != null && lzTargetExpr(ld.getBody(), sy, depth + 1)) sy.add(ld);
      return lzTargetExpr(l.getBody(), sy, depth + 1);
    }
    if (!(e instanceof OpApplNode a)) return false;
    SymbolNode op = a.getOperator();
    ExprOrOpArgNode[] g = a.getArgs();
    if (g.length == 0 && syms.contains(op)) return true;
    if (!(op instanceof OpDefNode od)) return false;
    int oc = BuiltInOPs.getOpCode(od.getName());
    if (oc == OPCODE_nop || oc == OPCODE_exc) return lzTargetExpr(g[0], syms, depth + 1);
    if (oc == OPCODE_ite) return lzTargetExpr(g[1], syms, depth + 1) || lzTargetExpr(g[2], syms, depth + 1);
    if (oc == OPCODE_case) {
      for (ExprOrOpArgNode p : g) if (lzTargetExpr(((OpApplNode) p).getArgs()[1], syms, depth + 1)) return true;
    }
    return false;
  }

  void lzOrderScan(SemanticNode n, Set<SymbolNode> syms, Env env, Map<OpDefNode, ExprNode> ldefs, Set<OpDefNode> seen, boolean[] st, int depth) {
    if (n == null || depth > 14 || st[1]) return;
    if (n instanceof LabelNode l) { lzOrderScan(l.getBody(), syms, env, ldefs, seen, st, depth + 1); return; }
    if (n instanceof SubstInNode s) { lzOrderScan(s.getBody(), syms, env, ldefs, seen, st, depth + 1); return; }
    if (n instanceof LetInNode l) {
      Set<SymbolNode> sy = new HashSet<>(syms);
      Env le = env;
      Map<OpDefNode, ExprNode> ld2 = new HashMap<>(ldefs);
      for (OpDefNode ld : l.getLets()) {
        if (ld.getBody() != null) {
          if (ld.getArity() == 0) {
            ld2.put(ld, ld.getBody());
            if (lzTargetExpr(ld.getBody(), sy, 0)) sy.add(ld);
          } else {
            le = le.with(ld, new BLetFn(ld, le));
          }
        }
      }
      lzOrderScan(l.getBody(), sy, le, ld2, seen, st, depth + 1);
      return;
    }
    if (!(n instanceof OpApplNode a)) return;
    SymbolNode op = a.getOperator();
    ExprOrOpArgNode[] g = a.getArgs();
    if (g.length == 0 && op instanceof OpDefNode od && ldefs.containsKey(od) && seen.add(od)) {
      lzOrderScan(ldefs.get(od), syms, env, ldefs, seen, st, depth + 1);
      seen.remove(od);
      return;
    }
    if (op instanceof OpDefNode od) {
      int oc = BuiltInOPs.getOpCode(od.getName());
      if (oc == OPCODE_fa) {
        lzOrderScan(g[0], syms, env, ldefs, seen, st, depth + 1);
        if (lzTargetExpr(g[0], syms, 0)) st[0] = true;
        for (int i = 1; i < g.length; i++) lzOrderScan(g[i], syms, env, ldefs, seen, st, depth + 1);
        return;
      }
      if (oc == OPCODE_domain) {
        lzOrderScan(g[0], syms, env, ldefs, seen, st, depth + 1);
        if (st[0] && lzTargetExpr(g[0], syms, 0)) st[1] = true;
        return;
      }
      if (oc == OPCODE_ite) {
        lzOrderScan(g[0], syms, env, ldefs, seen, st, depth + 1);
        boolean s0 = st[0];
        lzOrderScan(g[1], syms, env, ldefs, seen, st, depth + 1);
        boolean s1 = st[0];
        st[0] = s0;
        lzOrderScan(g[2], syms, env, ldefs, seen, st, depth + 1);
        st[0] = s1 || st[0];
        return;
      }
      if (oc == OPCODE_case) {
        boolean any = false;
        for (ExprOrOpArgNode p : g) {
          ExprOrOpArgNode[] pa = ((OpApplNode) p).getArgs();
          if (pa[0] != null) lzOrderScan(pa[0], syms, env, ldefs, seen, st, depth + 1);
          boolean cs = st[0];
          lzOrderScan(pa[1], syms, env, ldefs, seen, st, depth + 1);
          any |= st[0];
          st[0] = cs;
        }
        st[0] = any || st[0];
        return;
      }
      if (oc == OPCODE_fc || oc == OPCODE_nrfs || oc == OPCODE_be || oc == OPCODE_bf || oc == OPCODE_bc || oc == OPCODE_sso || oc == OPCODE_soa) {
        ExprNode[] bs = a.getBdedQuantBounds();
        if (bs != null) for (ExprNode b : bs) lzOrderScan(b, syms, env, ldefs, seen, st, depth + 1);
        for (int pass = 0; pass < 2 && !st[1]; pass++)
          for (ExprOrOpArgNode b : g) if (b != null) lzOrderScan(b, syms, env, ldefs, seen, st, depth + 1);
        return;
      }
      if (oc == 0 && !isStd(od) && g.length > 0) {
        OpDefNode dd = null;
        Env denv = new Env(null);
        if (env != null && env.get(od) instanceof BLetFn lf) { dd = lf.def(); denv = lf.env(); }
        else if ((env == null || env.get(od) == null) && od.getKind() == UserDefinedOpKind) {
          Object lk = tool.lookup(od, Context.Empty, false);
          dd = lk instanceof OpDefNode ood ? ood : od;
        }
        if (dd != null && !dd.getInRecursive() && dd.getBody() != null && dd.getParams().length == g.length && seen.add(dd)) {
          Set<SymbolNode> ps = new HashSet<>();
          for (int i = 0; i < g.length; i++) {
            if (dd.getParams()[i].getArity() == 0 && lzTargetExpr(g[i], syms, 0)) ps.add(dd.getParams()[i]);
            else lzOrderScan(g[i], syms, env, ldefs, seen, st, depth + 1);
          }
          if (!ps.isEmpty()) lzOrderScan(dd.getBody(), ps, denv, Map.of(), seen, st, depth + 1);
          seen.remove(dd);
          return;
        }
      }
    }
    for (ExprOrOpArgNode b : g) if (b != null) lzOrderScan(b, syms, env, ldefs, seen, st, depth + 1);
    ExprNode[] bs = a.getBdedQuantBounds();
    if (bs != null) for (ExprNode b : bs) lzOrderScan(b, syms, env, ldefs, seen, st, depth + 1);
  }

  boolean hasAppBeforeDom(SemanticNode n, Set<SymbolNode> syms, Env env) {
    boolean[] st = new boolean[2];
    lzOrderScan(n, syms, env, Map.of(), new HashSet<>(), st, 0);
    return st[1];
  }

  boolean needsLazyDom(LetInNode l, int idx, OpDefNode d, Ctx c) {
    if (d.getArity() != 0 || d.getBody() == null || d.getInRecursive() || rfsBody(d) != null) return false;
    if (c.primed || c.en != null || levelOfNode(d.getBody()) > (c.init ? 0 : 1)) return false;
    if (lzRes(d.getBody(), c.env, 0, true) == null) return false;
    Set<SymbolNode> sy = new HashSet<>();
    sy.add(d);
    Env le = c.env;
    Map<OpDefNode, ExprNode> ldefs = new HashMap<>();
    OpDefNode[] lets = l.getLets();
    for (int j = idx + 1; j < lets.length; j++) {
      OpDefNode ld = lets[j];
      if (ld.getBody() != null) {
        if (ld.getArity() == 0) {
          ldefs.put(ld, ld.getBody());
          if (lzTargetExpr(ld.getBody(), sy, 0)) sy.add(ld);
        } else {
          le = le.with(ld, new BLetFn(ld, le));
        }
      }
    }
    boolean[] st = new boolean[2];
    lzOrderScan(l.getBody(), sy, le, ldefs, new HashSet<>(), st, 0);
    return st[1];
  }

  boolean hasDomLetIn(SemanticNode n, Set<OpDefNode> seen, int depth) {
    if (n == null || depth > 10) return false;
    if (n instanceof LabelNode l) return hasDomLetIn(l.getBody(), seen, depth + 1);
    if (n instanceof SubstInNode s) return hasDomLetIn(s.getBody(), seen, depth + 1);
    if (n instanceof LetInNode l) {
      OpDefNode[] lets = l.getLets();
      Ctx bc = new Ctx(new Env(null), false, false, null, List.of());
      for (int li = 0; li < lets.length; li++) {
        OpDefNode d = lets[li];
        if (needsLazyDom(l, li, d, bc)) return true;
        if (d.getBody() != null && hasDomLetIn(d.getBody(), seen, depth + 1)) return true;
      }
      return hasDomLetIn(l.getBody(), seen, depth + 1);
    }
    if (!(n instanceof OpApplNode a)) return false;
    if (a.getOperator() instanceof OpDefNode od && BuiltInOPs.getOpCode(od.getName()) == 0 && !isStd(od) && od.getKind() == UserDefinedOpKind) {
      Object lk = tool.lookup(od, Context.Empty, false);
      OpDefNode dd = lk instanceof OpDefNode ood ? ood : od;
      if (dd != null && !dd.getInRecursive() && dd.getBody() != null && seen.add(dd) && hasDomLetIn(dd.getBody(), seen, depth + 1)) return true;
    }
    for (ExprOrOpArgNode g : a.getArgs()) if (g != null && hasDomLetIn(g, seen, depth + 1)) return true;
    ExprNode[] bs = a.getBdedQuantBounds();
    if (bs != null) for (ExprNode b : bs) if (hasDomLetIn(b, seen, depth + 1)) return true;
    return false;
  }

  boolean needsLazyDomInline(OpDefNode d, ExprOrOpArgNode[] g, Ctx x) {
    if (d.getInRecursive() || inlining >= 12 || d.getBody() == null) return false;
    FormalParamNode[] ps = d.getParams();
    if (ps.length != g.length) return false;
    if ((x.init || x.primed || x.en != null) && hasDomLetIn(d.getBody(), new HashSet<>(List.of(d)), 0)) return true;
    for (int i = 0; i < g.length; i++) {
      if (ps[i].getArity() != 0 || g[i] == null) continue;
      if (hasLzDomOrBranch(g[i], x.env, 0)) return true;
      if (!x.primed && x.en == null && levelOfNode(g[i]) <= (x.init ? 0 : 1)
          && lzRes(g[i], x.env, 0, true) != null && hasAppBeforeDom(d.getBody(), Set.of(ps[i]), new Env(null)))
        return true;
    }
    return false;
  }

  boolean appliedUse(SemanticNode n, OpDefNode d) {
    if (n instanceof LetInNode l) {
      for (OpDefNode ld : l.getLets()) if (ld.getBody() != null && appliedUse(ld.getBody(), d)) return true;
      return appliedUse(l.getBody(), d);
    }
    if (!(n instanceof OpApplNode a)) return false;
    ExprOrOpArgNode[] g = a.getArgs();
    if (a.getOperator() instanceof OpDefNode od && BuiltInOPs.getOpCode(od.getName()) == OPCODE_fa && g[0] instanceof OpApplNode f && f.getOperator() == d && f.getArgs().length == 0) return true;
    for (ExprOrOpArgNode b : g) if (b != null && appliedUse(b, d)) return true;
    ExprNode[] bs = a.getBdedQuantBounds();
    if (bs != null) for (ExprNode b : bs) if (appliedUse(b, d)) return true;
    return false;
  }

  String lzDomExpr(OpApplNode fc, Ctx x) {
    FormalParamNode[][] ps = fc.getBdedQuantSymbolLists();
    ExprNode[] bs = fc.getBdedQuantBounds();
    boolean[] tup = fc.isBdedQuantATuple();
    int total = 0;
    for (int i = 0; i < ps.length; i++) total += tup[i] ? 1 : ps[i].length;
    if (total == 1) return ev(bs[0], x);
    String a = nm("_ld");
    StringBuilder b = new StringBuilder("({ V " + a + "[" + total + "]; ");
    int ci = 0;
    for (int i = 0; i < ps.length; i++) {
      int reps = tup[i] ? 1 : ps[i].length;
      if (reps == 1) {
        b.append(a).append("[").append(ci++).append("] = ").append(ev(bs[i], x)).append("; ");
      } else {
        String dv = nm("_ldb");
        b.append("V ").append(dv).append(" = ").append(ev(bs[i], x)).append("; ");
        for (int k = 0; k < reps; k++) b.append(a).append("[").append(ci++).append("] = ").append(dv).append("; ");
      }
    }
    return b.append("set_prod(").append(a).append(", ").append(total).append("); })").toString();
  }

  String lzBody(LzF f, String arg, String domVar, Ctx x) {
    FormalParamNode[][] ps = f.fc().getBdedQuantSymbolLists();
    boolean[] tup = f.fc().isBdedQuantATuple();
    if (ps.length == 1 && !tup[0] && ps[0].length == 1) {
      Ctx c = x.env(f.env()).bindVal(ps[0][0], arg);
      return ev(f.fc().getArgs()[0], c);
    }
    StringBuilder o = new StringBuilder("({ ");
    Ctx[] cx = { x.env(f.env()).live(arg) };
    if (ps.length == 1 && tup[0]) {
      bindTuplePattern(o, ps[0], arg, cx);
    } else {
      int ncomp = 0;
      for (int i = 0; i < ps.length; i++) ncomp += tup[i] ? 1 : ps[i].length;
      o.append("if (VK(").append(arg).append(") != K_FCN || !VSEQ(").append(arg).append(") || VN(").append(arg).append(") != ").append(ncomp).append(") tl_lzfail(").append(domVar).append(", ").append(arg).append("); ");
      int ci = 0;
      for (int i = 0; i < ps.length; i++) {
        if (tup[i]) {
          String cv = nm("_lc");
          o.append("V ").append(cv).append(" = VD(").append(arg).append(")[").append(ncomp + ci++).append("]; ");
          bindTuplePattern(o, ps[i], cv, cx);
        } else {
          for (FormalParamNode fp : ps[i]) {
            String cv = nm("_lc");
            o.append("V ").append(cv).append(" = VD(").append(arg).append(")[").append(ncomp + ci++).append("]; ");
            cx[0] = cx[0].bindVal(fp, cv);
          }
        }
      }
    }
    o.append(ev(f.fc().getArgs()[0], cx[0])).append("; })");
    return o.toString();
  }

  void emitLzExc(LzF f, String d, Ctx x, StringBuilder o, List<String[]> ks, boolean setLets) {
    if (setLets) for (LzLet ll : f.lets()) if (ll.excIdx() == 0) o.append("if (").append(ll.dom()).append(" == VNONE) ").append(ll.dom()).append(" = ").append(d).append("; ");
    for (int ei = 0; ei < f.exc().size(); ei++) {
      Object[] ex = f.exc().get(ei);
      OpApplNode en = (OpApplNode) ex[0];
      Ctx ec = x.env((Env) ex[1]);
      ExprOrOpArgNode[] g = en.getArgs();
      for (int i = 1; i < g.length; i++) {
        ExprOrOpArgNode[] pa = ((OpApplNode) g[i]).getArgs();
        String k = nm("_lk"), v = nm("_lv"), at = nm("_lat");
        o.append("V ").append(k).append(" = ").append(ev(((OpApplNode) pa[0]).getArgs()[0], ec)).append(", ").append(v).append(" = VNONE, ").append(at).append(" = ");
        for (int j = ks.size() - 1; j >= 0; j--) o.append(ks.get(j)[1]).append(" != VNONE && veq(").append(ks.get(j)[0]).append(", ").append(k).append(") ? ").append(ks.get(j)[1]).append(" : ");
        o.append("set_mem(").append(d).append(", ").append(k).append(") ? ").append(lzBody(f, k, d, x)).append(" : VNONE; ");
        o.append("if (").append(at).append(" != VNONE) ").append(v).append(" = ").append(ev(pa[1], ec.at(at))).append("; ");
        ks.add(new String[] {k, v});
      }
      if (setLets) for (LzLet ll : f.lets()) if (ll.excIdx() == ei + 1) o.append("if (").append(ll.dom()).append(" == VNONE) ").append(ll.dom()).append(" = ").append(d).append("; ");
    }
  }

  String lazyDomain(LzF lf, ExprOrOpArgNode arg, Ctx x) {
    int ne = lf.exc().size();
    List<LzLet> top = new ArrayList<>(), inner = new ArrayList<>();
    for (LzLet ll : lf.lets()) {
      if (ll.excIdx() == ne) top.add(ll);
      else inner.add(ll);
    }
    if (inner.isEmpty() && top.size() == 1) {
      String dm = top.get(0).dom();
      return "(" + dm + " != VNONE ? " + dm + " : fcn_domain(" + ev(arg, x) + "))";
    }
    String dr = nm("_dr");
    StringBuilder o = new StringBuilder("({ V " + dr + " = VNONE; ");
    for (int i = top.size() - 1; i >= 0; i--) {
      String dm = top.get(i).dom();
      o.append("if (").append(dr).append(" == VNONE && ").append(dm).append(" != VNONE) ").append(dr).append(" = ").append(dm).append("; ");
    }
    if (!top.isEmpty()) {
      o.append("if (").append(dr).append(" != VNONE) { ");
      for (LzLet ll : top) o.append("if (").append(ll.dom()).append(" == VNONE) ").append(ll.dom()).append(" = ").append(dr).append("; ");
      o.append("} ");
    }
    if (!inner.isEmpty()) {
      String d = nm("_ld");
      o.append("if (").append(dr).append(" == VNONE) { V ").append(d).append(" = VNONE; ");
      for (int i = inner.size() - 1; i >= 0; i--) {
        String dm = inner.get(i).dom();
        o.append("if (").append(d).append(" == VNONE && ").append(dm).append(" != VNONE) ").append(d).append(" = ").append(dm).append("; ");
      }
      o.append("if (").append(d).append(" != VNONE) { ");
      emitLzExc(lf, d, x, o, new ArrayList<>(), true);
      o.append(dr).append(" = ").append(d).append("; } } ");
    }
    o.append("if (").append(dr).append(" == VNONE) ").append(dr).append(" = fcn_domain(").append(ev(arg, x)).append("); ").append(dr).append("; })");
    return o.toString();
  }

  String domOf(ExprOrOpArgNode e, Ctx x) {
    if (!x.primed && x.en == null) {
      LzF lf = lzRes(e, x.env, 0);
      if (lf != null && !lf.lets().isEmpty()) return lazyDomain(lf, e, x);
      String lb = lazyDomBranch(e, x, 0);
      if (lb != null) return lb;
    }
    return "fcn_domain(" + ev(e, x) + ")";
  }

  String lazyDomBranch(ExprOrOpArgNode e, Ctx x, int depth) {
    if (e == null || depth > 8 || x.primed || x.en != null || !envHasDom(x.env)) return null;
    if (e instanceof LabelNode l) return lazyDomBranch(unlabel(l), x, depth + 1);
    if (!(e instanceof OpApplNode a)) return null;
    SymbolNode op = a.getOperator();
    ExprOrOpArgNode[] g = a.getArgs();
    if (g.length == 0 && x.env.get(op) instanceof BExpr be)
      return lazyDomBranch(be.e(), x.withSubst(be.env(), be.subst()), depth + 1);
    if (g.length == 0 && op instanceof OpDefNode od && x.env.get(od) instanceof BLet bl && bl.dom() == null && bl.env() != null) {
      Ctx lx = new Ctx(bl.env(), x.primed, x.init, null, x.live, -1L, 0L, x.scope, false, Map.of(), Map.of(), bl.subst(), x.en);
      String sub = lazyDomBranch(od.getBody(), lx, depth + 1);
      if (sub == null) return null;
      return bl.memo() != null ? "(" + bl.memo() + " != VNONE ? fcn_domain(" + bl.memo() + ") : " + sub + ")" : sub;
    }
    if (!(op instanceof OpDefNode od)) return null;
    int oc = BuiltInOPs.getOpCode(od.getName());
    if (oc == OPCODE_nop) return lazyDomBranch(g[0], x, depth + 1);
    if (oc == OPCODE_ite && (hasLzDomOrBranch(g[1], x.env, 0) || hasLzDomOrBranch(g[2], x.env, 0)))
      return "(" + bc(g[0], x, NB_IF + "\n" + a.getLocation()) + " ? " + domOf(g[1], x) + " : " + domOf(g[2], x) + ")";
    if (oc == OPCODE_case) {
      boolean any = false;
      for (ExprOrOpArgNode p : g) if (hasLzDomOrBranch(((OpApplNode) p).getArgs()[1], x.env, 0)) { any = true; break; }
      if (!any) return null;
      StringBuilder b = new StringBuilder();
      String other = null;
      int open = 0;
      for (ExprOrOpArgNode p : g) {
        ExprOrOpArgNode[] pa = ((OpApplNode) p).getArgs();
        if (pa[0] == null) { other = domOf(pa[1], x); continue; }
        b.append("(").append(bc(pa[0], x, NB_CASE + pa[0].getLocation())).append(" ? ").append(domOf(pa[1], x)).append(" : ");
        open++;
      }
      b.append(other != null ? other : "({ tl_fail(75, \"Attempted to evaluate a CASE with no conditions true.\\n" + a.getLocation() + "\"); VNONE; })");
      for (int i = 0; i < open; i++) b.append(")");
      return b.toString();
    }
    return null;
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

  String bindTuplePattern(StringBuilder o, FormalParamNode[] t, String e, Ctx[] cx) {
    o.append("if (VK(").append(e).append(") != K_FCN || !VSEQ(").append(e).append(") || VN(").append(e).append(") != ").append(t.length).append(") tl_fail(75, tl_msgs[TL_MSG_ARG_MISMATCH]); ");
    Ctx c = cx[0].live(e);
    for (int k = 0; k < t.length; k++) {
      String tv = nm("_t");
      o.append("V ").append(tv).append(" = VD(").append(e).append(")[").append(t.length + k).append("]; ");
      c = c.bindVal(t[k], tv);
    }
    cx[0] = c;
    return "";
  }

  String lazyApply(ExprOrOpArgNode fe, ExprOrOpArgNode ae, Ctx x) {
    BFcnLambda bfl = resolveBind(fe, x.env, BFcnLambda.class, 0);
    if (bfl != null) {
      FcnLambdaValue flv = bfl.flv();
      if (flv.excepts != null && flv.excepts.length > 0) throw refuse("lazy infinite FcnLambdaValue with EXCEPT", fe);
      FcnParams params = flv.params;
      String d = nm("_ld"), a = nm("_la");
      StringBuilder o = new StringBuilder("({ V " + d + " = " + fcnParamsDom(params, fe) + "; V " + a + " = " + ev(ae, x) + "; if (!set_mem(" + d + ", " + a + ")) tl_lzfail(" + d + ", " + a + "); ");
      Ctx[] cx = { x.withSubst(bfl.env(), bfl.subst()).live(a) };
      if (params.formals.length == 1 && !params.isTuples[0] && params.formals[0].length == 1) {
        cx[0] = cx[0].bindVal(params.formals[0][0], a);
      } else if (params.formals.length == 1 && params.isTuples[0]) {
        bindTuplePattern(o, params.formals[0], a, cx);
      } else {
        int ncomp = 0;
        for (int i = 0; i < params.formals.length; i++) ncomp += params.isTuples[i] ? 1 : params.formals[i].length;
        o.append("if (VK(").append(a).append(") != K_FCN || !VSEQ(").append(a).append(") || VN(").append(a).append(") != ").append(ncomp).append(") tl_lzfail(").append(d).append(", ").append(a).append("); ");
        int ci = 0;
        for (int i = 0; i < params.formals.length; i++) {
          if (params.isTuples[i]) {
            String cv = nm("_lc");
            o.append("V ").append(cv).append(" = VD(").append(a).append(")[").append(ncomp + ci++).append("]; ");
            bindTuplePattern(o, params.formals[i], cv, cx);
          } else {
            for (FormalParamNode fp : params.formals[i]) {
              String cv = nm("_lc");
              o.append("V ").append(cv).append(" = VD(").append(a).append(")[").append(ncomp + ci++).append("]; ");
              cx[0] = cx[0].bindVal(fp, cv);
            }
          }
        }
      }
      o.append(ev(flv.body, cx[0])).append("; })");
      return o.toString();
    }
    LzF f = lzRes(fe, x.env, 0);
    if (f == null) return null;
    boolean track = !x.primed && x.en == null && !f.lets().isEmpty();
    String d = nm("_ld"), a = nm("_la");
    String domInit = lzDomExpr(f.fc(), x.env(f.env()));
    if (track) {
      String firstDom = f.lets().get(0).dom();
      domInit = "(" + firstDom + " != VNONE ? " + firstDom + " : " + domInit + ")";
    }
    StringBuilder o = new StringBuilder("({ V " + d + " = " + domInit + "; ");
    List<String[]> ks = new ArrayList<>();
    emitLzExc(f, d, x, o, ks, track);
    o.append("V ").append(a).append(" = ").append(ev(ae, x)).append("; ");
    for (int j = ks.size() - 1; j >= 0; j--) o.append(ks.get(j)[1]).append(" != VNONE && veq(").append(ks.get(j)[0]).append(", ").append(a).append(") ? ").append(ks.get(j)[1]).append(" : ");
    o.append("(set_mem(").append(d).append(", ").append(a).append(") ? 0 : (tl_lzfail(").append(d).append(", ").append(a).append("), 0), ").append(lzBody(f, a, d, x)).append("); })");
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
    return (frRepr(a, x.env, 0) ? "veq_fr(" : "veq(") + ev(a, x) + ", " + ev(b, x) + ")";
  }

  String memIn(ExprOrOpArgNode e, ExprOrOpArgNode s, Ctx x) {
    BSetPred bsp = resolveBind(s, x.env, BSetPred.class, 0);
    if (bsp != null) {
      SetPredValue spv = bsp.spv();
      String se = nm("_se"), sd = nm("_sd"), ok = nm("_ok");
      StringBuilder o = new StringBuilder("({ V " + se + " = " + ev(e, x) + "; V " + sd + " = " + constValOf(spv.inVal, s) + "; int " + ok + " = set_mem(" + sd + ", " + se + "); if (" + ok + ") { ");
      Ctx[] cx = { x.withSubst(bsp.env(), bsp.subst()).live(se) };
      if (spv.vars instanceof FormalParamNode fp) cx[0] = cx[0].bindVal(fp, se);
      else if (spv.vars instanceof FormalParamNode[] fps) bindTuplePattern(o, fps, se, cx);
      else throw refuse("SetPredValue bound variable kind", s);
      o.append(ok).append(" = ").append(bc(spv.pred, cx[0], NB_SSO)).append("; } ").append(ok).append("; })");
      return o.toString();
    }
    if (s instanceof OpApplNode sa && sa.getOperator() instanceof OpDefNode sd && BuiltInOPs.getOpCode(sd.getName()) == OPCODE_sso) {
      FormalParamNode[][] ps = sa.getBdedQuantSymbolLists();
      ExprNode[] bs = sa.getBdedQuantBounds();
      boolean[] tup = sa.isBdedQuantATuple();
      if (ps.length == 1 && (tup[0] || ps[0].length == 1)) {
        String se = nm("_se"), sdm = nm("_sd"), ok = nm("_ok");
        StringBuilder o = new StringBuilder("({ V " + se + " = " + ev(e, x) + "; V " + sdm + " = " + ev(bs[0], x.live(se)) + "; int " + ok + " = set_mem(" + sdm + ", " + se + "); if (" + ok + ") { ");
        Ctx[] cx = { x.live(se) };
        if (tup[0]) bindTuplePattern(o, ps[0], se, cx);
        else cx[0] = cx[0].bindVal(ps[0][0], se);
        o.append(ok).append(" = ").append(bc(sa.getArgs()[0], cx[0], NB_SSO)).append("; } ").append(ok).append("; })");
        return o.toString();
      }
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
    List<String> atoms = NOFAST || x.subst != null ? null : smallAtomElems(s, x.env, 0);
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
    if (NOFAST || x.subst != null || inlining >= 4 || !(e instanceof OpApplNode a)) return null;
    SymbolNode op = a.getOperator();
    if (!(op instanceof OpDefNode d)) return null;
    int oc = BuiltInOPs.getOpCode(d.getName());
    if (oc == OPCODE_nop) return unwrapFilter(a.getArgs()[0], x);
    if (oc == OPCODE_sso) {
      FormalParamNode[][] ps = a.getBdedQuantSymbolLists();
      ExprNode[] bs = a.getBdedQuantBounds();
      boolean[] tup = a.isBdedQuantATuple();
      if (ps.length == 1 && !tup[0] && ps[0].length == 1)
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
    for (FormalParamNode p : ps) if (p.getArity() > 0) return null;
    boolean[] st = strictParams(dd);
    for (int i = 0; i < ps.length; i++) {
      if (smallAtomElems(g[i], x.env, 0) != null) continue;
      Loc l = loc(g[i], x);
      if (l != null && l.lay.kind != LLEAF) continue;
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
      if (l != null && l.lay.kind != LLEAF) { en.m.put(ps[i], new BLoc(l)); continue; }
      String c = nm("_fa");
      pre.append("V ").append(c).append(" = ").append(ev(g[i], x)).append("; ");
      TX tg = tv(g[i], x);
      en.m.put(ps[i], new BVal(c, tg != null && tg.t.k != TS ? tg.t : null));
      lv.add(c);
    }
    Ctx bc = new Ctx(en, x.primed, x.init, null, lv, x.mayAssign, x.mustAssign, x.scope, x.s0Known);
    return new FilterSpec(pre.toString(), sps[0][0], sbs[0], ba.getArgs()[0], bc);
  }

  String filterEmptyBo(ExprOrOpArgNode a, ExprOrOpArgNode b, Ctx x, boolean isEq) {
    FilterSpec fs = isEmptySetExpr(b) ? unwrapFilter(a, x) : isEmptySetExpr(a) ? unwrapFilter(b, x) : null;
    if (fs == null) return null;
    String r = nm("_q");
    StringBuilder o = new StringBuilder("({ " + fs.prelude() + "int " + r + " = " + (isEq ? "1" : "0") + "; ");
    filterLoop(o, fs, c -> "if (" + bc(fs.pred(), c, NB_SSO) + ") " + r + " = " + (isEq ? "0" : "1") + "; ");
    return o.append(r).append("; })").toString();
  }

  String filterCardIv(ExprOrOpArgNode e, Ctx x) {
    FilterSpec fs = unwrapFilter(e, x);
    if (fs == null) return null;
    String c = nm("_fc");
    StringBuilder o = new StringBuilder("({ " + fs.prelude() + "int64_t " + c + " = 0; ");
    filterLoop(o, fs, cx -> "if (" + bc(fs.pred(), cx, NB_SSO) + ") " + c + "++; ");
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
      boundCtx = 1;
      loops(o, fps, fbs, ftup, 0, 0, cx, null, () -> body.get(cx[0]));
    } finally {
      inlining--;
    }
  }

  boolean filterScan(StringBuilder o, FilterSpec fs) {
    if (!pure(fs.bound(), new HashSet<>(), SIDE_EFFECTS) || !pure(fs.pred(), new HashSet<>(), SIDE_EFFECTS)) return false;
    filterLoop(o, fs, c -> "(void)(" + bc(fs.pred(), c, NB_SSO) + "); ");
    return true;
  }

  int boundCtx;

  void tlcLoops(StringBuilder o, FormalParamNode[][] ps, ExprNode[] bs, boolean[] tup, Ctx[] cx, String[] slots, Body body) {
    int n = 0;
    for (int i = 0; i < ps.length; i++) n += tup[i] ? 1 : ps[i].length;
    if (n <= 1) { loops(o, ps, bs, tup, 0, 0, cx, slots, body); return; }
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
    loops(o, rp, rb, rt, 0, 0, cx, slots, body);
  }

  void loops(StringBuilder o, FormalParamNode[][] ps, ExprNode[] bs, boolean[] tup, int gi, int pi, Ctx[] cx, String[] slots, Body body) {
    int bctx = boundCtx;
    boundCtx = 0;
    if (gi == ps.length) { o.append(body.get()); return; }
    if (pi == (tup[gi] ? 1 : ps[gi].length)) { loops(o, ps, bs, tup, gi + 1, 0, cx, slots, body); return; }
    if (slots == null && !tup[gi] && ps[gi].length == 1) {
      FilterSpec fs = unwrapFilter(bs[gi], cx[0]);
      StringBuilder sc = new StringBuilder();
      if (fs != null && filterScan(sc, fs)) {
        Ctx saved = cx[0];
        o.append("{ ").append(fs.prelude()).append(sc);
        filterLoop(o, fs, fc -> {
          StringBuilder t = new StringBuilder("if (" + bc(fs.pred(), fc, NB_SSO) + ") { ");
          cx[0] = saved.env(saved.env.with(ps[gi][0], fc.env.get(fs.param()))).merge(fc);
          loops(t, ps, bs, tup, gi + 1, 0, cx, null, body);
          cx[0] = saved;
          return t.append("} ").toString();
        });
        o.append("} ");
        return;
      }
    }
    String s = nm("_s"), i = nm("_i"), e = nm("_x");
    ExprOrOpArgNode da = domArg(bs[gi], cx[0]);
    String dv = null;
    Univ lu = null, tu = null;
    if (da != null) {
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
    } else if ((lu = exactConstUniv(bs[gi])) != null) {
      o.append("{ for (uint32_t ").append(i).append(" = 0; ").append(i).append(" < ").append(lu.n).append("u; ").append(i).append("++) { V ").append(e).append(" = U").append(lu.id).append("v[").append(i).append("]; ");
    } else {
      TX tsb = hasAnyTyped() ? tv(bs[gi], cx[0]) : null;
      Univ tsu = tsb != null && tsb.t.k == TS ? (tsb.t.fixed != null ? tsb.t.fixed : tsb.t.el) : null;
      String tsm = tsu != null && tsu.n > 0 && tsu.n <= 64 ? tsb.r.apply(tsu) : null;
      if (tsm != null) {
        tu = tsu;
        String tm = nm("_tm");
        o.append("{ for (uint64_t ").append(tm).append(" = ").append(tsm).append("; ").append(tm).append("; ").append(tm).append(" &= ").append(tm).append(" - 1) { uint32_t ").append(i).append(" = (uint32_t)__builtin_ctzll(").append(tm).append("); V ").append(e).append(" = U").append(tu.id).append("v[").append(i).append("]; ");
      } else {
        String bound = ev(bs[gi], cx[0]);
        o.append("{ V ").append(s).append(" = set_bound(").append(bound).append(", ").append(bctx).append("); for (uint32_t ").append(i).append(" = 0; ")
         .append(i).append(" < VN(").append(s).append("); ").append(i).append("++) { V ").append(e).append(" = VD(").append(s).append(")[").append(i).append("]; ");
      }
    }
    Ctx saved = cx[0];
    if (tup[gi]) {
      FormalParamNode[] t = ps[gi];
      o.append("if (VK(").append(e).append(") != K_FCN || !VSEQ(").append(e).append(") || VN(").append(e).append(") != ").append(t.length).append(") tl_fail(75, tl_msgs[TL_MSG_ARG_MISMATCH]); ");
      Ctx c = cx[0].live(e);
      for (int k = 0; k < t.length; k++) {
        String tv = nm("_t");
        o.append("V ").append(tv).append(" = VD(").append(e).append(")[").append(t.length + k).append("]; ");
        c = c.bindVal(t[k], tv);
      }
      cx[0] = c;
    } else if (dv != null) {
      cx[0] = saved.env(saved.env.with(ps[gi][pi], new BVal(e, elemTy(bs[gi], saved), da, saved.env, saved.primed, dv))).live(e, dv);
    } else if (lu != null) {
      Ty et = lu.comps != null || lu.vals != null ? null : lu.ints ? tInt(lu.lo, lu.lo + lu.n - 1) : new Ty(TE, 0, 0, lu, null);
      cx[0] = saved.env(saved.env.with(ps[gi][pi], new BVal(e, et, null, null, false, null,
          !saved.init ? bs[gi] : null, saved.env, saved.primed, "U" + lu.id + "s", !saved.init ? i : null, saved.scope,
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

  final Map<OpDefNode, Boolean> stdDefs = new HashMap<>();

  Set<String> cfgValued;

  Set<String> cfgValued() {
    if (cfgValued != null) return cfgValued;
    cfgValued = new HashSet<>();
    Vect<?> cs = tool.getModelConfig().getConstants();
    if (cs != null) for (int i = 0; i < cs.size(); i++) if (cs.elementAt(i) instanceof Vect<?> l && l.size() == 2) cfgValued.add(String.valueOf(l.elementAt(0)));
    for (Map.Entry<?, ?> me : ((Map<?, ?>) tool.getModelConfig().getModConstants()).entrySet())
      if (me.getValue() instanceof Vect<?> v) for (int i = 0; i < v.size(); i++) if (v.elementAt(i) instanceof Vect<?> l && l.size() == 2) cfgValued.add(me.getKey() + "!" + l.elementAt(0));
    return cfgValued;
  }

  boolean isCfgValued(OpDefNode d) {
    Set<String> cv = cfgValued();
    for (OpDefNode cur = d; cur != null; ) {
      if (cv.contains(cur.getName().toString())) return true;
      if (cur.getOriginallyDefinedInModuleNode() != null && cv.contains(cur.getOriginallyDefinedInModuleNode().getName() + "!" + cur.getName())) return true;
      OpDefNode nxt = cur.getSource();
      if (nxt == cur) break;
      cur = nxt;
    }
    return false;
  }

  Map<String, OpDefNode> rootOpByName;

  OpDefNode rootOp(String name) {
    if (rootOpByName == null) {
      rootOpByName = new HashMap<>();
      for (OpDefNode od : tool.getSpecProcessor().getRootModule().getOpDefs()) rootOpByName.put(od.getName().toString(), od);
    }
    return rootOpByName.get(name);
  }

  OpDefNode cfgOverrideOp(SymbolNode sym) {
    Map<?, ?> ov = tool.getModelConfig().getOverrides();
    String tgt = ov != null ? (String) ov.get(sym.getName().toString()) : null;
    if (tgt == null && sym instanceof OpDefNode od) {
      Map<?, ?> mov = tool.getModelConfig().getModOverrides();
      if (mov != null) {
        for (OpDefNode cur = od; cur != null; ) {
          if (cur.getOriginallyDefinedInModuleNode() != null && mov.get(cur.getOriginallyDefinedInModuleNode().getName().toString()) instanceof Map<?, ?> mm) {
            Object t = mm.get(cur.getName().toString());
            if (t instanceof String s) { tgt = s; break; }
          }
          OpDefNode nxt = cur.getSource();
          if (nxt == cur) break;
          cur = nxt;
        }
      }
    }
    return tgt == null ? null : rootOp(tgt);
  }

  boolean isStd(OpDefNode d) {
    return stdDefs.computeIfAbsent(d, k -> {
      ModuleNode m = k.getOriginallyDefinedInModuleNode();
      if (m == null || !STD.contains(m.getName().toString())) return false;
      if (tool.lookup(k, Context.Empty, false) instanceof OpDefNode o && o != k) return false;
      return cfgOverrideOp(k) == null;
    });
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
      if (lb instanceof BLet l && g.length == 0) return useBind(l, x, n);
      if (lb instanceof BExpr l && g.length == 0) return useBind(l, x, n);
      if (lb instanceof BLetFn lf) return inlineCall(lf.def(), lf.env(), lf.subst(), g, x, n);
      if (lb instanceof BSubstOpDef bsd) return applySubstOpDef(bsd, g, x, n);
      if (lb instanceof BLetRec lr) {
        List<String> pre = new ArrayList<>(List.of(x.primed ? "s1" : "s0", x.primed ? "NULL" : "s1"));
        for (String v : lr.live()) pre.add(v.endsWith("->memo") ? v.substring(0, v.length() - 6) : v);
        return recCall(lr.fn(), pre, g, x);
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
    if (g.length == 0 && o instanceof tlc2.value.impl.Value && isCfgValued(d)) return constOf(d, n);
    return evApplDef(d, g, x, n);
  }

  String evStdOrDef(OpDefNode od, ExprOrOpArgNode[] g, Ctx x, OpApplNode n) {
    int oc = BuiltInOPs.getOpCode(od.getName());
    if (oc != 0) return builtinArgs(oc, g, n, x);
    if (isStd(od)) return std(od, g, x, n);
    return evApplDef(od, g, x, n);
  }

  final Map<String, String> substOpFns = new HashMap<>();

  static boolean isEnvEmpty(Env e) {
    for (; e != null; e = e.up) if (!e.m.isEmpty()) return false;
    return true;
  }

  static ExprNode thmBody(ThmOrAssumpDefNode td) {
    LevelNode b = td.getBody();
    if (b instanceof ExprNode e) return e;
    if (b instanceof TheoremNode tn && tn.getTheorem() instanceof ExprNode e) return e;
    if (b instanceof AssumeNode an && an.getAssume() instanceof ExprNode e) return e;
    return null;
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

  static boolean isSubstClosed(Env se) {
    for (; se != null; se = se.up) {
      for (Bind b : se.m.values()) {
        if (b instanceof BVal) continue;
        if (b instanceof BSubst bs) { if (usesEnv(bs.e(), bs.env()) || !isSubstClosed(bs.subst())) return false; }
        else if (b instanceof BSubstOp bso) { if (usesEnv(bso.arg(), bso.env()) || !isSubstClosed(bso.subst())) return false; }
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

  String opFnSubst(OpDefNode d, Env subst) {
    String key = d.myUID + (boxedMode ? "b:" : "t:") + substKey(subst);
    String f = substOpFns.get(key);
    if (f != null) return f;
    f = "op" + (nop++) + "_" + safe(d.getName().toString());
    substOpFns.put(key, f);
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
    Ctx x = new Ctx(e, false, false, null, lv, -1L, 0L, 0, false, Map.of(), Map.of(), closeSubst(subst), null);
    String body = evFnBody(d.getBody(), x);
    bodies.append(sig).append(" {\n  (void)s0; (void)s1;\n  TL_ENTER(").append(site("operator " + d.getName())).append(");\n  return TL_RET(").append(body).append(");\n}\n");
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
    if (!d.getInRecursive()) for (int i = 0; i < g.length; i++) if (d.getParams()[i].getArity() == 0 && paramPrimed(d, i)) return inlineCall(d, new Env(null), x.subst, g, x, n);
    if (needsLazyDomInline(d, g, x)) {
      inlining++;
      try {
        return inlineCall(d, new Env(null), x.subst, g, x, n);
      } finally {
        inlining--;
      }
    }
    if (x.subst != null) {
      if (!d.getInRecursive() && (x.en != null || !isSubstClosed(x.subst))) return inlineCall(d, new Env(null), x.subst, g, x, n);
      if (x.en == null && isSubstClosed(x.subst)) {
        String fn = opFnSubst(d, x.subst);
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
      } else if (!d.getInRecursive() && paramPrimed(d, i)) {
        e.m.put(ps[i], new BExpr(g[i], x.env, x.subst, null));
      } else if (hasLzDomOrBranch(g[i], x.env, 0)) {
        e.m.put(ps[i], new BExpr(g[i], x.env, x.subst, null));
      } else if (!x.primed && x.en == null && g[i] != null && levelOfNode(g[i]) <= (x.init ? 0 : 1)
          && lzRes(g[i], x.env, 0, true) != null && hasAppBeforeDom(d.getBody(), Set.of(ps[i]), base)) {
        String dm = nm("_Ld");
        if (NOFAST) {
          o.append("V ").append(dm).append(" = VNONE; ");
          e.m.put(ps[i], new BExpr(g[i], x.env, x.subst, null, dm));
          lv.add(dm);
        } else {
          String m = nm("_L");
          o.append("V ").append(m).append(" = VNONE, ").append(dm).append(" = VNONE; ");
          e.m.put(ps[i], new BExpr(g[i], x.env, x.subst, m, dm));
          lv.add(m);
          lv.add(dm);
        }
      } else if ((gl = loc(g[i], x)) != null && gl.lay.kind != LLEAF) {
        e.m.put(ps[i], new BLoc(gl));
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
    if (!d.getInRecursive()) for (int i = 0; i < ps.length; i++) r[i] = !st[i] && ps[i].getArity() == 0;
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
    for (int i = 0; i < cp.size(); i++) {
      String q = nm("_At");
      hdr.append("  tl_th *").append(q).append(" = t->p[").append(i).append("];\n");
      lv.add(q + "->memo");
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
        String q = nm("_A");
        hdr.append("  V ").append(q).append(" = VNONE;\n");
        e.m.put(c.getKey(), new BExpr(be.e(), e, q));
        lv.add(q);
      } else if (NOFAST && c.getValue() instanceof BLet bl && bl.th() == null) {
        e.m.put(c.getKey(), new BLet(bl.def(), e, null));
      } else if (c.getValue() instanceof BLet bl && bl.th() == null) {
        String q = nm("_L");
        hdr.append("  V ").append(q).append(" = VNONE;\n");
        e.m.put(c.getKey(), new BLet(bl.def(), e, q));
        lv.add(q);
      } else if (c.getValue() instanceof BLet bl) {
        String q = loc.get(ci++);
        List<String> ld = new ArrayList<>();
        for (String dp : bl.deps()) ld.add(loc.get(cp.indexOf(dp)));
        e.m.put(c.getKey(), new BLet(bl.def(), null, q + "->memo", q, bl.pr(), bl.in(), bl.s1(), ld));
      } else {
        e.m.put(c.getKey(), new BThunk(loc.get(ci++)));
      }
    }
    if (gen) {
      String body = ev(g, new Ctx(e, x.primed, x.init, null, lv));
      if (body.length() < minLen) { thunkFns.put(key.toString(), ""); return null; }
      tn = "th" + (nth++);
      thunkFns.put(key.toString(), tn);
      thunkS1.put(tn, mentions(new StringBuilder(body), "s1") || mentions(new StringBuilder(body), "TL_TH") || mentions(new StringBuilder(body), "TL_THP") || caps.values().stream().anyMatch(b -> b instanceof BThunk || b instanceof BLet bl && bl.s1()));
      protos.append("static V ").append(tn).append("(tl_th *t);\n");
      bodies.append("static V ").append(tn).append("(tl_th *t) {\n  V *s0 = t->s0, *s1 = t->s1; (void)s0; (void)s1;\n").append(hdr).append("  return ").append(body).append(";\n}\n");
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
        if (pr >= 0 && b instanceof BExpr be && be.memo() != null && be.subst() == null && be.dom() == null) {
          Bind pb = caps.putIfAbsent(fp, b);
          if (pb == null ? !captures(be.e(), x.env(be.env()), caps, pr) : pb != b) return false;
        } else {
          if (!(b instanceof BVal || b instanceof BThunk)) return false;
          Bind pb = caps.putIfAbsent(fp, b);
          if (pb != null && pb != b) return false;
        }
      }
    } else if (op instanceof OpDefNode d && x.env.get(d) != null) {
      if (pr < 0 || a.getArgs().length > 0 || !(x.env.get(d) instanceof BLet bl) || bl.env() == null && bl.th() == null || bl.subst() != null || bl.dom() != null) return false;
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
    if (d.getKind() == UserDefinedOpKind && g.length == 0) r.add(d);
    Object lo = tool.lookup(d, Context.Empty, false);
    OpDefNode dd = lo instanceof OpDefNode od ? od : d;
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

  static int bodyLevel(SemanticNode n) {
    int lv = n instanceof LevelNode l ? l.getLevel() : 0;
    while (n instanceof SubstInNode || n instanceof LabelNode) {
      n = n instanceof SubstInNode s ? s.getBody() : ((LabelNode) n).getBody();
      if (n instanceof LevelNode l) lv = Math.max(lv, l.getLevel());
    }
    return lv;
  }

  boolean paramPrimed(OpDefNode d, int i) {
    FormalParamNode p = d.getParams()[i];
    List<Object> key = List.of(d, p);
    Boolean r = primedParams.get(key);
    if (r != null) return r;
    if (!rpStack.isEmpty()) return d.getBody() != null && (bodyLevel(d.getBody()) >= 2 || opHasEnabled(d)) && primedUse(d.getBody(), p, false, 0);
    primedParams.put(key, false);
    r = d.getBody() != null && (bodyLevel(d.getBody()) >= 2 || opHasEnabled(d)) && primedUse(d.getBody(), p, false, 0);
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
        if (dd != null && dd.getBody() != null && dd.getBody().getLevel() < 2 && !opHasEnabled(dd)) continue;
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

  boolean letPrimed(LetInNode l, OpDefNode d) {
    return (l.getLevel() >= 2 || hasEnabled(l, 0)) && primedUse(l, d, false, 0);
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

  BOpArg unwrapOpArg(BOpArg oa, SemanticNode n) {
    for (int k = 0; k < 64; k++) {
      if (!(oa.arg() instanceof OpArgNode on)) throw refuse("operator argument", n);
      SymbolNode op = on.getOp();
      if (op instanceof FormalParamNode fp) {
        Bind b = oa.env().get(fp);
        if (b instanceof BOpArg inner) { oa = inner; continue; }
        throw refuse("operator parameter", n);
      }
      return oa;
    }
    throw refuse("operator parameter cycle", n);
  }

  String applyOpArg(BOpArg oa, ExprOrOpArgNode[] g, Ctx x, SemanticNode n) {
    BOpArg resolved = unwrapOpArg(oa, n);
    SymbolNode op = ((OpArgNode) resolved.arg()).getOp();
    if (op instanceof OpDefNode d) {
      int oc = BuiltInOPs.getOpCode(d.getName());
      if (oc != 0) return builtinArgs(oc, g, n, x);
      if (isStd(d)) return std(d, g, x, n);
      OpDefNode ov = cfgOverrideOp(d);
      if (ov != null && ov != d && ov.getArity() == g.length && n instanceof OpApplNode an) return evStdOrDef(ov, g, x, an);
    } else if (op instanceof OpDeclNode cd && cd.getKind() == ConstantDeclKind) {
      Object lo = tool.lookup(cd, Context.Empty, false);
      OpDefNode od = lo instanceof OpDefNode o && o.getArity() == g.length ? o : cfgOverrideOp(cd);
      if (od != null && od.getArity() == g.length && n instanceof OpApplNode an) return evStdOrDef(od, g, x, an);
    }
    StringBuilder o = new StringBuilder("({ ");
    String[] vals = new String[g.length];
    Ctx c = x;
    for (int i = 0; i < g.length; i++) {
      vals[i] = nm("_a");
      o.append("V ").append(vals[i]).append(" = ").append(ev(g[i], x)).append("; ");
      c = c.live(vals[i]);
    }
    return o.append(applyOpArgVals(resolved, vals, c, n)).append("; })").toString();
  }

  String applyBuiltinStdVals(OpDefNode d, String[] vals, SemanticNode n) {
    int oc = BuiltInOPs.getOpCode(d.getName());
    if (oc != 0) {
      switch (oc) {
      case OPCODE_lnot: return "v_bool(!truth_m(" + vals[0] + ", \"Attempted to apply the operator ~ to a non-boolean\"))";
      case OPCODE_land: case OPCODE_cl: return "v_bool(truth(" + vals[0] + ") && truth(" + vals[1] + "))";
      case OPCODE_lor: case OPCODE_dl: return "v_bool(truth(" + vals[0] + ") || truth(" + vals[1] + "))";
      case OPCODE_implies: return "v_bool(!truth(" + vals[0] + ") || truth(" + vals[1] + "))";
      case OPCODE_equiv: return "v_bool(truth(" + vals[0] + ") == truth(" + vals[1] + "))";
      case OPCODE_eq: return "v_bool(veq(" + vals[0] + ", " + vals[1] + "))";
      case OPCODE_noteq: return "v_bool(!veq(" + vals[0] + ", " + vals[1] + "))";
      case OPCODE_in: return "v_bool(set_mem(" + vals[1] + ", " + vals[0] + "))";
      case OPCODE_notin: return "v_bool(!set_mem(" + vals[1] + ", " + vals[0] + "))";
      case OPCODE_subseteq: return "v_bool(set_subseteq(" + vals[0] + ", " + vals[1] + "))";
      case OPCODE_cup: return "set_union(" + vals[0] + ", " + vals[1] + ")";
      case OPCODE_cap: return "set_inter(" + vals[0] + ", " + vals[1] + ")";
      case OPCODE_setdiff: return "set_diff(" + vals[0] + ", " + vals[1] + ")";
      case OPCODE_subset: return "set_subset(" + vals[0] + ")";
      case OPCODE_union: return "set_bigunion(" + vals[0] + ")";
      case OPCODE_domain: return "fcn_domain(" + vals[0] + ")";
      default: throw refuse("builtin passed as operator argument " + d.getName(), n);
      }
    }
    switch (d.getName().toString()) {
    case "+": return "v_int(i_add(int_of_m(" + vals[0] + ", " + cstr(JAVA_OV) + "), int_of_m(" + vals[1] + ", " + cstr(JAVA_OV) + ")))";
    case "-": return "v_int(i_sub(int_of_m(" + vals[0] + ", " + cstr(JAVA_OV) + "), int_of_m(" + vals[1] + ", " + cstr(JAVA_OV) + ")))";
    case "*": return "v_int(i_mul(int_of_m(" + vals[0] + ", " + cstr(JAVA_OV) + "), int_of_m(" + vals[1] + ", " + cstr(JAVA_OV) + ")))";
    case "\\div": return "v_int(i_div(int_of_m(" + vals[0] + ", " + cstr(JAVA_OV) + "), int_of_m(" + vals[1] + ", " + cstr(JAVA_OV) + ")))";
    case "%": return "v_int(i_mod(int_of_m(" + vals[0] + ", " + cstr(JAVA_OV) + "), int_of_m(" + vals[1] + ", " + cstr(JAVA_OV) + ")))";
    case "^": return "v_int(i_pow(int_of_m(" + vals[0] + ", " + cstr(JAVA_OV) + "), int_of_m(" + vals[1] + ", " + cstr(JAVA_OV) + ")))";
    case "-.": return "v_int(i_neg(int_of_m(" + vals[0] + ", " + cstr(JAVA_OV) + ")))";
    case "<": return "v_bool(int_of_m(" + vals[0] + ", " + cstr(argErr(true, "first", "<", "integer")) + ") < int_of_m(" + vals[1] + ", " + cstr(argErr(true, "second", "<", "integer")) + "))";
    case ">": return "v_bool(int_of_m(" + vals[0] + ", " + cstr(argErr(true, "first", ">", "integer")) + ") > int_of_m(" + vals[1] + ", " + cstr(argErr(true, "second", ">", "integer")) + "))";
    case "\\leq": case "=<": case "<=": return "v_bool(int_of_m(" + vals[0] + ", " + cstr(argErr(true, "first", "<=", "integer")) + ") <= int_of_m(" + vals[1] + ", " + cstr(argErr(true, "second", "<=", "integer")) + "))";
    case "\\geq": case ">=": return "v_bool(int_of_m(" + vals[0] + ", " + cstr(argErr(true, "first", ">=", "integer")) + ") >= int_of_m(" + vals[1] + ", " + cstr(argErr(true, "second", ">=", "integer")) + "))";
    case "..": return "v_interval(int_of_m(" + vals[0] + ", " + cstr(JAVA_OV) + "), int_of_m(" + vals[1] + ", " + cstr(JAVA_OV) + "))";
    case "Seq": return "set_seqs(" + vals[0] + ")";
    case "Len": return "v_int(seq_len(" + vals[0] + "))";
    case "\\o": case "\\circ": return "seq_concat(" + vals[0] + ", " + vals[1] + ")";
    case "Append": return "seq_append(" + vals[0] + ", " + vals[1] + ")";
    case "Head": return "seq_head(" + vals[0] + ")";
    case "Tail": return "seq_tail(" + vals[0] + ")";
    case "Cardinality": return "v_int(set_card(" + vals[0] + "))";
    case "IsFiniteSet": return "tl_isfinite(" + vals[0] + ")";
    case "Permutations": return "tl_permutations(" + vals[0] + ")";
    case ":>": return "({ V _k = " + vals[0] + ", _v = " + vals[1] + "; mk_fcn(&_k, &_v, 1); })";
    case "@@": return "tl_merge(" + vals[0] + ", " + vals[1] + ")";
    case "ToString": return "tl_tostring(" + vals[0] + ")";
    default: throw refuse("builtin passed as operator argument " + d.getName(), n);
    }
  }

  String applyOpArgVals(BOpArg oa, String[] vals, Ctx x, SemanticNode n) {
    oa = unwrapOpArg(oa, n);
    SymbolNode op = ((OpArgNode) oa.arg()).getOp();
    if (op instanceof OpDeclNode cd && cd.getKind() == ConstantDeclKind) {
      Object lo = tool.lookup(cd, Context.Empty, false);
      OpDefNode od = lo instanceof OpDefNode o && o.getArity() == vals.length ? o : cfgOverrideOp(cd);
      if (od != null && od.getArity() == vals.length) op = od;
    }
    if (!(op instanceof OpDefNode d)) throw refuse("operator argument kind", n);
    if (BuiltInOPs.getOpCode(d.getName()) != 0 || isStd(d)) return applyBuiltinStdVals(d, vals, n);
    OpDefNode ov = cfgOverrideOp(d);
    if (ov != null && ov != d && ov.getArity() == vals.length) {
      if (BuiltInOPs.getOpCode(ov.getName()) != 0 || isStd(ov)) return applyBuiltinStdVals(ov, vals, n);
      d = ov;
    }
    FormalParamNode[] ps = d.getParams();
    if (ps.length != vals.length) throw refuse("operator argument arity", n);
    Bind lfb = oa.env().get(d);
    if (lfb instanceof BLetFn lf) {
      Env e = new Env(lf.env());
      for (int i = 0; i < ps.length; i++) e.m.put(ps[i], bv(vals[i]));
      return ev(d.getBody(), new Ctx(e, x.primed, x.init, x.at, x.live, -1L, 0L, x.scope, false, Map.of(), Map.of(), lf.subst(), x.en));
    }
    if (d.getName().toString().equals("LAMBDA")) {
      Env e = new Env(oa.env());
      for (int i = 0; i < ps.length; i++) e.m.put(ps[i], bv(vals[i]));
      return ev(d.getBody(), new Ctx(e, x.primed, x.init, x.at, x.live, -1L, 0L, x.scope, false, Map.of(), Map.of(), oa.subst(), x.en));
    }
    for (FormalParamNode p : ps) if (p.getArity() > 0) throw refuse("higher-order operator passed as argument", n);
    if (oa.subst() != null) {
      Env e = new Env(null);
      for (int i = 0; i < ps.length; i++) e.m.put(ps[i], bv(vals[i]));
      return ev(d.getBody(), new Ctx(e, x.primed, x.init, x.at, x.live, -1L, 0L, x.scope, false, Map.of(), Map.of(), oa.subst(), x.en));
    }
    String[] a = new String[vals.length + 2];
    a[0] = x.primed ? "s1" : "s0";
    a[1] = x.primed ? "NULL" : "s1";
    boolean[] lz = lazyParams(d);
    for (int i = 0; i < vals.length; i++) a[i + 2] = lz[i] ? "tl_val(" + vals[i] + ")" : vals[i];
    return opFn(d) + "(" + args(a) + ")";
  }

  String useBind(Bind b, Ctx x, SemanticNode n) {
    if (b instanceof BVal v) return v.c();
    if (b instanceof BLoc l) return locBox(l.l());
    if (b instanceof BTyped t) return boxTx(t.v());
    if (b instanceof BThunk t) return "tl_force(" + t.p() + ")";
    if (b instanceof BLet l) {
      if (l.th() != null && l.pr() == x.primed && l.in() == x.init) return l.s1() ? "((void)s1, tl_force(" + l.th() + "))" : "tl_force(" + l.th() + ")";
      if (l.env() == null) throw refuse("LET definition used at another state level", n);
      Ctx lx = new Ctx(l.env(), x.primed, x.init, null, x.live, -1L, 0L, x.scope, false, Map.of(), Map.of(), l.subst(), x.en);
      if (l.memo() == null) return "(" + ev(l.def().getBody(), lx) + ")";
      return "(" + l.memo() + " != VNONE ? " + l.memo() + " : (" + l.memo() + " = " + ev(l.def().getBody(), lx) + "))";
    }
    if (b instanceof BExpr e) {
      String v = ev(e.e(), x.withSubst(e.env(), e.subst()));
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
    for (String v : lv) sig.append(v.endsWith("->memo") ? ", tl_th *" + v.substring(0, v.length() - 6) : ", V " + v);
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
    String body = evFnBody(d.getBody(), new Ctx(be, false, false, null, blv, -1L, 0L, ++fnScope, false, Map.of(), Map.of(), c.subst, c.en));
    bodies.append(sig).append(" {\n  (void)s0; (void)s1;\n  return ").append(body).append(";\n}\n");
    return c.env(e);
  }

  static OpApplNode rfsBody(OpDefNode d) {
    return d.getArity() == 0 && d.getBody() instanceof OpApplNode b && b.getOperator() instanceof OpDefNode bd && BuiltInOPs.getOpCode(bd.getName()) == OPCODE_rfs ? b : null;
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
    String fn = "rf" + (nrec++) + "_" + safe(d.getName().toString());
    List<String> lv = new ArrayList<>(c.live);
    BRecFn rb = new BRecFn(d, fn, lv, np);
    Env e = c.env.with(d, rb);
    for (SymbolNode u : r.getUnbdedQuantSymbols()) e.m.put(u, rb);
    StringBuilder sig = new StringBuilder("static V " + fn + "(V *s0, V *s1");
    for (String v : lv) sig.append(v.endsWith("->memo") ? ", tl_th *" + v.substring(0, v.length() - 6) : ", V " + v);
    Env be = new Env(e);
    List<String> blv = new ArrayList<>(lv);
    StringBuilder chk = new StringBuilder();
    int scope = ++fnScope;
    String where = safe(d.getName().toString());
    for (int i = 0; i < ps.length; i++) {
      String dm = nm("_rd");
      chk.append("  V ").append(dm).append(" = ").append(ev(bs[i], new Ctx(new Env(e), false, false, null, lv, -1L, 0L, scope, false, Map.of(), Map.of(), c.subst, c.en))).append(";\n");
      for (FormalParamNode p : ps[i]) {
        String pn = "_rp" + (fresh++);
        sig.append(", V ").append(pn);
        be.m.put(p, bv(pn));
        blv.add(pn);
        chk.append("  if (!set_mem(").append(dm).append(", ").append(pn).append(")) tl_fail(75, \"In applying the function\\n").append(where).append(",\\nan argument is not in its domain.\");\n");
      }
    }
    sig.append(")");
    protos.append(sig).append(";\n");
    String body = evFnBody(r.getArgs()[0], new Ctx(be, false, false, null, blv, -1L, 0L, scope, false, Map.of(), Map.of(), c.subst, c.en));
    bodies.append(sig).append(" {\n  (void)s0; (void)s1;\n").append(chk).append("  return ").append(body).append(";\n}\n");
    return rb;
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
    for (String v : r.live()) pre.add(v.endsWith("->memo") ? v.substring(0, v.length() - 6) : v);
    return recCall(r.fn(), pre, av, x);
  }

  String letIn(LetInNode n, Ctx x, boolean asInt) {
    StringBuilder o = new StringBuilder("({ ");
    Ctx c = x;
    OpDefNode[] lets = n.getLets();
    for (int li = 0; li < lets.length; li++) {
      OpDefNode d = lets[li];
      if (d.getInRecursive()) { c = letRec(d, c); continue; }
      if (rfsBody(d) != null) { BRecFn rb = recFn(d, c); c = c.env(c.env.with(d, rb)); continue; }
      if (d.getArity() == 0 && d.getBody() != null && letPrimed(n, d)) { c = c.env(c.env.with(d, new BExpr(d.getBody(), c.env, c.subst, null))); continue; }
      if (needsLazyDom(n, li, d, c)) {
        String dm = nm("_Ld");
        if (NOFAST) {
          o.append("V ").append(dm).append(" = VNONE; ");
          Env e = c.env.with(d, null);
          e.m.put(d, new BLet(d, e, c.subst, null, null, false, false, false, List.of(), dm));
          c = new Ctx(e, c.primed, c.init, c.at, c.live, -1L, 0L, 0, false, Map.of(), Map.of(), c.subst, c.en).live(dm);
        } else {
          String m = nm("_L");
          o.append("V ").append(m).append(" = VNONE, ").append(dm).append(" = VNONE; ");
          Env e = c.env.with(d, null);
          e.m.put(d, new BLet(d, e, c.subst, m, null, false, false, false, List.of(), dm));
          c = new Ctx(e, c.primed, c.init, c.at, c.live, -1L, 0L, 0, false, Map.of(), Map.of(), c.subst, c.en).live(m, dm);
        }
        continue;
      }
      Lay sk = d.getArity() == 0 && strict(n.getBody()).contains(d) && !mentionsDomLet(d.getBody(), c.env) && !(lzRes(d.getBody(), c.env, 0) != null && appliedUse(n.getBody(), d)) ? shapeOf(d.getBody(), c, 0) : null;
      if (sk != null) {
        String m = nm("_Lg"), f = m + "f";
        Lay ul = emitAggTmp(sk, m, d.getBody(), c, o, f);
        c = c.env(c.env.with(d, new BLoc(new Loc(ul, m, "0", -1, false))));
        continue;
      }
      String t;
      if (NOFAST && d.getArity() == 0) {
        Env e = c.env.with(d, null);
        e.m.put(d, new BLet(d, e, c.subst, null));
        c = c.env(e);
      } else if (d.getArity() == 0 && (t = thunk(d.getBody(), c, o, LETMIN)) != null) {
        Env e = c.env.with(d, null);
        e.m.put(d, new BLet(d, e, c.subst, t + "->memo", t, c.primed, c.init, lastS1, lastDeps));
        c = new Ctx(e, c.primed, c.init, c.at, c.live, -1L, 0L, 0, false, Map.of(), Map.of(), c.subst, c.en).live(t + "->memo");
      } else if (d.getArity() == 0) {
        String m = nm("_L");
        o.append("V ").append(m).append(" = VNONE; ");
        Env e = c.env.with(d, null);
        BLet bl = new BLet(d, e, c.subst, m);
        e.m.put(d, bl);
        c = new Ctx(e, c.primed, c.init, c.at, c.live, -1L, 0L, 0, false, Map.of(), Map.of(), c.subst, c.en).live(m);
      } else {
        Env e = c.env.with(d, null);
        e.m.put(d, new BLetFn(d, e, c.subst));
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
    if (NOFAST || inHoist || x.subst != null || n.getLevel() != 0) return null;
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
    if (n instanceof LabelNode l) return stateFree(l.getBody(), seen);
    if (n instanceof SubstInNode s) return isSimpleSubst(s, null) && stateFree(s.getBody(), seen);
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

  final Map<OpDefNode, Boolean> constDefs = new HashMap<>();

  boolean constDef(OpDefNode d) {
    return constDefs.computeIfAbsent(d, k -> k.getLevel() == 0 && (k.getBody() == null || stateFree(k.getBody(), new HashSet<>())));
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
    bodies.append("static V ").append(c).append("_m = VNONE;\nstatic V ").append(c).append("(void) {\n  V *s0 = NULL, *s1 = NULL; (void)s0; (void)s1;\n  V m = __atomic_load_n(&").append(c).append("_m, __ATOMIC_ACQUIRE);\n  if (m == VNONE) { TL_ENTER(").append(site("constant " + d.getName())).append("); m = tl_persist(").append(body).append("); TL_LEAVE(); __atomic_store_n(&").append(c).append("_m, m, __ATOMIC_RELEASE); }\n  return m;\n}\n");
    return c;
  }

  static String safe(String s) {
    StringBuilder b = new StringBuilder();
    for (char ch : s.toCharArray()) b.append(Character.isLetterOrDigit(ch) ? ch : '_');
    return b.toString();
  }

  int icCount;
  int nop;

  static boolean tsValSafe(tlc2.value.impl.Value v) {
    if (v instanceof IntValue || v instanceof BoolValue || v instanceof StringValue || v instanceof ModelValue) return true;
    if (v instanceof IntervalValue iv) return iv.size() == 0;
    if (v instanceof SetEnumValue se) { for (int i = 0; i < se.elems.size(); i++) if (!tsValSafe(se.elems.elementAt(i))) return false; return true; }
    if (v instanceof TupleValue tv) { for (tlc2.value.impl.Value e : tv.elems) if (!tsValSafe(e)) return false; return true; }
    if (v instanceof RecordValue rv) { for (tlc2.value.impl.Value e : rv.values) if (!tsValSafe(e)) return false; return true; }
    return false;
  }

  static final Set<String> TS_SCALAR_OPS = Set.of("+", "-", "*", "\\div", "%", "^", "-.", "<", ">", "\\leq", "\\geq", "Len", "Cardinality", "IsFiniteSet");

  boolean tsScalar(Ty t) { return t != null && (t.k == TB || t.k == TI || t.k == TE); }

  boolean[] tsVars;
  boolean tsAll;

  boolean tsElemSafe(ExprOrOpArgNode e, Ctx x, Map<SymbolNode, Boolean> ps, int depth) {
    if (depth > 64) return false;
    if (e instanceof LabelNode l) return tsElemSafe(unlabel(l), x, ps, depth + 1);
    if (!(e instanceof OpApplNode a)) return false;
    if (x == null || x.subst == null) {
      if (ps.isEmpty() && levelOfNode(e) == 0 && stateFree(e, new HashSet<>()) && pure(e, new HashSet<>())) {
        tlc2.value.impl.Value sv = constEval(e);
        if (sv instanceof IntervalValue) return true;
        if (sv instanceof SetEnumValue se) { for (int i = 0; i < se.elems.size(); i++) if (!tsValSafe(se.elems.elementAt(i))) return false; return true; }
      }
    }
    if (a.getOperator() instanceof OpDefNode d) {
      String nm = d.getName().toString();
      if (isStd(d) && nm.equals("..")) return true;
      if (BuiltInOPs.getOpCode(d.getName()) == OPCODE_subset) return tsElemSafe(a.getArgs()[0], x, ps, depth + 1);
    }
    return tsSafe(e, x, ps, depth + 1);
  }

  ExprOrOpArgNode lazyInfCtor(ExprOrOpArgNode e, int depth) {
    if (depth > 32) return null;
    if (e instanceof LabelNode l) return lazyInfCtor(unlabel(l), depth + 1);
    if (e instanceof LetInNode l) return lazyInfCtor(l.getBody(), depth + 1);
    if (!(e instanceof OpApplNode a) || !(a.getOperator() instanceof OpDefNode d)) return null;
    int oc = BuiltInOPs.getOpCode(d.getName());
    if (oc == OPCODE_fc || oc == OPCODE_sso) {
      for (ExprNode b : a.getBdedQuantBounds())
        if (levelOfNode(b) == 0 && stateFree(b, new HashSet<>()) && pure(b, new HashSet<>())) {
          tlc2.value.impl.Value v = constEval(b);
          if (v != null && !isFinVal(v)) return e;
        }
      return null;
    }
    if (oc == 0 && a.getArgs().length == 0 && d.getKind() == UserDefinedOpKind && !isStd(d) && d.getBody() != null) return lazyInfCtor(d.getBody(), depth + 1);
    return null;
  }

  void lazyInfWalk(SemanticNode n, boolean init, Set<OpDefNode> seen, int depth) {
    if (depth > 400) return;
    if (n instanceof LabelNode l) { lazyInfWalk(l.getBody(), init, seen, depth + 1); return; }
    if (n instanceof LetInNode l) { lazyInfWalk(l.getBody(), init, seen, depth + 1); return; }
    if (!(n instanceof OpApplNode a)) return;
    ExprOrOpArgNode[] g = a.getArgs();
    if (a.getOperator() instanceof OpDefNode d) {
      int oc = BuiltInOPs.getOpCode(d.getName());
      if (oc == OPCODE_eq && g.length == 2 && tsVarOf(g[0], !init) != null) {
        ExprOrOpArgNode c = lazyInfCtor(g[1], 0);
        if (c != null) throw refuse("state variable assigned a function or set filter over an infinite set, which TLC keeps lazy", c);
      }
      if (oc == 0 && d.getKind() == UserDefinedOpKind && !isStd(d) && d.getBody() != null && seen.add(d)) lazyInfWalk(d.getBody(), init, seen, depth + 1);
    }
    for (ExprOrOpArgNode y : g) if (y != null) lazyInfWalk(y, init, seen, depth + 1);
  }

  void tsVarsFix() {
    tsVars = new boolean[vars.length];
    Arrays.fill(tsVars, true);
    List<SemanticNode> roots = new ArrayList<>();
    Vect<Action> inits = tool.getInitStateSpec();
    for (int i = 0; i < inits.size(); i++) roots.add(inits.elementAt(i).pred);
    Action next = tool.getNextStateSpec();
    if (next != null) roots.add(next.pred);
    for (int it = 0; it < vars.length + 2; it++) {
      boolean[] nv = tsVars.clone();
      tsAll = true;
      Set<String> seen = new HashSet<>();
      for (int r = 0; r < roots.size(); r++) tsWalk(roots.get(r), r < inits.size(), Map.of(), seen, nv, 0);
      if (!tsAll) Arrays.fill(nv, false);
      boolean same = Arrays.equals(nv, tsVars);
      tsVars = nv;
      if (same) return;
    }
    Arrays.fill(tsVars, false);
  }

  Integer tsVarOf(ExprOrOpArgNode e, boolean primed) {
    if (e instanceof LabelNode l) return tsVarOf(unlabel(l), primed);
    if (!(e instanceof OpApplNode a)) return null;
    if (primed) {
      if (!(a.getOperator() instanceof OpDefNode d) || BuiltInOPs.getOpCode(d.getName()) != OPCODE_prime) return null;
      return tsVarOf(a.getArgs()[0], false);
    }
    return a.getArgs().length == 0 && a.getOperator() instanceof OpDeclNode od && od.getKind() == VariableDeclKind ? varIndex.get(od) : null;
  }

  void tsWalk(SemanticNode n, boolean init, Map<SymbolNode, Boolean> ps, Set<String> seen, boolean[] nv, int depth) {
    if (!tsAll) return;
    if (depth > 400) { tsAll = false; return; }
    if (n instanceof LabelNode l) { tsWalk(l.getBody(), init, ps, seen, nv, depth + 1); return; }
    if (n instanceof LetInNode l) { tsWalk(l.getBody(), init, ps, seen, nv, depth + 1); return; }
    if (n instanceof SubstInNode) { tsAll = false; return; }
    if (!(n instanceof OpApplNode a)) return;
    SymbolNode op = a.getOperator();
    ExprOrOpArgNode[] g = a.getArgs();
    if (op instanceof FormalParamNode && op.getArity() > 0) { tsAll = false; return; }
    if (op instanceof OpDefNode d) {
      int oc = BuiltInOPs.getOpCode(d.getName());
      if (oc == OPCODE_prime && tsVarOf(g[0], false) == null) { tsAll = false; return; }
      if ((oc == OPCODE_eq || oc == OPCODE_in) && g.length == 2) {
        Integer vi = tsVarOf(g[0], !init);
        if (vi != null) {
          if (!(oc == OPCODE_eq ? tsSafe(g[1], null, ps, 0) : tsElemSafe(g[1], null, ps, 0))) nv[vi] = false;
        } else if (g[0] instanceof OpApplNode pa && (pa.getOperator() instanceof FormalParamNode
            || init && pa.getOperator() instanceof OpDefNode pd && BuiltInOPs.getOpCode(pd.getName()) == 0 && pa.getArgs().length == 0 && pd.getKind() == UserDefinedOpKind)) {
          tsAll = false;
          return;
        }
      }
      if (oc == 0 && d.getKind() == UserDefinedOpKind && !isStd(d) && d.getBody() != null) {
        Map<SymbolNode, Boolean> np = new HashMap<>(ps);
        FormalParamNode[] fp = d.getParams();
        for (int i = 0; i < fp.length && i < g.length; i++) {
          if (fp[i].getArity() > 0) { tsAll = false; return; }
          np.put(fp[i], tsSafe(g[i], null, ps, 0));
        }
        StringBuilder key = new StringBuilder(d.myUID + (init ? "i" : "n"));
        np.entrySet().stream().map(en -> en.getKey().myUID + (en.getValue() ? "+" : "-")).sorted().forEach(key::append);
        for (ExprOrOpArgNode y : g) tsWalk(y, init, ps, seen, nv, depth + 1);
        if (seen.add(key.toString())) tsWalk(d.getBody(), init, np, seen, nv, depth + 1);
        return;
      }
    }
    FormalParamNode[][] qs = a.getBdedQuantSymbolLists();
    ExprNode[] bs = a.getBdedQuantBounds();
    Map<SymbolNode, Boolean> np = ps;
    if (qs != null && bs != null) {
      np = new HashMap<>(ps);
      for (int i = 0; i < qs.length; i++) {
        tsWalk(bs[i], init, ps, seen, nv, depth + 1);
        boolean b = !a.isBdedQuantATuple()[i] && tsElemSafe(bs[i], null, ps, 0);
        for (FormalParamNode q : qs[i]) np.put(q, b);
      }
    }
    for (ExprOrOpArgNode y : g) if (y != null) tsWalk(y, init, np, seen, nv, depth + 1);
  }

  boolean tsSafe(ExprOrOpArgNode e, Ctx x, Map<SymbolNode, Boolean> ps, int depth) {
    if (depth > 64) return false;
    if (e instanceof LabelNode l) return tsSafe(unlabel(l), x, ps, depth + 1);
    if (e instanceof LetInNode l) return tsSafe(l.getBody(), x, ps, depth + 1);
    if (e instanceof NumeralNode || e instanceof StringNode) return true;
    if (!(e instanceof OpApplNode a)) return false;
    if ((x == null || x.subst == null) && ps.isEmpty() && levelOfNode(e) == 0 && stateFree(e, new HashSet<>()) && pure(e, new HashSet<>())) {
      tlc2.value.impl.Value v = constEval(e);
      if (v != null) return tsValSafe(v);
    }
    SymbolNode op = a.getOperator();
    ExprOrOpArgNode[] g = a.getArgs();
    if (ps.containsKey(op)) return ps.get(op);
    if (op instanceof OpDeclNode od && od.getKind() == VariableDeclKind) {
      Integer i = varIndex.get(od);
      if (i == null) return false;
      if (tsVars == null) tsVarsFix();
      return tsVars[i];
    }
    if (op instanceof FormalParamNode) {
      if (x == null) return false;
      Bind b = x.env.get(op);
      if (b instanceof BVal bv) {
        if (tsScalar(bv.t())) return true;
        if (bv.setExpr() != null && x.subst == null && bv.setEnv() == null && levelOfNode(bv.setExpr()) == 0 && stateFree(bv.setExpr(), new HashSet<>()) && pure(bv.setExpr(), new HashSet<>())) {
          tlc2.value.impl.Value sv = constEval(bv.setExpr());
          if (sv instanceof SetEnumValue se) { for (int i = 0; i < se.elems.size(); i++) if (!tsValSafe(se.elems.elementAt(i))) return false; return true; }
          if (sv instanceof IntervalValue) return true;
        }
        if (bv.setExpr() != null && bv.setEnv() == x.env) return tsElemSafe(bv.setExpr(), x, ps, depth + 1);
      }
      return false;
    }
    if (!(op instanceof OpDefNode d)) return false;
    int oc = BuiltInOPs.getOpCode(d.getName());
    switch (oc) {
    case OPCODE_eq: case OPCODE_noteq: case OPCODE_land: case OPCODE_lor: case OPCODE_lnot: case OPCODE_implies: case OPCODE_equiv:
    case OPCODE_in: case OPCODE_notin: case OPCODE_subseteq: case OPCODE_cl: case OPCODE_dl: case OPCODE_be: case OPCODE_bf: case OPCODE_ue: case OPCODE_uf:
      return true;
    case OPCODE_tup: case OPCODE_se:
      for (ExprOrOpArgNode y : g) if (!tsSafe(y, x, ps, depth + 1)) return false;
      return true;
    case OPCODE_rc:
      for (ExprOrOpArgNode y : g) if (!(y instanceof OpApplNode p && p.getArgs().length == 2 && tsSafe(p.getArgs()[1], x, ps, depth + 1))) return false;
      return true;
    case OPCODE_ite: return tsSafe(g[1], x, ps, depth + 1) && tsSafe(g[2], x, ps, depth + 1);
    case 0: break;
    default: return false;
    }
    String nm = d.getName().toString();
    if (isStd(d)) {
      if (TS_SCALAR_OPS.contains(nm)) return true;
      if (nm.equals("PrintT")) return true;
      if (nm.equals("Print") && g.length == 2) return tsSafe(g[1], x, ps, depth + 1);
      if ((nm.equals("\\o") || nm.equals("\\circ")) && g.length == 2) return tsSafe(g[0], x, ps, depth + 1) && tsSafe(g[1], x, ps, depth + 1);
      return false;
    }
    Bind lb = x == null ? null : x.env.get(d);
    if (lb instanceof BLet bl && bl.def().getArity() == 0 && bl.def().getBody() != null) return tsSafe(bl.def().getBody(), x, Map.of(), depth + 1);
    if (d.getKind() != UserDefinedOpKind || d.getBody() == null || d.getInRecursive() || lb != null) return false;
    Map<SymbolNode, Boolean> np = new HashMap<>(ps);
    FormalParamNode[] fp = d.getParams();
    for (int i = 0; i < fp.length && i < g.length; i++) { if (fp[i].getArity() > 0) return false; np.put(fp[i], tsSafe(g[i], x, ps, depth + 1)); }
    return tsSafe(d.getBody(), x, np, depth + 1);
  }

  int s0Unsure = 0;
  boolean anyUsed = false;

  String anyVal() {
    anyUsed = true;
    return "mk_lazy(L_ANY, NULL, 0)";
  }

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
    f = "op" + (nop++) + "_" + safe(d.getName().toString());
    opFns.put(d, f);
    FormalParamNode[] ps = d.getParams();
    boolean[] lz = lazyParams(d);
    boolean ep = epMemo(d);
    List<String> mk = ep ? null : memoKey(d, lz);
    boolean inl = !ep && mk == null && !d.getInRecursive() && d.getBody() != null && work(d.getBody(), new HashSet<>(), 0) <= 4;
    StringBuilder sig = new StringBuilder((inl ? "static inline V " : "static V ") + f + "(V *s0, V *s1");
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
    String body = evFnBody(d.getBody(), x);
    bodies.append(sig).append(" {\n  (void)s0; (void)s1;\n  TL_ENTER(").append(site("operator " + d.getName())).append(");\n");
    if (ep) {
      String eg = "eg_" + f, evv = "ev_" + f;
      protos.append("static __thread uint64_t ").append(eg).append(";\nstatic __thread V ").append(evv).append(";\n");
      bodies.append("  if (tl_transient && tl_phase == PH_NEXT && s0 == tl_ep_s0 && ").append(eg).append(" == tl_ep_gen) return TL_RET(").append(evv).append(");\n");
      bodies.append("  V _er = ").append(body).append(";\n");
      bodies.append("  if (tl_transient && tl_phase == PH_NEXT && s0 == tl_ep_s0) { _er = tl_ep_pin(_er); ").append(eg).append(" = tl_ep_gen; ").append(evv).append(" = _er; }\n");
      bodies.append("  return TL_RET(_er);\n}\n");
    } else if (mk != null) {
      String mc = "mc" + f;
      protos.append("static __thread tl_mc ").append(mc).append(";\n");
      int np = work(d.getBody(), new HashSet<>(), 0) >= 32 ? ps.length : 0;
      bodies.append("  V _mk[] = {").append(String.join(", ", mk)).append("}, *_me, _mr = tl_memo_getp(&").append(mc).append(", ").append(mk.size()).append(", ").append(np).append(", _mk, &_me);\n");
      for (int i = 0; i < ps.length; i++) bodies.append(lz[i] ? "  if (_Ap" + i + "->memo != VNONE) _Ap" + i + "->memo = _mk[" + i + "];\n" : "  p" + i + " = _mk[" + i + "];\n");
      bodies.append("  if (_mr != VNONE) return TL_RET(_mr);\n");
      bodies.append("  return TL_RET(tl_memo_put(&").append(mc).append(", _me, ").append(mk.size()).append(", _mk, ").append(body).append("));\n}\n");
    } else bodies.append("  return TL_RET(").append(body).append(");\n}\n");
    return f;
  }

  boolean epMemo(OpDefNode d) {
    if (NOFAST || d.getArity() != 0 || d.getBody() == null || vars.length == 0 || !pure(d.getBody(), new HashSet<>(), SIDE_EFFECTS)) return false;
    Set<Integer> rv = new TreeSet<>();
    return readVars(d.getBody(), new HashSet<>(), rv) && rv.size() == vars.length && work(d.getBody(), new HashSet<>(), 0) >= 1;
  }

  List<String> memoKey(OpDefNode d, boolean[] lz) {
    if (NOFAST || d.getBody() == null || !pure(d.getBody(), new HashSet<>(), SIDE_EFFECTS)) return null;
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
    if (!(n instanceof OpApplNode a)) return true;
    SymbolNode op = a.getOperator();
    if (op instanceof OpDeclNode d && d.getKind() == VariableDeclKind) { Integer i = varIndex.get(d); if (i == null) return false; out.add(i); }
    else if (op instanceof OpDeclNode d && d.getKind() != ConstantDeclKind) return false;
    if (op instanceof OpDefNode d) {
      int oc = BuiltInOPs.getOpCode(d.getName());
      if (oc == OPCODE_prime || oc == OPCODE_enabled || oc == OPCODE_unchanged || oc == OPCODE_sa || oc == OPCODE_aa) return false;
      if (oc == 0 && d.getKind() == UserDefinedOpKind && !isStd(d)) {
        Object o = tool.lookup(d, Context.Empty, false);
        OpDefNode dd = o instanceof OpDefNode od ? od : d;
        if (dd.getBody() != null && seen.add(dd) && !readVars(dd.getBody(), seen, out)) return false;
      }
    }
    for (ExprOrOpArgNode g : a.getArgs()) if (g != null && !(g instanceof OpArgNode) && !readVars(g, seen, out)) return false;
    for (ExprOrOpArgNode g : a.getArgs()) if (g instanceof OpArgNode oa && oa.getOp() instanceof OpDefNode od && od.getBody() != null && seen.add(od) && !readVars(od.getBody(), seen, out)) return false;
    ExprNode[] bs = a.getBdedQuantBounds();
    if (bs != null) for (ExprNode b : bs) if (!readVars(b, seen, out)) return false;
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

  String std(OpDefNode d, ExprOrOpArgNode[] g, Ctx x, SemanticNode n) {
    String s = d.getName().toString();
    switch (s) {
    case "+": return "v_int(i_add(" + ivm(g[0], x, JAVA_OV) + ", " + ivm(g[1], x, JAVA_OV) + "))";
    case "-": return "v_int(i_sub(" + ivm(g[0], x, JAVA_OV) + ", " + ivm(g[1], x, JAVA_OV) + "))";
    case "*": return "v_int(i_mul(" + ivm(g[0], x, JAVA_OV) + ", " + ivm(g[1], x, JAVA_OV) + "))";
    case "\\div": return "v_int(i_div(" + ivm(g[0], x, JAVA_OV) + ", " + ivm(g[1], x, JAVA_OV) + "))";
    case "%": return "v_int(i_mod(" + ivm(g[0], x, JAVA_OV) + ", " + ivm(g[1], x, JAVA_OV) + "))";
    case "^": return "v_int(i_pow(" + ivm(g[0], x, JAVA_OV) + ", " + ivm(g[1], x, JAVA_OV) + "))";
    case "-.": return "v_int(i_neg(" + ivm(g[0], x, JAVA_OV) + "))";
    case "<": return "v_bool(" + cmpIv(g, x, "<", "<") + ")";
    case ">": return "v_bool(" + cmpIv(g, x, ">", ">") + ")";
    case "\\leq": case "=<": case "<=": return "v_bool(" + cmpIv(g, x, "<=", "<=") + ")";
    case "\\geq": case ">=": return "v_bool(" + cmpIv(g, x, ">=", ">=") + ")";
    case "..": return "v_interval(" + ivm(g[0], x, JAVA_OV) + ", " + ivm(g[1], x, JAVA_OV) + ")";
    case "Nat": return "mk_lazy(L_NAT, NULL, 0)";
    case "Int": return "mk_lazy(L_INT, NULL, 0)";
    case "Seq": return "set_seqs(" + ev(g[0], x) + ")";
    case "Len": return "v_int(seq_len(" + ev(g[0], x) + "))";
    case "\\o": case "\\circ": return "seq_concat(" + ev(g[0], x) + ", " + ev(g[1], x) + ")";
    case "Append": return "seq_append(" + ev(g[0], x) + ", " + ev(g[1], x) + ")";
    case "Head": return "seq_head(" + ev(g[0], x) + ")";
    case "Tail":
      if (!NOFAST && g[0] instanceof OpApplNode ta && ta.getOperator() instanceof OpDefNode td && isStd(td) && td.getName().toString().equals("Append"))
        return "seq_tail_append(" + ev(ta.getArgs()[0], x) + ", " + ev(ta.getArgs()[1], x) + ")";
      return "seq_tail(" + ev(g[0], x) + ")";
    case "SubSeq": return "seq_subseq(" + ev(g[0], x) + ", " + ivm(g[1], x, argErr(false, "second", "SubSeq", "natural number")) + ", " + ivm(g[2], x, argErr(false, "third", "SubSeq", "natural number")) + ")";
    case "SelectSeq": {
      String sq = nm("_sq"), i = nm("_i"), w = nm("_w"), buf = nm("_b"), mk = nm("_m"), e = nm("_x");
      BOpArg oa = new BOpArg(g[1], x.env, x.subst);
      Ctx c = x.live(sq, e);
      String test = "truth_m(" + applyOpArgVals(oa, new String[] {e}, c, n) + ", " + cq(cFmtEscape(argErr(false, "second", "SelectSeq", "boolean-valued operator"))) + ")";
      String rm = nm("_rm");
      return "({ V " + sq + " = " + ev(g[0], x) + "; int64_t " + i + "_n = seq_len_m(" + sq + ", " + cq(argErr(false, "first", "SelectSeq", "sequence")) + "); size_t " + mk + " = tmp_mark(); V *" + buf
          + " = tmp_alloc(" + i + "_n + 1); size_t " + w + " = 0; for (int64_t " + i + " = 0; " + i + " < " + i + "_n; " + i + "++) { V " + e
          + " = VD(" + sq + ")[" + i + "_n + " + i + "]; uint64_t " + rm + " = TL_MARK(); int " + rm + "_t = " + test + "; " + rel(rm, x.live)
          + "if (" + rm + "_t) " + buf + "[" + w + "++] = " + e + "; } V " + sq + "_r = mk_seq(" + buf
          + ", " + w + "); tmp_release(" + mk + "); " + sq + "_r; })";
    }
    case "Cardinality": {
      String fc = filterCardIv(g[0], x);
      return fc != null ? "v_int(" + fc + ")" : "v_int(set_card(" + ev(g[0], x) + "))";
    }
    case "IsFiniteSet": return "tl_isfinite(" + ev(g[0], x) + ")";
    case "Assert": return "({ tl_assert(" + ev(g[0], x) + ", " + ev(g[1], x) + "); VTRUE; })";
    case "Print": {
      String ce = narrowStdConst(s, g, x, n, false);
      if (ce != null) return ce;
      return "({ V _po = " + ev(g[0], x) + "; V _pv = " + ev(g[1], x) + "; tl_print(stdout, _po); printf(\"  \"); tl_print(stdout, _pv); printf(\"\\n\"); _pv; })";
    }
    case "PrintT": {
      String ce = narrowStdConst(s, g, x, n, false);
      if (ce != null) return ce;
      return "({ tl_print(stdout, " + ev(g[0], x) + "); printf(\"\\n\"); VTRUE; })";
    }
    case "TLCEval": return ev(g[0], x);
    case "Permutations": return "tl_permutations(" + ev(g[0], x) + ")";
    case ":>": return "({ V _k = " + ev(g[0], x) + ", _v = " + ev(g[1], x) + "; mk_fcn(&_k, &_v, 1); })";
    case "@@": return "tl_merge(" + ev(g[0], x) + ", " + ev(g[1], x) + ")";
    case "SortSeq": {
      String sq = nm("_sq"), i = nm("_i"), j = nm("_j"), buf = nm("_b"), mk = nm("_m"), a = nm("_a"), b = nm("_b2"), rm = nm("_rm");
      BOpArg oa = new BOpArg(g[1], x.env, x.subst);
      Ctx c = x.live(sq, a, b);
      String cmp = "truth_m(" + applyOpArgVals(oa, new String[] {a, b}, c, n) + ", " + cq(cFmtEscape(argErr(false, "second", "SortSeq", "boolean function"))) + ")";
      return "({ V " + sq + " = " + ev(g[0], x) + "; if (VK(" + sq + ") == K_STR) " + sq + " = tl_str_tup(" + sq + "); int64_t " + i + "_n = seq_len_m(" + sq + ", " + cq(argErr(false, "first", "SortSeq", "natural number")) + "); V " + sq + "_r = VEMPTY_SEQ; if (" + i + "_n > 0) { size_t " + mk + " = tmp_mark(); V *" + buf + " = tmp_alloc(" + i + "_n); " + buf + "[0] = VD(" + sq + ")[" + i + "_n]; for (int64_t " + i + " = 1; " + i + " < " + i + "_n; " + i + "++) { int64_t " + j + " = " + i + "; V " + a + " = VD(" + sq + ")[" + i + "_n + " + i + "]; while (" + j + " > 0) { V " + b + " = " + buf + "[" + j + " - 1]; uint64_t " + rm + " = TL_MARK(); int " + rm + "_t = " + cmp + "; " + rel(rm, x.live, sq) + "if (!" + rm + "_t) break; " + buf + "[" + j + "] = " + b + "; " + j + "--; } " + buf + "[" + j + "] = " + a + "; } " + sq + "_r = mk_seq(" + buf + ", (size_t)" + i + "_n); tmp_release(" + mk + "); } " + sq + "_r; })";
    }
    case "ToString": {
      String ce = narrowStdConst(s, g, x, n, false);
      if (ce != null) return ce;
      if (!tsSafe(g[0], x, Map.of(), 0)) throw refuse("ToString of a value whose TLC form tlac cannot determine", n);
      return "tl_tostring(" + ev(g[0], x) + ")";
    }
    case "Any": return anyVal();
    default:
      throw refuse("standard operator " + s, n);
    }
  }

  String builtinArgs(int oc, ExprOrOpArgNode[] g, SemanticNode n, Ctx x) {
    switch (oc) {
    case OPCODE_lnot: return "v_bool(!" + bc(g[0], x, "Attempted to apply the operator ~ to a non-boolean") + ")";
    case OPCODE_land: case OPCODE_cl: return "v_bool((" + bo(g[0], x) + ") && (" + bo(g[1], x) + "))";
    case OPCODE_lor: case OPCODE_dl: return "v_bool((" + bo(g[0], x) + ") || (" + bo(g[1], x) + "))";
    case OPCODE_implies: return "v_bool(!(" + bo(g[0], x) + ") || (" + bo(g[1], x) + "))";
    case OPCODE_equiv: return "v_bool((" + bo(g[0], x) + ") == (" + bo(g[1], x) + "))";
    case OPCODE_eq: return "v_bool(veq(" + ev(g[0], x) + ", " + ev(g[1], x) + "))";
    case OPCODE_noteq: return "v_bool(!veq(" + ev(g[0], x) + ", " + ev(g[1], x) + "))";
    case OPCODE_in: return "v_bool(set_mem(" + ev(g[1], x) + ", " + ev(g[0], x) + "))";
    case OPCODE_notin: return "v_bool(!set_mem(" + ev(g[1], x) + ", " + ev(g[0], x) + "))";
    case OPCODE_subseteq: return "v_bool(set_subseteq(" + ev(g[0], x) + ", " + ev(g[1], x) + "))";
    case OPCODE_unchanged: return "v_bool(veq(" + ev(g[0], x) + ", " + ev(g[0], x.prime()) + "))";
    default:
      if (n instanceof OpApplNode an) return builtin(oc, an, x);
      throw refuse("builtin passed as operator argument", n);
    }
  }

  String builtin(int oc, OpApplNode n, Ctx x) {
    ExprOrOpArgNode[] g = n.getArgs();
    switch (oc) {
    case OPCODE_cl: case OPCODE_land: case OPCODE_dl: case OPCODE_lor: case OPCODE_lnot: case OPCODE_implies: case OPCODE_equiv:
    case OPCODE_eq: case OPCODE_noteq: case OPCODE_in: case OPCODE_notin: case OPCODE_subseteq: case OPCODE_be: case OPCODE_bf:
    case OPCODE_unchanged: case OPCODE_sa: case OPCODE_aa:
      return "v_bool(" + bo(n, x) + ")";
    case OPCODE_cup: case OPCODE_cap: case OPCODE_setdiff: {
      TX t = tv(n, x);
      String b = t == null || t.t.fixed == null ? null : boxTx(t);
      if (b != null) return b;
      if (NOFAST) return (oc == OPCODE_cup ? "set_union(" : oc == OPCODE_cap ? "set_inter(" : "set_diff(") + ev(g[0], x) + ", " + ev(g[1], x) + ")";
      if (oc == OPCODE_cup) {
        if (g[1] instanceof OpApplNode se && se.getOperator() instanceof OpDefNode sd && BuiltInOPs.getOpCode(sd.getName()) == OPCODE_se && se.getArgs().length == 1)
          return "set_add(" + ev(g[0], x) + ", " + ev(se.getArgs()[0], x) + ")";
        if (g[0] instanceof OpApplNode se && se.getOperator() instanceof OpDefNode sd && BuiltInOPs.getOpCode(sd.getName()) == OPCODE_se && se.getArgs().length == 1) {
          String sv = nm("_se");
          return "({ V " + sv + " = " + ev(se.getArgs()[0], x) + "; set_add(" + ev(g[1], x) + ", " + sv + "); })";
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
      LzF lf = lzRes(g[0], x.env, 0);
      if (lf != null) {
        boolean inf = false;
        for (ExprNode b : lf.fc().getBdedQuantBounds()) {
          if (levelOfNode(b) == 0 && stateFree(b, new HashSet<>()) && pure(b, new HashSet<>())) {
            tlc2.value.impl.Value dv = constEval(b);
            if (dv != null && !isFinVal(dv)) { inf = true; break; }
          }
        }
        if (inf) return lzDomExpr(lf.fc(), x.env(lf.env()));
        if (!x.primed && x.en == null && !lf.lets().isEmpty()) return lazyDomain(lf, g[0], x);
      }
      String lb = lazyDomBranch(g[0], x, 0);
      if (lb != null) return lb;
      String rd = recFnDom(g[0], x);
      if (rd != null) return rd;
      Loc l = loc(g[0], x);
      if (l != null && l.lay.kind == LFCN) return "U" + l.lay.dom.id + "s";
      return "fcn_domain(" + ev(g[0], x) + ")";
    }
    case OPCODE_ite: return "(" + bc(g[0], x, NB_IF + "\n" + n.getLocation()) + " ? " + ev(g[1], x) + " : " + ev(g[2], x) + ")";
    case OPCODE_case: {
      StringBuilder b = new StringBuilder();
      String other = null;
      int open = 0;
      for (ExprOrOpArgNode p : g) {
        ExprOrOpArgNode[] pa = ((OpApplNode) p).getArgs();
        if (pa[0] == null) { other = ev(pa[1], x); continue; }
        b.append("(").append(bc(pa[0], x, NB_CASE + pa[0].getLocation())).append(" ? ").append(ev(pa[1], x)).append(" : ");
        open++;
      }
      b.append(other != null ? other : "({ tl_fail(75, \"Attempted to evaluate a CASE with no conditions true.\\n" + n.getLocation() + "\"); VNONE; })");
      for (int i = 0; i < open; i++) b.append(")");
      return b.toString();
    }
    case OPCODE_uc: return "({ tl_fail(75, \"TLC attempted to evaluate an unbounded CHOOSE.\"); VNONE; })";
    case OPCODE_ue: return "({ tl_fail(75, \"TLC attempted to evaluate an unbounded \\\\E.\"); VFALSE; })";
    case OPCODE_uf: return "({ tl_fail(75, \"TLC attempted to evaluate an unbounded \\\\A.\"); VFALSE; })";
    case OPCODE_cdot: return "({ tl_fail(75, \"The current version of TLC does not support action composition.\"); VFALSE; })";
    case OPCODE_box: case OPCODE_diamond: case OPCODE_leadto: case OPCODE_arrow:
    case OPCODE_wf: case OPCODE_sf: case OPCODE_te: case OPCODE_tf: {
      String tag = switch (oc) {
        case OPCODE_sf -> "SF";
        case OPCODE_wf -> "WF";
        case OPCODE_te -> "\\EE";
        case OPCODE_tf -> "\\AA";
        case OPCODE_leadto -> "a ~> b";
        case OPCODE_arrow -> "a -+-> formula";
        case OPCODE_box -> "[]A";
        default -> "<>A";
      };
      return "({ tl_fail(75, " + cq(mpFmt(false, EC.TLC_ENCOUNTERED_FORMULA_IN_PREDICATE, cFmtEscape(tag), cFmtEscape(n.toString()))) + "); VFALSE; })";
    }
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
            if (ct) return "if (" + bc(fs.pred(), fc, NB_SSO) + " && " + r + " == VNONE) " + r + " = " + evar + "; ";
            Ctx qc = x.env(x.env.with(ps[0][0], fb)).merge(fc);
            return "if (" + bc(fs.pred(), fc, NB_SSO) + " && " + bc(g[0], qc, nbAt(n)) + ") { " + r + " = " + evar + "; goto " + r + "_d; } ";
          });
          o.append(r).append("_d: if (").append(r).append(" == VNONE) tl_fail(75, \"Attempted to compute the value of an expression of form\\nCHOOSE x \\\\in S: P, but no element of S satisfied P.\"); ").append(r).append("; })");
          return o.toString();
        }
        if (!NOFAST && isConstTrue(g[0])) return "set_first(set_bound(" + ev(bs[0], x) + ", 2))";
      }
      String r = nm("_c");
      StringBuilder o = new StringBuilder("({ V " + r + " = VNONE; ");
      Ctx[] cx = {x};
      String[] elemVar = new String[1];
      boundCtx = 2;
      loopsCapture(o, ps, bs, tup, cx, elemVar, new String[0], () -> "if (" + bc(g[0], cx[0], nbAt(n)) + ") { " + r + " = " + elemVar[0] + "; goto " + r + "_d; } ");
      o.append(r).append("_d: if (").append(r).append(" == VNONE) tl_fail(75, \"Attempted to compute the value of an expression of form\\nCHOOSE x \\\\in S: P, but no element of S satisfied P.\"); ").append(r).append("; })");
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
        for (int k = 0; k < reps; k++) o.append(cap).append(" *= ").append(boundCard(bs[i], x, 0)).append("; ");
      }
      o.append("V *").append(buf).append(" = tmp_alloc(").append(cap).append(" + 1); size_t ").append(w).append(" = 0; ");
      Ctx[] cx = {x};
      tlcLoops(o, ps, bs, tup, cx, new String[] {buf + "[" + w + " - 1]"}, () -> buf + "[" + w + "++] = " + ev(g[0], cx[0]) + "; ");
      o.append("V ").append(buf).append("_r = mk_set(").append(buf).append(", ").append(w).append("); tmp_release(").append(mk).append("); ").append(buf).append("_r; })");
      return o.toString();
    }
    case OPCODE_sso: {
      FormalParamNode[][] ps = n.getBdedQuantSymbolLists();
      ExprNode[] bs = n.getBdedQuantBounds();
      boolean[] tup = n.isBdedQuantATuple();
      if (ps.length != 1 || (!tup[0] && ps[0].length != 1)) throw refuse("set filter with several bound variables", n);
      String buf = nm("_b"), w = nm("_w"), mk = nm("_m");
      StringBuilder o = new StringBuilder("({ size_t " + mk + " = tmp_mark(); V *" + buf + " = tmp_alloc(" + boundCard(bs[0], x, 1) + " + 1); size_t " + w + " = 0; ");
      Ctx[] cx = {x};
      String[] elemVar = new String[1];
      boundCtx = 1;
      loopsCapture(o, ps, bs, tup, cx, elemVar, new String[0], () -> "if (" + bc(g[0], cx[0], NB_SSO) + ") " + buf + "[" + w + "++] = " + elemVar[0] + "; ");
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
      Loc l = loc(n, x);
      if (l != null) return locBox(l);
      String rhit = recCseHit(g[0], g[1], x);
      if (rhit != null) return rhit;
      if (NOFAST) return "rec_get(" + ev(g[0], x) + ", " + ev(g[1], x) + ")";
      String ic = "_ic" + (icCount++);
      protos.append("static __thread uint64_t ").append(ic).append(";\n");
      return "rec_get_c(" + ev(g[0], x) + ", " + ev(g[1], x) + ", &" + ic + ")";
    }
    case OPCODE_fa: {
      String rfa = recFnApply(n, x);
      if (rfa != null) return rfa;
      String lz = lazyApply(g[0], g[1], x);
      if (lz != null) return lz;
      if (mergeRepr(g[0], x.env, 0)) return "fcn_apply_fr(" + ev(g[0], x) + ", " + ev(g[1], x) + ")";
      if (!NOFAST && g[1] instanceof OpApplNode ga && ga.getOperator() instanceof FormalParamNode fp && ga.getArgs().length == 0
          && x.env.get(fp) instanceof BVal bv && bv.domV() != null && bv.domPrimed() == x.primed
          && sameExpr(g[0], bv.domFn(), x.env, bv.domEnv()))
        return bv.domV();
      Loc l = loc(n, x);
      if (l != null) return locBox(l);
      String[] fhit = fcnCseHit(g[0], g[1], x);
      if (fhit != null) return fhit[0];
      String f = ev(g[0], x);
      if (!NOFAST && g[1] instanceof OpApplNode ka && ka.getOperator() instanceof OpDefNode kd
          && BuiltInOPs.getOpCode(kd.getName()) == OPCODE_tup && ka.getArgs().length == 2)
        return "fcn_apply2(" + f + ", " + ev(ka.getArgs()[0], x) + ", " + ev(ka.getArgs()[1], x) + ")";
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
        for (int k = 0; k < reps; k++) o.append(cap).append(" *= ").append(boundCard(bs[i], x, 0)).append("; ");
      }
      o.append("V *").append(kb).append(" = tmp_alloc(").append(cap).append(" + 1), *").append(vb).append(" = tmp_alloc(").append(cap).append(" + 1); size_t ").append(w).append(" = 0; ");
      Ctx[] cx = {x};
      if (single) {
        String[] elemVar = new String[1];
        loopsCapture(o, ps, bs, tup, cx, elemVar, new String[] {vb + "[" + w + " - 1]"}, () -> kb + "[" + w + "] = " + elemVar[0] + "; " + vb + "[" + w + "++] = " + ev(g[0], cx[0]) + "; ");
      } else if (ps.length == 1 && tup[0]) {
        loops(o, ps, bs, tup, 0, 0, cx, new String[] {kb + "[" + w + " - 1]", vb + "[" + w + " - 1]"}, () -> {
          StringBuilder t = new StringBuilder("{ V _kt[" + ps[0].length + "]; ");
          for (int i = 0; i < ps[0].length; i++) t.append("_kt[").append(i).append("] = ").append(((BVal) cx[0].env.get(ps[0][i])).c()).append("; ");
          t.append(kb).append("[").append(w).append("] = mk_seq(_kt, ").append(ps[0].length).append("); ").append(vb).append("[").append(w).append("++] = ").append(ev(g[0], cx[0])).append("; } ");
          return t.toString();
        });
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
        if (pure(g[0], new HashSet<>())) loops(o, ps, bs, tup, 0, 0, cx, fsl, fb);
        else tlcLoops(o, ps, bs, tup, cx, fsl, fb);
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
        Ctx ax = x.at(at).live(at, r);
        if (path.length == 1) {
          String[] ce = i == 1 ? fcnCseHit(g[0], path[0], x) : null;
          if (ce != null) {
            o.append("{ V ").append(at).append(" = ").append(ce[0]).append("; ");
            o.append(r).append(" = fcn_update1_pos(").append(r).append(", ").append(ce[1]).append(", ").append(ev(pa[1], ax)).append("); } ");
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
      String f = "en" + (nen++);
      List<String> lv = new ArrayList<>(x.live);
      StringBuilder sig = new StringBuilder("static int " + f + "(V *s0");
      for (String v : lv) sig.append(v.endsWith("->memo") ? ", tl_th *" + v.substring(0, v.length() - 6) : ", V " + v);
      sig.append(")");
      protos.append(sig).append(";\n");
      StringBuilder b = new StringBuilder();
      EnScope en = new EnScope();
      s0Unsure++;
      int rad = recActDepth;
      recActDepth = 0;
      try {
        act(g[0], new Ctx(x.env, false, false, null, lv, 0L, 0L, ++fnScope, false, Map.of(), Map.of(), Env.branch(x.subst), en), simpleK((o, y) -> o.append("tl_en_flag = 1;\n")), b);
      } finally {
        s0Unsure--;
        recActDepth = rad;
      }
      int ne = en.slots.size();
      String s1decl = ne == 0 ? "V s1b[2 * NS]; V *s1 = s1b; tl_unassigned(s1, NS);" : "V s1b[2 * NS + " + ne + "]; V *s1 = s1b; tl_unassigned(s1, NS); for (int _j = 0; _j < " + ne + "; _j++) s1[2 * NS + _j] = VNONE;";
      bodies.append(sig).append(" {\n  ").append(s1decl).append("\n  int saved = tl_en_flag; tl_en_flag = 0;\n").append(b).append("  int r = tl_en_flag; tl_en_flag = saved; return r;\n}\n");
      StringBuilder c = new StringBuilder("v_bool(" + f + "(" + (x.primed ? "s1" : "s0"));
      for (String v : lv) c.append(", ").append(v.endsWith("->memo") ? v.substring(0, v.length() - 6) : v);
      return c.append("))").toString();
    }
    default:
      throw refuse("builtin " + n.getOperator().getName(), n);
    }
  }

  void loopsCapture(StringBuilder o, FormalParamNode[][] ps, ExprNode[] bs, boolean[] tup, Ctx[] cx, String[] elemVar, String[] slots, Body body) {
    int bctx = boundCtx;
    boundCtx = 0;
    String s = nm("_s"), i = nm("_i"), e = nm("_x");
    ExprOrOpArgNode da = domArg(bs[0], cx[0]);
    String dv = null;
    if (da != null) {
      String dk = nm("_dk");
      o.append("{ V ").append(s).append(" = ").append(ev(da, cx[0])).append("; if (VK(").append(s).append(") != K_FCN) fcn_domain(").append(s).append("); const V *").append(dk).append(" = tl_fkeys(").append(s).append(")");
      if (!tup[0] && pure(da, new HashSet<>(), SIDE_EFFECTS)) {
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
      o.append("{ V ").append(s).append(" = set_bound(").append(ev(bs[0], cx[0])).append(", ").append(bctx).append("); for (uint32_t ").append(i).append(" = 0; ")
       .append(i).append(" < VN(").append(s).append("); ").append(i).append("++) { V ").append(e).append(" = VD(").append(s).append(")[").append(i).append("]; ");
    }
    Ctx saved = cx[0];
    if (tup[0]) {
      FormalParamNode[] t = ps[0];
      o.append("if (VK(").append(e).append(") != K_FCN || !VSEQ(").append(e).append(") || VN(").append(e).append(") != ").append(t.length).append(") tl_fail(75, tl_msgs[TL_MSG_ARG_MISMATCH]); ");
      Ctx c = cx[0].live(e);
      for (int k = 0; k < t.length; k++) {
        String tv = nm("_t");
        o.append("V ").append(tv).append(" = VD(").append(e).append(")[").append(t.length + k).append("]; ");
        c = c.bindVal(t[k], tv);
      }
      cx[0] = c;
    } else if (dv != null) {
      cx[0] = saved.env(saved.env.with(ps[0][0], new BVal(e, elemTy(bs[0], saved), da, saved.env, saved.primed, dv))).live(e, dv);
    } else if (da == null && !saved.init && levelOfNode(bs[0]) <= 1 && pure(bs[0], new HashSet<>(), SIDE_EFFECTS)) {
      cx[0] = saved.env(saved.env.with(ps[0][0], new BVal(e, elemTy(bs[0], saved), null, null, false, null, bs[0], saved.env, saved.primed, s, i, saved.scope, null, null, -1))).live(e);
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

  int recActDepth = 0, nra = 0;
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

  final Set<OpDefNode> rpStack = new HashSet<>();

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
    if (actPreds != null) {
      Integer aid = actPreds.get(n);
      if (aid != null) {
        o.append("tl_actseq++;");
        if (!inAct) {
          o.append(" TL_ACT(").append(aid).append(");");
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
      if (enteredAct) { inAct = false; curActId = -1; }
    }
  }

  void actBody(SemanticNode n, Ctx x, K k, StringBuilder o) {
    if (n.getKind() == LabelKind) { act(((LabelNode) n).getBody(), x, k, o); return; }
    if (n.getKind() == SubstInKind) { SubstInNode s = (SubstInNode) n; act(s.getBody(), pushSubst(s, x), k, o); return; }
    if (n.getKind() == LetInKind) {
      LetInNode l = (LetInNode) n;
      Ctx c = x;
      o.append("{\n");
      Set<SymbolNode> stLets = !x.init ? strict(l.getBody()) : Set.of();
      boolean noBr = !x.init && !hasActBranch(l.getBody());
      boolean allAsgn = vars.length == 0 || vars.length <= 63 && x.mustAssign == ((1L << vars.length) - 1L);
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
          Lay sk = !md && noBr && stLets.contains(d) && d.getBody() != null && levelOfNode(d.getBody()) < 2 ? shapeOf(d.getBody(), c, 0) : null;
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
          if (!md && stLets.contains(d) && d.getBody() != null && levelOfNode(d.getBody()) < 2 && loc(d.getBody(), c) == null && shapeOf(d.getBody(), c, 0) == null) {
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
      return;
    }
    if (n.getKind() != OpApplKind) { guard(n, x, k, o); return; }
    OpApplNode a = (OpApplNode) n;
    SymbolNode op = a.getOperator();
    ExprOrOpArgNode[] g = a.getArgs();
    if (op instanceof FormalParamNode fp && g.length == 0) {
      Bind b = x.env.get(fp);
      if (b instanceof BExpr e) { act(e.e(), x.withSubst(e.env(), e.subst()), k, o); return; }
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
        if (sb instanceof BSubstOp bso && bso.arg() instanceof OpArgNode on) {
          if (on.getOp() instanceof OpDeclNode sd && sd.getKind() == ConstantDeclKind && tool.lookup(sd, Context.Empty, false) instanceof OpDefNode od
              && od.getArity() == g.length && od.getKind() == UserDefinedOpKind && !od.getInRecursive() && Math.max(levelOf(od), a.getLevel()) >= (x.init ? 1 : 2)) {
            inlineAct(od, new Env(null), bso.subst(), g, x, k, o, n);
            return;
          }
          if (on.getOp() instanceof OpDefNode od && BuiltInOPs.getOpCode(od.getName()) == 0 && !isStd(od)) {
            Bind lfb = bso.env().get(od);
            if (lfb instanceof BLetFn lf && !lf.def().getInRecursive() && lf.def().getArity() == g.length) {
              inlineAct(lf.def(), lf.env(), lf.subst(), g, x, k, o, n);
              return;
            }
            Object lo = tool.lookup(od, Context.Empty, false);
            OpDefNode dd = lo instanceof OpDefNode ood ? ood : od;
            if (dd.getKind() == UserDefinedOpKind && !dd.getInRecursive() && dd.getArity() == g.length) {
              inlineAct(dd, new Env(null), bso.subst(), g, x, k, o, n);
              return;
            }
          }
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
    switch (oc) {
    case OPCODE_cl: case OPCODE_land: conj(g, 0, x, k, o); return;
    case OPCODE_dl: case OPCODE_lor: {
      List<ExprOrOpArgNode> bs = new ArrayList<>();
      for (ExprOrOpArgNode b : g) collectDisj(b, bs);
      K kk = bs.size() > 1 ? lift(k, x) : k;
      for (ExprOrOpArgNode b : bs) {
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
      tlcLoops(inner, ps, bs, tup, cx, null, () -> {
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
        o.append(rel(rm, x.live)).append("}\n}\n").append(t).append("[").append(i).append("] = VNONE; }\n");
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
      if (x.init) {
        if (canInitAssign(g[0], x, new HashSet<>(), 0)) { initForall(a, x, k, o); return; }
        guard(n, x, k, o);
        return;
      }
      if (levelOfNode(g[0]) >= 2) throw refuse("\\A over an action", n);
      guard(n, x, k, o);
      return;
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

  boolean initActRef(SemanticNode n, OpDefNode d) {
    if (n instanceof LabelNode l) return initActRef(l.getBody(), d);
    if (n instanceof LetInNode l) return initActRef(l.getBody(), d);
    if (!(n instanceof OpApplNode a)) return false;
    if (a.getOperator() == d) return a.getArgs().length == 0;
    if (!(a.getOperator() instanceof OpDefNode od)) return false;
    ExprOrOpArgNode[] g = a.getArgs();
    switch (BuiltInOPs.getOpCode(od.getName())) {
    case OPCODE_cl: case OPCODE_land: case OPCODE_dl: case OPCODE_lor:
      for (ExprOrOpArgNode b : g) if (initActRef(b, d)) return true;
      return false;
    case OPCODE_be: case OPCODE_bf: case OPCODE_nop: return initActRef(g[0], d);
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
    if (op instanceof FormalParamNode fp && g.length == 0) {
      Bind b = x.env.get(fp);
      if (b instanceof BExpr e) return canInitAssign(e.e(), x.withSubst(e.env(), e.subst()), seen, depth + 1);
      return false;
    }
    if (op instanceof OpDeclNode cd) {
      Bind sb = lookupSubst(cd, x);
      if (sb != null) {
        if (g.length == 0 && sb instanceof BSubst bs) return canInitAssign(bs.e(), x.withSubst(bs.env(), bs.subst()), seen, depth + 1);
        if (sb instanceof BSubstOpDef bsd && !bsd.def().getInRecursive() && bsd.def().getArity() == g.length)
          return canInitAssignOp(bsd.def(), bsd.env(), bsd.subst(), g, x, seen, depth + 1);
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

  void initForall(OpApplNode a, Ctx x, K k, StringBuilder o) {
    FormalParamNode[][] ps = a.getBdedQuantSymbolLists();
    ExprNode[] bs = a.getBdedQuantBounds();
    boolean[] tup = a.isBdedQuantATuple();
    int G = bs.length;
    String fn = "bf" + (nk++);
    String st = fn + "_t";
    List<String> capLive = new ArrayList<>(x.live);
    protos.append("typedef struct { V bs[").append(G).append("]; uint64_t n; uint64_t i; void (*kf)(V *, V *, void *); void *kc; ");
    for (int i = 0; i < capLive.size(); i++) {
      String v = capLive.get(i);
      protos.append(v.endsWith("->memo") ? "tl_th *f" + i + "; " : "V f" + i + "; ");
    }
    protos.append("} ").append(st).append(";\n");
    protos.append("static void ").append(fn).append("(V *s0, V *s1, void *_kc0);\n");

    int outerSite = curSite;
    StringBuilder bb = new StringBuilder();
    bb.append("  (void)s0; (void)s1;\n");
    bb.append("  ").append(st).append(" *_cs = (").append(st).append(" *)_kc0;\n");
    bb.append("  if (_cs->i == _cs->n) { _cs->kf(s0, s1, _cs->kc); return; }\n");
    bb.append("  ").append(st).append(" _nx = *_cs; _nx.i = _cs->i + 1;\n");
    bb.append("  void (*_kf)(V *, V *, void *) = ").append(fn).append("; void *_kc = &_nx; (void)_kf; (void)_kc;\n");
    for (int i = 0; i < capLive.size(); i++) {
      String v = capLive.get(i);
      if (v.endsWith("->memo")) {
        String tn = v.substring(0, v.length() - 6);
        bb.append("  tl_th *").append(tn).append(" = _cs->f").append(i).append("; (void)").append(tn).append(";\n");
      } else {
        bb.append("  V ").append(v).append(" = _cs->f").append(i).append("; (void)").append(v).append(";\n");
      }
    }
    bb.append("  uint64_t _q = _cs->i == 0 ? 0 : _cs->n - _cs->i;\n");
    int totalFactors = 0;
    for (int gi = 0; gi < G; gi++) totalFactors += tup[gi] ? 1 : ps[gi].length;
    Ctx bc = x.unknownAssign(++fnScope);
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
    bodies.append("static void ").append(fn).append("(V *s0, V *s1, void *_kc0) {\n").append(bb).append("}\n");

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
    String bfVar = nm("_bf");
    o.append(st).append(" ").append(bfVar).append(" = { { ");
    for (int gi = 0; gi < G; gi++) o.append(gi > 0 ? ", " : "").append(bvs[gi]);
    o.append(" }, ").append(tot).append(", 0, ").append(kfName).append(", ").append(kcExpr);
    for (String v : capLive) o.append(", ").append(v.endsWith("->memo") ? v.substring(0, v.length() - 6) : v);
    o.append(" };\n");
    o.append(fn).append("(s0, s1, &").append(bfVar).append(");\n");
    if (!(k instanceof TailRecK)) o.append("TL_SITE(").append(outerSite).append(");\n");
    o.append("}\n");
  }

  static int levelOf(OpDefNode d) { return d.getBody() == null ? 0 : d.getBody().getLevel(); }
  static int levelOfNode(ExprOrOpArgNode e) { return e instanceof LevelNode l ? l.getLevel() : 0; }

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
          if (boxedMode) return "veq(RVB(s1, " + vi + "), RVB(s0, " + vi + "))";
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

  void unchangedList(ExprOrOpArgNode[] g, int i, Ctx x, K k, StringBuilder o) {
    if (i == g.length) { k.emit(o, x); return; }
    unchanged(g[i], x, (oo, y) -> unchangedList(g, i + 1, x.merge(y), k, oo), o);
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
    List<Univ> comps;
    List<tlc2.value.impl.Value> vals;
    List<String> elemCode;
    Univ(int id, boolean ints, long lo, int n, List<String> at) { this.id = id; this.ints = ints; this.lo = lo; this.n = n; this.at = at; }
    boolean hasMv() {
      if (ints) return false;
      if (comps != null) { for (Univ c : comps) if (c.hasMv()) return true; return false; }
      if (vals != null) { for (tlc2.value.impl.Value v : vals) if (valueHasMv(v)) return true; return false; }
      for (String a : at) if (a.startsWith("M")) return true;
      return false;
    }
    boolean has(Univ o) {
      if (comps != null || o.comps != null || vals != null || o.vals != null) return o == this;
      if (o.ints != ints) return false;
      if (ints) return o.n == 0 || (o.lo >= lo && o.lo + o.n <= lo + n);
      return at.containsAll(o.at);
    }
    int pos(String a) { return at.indexOf(a); }
    String elem(int k) {
      if (elemCode != null) return elemCode.get(k);
      if (comps != null) {
        StringBuilder b = new StringBuilder("({ V _te[" + comps.size() + "]; ");
        int r = k;
        String[] es = new String[comps.size()];
        for (int c = comps.size() - 1; c >= 0; c--) { es[c] = comps.get(c).elem(r % comps.get(c).n); r /= comps.get(c).n; }
        for (int c = 0; c < es.length; c++) b.append("_te[").append(c).append("] = ").append(es[c]).append("; ");
        return b.append("mk_seq(_te, ").append(comps.size()).append("); })").toString();
      }
      return ints ? "v_int(" + (lo + k) + ")" : a2v(at.get(k));
    }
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

  static final class PackU {
    final int id, n;
    final List<Long> ints;
    final long lo;
    final boolean contig;
    final List<String> atoms;
    final int falseIdx, trueIdx;
    PackU(int id, List<Long> ints, long lo, boolean contig, List<String> atoms, int falseIdx, int trueIdx) {
      this.id = id;
      this.ints = ints;
      this.lo = lo;
      this.contig = contig;
      this.atoms = atoms;
      this.falseIdx = falseIdx;
      this.trueIdx = trueIdx;
      this.n = ints.size() + atoms.size() + (falseIdx >= 0 ? 1 : 0) + (trueIdx >= 0 ? 1 : 0);
    }
  }

  final List<Univ> univs = new ArrayList<>();
  final Map<String, Univ> univByKey = new HashMap<>();
  final List<PackU> packUs = new ArrayList<>();
  final Map<String, PackU> packUByKey = new HashMap<>();
  final Map<String, String> atomText = new HashMap<>();
  Ty[] vty;
  PackU[] vpack;
  boolean hasCons, hasSym;
  boolean boxedMode = NOFAST;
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

  static boolean valueHasMv(tlc2.value.impl.Value v) {
    if (v instanceof ModelValue) return true;
    if (v instanceof TupleValue tv) { for (tlc2.value.impl.Value e : tv.elems) if (valueHasMv(e)) return true; return false; }
    if (v instanceof RecordValue rv) { for (tlc2.value.impl.Value e : rv.values) if (valueHasMv(e)) return true; return false; }
    if (v instanceof SetEnumValue se) { for (int i = 0; i < se.elems.size(); i++) if (valueHasMv(se.elems.elementAt(i))) return true; return false; }
    if (v instanceof FcnRcdValue fv) {
      if (fv.domain != null) for (tlc2.value.impl.Value e : fv.domain) if (valueHasMv(e)) return true;
      for (tlc2.value.impl.Value e : fv.values) if (valueHasMv(e)) return true;
    }
    return false;
  }

  static boolean valueSupported(tlc2.value.impl.Value v) {
    if (v instanceof BoolValue || v instanceof IntValue || v instanceof StringValue || v instanceof ModelValue) return true;
    if (v instanceof TupleValue tv) { for (tlc2.value.impl.Value e : tv.elems) if (!valueSupported(e)) return false; return true; }
    if (v instanceof RecordValue rv) { for (tlc2.value.impl.Value e : rv.values) if (!valueSupported(e)) return false; return true; }
    if (v instanceof SetEnumValue se) { for (int i = 0; i < se.elems.size(); i++) if (!valueSupported(se.elems.elementAt(i))) return false; return true; }
    if (v instanceof FcnRcdValue fv) {
      if (fv.domain != null) for (tlc2.value.impl.Value e : fv.domain) if (!valueSupported(e)) return false;
      for (tlc2.value.impl.Value e : fv.values) if (!valueSupported(e)) return false;
      return true;
    }
    return false;
  }

  Univ univVals(List<tlc2.value.impl.Value> vs) {
    StringBuilder k = new StringBuilder("v").append(vs.size()).append(":");
    for (tlc2.value.impl.Value e : vs) k.append(e.getClass().getSimpleName()).append(":").append(e.toString()).append(";");
    Univ u = univByKey.get(k.toString());
    if (u == null) {
      List<String> ec = new ArrayList<>(vs.size());
      for (tlc2.value.impl.Value e : vs) ec.add(value(e, null));
      u = new Univ(univs.size(), false, 0, vs.size(), null);
      u.vals = vs;
      u.elemCode = ec;
      univs.add(u);
      univByKey.put(k.toString(), u);
    }
    return u;
  }

  Univ setUnivTS(tlc2.value.impl.Value v, int max) {
    Univ u = setUniv(v, max);
    if (u != null) return u;
    Univ du = domUniv(v);
    if (du != null && du.n <= max) return du;
    if (v instanceof Enumerable en && !(v instanceof SetEnumValue) && !(v instanceof IntervalValue)) {
      try {
        if (en.size() > max) return null;
        v = (tlc2.value.impl.Value) v.toSetEnum();
      } catch (Throwable t) {
        return null;
      }
    }
    if (!(v instanceof SetEnumValue se) || !safeNormalize(se)) return null;
    int n = se.elems.size();
    if (n == 0 || n > max) return null;
    u = setUniv(se, max);
    if (u != null) return u;
    List<tlc2.value.impl.Value> vs = new ArrayList<>(n);
    for (int i = 0; i < n; i++) {
      tlc2.value.impl.Value e = se.elems.elementAt(i);
      if (!valueSupported(e)) return null;
      vs.add(e);
    }
    return univVals(vs);
  }

  Univ setUniv(tlc2.value.impl.Value v, int max) {
    if (v instanceof IntervalValue iv) {
      if ((long) iv.high - iv.low + 1 > max || iv.high < iv.low) return null;
      return univInts(iv.low, iv.high);
    }
    if (!(v instanceof SetEnumValue se) || !safeNormalize(se)) return null;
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

  PackU packUniv(tlc2.value.impl.Value v) {
    if (NOFAST || hasSym || !(v instanceof SetEnumValue se) || !safeNormalize(se)) return null;
    int n = se.elems.size();
    if (n == 0 || n > 256) return null;
    TreeSet<Long> iset = new TreeSet<>();
    TreeSet<String> aset = new TreeSet<>(this::atomCmp);
    boolean hasF = false, hasT = false;
    for (int i = 0; i < n; i++) {
      tlc2.value.impl.Value e = se.elems.elementAt(i);
      if (e instanceof IntValue iv) {
        if (iv.val < -67108864L || iv.val > 67108863L) return null;
        iset.add((long) iv.val);
      } else if (e instanceof BoolValue bv) {
        if (bv.val) hasT = true; else hasF = true;
      } else {
        String a = atomOf(e);
        if (a == null) return null;
        aset.add(a);
      }
    }
    List<Long> ints = new ArrayList<>(iset);
    List<String> atoms = new ArrayList<>(aset);
    long lo = ints.isEmpty() ? 0L : ints.get(0);
    boolean contig = !ints.isEmpty() && ints.get(ints.size() - 1) - lo + 1 == ints.size();
    String k = "p:" + ints + ":" + atoms + ":" + hasF + ":" + hasT;
    PackU u = packUByKey.get(k);
    if (u == null) {
      int bi = ints.size() + atoms.size();
      int fi = hasF ? bi++ : -1;
      int ti = hasT ? bi : -1;
      u = new PackU(packUs.size(), ints, lo, contig, atoms, fi, ti);
      packUs.add(u);
      packUByKey.put(k, u);
    }
    return u;
  }

  void deriveTypes() {
    boxCount = new int[vars.length];
    writes = new int[vars.length];
    vty = new Ty[vars.length];
    vpack = new PackU[vars.length];
    vlay = new Lay[vars.length];
    vsrc = new ExprOrOpArgNode[vars.length];
    vbase = new int[vars.length];
    for (int i = 0; i < vars.length; i++) vbase[i] = i;
    nslots = vars.length;
    hasCons = tool.getModelConstraints().length > 0 || tool.getActionConstraints().length > 0;
    String[] st = tool.getModelConfig().getSymmetry() == null || tool.getModelConfig().getSymmetry().isEmpty() ? null : new String[0];
    hasSym = st != null;
    Action[] invs = tool.getInvariants();
    if (NOFAST || tool.getImpliedTemporals().length > 0 && st != null) return;
    try {
      for (Action a : invs) if (a.con == Context.Empty) collectTypes(unlabel(a.pred), new HashSet<>());
    } catch (Refuse r) {
      throw r;
    } catch (RuntimeException e) {
      Arrays.fill(vty, null);
      Arrays.fill(vlay, null);
      Arrays.fill(vpack, null);
      Arrays.fill(vsrc, null);
      return;
    }
    if (st != null) {
      Set<String> dom = symDomain();
      for (int i = 0; i < vty.length; i++) {
        Ty t = vty[i];
        if (t == null || dom == null) { if (dom == null) vty[i] = null; continue; }
        Univ u = t.k == TE || t.k == TS ? t.fixed : null;
        if (u != null && !closedUnder(u, dom)) vty[i] = null;
      }
      for (int i = 0; i < vty.length; i++) if (vlay[i] != null && (dom == null || !layClosed(vlay[i], dom))) vlay[i] = null;
    }
    int b = 0;
    for (int i = 0; i < vars.length; i++) { vbase[i] = b; b += agg(i) ? vlay[i].n : 1; }
    nslots = b;
  }

  Set<String> symDomain() {
    String sym = tool.getModelConfig().getSymmetry();
    for (OpDefNode od : tool.getSpecProcessor().getRootModule().getOpDefs()) {
      if (!od.getName().toString().equals(sym) || od.getArity() != 0) continue;
      tlc2.value.impl.Value v = constEval(od.getBody());
      if (!(v instanceof Enumerable en)) return null;
      Set<String> d = new HashSet<>();
      try {
        ValueEnumeration it = en.elements();
        for (tlc2.value.impl.Value f; (f = it.nextElement()) != null;) {
          if (!(f instanceof FcnRcdValue fr)) return null;
          for (tlc2.value.impl.Value k : fr.domain) { String a = atomOf(k); if (a == null) return null; d.add(a); }
        }
      } catch (RuntimeException e) {
        return null;
      }
      return d;
    }
    return null;
  }

  void collectTypes(SemanticNode n, Set<OpDefNode> seen) {
    if (n instanceof LabelNode l) { collectTypes(l.getBody(), seen); return; }
    if (n instanceof SubstInNode s) { if (isSimpleSubst(s, null)) collectTypes(s.getBody(), seen); return; }
    if (!(n instanceof OpApplNode a)) return;
    SymbolNode op = a.getOperator();
    ExprOrOpArgNode[] g = a.getArgs();
    if (!(op instanceof OpDefNode d)) return;
    int oc = BuiltInOPs.getOpCode(d.getName());
    if (oc == OPCODE_cl || oc == OPCODE_land) { for (ExprOrOpArgNode x : g) collectTypes(x, seen); return; }
    if (oc == OPCODE_in || oc == OPCODE_subseteq) {
      if (!(g[0] instanceof OpApplNode l) || !(l.getOperator() instanceof OpDeclNode v) || v.getKind() != VariableDeclKind || l.getArgs().length > 0) return;
      Integer io = varIndex.get(v);
      if (io == null) return;
      int i = io;
      if (vty[i] != null || vpack[i] != null || vlay[i] != null || levelOfNode(g[1]) != 0) return;
      if (oc == OPCODE_in) {
        deriveScalar(i, g[1], false);
        if (vty[i] == null && vpack[i] == null && !demoted.contains(i)) { Lay ly = layOf(g[1], 0); if (ly.kind != LLEAF) { vlay[i] = ly; vsrc[i] = g[1]; } }
        return;
      }
      deriveScalar(i, g[1], true);
      return;
    }
    if (oc != 0 || g.length > 0 || d.getKind() != UserDefinedOpKind || isStd(d)) return;
    Object o = tool.lookup(d, Context.Empty, false);
    OpDefNode dd = o instanceof OpDefNode od ? od : d;
    if (dd.getBody() == null || dd.getArity() != 0 || !seen.add(dd)) return;
    collectTypes(dd.getBody(), seen);
  }

  void deriveScalar(int i, ExprOrOpArgNode s, boolean sub) {
    if (!sub && s instanceof OpApplNode sa && sa.getOperator() instanceof OpDefNode sd && BuiltInOPs.getOpCode(sd.getName()) == OPCODE_subset) { sub = true; s = sa.getArgs()[0]; }
    tlc2.value.impl.Value val = constEval(s);
    if (val == null) return;
    if (sub) {
      Univ u = setUnivTS(val, MAXVU);
      if (u != null) vty[i] = new Ty(TS, 0, 0, u, u);
      return;
    }
    if (val instanceof SetEnumValue se) {
      if (!safeNormalize(se)) return;
      if (se.elems.size() == 2 && se.elems.elementAt(0) instanceof BoolValue && se.elems.elementAt(1) instanceof BoolValue) { vty[i] = T_BOOL; return; }
    }
    Univ u = setUniv(val, 1 << 16);
    if (u == null) {
      PackU pu = packUniv(val);
      if (pu != null) { vpack[i] = pu; vsrc[i] = s; }
      return;
    }
    if (u.ints) { if (u.lo >= Integer.MIN_VALUE && u.lo + u.n - 1 <= Integer.MAX_VALUE) vty[i] = new Ty(TI, u.lo, u.lo + u.n - 1, null, null); }
    else vty[i] = new Ty(TE, 0, 0, u, u);
  }

  boolean typed(int i) { return vty != null && vty[i] != null; }

  String rawType(int i) {
    Ty t = vty[i];
    return t.k == TS ? "uint64_t" : t.k == TI ? "int64_t" : t.k == TB ? "int" : "uint32_t";
  }

  String readTyped(int vi, Ctx x) {
    Ty t = vty[vi];
    int i = vbase[vi];
    if (!x.primed && x.s0Known) {
      switch (t.k) {
      case TB: return "((int)s0[" + i + "])";
      case TI: return t.lo == 0 ? "((int64_t)s0[" + i + "])" : "((int64_t)s0[" + i + "] + " + t.lo + "ll)";
      default: return "((" + rawType(vi) + ")s0[" + i + "])";
      }
    }
    String s = x.primed ? "s1" : "s0";
    boolean chk = x.primed || x.init;
    switch (t.k) {
    case TB: return chk ? "TRB(" + s + ", " + i + ")" : "((int)RV(" + s + ", " + i + "))";
    case TI: return chk ? "TRI(" + s + ", " + i + ", " + t.lo + "ll)" : "((int64_t)RV(" + s + ", " + i + ") + " + t.lo + "ll)";
    default: return chk ? "((" + rawType(vi) + ")TRC(" + s + ", " + i + "))" : "((" + rawType(vi) + ")RV(" + s + ", " + i + "))";
    }
  }

  String boxRaw(int i, String r) { return boxRawT(vty[i], r); }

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
      if (t.k == TI && v.t.k == TI) {
        if (v.t.lo >= t.lo && v.t.hi <= Integer.MAX_VALUE && v.t.hi - t.lo < 0x7FFFFFFFL)
          return t.lo == 0 ? "(V)(" + v.c + ")" : "(V)((" + v.c + ") - " + t.lo + "ll)";
        return "tl_rawi(" + v.c + ", " + t.lo + "ll, &" + side + ")";
      }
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
      if (v instanceof SetEnumValue se) {
        try { se.normalize(); } catch (util.Assert.TLCRuntimeException e) { return null; }
        if (se.elems.size() == 0) return emptySet();
      }
      Univ el = setUniv(v, MAXU);
      if (el == null) return null;
      List<String> at = new ArrayList<>();
      List<Long> is = new ArrayList<>();
      tlc2.value.impl.Value sv = v instanceof IntervalValue ? (tlc2.value.impl.Value) ((IntervalValue) v).toSetEnum() : v;
      SetEnumValue se = (SetEnumValue) sv;
      if (!safeNormalize(se)) return null;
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

  TX txUniv(Univ el) {
    if (el.n > MAXU) return null;
    return new TX(new Ty(TS, 0, 0, el, null), null, w -> {
      if (!w.has(el)) return null;
      if (w == el) return "((uint64_t)" + Long.toUnsignedString(el.n == 64 ? -1L : (1L << el.n) - 1L) + "ull)";
      long m = 0;
      for (int k = 0; k < el.n; k++) m |= 1L << (el.ints ? el.lo + k - w.lo : w.pos(el.at.get(k)));
      return "((uint64_t)" + Long.toUnsignedString(m) + "ull)";
    });
  }

  TX emptySet() { return new TX(new Ty(TS, 0, 0, null, null), null, u -> "((uint64_t)0)"); }

  final Map<OpDefNode, Optional<tlc2.value.impl.Value>> foldMemo = new HashMap<>();
  static final Set<String> IMPURE = Set.of("Print", "PrintT", "Assert", "TLCSet", "TLCGet", "RandomElement", "JavaTime", "TLCEval");

  boolean pure(SemanticNode n, Set<OpDefNode> seen) { return pure(n, seen, IMPURE); }

  static final Set<String> SIDE_EFFECTS = Set.of("Print", "PrintT", "TLCSet", "TLCGet", "RandomElement", "JavaTime");

  boolean pure(SemanticNode n, Set<OpDefNode> seen, Set<String> bad) {
    if (n instanceof LabelNode l) return pure(l.getBody(), seen, bad);
    if (n instanceof SubstInNode s) {
      if (!pure(s.getBody(), seen, bad)) return false;
      for (Subst u : s.getSubsts()) if (!pure(u.getExpr(), seen, bad)) return false;
      return true;
    }
    if (n instanceof LetInNode l) {
      for (OpDefNode d : l.getLets()) if (d.getBody() != null && !pure(d.getBody(), seen, bad)) return false;
      return pure(l.getBody(), seen, bad);
    }
    if (!(n instanceof OpApplNode a)) return true;
    SymbolNode op = a.getOperator();
    if (bad.contains(op.getName().toString())) return false;
    if (op instanceof OpDefNode d && d.getKind() == UserDefinedOpKind && d.getBody() != null && seen.add(d) && !pure(d.getBody(), seen, bad)) return false;
    for (ExprOrOpArgNode g : a.getArgs()) if (g != null && !pure(g, seen, bad)) return false;
    ExprNode[] bs = a.getBdedQuantBounds();
    if (bs != null) for (ExprNode b : bs) if (!pure(b, seen, bad)) return false;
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
    if (b instanceof BLoc l) return l.l().lay.kind == LLEAF && l.l().lay.t != null ? txOfRaw(l.l().lay.t, readSlot(l.l()), !l.l().chk) : null;
    if (b instanceof BVal v && v.t() != null) {
      Ty t = v.t();
      switch (t.k) {
      case TB: return txBool("((int)(" + v.c() + "))");
      case TI: return txInt("int_of(" + v.c() + ")", t.lo, t.hi);
      case TE: return txEnum("AIX(" + v.c() + ")", t.el);
      default: return null;
      }
    }
    if (b instanceof BExpr e) { TX r = tv(e.e(), x.withSubst(e.env(), e.subst())); return r == null || (r.c != null && r.c.length() > 300) ? null : r; }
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
    case AtNodeKind: return x.at == null ? null : atTx.get(x.at);
    case LabelKind: return tv(((LabelNode) n).getBody(), x);
    case SubstInKind: {
      SubstInNode s = (SubstInNode) n;
      return tv(s.getBody(), pushSubst(s, x));
    }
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
      if (x.primed && isEnAbstractVar(d, x)) return null;
      Bind sb = lookupSubst(d, x);
      if (sb != null) {
        if (sb instanceof BSubst bs) return tv(bs.e(), x.withSubst(bs.env(), bs.subst()));
        return null;
      }
      if (d.getKind() == VariableDeclKind) {
        Integer i = varIndex.get(d);
        if (i == null || !typed(i)) return null;
        Ty t = vty[i];
        String c = readTyped(i, x);
        switch (t.k) {
        case TB: return txBool(c);
        case TI: return txInt(c, x.primed || x.init ? Long.MIN_VALUE : t.lo, x.primed || x.init ? Long.MAX_VALUE : t.hi);
        case TE: return txEnum(c, x.primed || x.init ? null : t.fixed);
        default: { Univ u = t.fixed; return new TX(new Ty(TS, 0, 0, u, u), null, w -> w == u ? c : null); }
        }
      }
      if (d.getKind() == ConstantDeclKind) {
        Object o = tool.lookup(d, Context.Empty, false);
        if (o instanceof tlc2.value.impl.Value v) return constTx(v);
        if (o instanceof OpDefNode od && od.getArity() == 0 && constDef(od)) { tlc2.value.impl.Value v = fold(od); return v == null ? null : constTx(v); }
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
    if (x.env.get(d) != null) return g.length == 0 && x.env.get(d) instanceof BLoc ? tvBind(x.env.get(d), x) : null;
    if (isStd(d)) return tvStd(d, g, x);
    if (x.subst != null) return null;
    Object o = tool.lookup(d, Context.Empty, false);
    OpDefNode dd = o instanceof OpDefNode od ? od : d;
    if (o instanceof tlc2.value.impl.Value v) return g.length == 0 ? constTx(v) : null;
    if (dd.getKind() != UserDefinedOpKind || dd.getInRecursive() || dd.getBody() == null) return null;
    if (g.length == 0 && constDef(dd)) { tlc2.value.impl.Value v = fold(dd); return v == null ? null : constTx(v); }
    FormalParamNode[] ps = dd.getParams();
    if (ps.length != g.length) return null;
    Env e = new Env(null);
    for (int i = 0; i < ps.length; i++) {
      if (ps[i].getArity() > 0) return null;
      TX a = tv(g[i], x);
      if (a == null) {
        Loc l = loc(g[i], x);
        if (l == null || l.lay.kind == LLEAF) return null;
        e.m.put(ps[i], new BLoc(l));
        continue;
      }
      if ((a.c != null && a.c.length() > 300) || boxTx(a) == null) return null;
      e.m.put(ps[i], new BTyped(a));
    }
    if (inlining > 8) return null;
    inlining++;
    try {
      TX r = tv(dd.getBody(), new Ctx(e, x.primed, x.init, null, x.live, -1L, 0L, x.scope));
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
      if (a.t.lo >= Integer.MIN_VALUE && a.t.hi <= Integer.MAX_VALUE && b.t.lo >= Integer.MIN_VALUE && b.t.hi <= Integer.MAX_VALUE) {
        if (s.equals("+")) {
          long lo = a.t.lo + b.t.lo, hi = a.t.hi + b.t.hi;
          if (lo >= Integer.MIN_VALUE && hi <= Integer.MAX_VALUE) return txInt("(" + a.c + " + " + b.c + ")", lo, hi);
        } else if (s.equals("-")) {
          long lo = a.t.lo - b.t.hi, hi = a.t.hi - b.t.lo;
          if (lo >= Integer.MIN_VALUE && hi <= Integer.MAX_VALUE) return txInt("(" + a.c + " - " + b.c + ")", lo, hi);
        }
      }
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
    if (f != null) return f.n <= 64 ? f : null;
    Univ ea = a.t.el, eb = b == null ? null : b.t.el;
    if (ea == null) return eb != null ? (eb.n <= 64 ? eb : null) : univAtoms(List.of());
    if (eb == null || ea.has(eb)) return ea.n <= 64 ? ea : null;
    if (eb.has(ea)) return eb.n <= 64 ? eb : null;
    if (ea.ints != eb.ints) return null;
    if (ea.ints) {
      long lo = Math.min(ea.lo, eb.lo), hi = Math.max(ea.lo + ea.n, eb.lo + eb.n) - 1;
      return hi - lo + 1 <= MAXU ? univInts(lo, hi) : null;
    }
    if (ea.at == null || eb.at == null) return null;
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
    if (a.at == null || b.at == null) return null;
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
    case OPCODE_fa: {
      TX tl = tvLoc(n, x);
      if (tl != null) return tl;
      if (g.length == 2 && g[1].getKind() == NumeralKind && ((NumeralNode) g[1]).bigVal() == null) {
        int ci = ((NumeralNode) g[1]).val();
        BVal bv = resolveBVal(g[0], x.env, 0);
        if (bv != null && bv.idxUniv() != null && bv.idxUniv().comps != null && bv.idxScope() == x.scope
            && ci >= 1 && ci <= bv.idxUniv().comps.size()) {
          List<Univ> comps = bv.idxUniv().comps;
          int stride = 1;
          for (int k = ci; k < comps.size(); k++) stride *= comps.get(k).n;
          Univ cu = comps.get(ci - 1);
          String idx = stride == 1 ? bv.idxVar() : "(" + bv.idxVar() + " / " + stride + "u)";
          if (ci > 1) idx = "(" + idx + " % " + cu.n + "u)";
          if (cu.ints) return txInt("((int64_t)" + idx + " + " + cu.lo + "ll)", cu.lo, cu.lo + cu.n - 1);
          if (cu.at != null) return txEnum("U" + cu.id + "a[" + idx + "]", cu);
        }
      }
      return null;
    }
    case OPCODE_rs: return tvLoc(n, x);
    case OPCODE_bc: {
      FormalParamNode[][] ps = n.getBdedQuantSymbolLists();
      ExprNode[] bs = n.getBdedQuantBounds();
      boolean[] tup = n.isBdedQuantATuple();
      if (ps != null && ps.length == 1 && !tup[0] && ps[0].length == 1) {
        Ty et = elemTy(bs[0], x);
        if (et != null && et.k == TE) return txEnum("AIX(" + ev(n, x) + ")", et.el);
        if (et != null && et.k == TI) return txInt("int_of(" + ev(n, x) + ")", et.lo, et.hi);
      }
      return null;
    }
    case OPCODE_sso: {
      if (!hasAnyTyped()) return null;
      FormalParamNode[][] ps = n.getBdedQuantSymbolLists();
      ExprNode[] bs = n.getBdedQuantBounds();
      boolean[] tup = n.isBdedQuantATuple();
      if (ps == null || ps.length != 1 || tup[0] || ps[0].length != 1) return null;
      TX base = tv(bs[0], x);
      Univ u = base != null && base.t.k == TS ? (base.t.fixed != null ? base.t.fixed : base.t.el) : exactConstUniv(bs[0]);
      if (u == null || u.n == 0 || u.n > 64) return null;
      String bm = base != null && base.t.k == TS ? base.r.apply(u) : "((uint64_t)" + Long.toUnsignedString(u.n == 64 ? -1L : (1L << u.n) - 1L) + "ull)";
      if (bm == null) return null;
      Ty et = u.comps != null || u.vals != null ? null : u.ints ? tInt(u.lo, u.lo + u.n - 1) : new Ty(TE, 0, 0, u, null);
      Univ fx = base != null && base.t.k == TS ? base.t.fixed : (u.comps != null || u.vals != null ? u : null);
      return new TX(new Ty(TS, 0, 0, u, fx), null, w -> {
        if (w != u) return null;
        String tm = nm("_sm"), om = nm("_om"), iv = nm("_si"), xv = nm("_sx");
        BVal kbv = new BVal(xv, et, null, null, false, null, null, null, false, null, null, -1, u, iv, x.scope);
        Ctx kx = new Ctx(x.env.with(ps[0][0], kbv), x.primed, x.init, x.at, x.live, x.mayAssign, x.mustAssign, x.scope, x.s0Known, x.fcnCse, x.recCse).live(xv);
        String pr = bo(g[0], kx);
        return "({ uint64_t " + om + " = 0; for (uint64_t " + tm + " = " + bm + "; " + tm + "; " + tm + " &= " + tm + " - 1) { uint32_t " + iv + " = (uint32_t)__builtin_ctzll(" + tm + "); V " + xv + " = U" + u.id + "v[" + iv + "]; if (" + pr + ") " + om + " |= 1ull << " + iv + "; } " + om + "; })";
      });
    }
    case OPCODE_domain: {
      Loc l = loc(g[0], x);
      if (l == null || l.lay.kind != LFCN || l.lay.dom.comps != null || l.lay.dom.n > MAXU) return null;
      return txUniv(l.lay.dom);
    }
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
      TX a = tv(g[0], x);
      if (a == null || a.t.k != TS) return null;
      if (a.t.fixed != null && (a.t.fixed.vals != null || a.t.fixed.comps != null) && levelOfNode(g[1]) == 0 && stateFree(g[1], new HashSet<>())) {
        Univ gu = setUnivTS(constEval(g[1]), MAXVU);
        if (gu == a.t.fixed) {
          String ma = a.r.apply(gu);
          long mask = gu.n == 64 ? -1L : (1L << gu.n) - 1L;
          return ma == null ? null : txBool("((" + ma + " & ~((uint64_t)" + Long.toUnsignedString(mask) + "ull)) == 0)");
        }
      }
      TX b = tv(g[1], x);
      if (b == null || b.t.k != TS) return null;
      Univ u = pickU(a, b);
      if (u == null) return null;
      String ma = a.r.apply(u), mb = b.r.apply(u);
      return ma == null || mb == null ? null : txBool("((" + ma + " & ~" + mb + ") == 0)");
    }
    case OPCODE_cup: case OPCODE_cap: case OPCODE_setdiff: {
      TX a = tv(g[0], x), b = tv(g[1], x);
      TX r = tvSetOp(oc, a, b);
      if (r != null || oc == OPCODE_cap || a == null || a.t.k != TS) return r;
      Univ u = a.t.fixed != null ? a.t.fixed : a.t.el;
      if (u != null && (u.vals != null || u.comps != null)
          && g[1] instanceof OpApplNode se && se.getOperator() instanceof OpDefNode sd
          && BuiltInOPs.getOpCode(sd.getName()) == OPCODE_se && se.getArgs().length == 1) {
        boolean[] allIn = {false};
        String p = posInGen(u, se.getArgs()[0], x, allIn);
        if (oc == OPCODE_cup && allIn[0]) {
          return new TX(new Ty(TS, 0, 0, u, a.t.fixed), null, w -> {
            if (w != u) return null;
            String ma = a.r.apply(w);
            return ma == null ? null : "(" + ma + " | (1ull << (" + p + ")))";
          });
        }
        if (oc == OPCODE_setdiff) {
          return new TX(new Ty(TS, 0, 0, u, a.t.fixed), null, w -> {
            if (w != u) return null;
            String ma = a.r.apply(w);
            if (ma == null) return null;
            return allIn[0] ? "(" + ma + " & ~(1ull << (" + p + ")))" : "({ int _dp = " + p + "; _dp >= 0 ? (" + ma + " & ~(1ull << _dp)) : " + ma + "; })";
          });
        }
      }
      return null;
    }
    case OPCODE_se: {
      if (g.length == 0) return emptySet();
      List<TX> es = new ArrayList<>();
      Univ el = null;
      for (ExprOrOpArgNode e : g) {
        TX t = tv(e, x);
        if (t == null) return null;
        Univ te;
        if (t.t.k == TE && t.t.el != null && t.t.el.n <= MAXU) te = t.t.el;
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
        for (int k = 0; k < es.size(); k++) {
          TX t = es.get(k);
          String dp = directPos(u, g[k], x);
          if (dp != null) b.append(" | (1ull << ").append(dp).append(")");
          else if (u.ints) b.append(" | (1ull << (").append(t.c).append(" - ").append(u.lo).append("ll))");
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
    if (!boxedMode && !x.primed && !x.init && s0Unsure == 0 && x.subst == null && e instanceof OpApplNode ea && ea.getOperator() instanceof OpDeclNode ed && ed.getKind() == VariableDeclKind && ea.getArgs().length == 0) {
      Integer vio = varIndex.get(ed);
      if (vio != null && agg(vio) && vsrc[vio] == s) { layIds(vlay[vio]); return "MK" + vlay[vio].id + "(s0 + " + vbase[vio] + ")"; }
      if (vio != null && vpack != null && vpack[vio] != null && vsrc[vio] == s)
        return !hasCons ? "1" : "(PU" + vpack[vio].id + "_idx(s0[" + vbase[vio] + "]) >= 0)";
    }
    TX a = tv(e, x);
    if (a == null) {
      TX b = tv(s, x);
      if (b == null || b.t.k != TS) return null;
      Univ u = pickU(b, null);
      if (u == null || (u.vals == null && u.comps == null)) return null;
      String m = b.r.apply(u);
      if (m == null) return null;
      boolean[] allIn = {false};
      String p = posInGen(u, e, x, allIn);
      if (allIn[0]) return "((" + m + " >> (" + p + ")) & 1)";
      return "({ int _ip = " + p + "; _ip >= 0 && ((" + m + " >> _ip) & 1); })";
    }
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
      if (u == null || u.ints || u.at == null) return null;
      String m = b.r.apply(u);
      if (m == null) return null;
      String dp = directPos(u, e, x);
      if (dp != null) return "((" + m + " >> " + dp + ") & 1)";
      if (a.c.startsWith("AT_")) { int p = u.pos(a.c.substring(3)); return p < 0 ? "({ (void)" + m + "; 0; })" : "((" + m + " >> " + p + ") & 1)"; }
      return "({ int _ip = U" + u.id + "p[" + a.c + "]; _ip >= 0 && ((" + m + " >> _ip) & 1); })";
    }
    if (a.t.k == TI) {
      Univ u = pickU(b, null);
      if (u == null || !u.ints) return null;
      String m = b.r.apply(u);
      if (m == null) return null;
      String dp = directPos(u, e, x);
      if (dp != null) return "((" + m + " >> " + dp + ") & 1)";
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
      if (u.ints) return tInt(u.lo, u.lo + u.n - 1);
      if (u.at != null) return new Ty(TE, 0, 0, u, null);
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
    o.append("static inline uint32_t AIX(V v) { return (uint32_t)(((v) >> VKSHIFT) == K_MV ? ((v) & VIDX) - AT_mv0 : NMV + ((v) & VIDX) - AT_str0); }\n");
    o.append("#define TRB(s, i) ({ V _tv = RV(s, i); _tv == VOOT ? truth((s)[NS + (i)]) : (int)_tv; })\n");
    o.append("#define TRI(s, i, lo) ({ V _tv = RV(s, i); _tv == VOOT ? int_of((s)[NS + (i)]) : (int64_t)_tv + (lo); })\n");
    o.append("#define TRC(s, i) ({ V _tv = RV(s, i); if (_tv == VOOT) tl_oot(tl_spec.slotnames[i]); _tv; })\n");
    o.append("#define BXV(s, i, e) ({ V _v = RV(s, i); _v == VOOT ? (s)[NS + (i)] : (e); })\n");
    o.append("static inline V tl_ubb(V v, V *sd) { TLC(TLC_UNBOX); if (v == VTRUE || v == VFALSE) return v; *sd = v; return VOOT; }\n");
    o.append("static inline V tl_rawi(int64_t x, int64_t lo, V *sd) { int64_t d = x - lo; if (d >= 0 && d < 0x7FFFFFFFll) return (V)d; *sd = v_int(x); return VOOT; }\n");
    o.append("static inline V tl_ubi(V v, int64_t lo, V *sd) { TLC(TLC_UNBOX); if (VK(v) == K_INT) { int64_t d = int_of(v) - lo; if (d >= 0 && d < 0x7FFFFFFFll) return (V)d; } *sd = v; return VOOT; }\n");
    o.append("static inline V tl_ube(V v, V *sd) { TLC(TLC_UNBOX); uint32_t k = VK(v); if (k == K_STR || k == K_MV) { uint32_t r = AIX(v); if (r < NATOMS && AT[r] == v) return r; } *sd = v; return VOOT; }\n");
    o.append("static inline V tl_ubm(V v, const V *u, uint32_t n, V *sd) { TLC(TLC_UNBOX); V r = tl_munbox(v, u, n); if (r == VOOT) *sd = v; return r; }\n");
    for (Map.Entry<String, Integer> e : ax.entrySet()) tc.append("  AT[AT_").append(e.getKey()).append("] = ").append(e.getKey()).append(";\n");
    if (!mvs.isEmpty()) tc.append("  AT_mv0 = AT[0] & VIDX;\n");
    if (!sorted.isEmpty()) tc.append("  AT_str0 = AT[NMV] & VIDX;\n");
    tc.append("  for (uint32_t i = 0; i < NATOMS; i++) if (AIX(AT[i]) != i) tl_fail(75, \"string and model value identifiers are not contiguous\");\n");
    o.append("#define BXG(s, i, f) ({ V _g = RV(s, i); _g == VOOT ? (s)[NS + (i)] : f((s) + (i)); })\n");
    StringBuilder lpre = new StringBuilder(), lbody = new StringBuilder();
    for (int i = 0; i < vars.length; i++) if (agg(i)) layIds(vlay[i]);
    for (int k = 0; k < lays.size(); k++) genLay(lays.get(k), lpre, lbody);
    for (Univ u : univs) {
      String id = "U" + u.id;
      o.append("static V ").append(id).append("v[").append(Math.max(1, u.n)).append("];\n");
      for (int k = 0; k < u.n; k++) tc.append("  ").append(id).append("v[").append(k).append("] = ").append(u.elem(k)).append(";\n");
      if (u.vals != null) tc.append("  tl_sort_univ(").append(id).append("v, ").append(u.n).append(");\n");
      o.append("static V ").append(id).append("s;\n");
      tc.append("  ").append(id).append("s = ").append(u.n == 0 ? "mk_set_sorted(NULL, 0)" : "mk_set_sorted(" + id + "v, " + u.n + ")").append(";\n");
      if (!u.ints && u.comps == null && u.vals == null) {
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
    for (PackU pu : packUs) {
      String id = "PU" + pu.id;
      o.append("static V ").append(id).append("v[").append(Math.max(1, pu.n)).append("];\n");
      int idx = 0;
      for (long iv : pu.ints) tc.append("  ").append(id).append("v[").append(idx++).append("] = v_int(").append(iv).append("ll);\n");
      if (!pu.atoms.isEmpty()) {
        if (pu.atoms.size() > 2) {
          o.append("static int ").append(id).append("p[NATOMS + 1];\n");
          tc.append("  for (int k = 0; k <= NATOMS; k++) ").append(id).append("p[k] = -1;\n");
        }
        for (String a : pu.atoms) {
          tc.append("  ").append(id).append("v[").append(idx).append("] = ").append(a).append(";\n");
          if (pu.atoms.size() > 2) tc.append("  ").append(id).append("p[AT_").append(a).append("] = ").append(idx).append(";\n");
          idx++;
        }
      }
      if (pu.falseIdx >= 0) tc.append("  ").append(id).append("v[").append(pu.falseIdx).append("] = VFALSE;\n");
      if (pu.trueIdx >= 0) tc.append("  ").append(id).append("v[").append(pu.trueIdx).append("] = VTRUE;\n");
      o.append("TL_HOT static inline __attribute__((always_inline)) int ").append(id).append("_idx(V v) {\n");
      if (pu.atoms.size() > 0 && pu.atoms.size() <= 2) {
        int ai = pu.ints.size();
        for (String a : pu.atoms) o.append("  if (v == ").append(a).append(") return ").append(ai++).append(";\n");
      }
      if (!pu.ints.isEmpty()) {
        o.append("  if ((v >> 27) == (K_INT << 1)) {\n    int64_t _x = (int64_t)((int32_t)((v & 0x07FFFFFFu) << 5) >> 5);\n");
        if (pu.contig) {
          o.append("    uint64_t _d = (uint64_t)(_x - ").append(pu.lo).append("ll);\n    return _d < ").append(pu.ints.size()).append("ull ? (int)_d : -1;\n");
        } else {
          o.append("    switch (_x) {\n");
          for (int k = 0; k < pu.ints.size(); k++) o.append("    case ").append(pu.ints.get(k)).append("ll: return ").append(k).append(";\n");
          o.append("    default: return -1;\n    }\n");
        }
        o.append("  }\n");
      }
      if (pu.atoms.size() > 2) {
        o.append("  uint32_t _k = VK(v);\n  if (_k == K_STR || _k == K_MV) {\n    uint32_t _r = AIX(v);\n    if (_r < NATOMS && AT[_r] == v) return ").append(id).append("p[_r];\n  }\n");
      }
      if (pu.falseIdx >= 0) o.append("  if (v == VFALSE) return ").append(pu.falseIdx).append(";\n");
      if (pu.trueIdx >= 0) o.append("  if (v == VTRUE) return ").append(pu.trueIdx).append(";\n");
      o.append("  return -1;\n}\n");
    }
    for (int i = 0; i < vars.length; i++) {
      if (!typed(i)) continue;
      o.append("static inline int TQ").append(i).append("(V a, V sa, V b, V sb) { if (a != VOOT && b != VOOT) return a == b; return veq(a == VOOT ? sa : ")
       .append(boxRaw(i, "a")).append(", b == VOOT ? sb : ").append(boxRaw(i, "b")).append("); }\n");
    }
    o.append(lpre);
    for (int i = 0; i < vars.length; i++) {
      if (!agg(i)) continue;
      String lbf = lb(vlay[i]);
      o.append("static int GQ").append(i).append("(const V *a, V sa, const V *b, V sb) {\n  if (a[0] == VOOT || b[0] == VOOT) return veq(a[0] == VOOT ? sa : ").append(lbf).append("(a), b[0] == VOOT ? sb : ").append(lbf).append("(b));\n");
      List<Ty> sl = new ArrayList<>();
      slotTys(vlay[i], sl);
      for (int j = 0; j < sl.size(); j++) {
        if (sl.get(j) != null) o.append("  if (a[").append(j).append("] != b[").append(j).append("]) return 0;\n");
        else o.append("  if (!veq(a[").append(j).append("], b[").append(j).append("])) return 0;\n");
      }
      o.append("  return 1;\n}\n");
    }
    layBodies = lbody.toString();
    return o.toString();
  }

  String layBodies = "";
  final Set<Univ> upUnivs = new LinkedHashSet<>();
  final Set<Univ> pmUnivs = new LinkedHashSet<>();

  boolean layHasBoxed(Lay l) {
    if (l.kind == LLEAF) return l.t == null;
    if (l.kind == LFCN) return layHasBoxed(l.el);
    for (Lay f : l.fl) if (layHasBoxed(f)) return true;
    return false;
  }

  boolean symFilterable(int i) {
    if (agg(i) || vty[i] == null) return false;
    Ty t = vty[i];
    return (t.k == TE && t.fixed.hasMv() && t.fixed.n <= 64) || (t.k == TS && t.fixed.hasMv() && t.fixed.n <= 8);
  }

  int symFiltCard(int i) {
    Ty t = vty[i];
    return t.k == TE ? t.fixed.n : (1 << t.fixed.n);
  }

  boolean symInvVar(int i) {
    if (agg(i) || vty[i] == null) return false;
    Ty t = vty[i];
    return t.k == TB || t.k == TI || ((t.k == TE || t.k == TS) && !t.fixed.hasMv());
  }

  boolean hasCanonPack;

  boolean laySmallDom(Lay l) {
    if (l.kind == LLEAF) return true;
    if (l.kind == LFCN) return l.dom.n <= 8 && laySmallDom(l.el);
    for (Lay f : l.fl) if (!laySmallDom(f)) return false;
    return true;
  }

  String packFieldExpr(Ty t, String raw) {
    return t.k == TE ? "(V)U" + t.fixed.id + "p[" + raw + "]" : raw;
  }

  void permPackLay(Lay l, String src, int dst, int[] wi, int[] sh, int[] bits, StringBuilder o) {
    switch (l.kind) {
    case LLEAF: {
      if (bits[dst] <= 0) return;
      String expr;
      if (l.t.k == TE && l.t.fixed.hasMv()) expr = "(V)U" + l.t.fixed.id + "p[SPA[(size_t)p * NATOMS + (" + src + ")[0]]]";
      else if (l.t.k == TE) expr = "(V)U" + l.t.fixed.id + "p[(" + src + ")[0]]";
      else if (l.t.k == TS && l.t.fixed.hasMv()) {
        upUnivs.add(l.t.fixed);
        if (l.t.fixed.n <= 8) {
          pmUnivs.add(l.t.fixed);
          expr = "UPM" + l.t.fixed.id + "[((size_t)p << " + l.t.fixed.n + ") | (" + src + ")[0]]";
        } else {
          expr = "tl_pmask(UP" + l.t.fixed.id + " + (size_t)p * " + l.t.fixed.n + ", (" + src + ")[0])";
        }
      } else expr = "(" + src + ")[0]";
      int pos = wi[dst] * 32 + sh[dst];
      o.append("    cur |= (uint64_t)(").append(expr).append(") << ").append(pos).append(";\n");
      return;
    }
    case LFCN: {
      if (l.dom.hasMv()) upUnivs.add(l.dom);
      for (int q = 0; q < l.dom.n; q++) {
        String k = l.dom.hasMv() ? "UPI" + l.dom.id + "[(size_t)p * " + l.dom.n + " + " + q + "]" : Integer.toString(q);
        permPackLay(l.el, "(" + src + " + (" + k + ") * " + l.el.n + ")", dst + q * l.el.n, wi, sh, bits, o);
      }
      return;
    }
    default:
      for (int i = 0; i < l.fl.size(); i++) permPackLay(l.fl.get(i), "(" + src + " + " + l.foff(i) + ")", dst + l.foff(i), wi, sh, bits, o);
    }
  }

  String symCanon(Ty[] st, int[] wi, int[] sh, int[] bits, int nbox, int nw) {
    upUnivs.clear();
    pmUnivs.clear();
    Integer[] ord = new Integer[vars.length];
    for (int i = 0; i < vars.length; i++) ord[i] = i;
    Arrays.sort(ord, (a, b) -> {
      int pa = symFilterable(a) ? 0 : (agg(a) ? (layHasBoxed(vlay[a]) ? 2 : 1) : (vty[a] == null ? (writes[a] == 0 ? 3 : 4) : symInvVar(a) ? 5 : 1));
      int pb = symFilterable(b) ? 0 : (agg(b) ? (layHasBoxed(vlay[b]) ? 2 : 1) : (vty[b] == null ? (writes[b] == 0 ? 3 : 4) : symInvVar(b) ? 5 : 1));
      if (pa != pb) return Integer.compare(pa, pb);
      int na = agg(a) ? vlay[a].n : (symFilterable(a) ? symFiltCard(a) : 1);
      int nb = agg(b) ? vlay[b].n : (symFilterable(b) ? symFiltCard(b) : 1);
      return na != nb ? Integer.compare(na, nb) : Integer.compare(a, b);
    });
    int[] filt = new int[2];
    int nfilt = 0;
    if (ord.length > 0 && symFilterable(ord[0])) {
      filt[nfilt++] = ord[0];
      if (ord.length > 1 && symFilterable(ord[1]) && symFiltCard(ord[0]) * symFiltCard(ord[1]) <= 4096)
        filt[nfilt++] = ord[1];
    }
    for (int k = 0; k < nfilt; k++) {
      Ty t = vty[filt[k]];
      if (t.k == TS) { upUnivs.add(t.fixed); pmUnivs.add(t.fixed); }
    }
    StringBuilder invInit = new StringBuilder();
    StringBuilder f = new StringBuilder(), f0 = new StringBuilder();
    List<Integer> boxSlots = new ArrayList<>();
    boolean hasCheap = false;
    for (int k = nfilt; k < ord.length; k++) {
      int i = ord[k];
      if (symInvVar(i)) {
        invInit.append("  best[").append(vbase[i]).append("] = cur[").append(vbase[i]).append("] = s[").append(vbase[i]).append("];\n");
        continue;
      }
      String src = "(s + " + vbase[i] + ")", dst = Integer.toString(vbase[i]);
      boolean isBareBox = !agg(i) && vty[i] == null;
      if (isBareBox) {
        boxSlots.add(vbase[i]);
      } else {
        hasCheap = true;
        Lay ly = agg(i) ? vlay[i] : new Lay(LLEAF, vty[i], null, null, null, null, 1, null, true);
        permLay(ly, src, dst, f, false);
        permLay(ly, src, dst, f0, true);
      }
    }
    boolean hasBox = !boxSlots.isEmpty();
    boolean twoPass = hasCheap && hasBox;
    StringBuilder boxCols = new StringBuilder();
    for (int sl : boxSlots) {
      boxCols.append("  if (_nc == 1) { best[").append(sl).append("] = tl_sym_perm(_cands[0], s[").append(sl).append("]); } else {\n")
             .append("    V _mn = UINT32_MAX; uint32_t _n2 = 0;\n")
             .append("    for (uint32_t _ci = 0; _ci < _nc; _ci++) { int p = _cands[_ci]; V _v = tl_sym_perm(p, s[").append(sl).append("]); if (_v < _mn) { _mn = _v; _cands[0] = p; _n2 = 1; } else if (_v == _mn) _cands[_n2++] = p; }\n")
             .append("    best[").append(sl).append("] = _mn; _nc = _n2;\n  }\n");
    }
    StringBuilder cb = new StringBuilder();
    cb.append("TL_HOT static void tl_canon_t(V *s) {\n  int np = SYM_NP;\n  if (np <= 0) return;\n  V best[NS], cur[NS];\n");
    if (nfilt > 0) {
      Ty t0 = vty[filt[0]];
      String k0 = t0.k == TE ? "(uint32_t)U" + t0.fixed.id + "p[s[" + vbase[filt[0]] + "]]" : "s[" + vbase[filt[0]] + "]";
      if (nfilt == 1) {
        cb.append("  uint32_t _fk = ").append(k0).append(";\n");
        cb.append("  best[").append(vbase[filt[0]]).append("] = cur[").append(vbase[filt[0]]).append("] = SYM_FB0[_fk];\n");
      } else {
        Ty t1 = vty[filt[1]];
        String k1 = t1.k == TE ? "(uint32_t)U" + t1.fixed.id + "p[s[" + vbase[filt[1]] + "]]" : "s[" + vbase[filt[1]] + "]";
        cb.append("  uint32_t _fk = ").append(k0).append(" * ").append(symFiltCard(filt[1])).append("u + ").append(k1).append(";\n");
        cb.append("  best[").append(vbase[filt[0]]).append("] = cur[").append(vbase[filt[0]]).append("] = SYM_FB0[_fk];\n");
        cb.append("  best[").append(vbase[filt[1]]).append("] = cur[").append(vbase[filt[1]]).append("] = SYM_FB1[_fk];\n");
      }
      cb.append(invInit);
      if (f.length() == 0 && !hasBox) {
        cb.append("  memcpy(s, best, sizeof best);\n}\n");
      } else if (twoPass) {
        cb.append("  uint32_t _foff = SYM_FOFF[_fk], _flen = SYM_FLEN[_fk];\n");
        cb.append("  int _cands[np]; uint32_t _nc = 0;\n");
        cb.append("  if (_flen) { int p = SYM_FLIST[_foff];\n").append(f0).append("    _cands[_nc++] = p; }\n");
        cb.append("  for (uint32_t _fi = 1; _fi < _flen; _fi++) {\n    int p = SYM_FLIST[_foff + _fi];\n    int lt = 0;\n").append(f);
        cb.append("    if (lt) { memcpy(best, cur, sizeof best); _nc = 0; }\n    _cands[_nc++] = p;\n  next_p: ;\n  }\n");
        cb.append(boxCols);
        cb.append("  memcpy(s, best, sizeof best);\n}\n");
      } else if (!hasBox) {
        cb.append("  uint32_t _foff = SYM_FOFF[_fk], _flen = SYM_FLEN[_fk];\n");
        cb.append("  if (_flen) { int p = SYM_FLIST[_foff];\n").append(f0).append("  }\n");
        cb.append("  for (uint32_t _fi = 1; _fi < _flen; _fi++) {\n    int p = SYM_FLIST[_foff + _fi];\n    int lt = 0;\n").append(f);
        cb.append("    if (lt) memcpy(best, cur, sizeof best);\n  next_p: ;\n  }\n  memcpy(s, best, sizeof best);\n}\n");
      } else {
        cb.append("  uint32_t _foff = SYM_FOFF[_fk], _flen = SYM_FLEN[_fk];\n");
        cb.append("  int _cands[np]; uint32_t _nc = _flen;\n");
        cb.append("  for (uint32_t _fi = 0; _fi < _flen; _fi++) _cands[_fi] = SYM_FLIST[_foff + _fi];\n");
        cb.append(boxCols);
        cb.append("  memcpy(s, best, sizeof best);\n}\n");
      }
    } else if (twoPass) {
      cb.append("  int _cands[np]; uint32_t _nc = 0;\n").append(invInit);
      cb.append("  { int p = 0;\n").append(f0).append("    _cands[_nc++] = 0; }\n");
      cb.append("  for (int p = 1; p < np; p++) {\n    int lt = 0;\n").append(f);
      cb.append("    if (lt) { memcpy(best, cur, sizeof best); _nc = 0; }\n    _cands[_nc++] = p;\n  next_p: ;\n  }\n");
      cb.append(boxCols);
      cb.append("  memcpy(s, best, sizeof best);\n}\n");
    } else if (hasBox) {
      cb.append("  int _cands[np]; uint32_t _nc = (uint32_t)np;\n").append(invInit);
      cb.append("  for (int p = 0; p < np; p++) _cands[p] = p;\n");
      cb.append(boxCols);
      cb.append("  memcpy(s, best, sizeof best);\n}\n");
    } else {
      cb.append("  memcpy(best, s, sizeof best);\n").append(invInit);
      cb.append("  for (int p = 0; p < np; p++) {\n    int lt = 0;\n").append(f);
      cb.append("    if (lt) memcpy(best, cur, sizeof best);\n  next_p: ;\n  }\n  memcpy(s, best, sizeof best);\n}\n");
    }
    boolean canPack = nbox == 0 && nw >= 1 && nw <= 2 && !hasBox;
    for (int i = 0; i < vars.length && canPack; i++) if (agg(i) && !laySmallDom(vlay[i])) canPack = false;
    hasCanonPack = canPack;
    if (canPack) {
      StringBuilder cp = new StringBuilder("TL_HOT static int tl_canon_pack(const V *s, uint32_t *w) {\n");
      for (int j = 0; j < nslots; j++) {
        Ty t = st[j];
        cp.append("  { V r = s[").append(j).append("]; ");
        switch (t.k) {
        case TB: cp.append("if (r > 1u) return 0; }\n"); break;
        case TI: cp.append("if (r > ").append(t.hi - t.lo).append("u) return 0; }\n"); break;
        case TE: cp.append("if (r >= NATOMS || U").append(t.fixed.id).append("p[r] < 0) return 0; }\n"); break;
        default: cp.append("if (r >> ").append(t.fixed.n).append(") return 0; }\n");
        }
      }
      cp.append("  int np = SYM_NP;\n  if (np <= 0) return tl_pack(s, w);\n  uint64_t base = 0;\n");
      if (nfilt > 0) {
        Ty t0 = vty[filt[0]];
        int sl0 = vbase[filt[0]];
        String k0 = t0.k == TE ? "(uint32_t)U" + t0.fixed.id + "p[s[" + sl0 + "]]" : "s[" + sl0 + "]";
        if (nfilt == 1) {
          cp.append("  uint32_t _fk = ").append(k0).append(";\n");
        } else {
          Ty t1 = vty[filt[1]];
          int sl1 = vbase[filt[1]];
          String k1 = t1.k == TE ? "(uint32_t)U" + t1.fixed.id + "p[s[" + sl1 + "]]" : "s[" + sl1 + "]";
          cp.append("  uint32_t _fk = ").append(k0).append(" * ").append(symFiltCard(filt[1])).append("u + ").append(k1).append(";\n");
          if (bits[sl1] > 0) cp.append("  base |= (uint64_t)(").append(packFieldExpr(t1, "SYM_FB1[_fk]")).append(") << ").append(wi[sl1] * 32 + sh[sl1]).append(";\n");
        }
        if (bits[sl0] > 0) cp.append("  base |= (uint64_t)(").append(packFieldExpr(t0, "SYM_FB0[_fk]")).append(") << ").append(wi[sl0] * 32 + sh[sl0]).append(";\n");
      }
      StringBuilder pf = new StringBuilder();
      for (int k = nfilt; k < ord.length; k++) {
        int i = ord[k];
        if (symInvVar(i)) {
          int sl = vbase[i];
          if (bits[sl] > 0) cp.append("  base |= (uint64_t)(").append(packFieldExpr(vty[i], "s[" + sl + "]")).append(") << ").append(wi[sl] * 32 + sh[sl]).append(";\n");
          continue;
        }
        Lay ly = agg(i) ? vlay[i] : new Lay(LLEAF, vty[i], null, null, null, null, 1, null, true);
        permPackLay(ly, "(s + " + vbase[i] + ")", vbase[i], wi, sh, bits, pf);
      }
      if (pf.length() == 0) {
        cp.append("  w[0] = (uint32_t)base;\n");
        if (nw == 2) cp.append("  w[1] = (uint32_t)(base >> 32);\n");
        cp.append("  return 1;\n}\n");
      } else {
        cp.append("  uint64_t best = UINT64_MAX;\n");
        if (nfilt > 0) {
          cp.append("  uint32_t _foff = SYM_FOFF[_fk], _flen = SYM_FLEN[_fk];\n");
          cp.append("  for (uint32_t _fi = 0; _fi < _flen; _fi++) {\n    int p = SYM_FLIST[_foff + _fi];\n");
        } else {
          cp.append("  for (int p = 0; p < np; p++) {\n");
        }
        cp.append("    uint64_t cur = base;\n").append(pf).append("    if (cur < best) best = cur;\n  }\n");
        cp.append("  w[0] = (uint32_t)best;\n");
        if (nw == 2) cp.append("  w[1] = (uint32_t)(best >> 32);\n");
        cp.append("  return 1;\n}\n");
      }
      cb.append(cp);
    }
    boolean keepSpa = mentions(cb, "SPA");
    boolean buildSpa = keepSpa || (nfilt >= 1 && vty[filt[0]].k == TE) || (nfilt == 2 && vty[filt[1]].k == TE);
    boolean needFlist = mentions(cb, "SYM_FLIST");
    StringBuilder o = new StringBuilder();
    o.append("static int SYM_NP;\n");
    if (keepSpa) o.append("static uint32_t *SPA;\n");
    for (Univ u : upUnivs) {
      if (mentions(cb, "UP" + u.id)) o.append("static int *UP").append(u.id).append(";\n");
      if (mentions(cb, "UPI" + u.id)) o.append("static int *UPI").append(u.id).append(";\n");
    }
    for (Univ u : pmUnivs) if (mentions(cb, "UPM" + u.id)) o.append("static V *UPM").append(u.id).append(";\n");
    if (nfilt > 0) {
      int nc = nfilt == 1 ? symFiltCard(filt[0]) : symFiltCard(filt[0]) * symFiltCard(filt[1]);
      if (needFlist) o.append("static uint32_t SYM_FOFF[").append(nc).append("], SYM_FLEN[").append(nc).append("];\n");
      o.append("static V SYM_FB0[").append(nc).append("];\n");
      if (nfilt == 2) o.append("static V SYM_FB1[").append(nc).append("];\n");
      if (needFlist) o.append("static int *SYM_FLIST;\n");
    }
    o.append("static inline V tl_pmask(const int *up, V m) { V r = 0; while (m) { r |= 1u << up[__builtin_ctz(m)]; m &= m - 1; } return r; }\n");
    o.append("static void tl_sym_tables(void) {\n  int np = SYM_NP = tl_sym_nperms();\n");
    if (buildSpa) {
      o.append(keepSpa ? "  SPA" : "  uint32_t *SPA").append(" = malloc((size_t)(np > 0 ? np : 1) * NATOMS * sizeof(uint32_t));\n");
      o.append("  for (int p = 0; p < np; p++) for (uint32_t a = 0; a < NATOMS; a++) { V e = tl_sym_perm(p, AT[a]); uint32_t k = VK(e); SPA[(size_t)p * NATOMS + a] = (k == K_STR || k == K_MV) && AIX(e) < NATOMS && AT[AIX(e)] == e ? AIX(e) : 0xFFFFFFFFu; }\n");
    }
    List<String> localFrees = new ArrayList<>();
    if (buildSpa && !keepSpa) localFrees.add("SPA");
    for (Univ u : upUnivs) {
      String id = "U" + u.id;
      boolean keepUp = mentions(cb, "UP" + u.id);
      boolean keepUpi = mentions(cb, "UPI" + u.id);
      boolean keepUpm = pmUnivs.contains(u) && mentions(cb, "UPM" + u.id);
      boolean buildUpm = keepUpm || (nfilt >= 1 && vty[filt[0]].k == TS && vty[filt[0]].fixed == u) || (nfilt == 2 && vty[filt[1]].k == TS && vty[filt[1]].fixed == u);
      boolean needUp = keepUp || buildUpm;
      if (needUp) {
        o.append(keepUp ? "  UP" : "  int *UP").append(u.id).append(" = malloc((size_t)(np > 0 ? np : 1) * ").append(u.n).append(" * sizeof(int));\n");
        if (!keepUp) localFrees.add("UP" + u.id);
      }
      if (keepUpi) o.append("  UPI").append(u.id).append(" = malloc((size_t)(np > 0 ? np : 1) * ").append(u.n).append(" * sizeof(int));\n");
      o.append("  for (int p = 0; p < np; p++) for (uint32_t k = 0; k < ").append(u.n).append("u; k++) { V e = tl_sym_perm(p, ").append(id).append("v[k]); uint32_t q = 0; while (q < ").append(u.n).append("u && !veq(").append(id).append("v[q], e)) q++; if (q == ").append(u.n).append("u) {");
      for (String lf : localFrees) o.append(" free(").append(lf).append(");");
      o.append(" tl_fail(75, \"a symmetry permutation leaves the type of a state variable\"); }");
      if (needUp) o.append(" UP").append(u.id).append("[(size_t)p * ").append(u.n).append(" + k] = (int)q;");
      if (keepUpi) o.append(" UPI").append(u.id).append("[(size_t)p * ").append(u.n).append(" + q] = (int)k;");
      o.append(" }\n");
    }
    for (Univ u : pmUnivs) {
      boolean keepUpm = mentions(cb, "UPM" + u.id);
      boolean buildUpm = keepUpm || (nfilt >= 1 && vty[filt[0]].k == TS && vty[filt[0]].fixed == u) || (nfilt == 2 && vty[filt[1]].k == TS && vty[filt[1]].fixed == u);
      if (!buildUpm) continue;
      o.append(keepUpm ? "  UPM" : "  V *UPM").append(u.id).append(" = malloc((size_t)(np > 0 ? np : 1) * ").append(1 << u.n).append("u * sizeof(V));\n");
      if (!keepUpm) localFrees.add("UPM" + u.id);
      o.append("  for (int p = 0; p < np; p++) for (uint32_t m = 0; m < ").append(1 << u.n).append("u; m++) UPM").append(u.id).append("[((size_t)p << ").append(u.n).append(") | m] = tl_pmask(UP").append(u.id).append(" + (size_t)p * ").append(u.n).append(", m);\n");
    }
    if (nfilt == 1) {
      Ty t0 = vty[filt[0]];
      int c0 = symFiltCard(filt[0]);
      String img0 = t0.k == TE ? "SPA[(size_t)p * NATOMS + U" + t0.fixed.id + "a[x0]]" : "UPM" + t0.fixed.id + "[((size_t)p << " + t0.fixed.n + ") | x0]";
      if (needFlist) {
        o.append("  SYM_FLIST = malloc((size_t)(np > 0 ? np : 1) * ").append(c0).append(" * sizeof(int));\n");
        o.append("  uint32_t _fw = 0;\n");
      }
      o.append("  for (uint32_t x0 = 0; x0 < ").append(c0).append("u; x0++) {\n");
      o.append("    V b0 = 0xFFFFFFFFu; for (int p = 0; p < np; p++) { V v0 = ").append(img0).append("; if (v0 < b0) b0 = v0; }\n");
      o.append("    SYM_FB0[x0] = b0;");
      if (needFlist) {
        o.append(" SYM_FOFF[x0] = _fw;\n");
        o.append("    for (int p = 0; p < np; p++) if (").append(img0).append(" == b0) SYM_FLIST[_fw++] = p;\n");
        o.append("    SYM_FLEN[x0] = _fw - SYM_FOFF[x0];\n");
      } else {
        o.append("\n");
      }
      o.append("  }\n");
    } else if (nfilt == 2) {
      Ty t0 = vty[filt[0]], t1 = vty[filt[1]];
      int c0 = symFiltCard(filt[0]), c1 = symFiltCard(filt[1]);
      String img0 = t0.k == TE ? "SPA[(size_t)p * NATOMS + U" + t0.fixed.id + "a[x0]]" : "UPM" + t0.fixed.id + "[((size_t)p << " + t0.fixed.n + ") | x0]";
      String img1 = t1.k == TE ? "SPA[(size_t)p * NATOMS + U" + t1.fixed.id + "a[x1]]" : "UPM" + t1.fixed.id + "[((size_t)p << " + t1.fixed.n + ") | x1]";
      if (needFlist) {
        o.append("  SYM_FLIST = malloc((size_t)(np > 0 ? np : 1) * ").append(c0 * c1).append(" * sizeof(int));\n");
        o.append("  uint32_t _fw = 0;\n");
      }
      o.append("  for (uint32_t x0 = 0; x0 < ").append(c0).append("u; x0++) for (uint32_t x1 = 0; x1 < ").append(c1).append("u; x1++) {\n");
      o.append("    uint32_t _fk = x0 * ").append(c1).append("u + x1;\n");
      o.append("    V b0 = 0xFFFFFFFFu, b1 = 0xFFFFFFFFu;\n");
      o.append("    for (int p = 0; p < np; p++) { V v0 = ").append(img0).append(", v1 = ").append(img1).append("; if (v0 < b0 || (v0 == b0 && v1 < b1)) { b0 = v0; b1 = v1; } }\n");
      o.append("    SYM_FB0[_fk] = b0; SYM_FB1[_fk] = b1;");
      if (needFlist) {
        o.append(" SYM_FOFF[_fk] = _fw;\n");
        o.append("    for (int p = 0; p < np; p++) if (").append(img0).append(" == b0 && ").append(img1).append(" == b1) SYM_FLIST[_fw++] = p;\n");
        o.append("    SYM_FLEN[_fk] = _fw - SYM_FOFF[_fk];\n");
      } else {
        o.append("\n");
      }
      o.append("  }\n");
    }
    for (String lf : localFrees) o.append("  free(").append(lf).append(");\n");
    o.append("}\n").append(cb);
    return o.toString();
  }

  void permLay(Lay l, String src, String dst, StringBuilder o, boolean first) {
    switch (l.kind) {
    case LLEAF: {
      String expr;
      if (l.t == null) expr = "tl_sym_perm(p, (" + src + ")[0])";
      else if (l.t.k == TE && l.t.fixed.hasMv()) expr = "SPA[(size_t)p * NATOMS + (" + src + ")[0]]";
      else if (l.t.k == TS && l.t.fixed.hasMv()) {
        upUnivs.add(l.t.fixed);
        if (l.t.fixed.n <= 8) {
          pmUnivs.add(l.t.fixed);
          expr = "UPM" + l.t.fixed.id + "[((size_t)p << " + l.t.fixed.n + ") | (" + src + ")[0]]";
        } else {
          expr = "tl_pmask(UP" + l.t.fixed.id + " + (size_t)p * " + l.t.fixed.n + ", (" + src + ")[0])";
        }
      } else expr = "(" + src + ")[0]";
      if (first) o.append("    best[").append(dst).append("] = ").append(expr).append(";\n");
      else o.append("    { int _di = ").append(dst).append("; V _v = ").append(expr).append("; if (!lt) { if (_v > best[_di]) goto next_p; if (_v < best[_di]) lt = 1; } cur[_di] = _v; }\n");
      return;
    }
    case LFCN: {
      if (l.dom.hasMv()) upUnivs.add(l.dom);
      if (l.dom.n <= 8) {
        for (int q = 0; q < l.dom.n; q++) {
          String k = l.dom.hasMv() ? "UPI" + l.dom.id + "[(size_t)p * " + l.dom.n + " + " + q + "]" : Integer.toString(q);
          permLay(l.el, "(" + src + " + (" + k + ") * " + l.el.n + ")", "(" + dst + " + " + (q * l.el.n) + ")", o, first);
        }
        return;
      }
      String q = nm("_q"), k = q;
      if (l.dom.hasMv()) k = "UPI" + l.dom.id + "[(size_t)p * " + l.dom.n + " + " + q + "]";
      o.append("    for (uint32_t ").append(q).append(" = 0; ").append(q).append(" < ").append(l.dom.n).append("u; ").append(q).append("++) {\n");
      permLay(l.el, "(" + src + " + (" + k + ") * " + l.el.n + ")", "(" + dst + " + " + q + " * " + l.el.n + ")", o, first);
      o.append("    }\n");
      return;
    }
    default:
      for (int i = 0; i < l.fl.size(); i++) permLay(l.fl.get(i), "(" + src + " + " + l.foff(i) + ")", "(" + dst + " + " + l.foff(i) + ")", o, first);
    }
  }

  void slotTys(Lay l, List<Ty> out) {
    switch (l.kind) {
    case LLEAF: out.add(l.t); return;
    case LFCN: for (int k = 0; k < l.dom.n; k++) slotTys(l.el, out); return;
    default: for (Lay f : l.fl) slotTys(f, out);
    }
  }

  void slotPacks(Lay l, List<PackU> out) {
    if (l.kind == LLEAF) { out.add(l.packU); return; }
    if (l.kind == LFCN) { for (int i = 0; i < l.dom.n; i++) slotPacks(l.el, out); return; }
    for (Lay f : l.fl) slotPacks(f, out);
  }

  String typedPost(StringBuilder invbB, boolean sym, StringBuilder o) {
    Ty[] st = new Ty[nslots];
    PackU[] sp = new PackU[nslots];
    boolean[] ag = new boolean[nslots];
    for (int i = 0; i < vars.length; i++) {
      if (agg(i)) {
        List<Ty> l = new ArrayList<>();
        List<PackU> pl = new ArrayList<>();
        slotTys(vlay[i], l);
        slotPacks(vlay[i], pl);
        for (int j = 0; j < l.size(); j++) { st[vbase[i] + j] = l.get(j); sp[vbase[i] + j] = pl.get(j); ag[vbase[i] + j] = true; }
      } else {
        st[vbase[i]] = vty[i];
        sp[vbase[i]] = vpack[i];
      }
    }
    int nb = 0;
    for (int j = 0; j < nslots; j++) if (st[j] == null && sp[j] == null) nb++;
    int[] wi = new int[nslots], sh = new int[nslots], bits = new int[nslots];
    int w = nb, used = 0;
    boolean any = false;
    for (int j = 0; j < nslots; j++) {
      Ty t = st[j];
      PackU pu = sp[j];
      if (t == null && pu == null) continue;
      long span = pu != null ? pu.n - 1 : (t.k == TB ? 1 : t.k == TI ? t.hi - t.lo : t.k == TE ? t.fixed.n - 1 : -1);
      int b = pu != null ? (span <= 0 ? 0 : 64 - Long.numberOfLeadingZeros(span)) : (t.k == TS ? t.fixed.n : span <= 0 ? 0 : 64 - Long.numberOfLeadingZeros(span));
      if (!any) { any = true; used = 0; }
      if (used + b > 32) { w++; used = 0; }
      wi[j] = w; sh[j] = used; bits[j] = b;
      used += b;
    }
    int nw = any ? w + 1 : nb;
    boolean mixedRadix = false;
    long[] card = new long[nslots];
    int firstTyped = -1;
    if (!sym && any && nw > nb + 1) {
      long prod = 1;
      boolean ok = true;
      for (int j = 0; j < nslots; j++) {
        Ty t = st[j];
        PackU pu = sp[j];
        if (t == null && pu == null) continue;
        if (firstTyped < 0) firstTyped = j;
        long c = pu != null ? (long) pu.n : (t.k == TB ? 2L : t.k == TI ? (t.hi - t.lo + 1L) : t.k == TE ? (long) t.fixed.n : (t.fixed.n <= 31 ? (1L << t.fixed.n) : -1L));
        if (c <= 0 || prod > (1L << 32) / c) { ok = false; break; }
        card[j] = c;
        prod *= c;
      }
      if (ok && firstTyped >= 0) {
        mixedRadix = true;
        nw = nb + 1;
      }
    }
    StringBuilder pk = new StringBuilder("TL_HOT static int tl_pack(const V *s, uint32_t *w) {\n");
    StringBuilder up = new StringBuilder("TL_HOT static void tl_unpack(const uint32_t *w, V *s) {\n");
    if (mixedRadix) {
      int bw = 0;
      for (int j = 0; j < nslots; j++) {
        if (st[j] != null || sp[j] != null) continue;
        if (ag[j]) pk.append("  if (s[").append(j).append("] == VOOT) return 0;\n");
        pk.append("  w[").append(bw).append("] = s[").append(j).append("];\n");
        up.append("  s[").append(j).append("] = w[").append(bw).append("];\n");
        bw++;
      }
      pk.append("  uint32_t _acc = 0;\n");
      for (int j = 0; j < nslots; j++) {
        Ty t = st[j];
        PackU pu = sp[j];
        if (t == null && pu == null) continue;
        if (pu != null) {
          pk.append("  { int _px = PU").append(pu.id).append("_idx(s[").append(j).append("]); if (_px < 0) return 0; V r = (V)_px; ");
        } else {
          pk.append("  { V r = s[").append(j).append("]; ");
          switch (t.k) {
          case TB: pk.append("if (r > 1u) return 0; "); break;
          case TI: pk.append("if (r > ").append(t.hi - t.lo).append("u) return 0; "); break;
          case TE: pk.append("if (r >= NATOMS) return 0; r = (V)U").append(t.fixed.id).append("p[r]; if (r == VNONE) return 0; "); break;
          default: pk.append("if (r >> ").append(t.fixed.n).append(") return 0; ");
          }
        }
        if (j == firstTyped) pk.append("_acc = r; }\n");
        else if (card[j] > 1) pk.append("_acc = _acc * ").append(card[j]).append("u + r; }\n");
        else pk.append("}\n");
      }
      pk.append("  w[").append(nb).append("] = _acc;\n");
      up.append("  uint32_t _acc = w[").append(nb).append("];\n");
      for (int j = nslots - 1; j >= 0; j--) {
        Ty t = st[j];
        PackU pu = sp[j];
        if (t == null && pu == null) continue;
        String rv;
        if (j == firstTyped) {
          rv = "_acc";
        } else if (card[j] > 1) {
          up.append("  { uint32_t _r = _acc % ").append(card[j]).append("u; _acc /= ").append(card[j]).append("u; ");
          rv = "_r";
        } else {
          rv = "0u";
        }
        String val = pu != null ? "PU" + pu.id + "v[" + rv + "]" : (t.k == TE ? "U" + t.fixed.id + "a[" + rv + "]" : rv);
        if (j != firstTyped && card[j] > 1) up.append("s[").append(j).append("] = ").append(val).append("; }\n");
        else up.append("  s[").append(j).append("] = ").append(val).append(";\n");
      }
    } else {
      for (int k = nb; k < nw; k++) pk.append("  w[").append(k).append("] = 0;\n");
      int bw = 0;
      for (int j = 0; j < nslots; j++) {
        Ty t = st[j];
        PackU pu = sp[j];
        if (t == null && pu == null) {
          if (ag[j]) pk.append("  if (s[").append(j).append("] == VOOT) return 0;\n");
          pk.append("  w[").append(bw).append("] = s[").append(j).append("];\n");
          up.append("  s[").append(j).append("] = w[").append(bw).append("];\n");
          bw++;
          continue;
        }
        String m = Long.toString((1L << bits[j]) - 1) + "u", word = "w[" + wi[j] + "]";
        if (pu != null) {
          pk.append("  { int _px = PU").append(pu.id).append("_idx(s[").append(j).append("]); if (_px < 0) return 0; V r = (V)_px; ");
        } else {
          pk.append("  { V r = s[").append(j).append("]; ");
          switch (t.k) {
          case TB: pk.append("if (r > 1u) return 0; "); break;
          case TI: pk.append("if (r > ").append(t.hi - t.lo).append("u) return 0; "); break;
          case TE: pk.append("if (r >= NATOMS) return 0; r = (V)U").append(t.fixed.id).append("p[r]; if (r == VNONE) return 0; "); break;
          default: pk.append("if (r >> ").append(t.fixed.n).append(") return 0; ");
          }
        }
        if (bits[j] > 0) pk.append(word).append(" |= r << ").append(sh[j]).append("; ");
        pk.append("}\n");
        String fld = bits[j] > 0 ? "((" + word + " >> " + sh[j] + ") & " + m + ")" : "0u";
        up.append("  s[").append(j).append("] = ").append(pu != null ? "PU" + pu.id + "v[" + fld + "]" : (t.k == TE ? "U" + t.fixed.id + "a[" + fld + "]" : fld)).append(";\n");
      }
    }
    StringBuilder bx = new StringBuilder("static void tl_boxall(const V *s, V *b) {\n");
    for (int i = 0; i < vars.length; i++) {
      int sl = vbase[i];
      if (agg(i)) bx.append("  b[").append(i).append("] = BXG(s, ").append(sl).append(", ").append(lb(vlay[i])).append(");\n");
      else if (typed(i)) bx.append("  b[").append(i).append("] = BXV(s, ").append(sl).append(", ").append(boxRaw(i, "_v")).append(");\n");
      else bx.append("  b[").append(i).append("] = s[").append(sl).append("];\n");
    }
    o.append(layBodies);
    o.append(pk).append("  return 1;\n}\n").append(up).append("}\n").append(bx).append("}\n");
    if (sym) o.append(symCanon(st, wi, sh, bits, nb, nw));
    o.append("static int tl_invb(V *s0) {\n  V *s1 = NULL; (void)s1;\n").append(invbB).append("  return -1;\n}\n");
    o.append("static const unsigned char tl_typed[] = {");
    for (int j = 0; j < nslots; j++) o.append(st[j] != null || sp[j] != null ? "1, " : "0, ");
    o.append("};\n");
    return nslots + ", " + nw + ", tl_slotnames_, tl_typed, tl_pack, tl_unpack, tl_boxall, tl_invb";
  }


  static final int LLEAF = 0, LFCN = 1, LREC = 2;

  final class Lay {
    final int kind;
    final Ty t;
    final Univ dom;
    final Lay el;
    final List<String> fn;
    final List<Lay> fl;
    final int n;
    final ExprOrOpArgNode src;
    final boolean exact;
    final PackU packU;
    int id = -1;
    Lay(int kind, Ty t, Univ dom, Lay el, List<String> fn, List<Lay> fl, int n, ExprOrOpArgNode src, boolean exact) {
      this(kind, t, dom, el, fn, fl, n, src, exact, null);
    }
    Lay(int kind, Ty t, Univ dom, Lay el, List<String> fn, List<Lay> fl, int n, ExprOrOpArgNode src, boolean exact, PackU packU) {
      this.kind = kind; this.t = t; this.dom = dom; this.el = el; this.fn = fn; this.fl = fl; this.n = n; this.src = src; this.exact = exact; this.packU = packU;
    }
    int foff(int k) { int o = 0; for (int i = 0; i < k; i++) o += fl.get(i).n; return o; }
    boolean hasBox() {
      if (kind == LLEAF) return t == null && packU == null;
      if (kind == LFCN) return el.hasBox();
      for (Lay f : fl) if (f.hasBox()) return true;
      return false;
    }
    String key() {
      switch (kind) {
      case LLEAF: return t == null ? (packU == null ? "B" : "P" + packU.id) : "T" + t.key();
      case LFCN: return "F" + dom.id + "(" + el.key() + ")";
      default: {
        StringBuilder b = new StringBuilder("R(");
        for (int i = 0; i < fn.size(); i++) b.append(fn.get(i)).append(":").append(fl.get(i).key()).append(",");
        return b.append(")").toString();
      }
      }
    }
    String shapeKey() {
      switch (kind) {
      case LLEAF: return "L";
      case LFCN: return "F" + dom.id + "(" + el.shapeKey() + ")";
      default: {
        StringBuilder b = new StringBuilder("R(");
        for (int i = 0; i < fn.size(); i++) b.append(fn.get(i)).append(":").append(fl.get(i).shapeKey()).append(",");
        return b.append(")").toString();
      }
      }
    }
    boolean checks() {
      if (kind == LLEAF) return !exact;
      if (kind == LFCN) return el.checks();
      for (Lay l : fl) if (l.checks()) return true;
      return false;
    }
  }

  record BLoc(Loc l) implements Bind {}
  record Loc(Lay lay, String arr, String off, int var, boolean chk) {}

  Lay[] vlay;
  int[] vbase;
  ExprOrOpArgNode[] vsrc;
  final List<Lay> lays = new ArrayList<>();
  final Map<String, TX> atTx = new HashMap<>();

  boolean agg(int i) { return vlay != null && vlay[i] != null; }

  Lay leafBoxed(ExprOrOpArgNode s) { return new Lay(LLEAF, null, null, null, null, null, 1, s, false); }

  Univ univOfValues(List<tlc2.value.impl.Value> vs) {
    boolean ints = true, atoms = true;
    long lo = Long.MAX_VALUE, hi = Long.MIN_VALUE;
    List<String> at = new ArrayList<>();
    Set<Long> is = new HashSet<>();
    for (tlc2.value.impl.Value e : vs) {
      if (e instanceof IntValue x) { atoms = false; lo = Math.min(lo, x.val); hi = Math.max(hi, x.val); is.add((long) x.val); }
      else { ints = false; String a = atomOf(e); if (a == null) return null; at.add(a); }
    }
    if (vs.isEmpty()) return null;
    if (ints) return hi - lo + 1 == is.size() && is.size() <= 64 ? univInts(lo, hi) : null;
    if (atoms) { Univ u = univAtoms(at); return u.n <= 64 ? u : null; }
    return null;
  }

  Univ univTuples(List<Univ> cs) {
    StringBuilder k = new StringBuilder("t");
    int n = 1;
    for (Univ c : cs) { k.append(c.id).append(","); n *= c.n; }
    Univ u = univByKey.get(k.toString());
    if (u == null) { u = new Univ(univs.size(), false, 0, n, null); u.comps = cs; univs.add(u); univByKey.put(k.toString(), u); }
    return u;
  }

  Univ domUniv(tlc2.value.impl.Value v) {
    if (v instanceof Enumerable en && !(v instanceof SetEnumValue) && !(v instanceof IntervalValue)) {
      try {
        if (en.size() > 64) return null;
        v = (tlc2.value.impl.Value) v.toSetEnum();
      } catch (Throwable t) {
        return null;
      }
    }
    if (v instanceof IntervalValue iv) return iv.high >= iv.low && (long) iv.high - iv.low < 64 ? univInts(iv.low, iv.high) : null;
    if (!(v instanceof SetEnumValue se) || !safeNormalize(se)) return null;
    int n = se.elems.size();
    if (n == 0 || n > 64) return null;
    if (!(se.elems.elementAt(0) instanceof TupleValue t0)) {
      List<tlc2.value.impl.Value> vs = new ArrayList<>();
      for (int i = 0; i < n; i++) vs.add(se.elems.elementAt(i));
      return univOfValues(vs);
    }
    int m = t0.elems.length;
    if (m == 0) return null;
    List<Set<tlc2.value.impl.Value>> cs = new ArrayList<>();
    for (int c = 0; c < m; c++) cs.add(new LinkedHashSet<>());
    for (int i = 0; i < n; i++) {
      if (!(se.elems.elementAt(i) instanceof TupleValue t) || t.elems.length != m) return null;
      for (int c = 0; c < m; c++) cs.get(c).add(t.elems[c]);
    }
    List<Univ> us = new ArrayList<>();
    int prod = 1;
    for (Set<tlc2.value.impl.Value> c : cs) {
      Univ u = univOfValues(new ArrayList<>(c));
      if (u == null || u.comps != null) return null;
      us.add(u);
      prod *= u.n;
    }
    return prod == n ? univTuples(us) : null;
  }

  Lay leafOfConst(ExprOrOpArgNode s) {
    if (levelOfNode(s) != 0 || !stateFree(s, new HashSet<>()) || !pure(s, new HashSet<>())) return null;
    tlc2.value.impl.Value v = constEval(s);
    if (v == null) return null;
    if (v instanceof SetEnumValue se) {
      if (!safeNormalize(se)) return null;
      if (se.elems.size() == 2 && se.elems.elementAt(0) instanceof BoolValue && se.elems.elementAt(1) instanceof BoolValue) return new Lay(LLEAF, T_BOOL, null, null, null, null, 1, s, true);
    }
    Univ u = setUniv(v, 1 << 16);
    if (u == null) {
      PackU pu = packUniv(v);
      return pu != null ? new Lay(LLEAF, null, null, null, null, null, 1, s, !hasCons, pu) : null;
    }
    int cnt = v instanceof SetEnumValue se2 ? se2.elems.size() : u.n;
    if (u.ints) return u.lo >= Integer.MIN_VALUE && u.lo + u.n - 1 <= Integer.MAX_VALUE ? new Lay(LLEAF, new Ty(TI, u.lo, u.lo + u.n - 1, null, null), null, null, null, null, 1, s, cnt == u.n) : null;
    return new Lay(LLEAF, new Ty(TE, 0, 0, u, u), null, null, null, null, 1, s, true);
  }

  Lay layOf(ExprOrOpArgNode s, int depth) {
    if (depth > 6) return leafBoxed(s);
    if (s instanceof OpApplNode a && a.getOperator() instanceof OpDefNode d) {
      int oc = BuiltInOPs.getOpCode(d.getName());
      ExprOrOpArgNode[] g = a.getArgs();
      if (oc == OPCODE_sof) {
        Univ dom = levelOfNode(g[0]) == 0 && stateFree(g[0], new HashSet<>()) ? domUniv(constEval(g[0])) : null;
        if (dom != null) {
          Lay el = layOf(g[1], depth + 1);
          if ((long) el.n * dom.n <= 512) return new Lay(LFCN, null, dom, el, null, null, el.n * dom.n, s, true);
        }
        return leafBoxed(s);
      }
      if (oc == OPCODE_sor) {
        TreeMap<String, Lay> m = new TreeMap<>(this::atomCmp);
        for (ExprOrOpArgNode p : g) {
          ExprOrOpArgNode[] pa = ((OpApplNode) p).getArgs();
          if (!(pa[0] instanceof StringNode sn)) return leafBoxed(s);
          m.put(atomOf(new StringValue(sn.getRep())), layOf(pa[1], depth + 1));
        }
        int n = 0;
        for (Lay l : m.values()) n += l.n;
        if (n > 512) return leafBoxed(s);
        return new Lay(LREC, null, null, null, new ArrayList<>(m.keySet()), new ArrayList<>(m.values()), n, s, true);
      }
      if (oc == OPCODE_subset && levelOfNode(g[0]) == 0 && stateFree(g[0], new HashSet<>())) {
        Univ u = setUnivTS(constEval(g[0]), MAXVU);
        if (u != null) return new Lay(LLEAF, new Ty(TS, 0, 0, u, u), null, null, null, null, 1, s, true);
        return leafBoxed(s);
      }
      Lay c = leafOfConst(s);
      if (c != null) return c;
      if (oc == 0 && g.length == 0 && d.getKind() == UserDefinedOpKind && !isStd(d)) {
        Object o = tool.lookup(d, Context.Empty, false);
        OpDefNode dd = o instanceof OpDefNode od ? od : d;
        if (dd.getBody() != null && dd.getArity() == 0) {
          Lay r = layOf(dd.getBody(), depth + 1);
          if (r.kind != LLEAF) return r;
        }
      }
      return leafBoxed(s);
    }
    Lay c = leafOfConst(s);
    return c != null ? c : leafBoxed(s);
  }

  boolean closedUnder(Univ u, Set<String> dom) {
    if (u == null || u.ints) return true;
    if (u.comps != null) { for (Univ c : u.comps) if (!closedUnder(c, dom)) return false; return true; }
    if (u.vals != null) return !u.hasMv();
    boolean any = false, all = true;
    for (String d : dom) { if (u.at.contains(d)) any = true; else all = false; }
    return !any || all;
  }

  final Map<String, String> genPosConst = new HashMap<>();
  final Map<String, String> genPosTab = new HashMap<>();

  String posInGen(Univ u, ExprOrOpArgNode e, Ctx x, boolean[] allIn) {
    if (u.comps != null) {
      String pc = posCode(u, e, x);
      if (pc != null) {
        if (e instanceof OpApplNode ka && ka.getArgs().length == u.comps.size()) {
          boolean ok = true;
          for (int c = 0; c < u.comps.size() && ok; c++) {
            Univ cu = u.comps.get(c);
            TX tc = tv(ka.getArgs()[c], x);
            if (tc == null) ok = false;
            else if (cu.ints) ok = tc.t.k == TI && tc.t.lo >= cu.lo && tc.t.hi < cu.lo + cu.n;
            else ok = tc.t.k == TE && tc.t.el != null && cu.has(tc.t.el);
          }
          allIn[0] = ok && !x.primed && !x.init;
        }
        return pc;
      }
      return "tl_lpos(" + ev(e, x) + ", U" + u.id + "v, " + u.n + ")";
    }
    if (levelOfNode(e) == 0 && stateFree(e, new HashSet<>()) && pure(e, new HashSet<>())) {
      tlc2.value.impl.Value cv = constEval(e);
      if (cv != null && valueSupported(cv)) {
        boolean found = false;
        for (tlc2.value.impl.Value v : u.vals) if (v.equals(cv)) { found = true; break; }
        if (!found) return "-1";
        allIn[0] = true;
        String key = u.id + ":" + cv.getClass().getSimpleName() + ":" + cv.toString();
        String nm = genPosConst.get(key);
        if (nm == null) {
          nm = "GPC" + genPosConst.size();
          genPosConst.put(key, nm);
          protos.append("static int ").append(nm).append(";\n");
          consts.append("  ").append(nm).append(" = tl_lpos(").append(value(cv, null)).append(", U").append(u.id).append("v, ").append(u.n).append(");\n");
        }
        return nm;
      }
    }
    if (e instanceof OpApplNode ra && ra.getOperator() instanceof OpDefNode rd && BuiltInOPs.getOpCode(rd.getName()) == OPCODE_rc) {
      ExprOrOpArgNode[] g = ra.getArgs();
      int nf = g.length, dyn = -1;
      String[] fnames = new String[nf];
      tlc2.value.impl.Value[] cvals = new tlc2.value.impl.Value[nf];
      TX dynTx = null;
      Univ dynU = null;
      ExprOrOpArgNode dynExpr = null;
      boolean ok = nf > 0;
      for (int i = 0; i < nf && ok; i++) {
        ExprOrOpArgNode[] pa = ((OpApplNode) g[i]).getArgs();
        if (!(pa[0] instanceof StringNode sn)) { ok = false; break; }
        fnames[i] = sn.getRep().toString();
        tlc2.value.impl.Value cv = levelOfNode(pa[1]) == 0 && stateFree(pa[1], new HashSet<>()) && pure(pa[1], new HashSet<>()) ? constEval(pa[1]) : null;
        if (cv != null) {
          cvals[i] = cv;
          if (!valueSupported(cv)) ok = false;
        } else if (dyn < 0) {
          TX t = tv(pa[1], x);
          if (t != null && t.t.k == TE && t.t.el != null && t.t.el.at != null && t.t.el.n <= 64) { dyn = i; dynTx = t; dynU = t.t.el; dynExpr = pa[1]; }
          else if (t != null && t.t.k == TI && t.t.lo > Long.MIN_VALUE && t.t.hi < Long.MAX_VALUE && t.t.hi - t.t.lo < 64) { dyn = i; dynTx = t; dynU = univInts(t.t.lo, t.t.hi); dynExpr = pa[1]; }
          else ok = false;
        } else ok = false;
      }
      if (ok && dyn >= 0) {
        StringBuilder key = new StringBuilder().append(u.id).append(":").append(dynU.id).append(":").append(dyn).append(":");
        for (int i = 0; i < nf; i++) key.append(fnames[i]).append("=").append(i == dyn ? "*" : cvals[i].toString()).append(",");
        String tn = genPosTab.get(key.toString());
        if (tn == null) {
          tn = "GPT" + genPosTab.size();
          genPosTab.put(key.toString(), tn);
          protos.append("static int ").append(tn).append("[").append(dynU.n).append("];\n");
          StringBuilder cb = new StringBuilder("  for (uint32_t _k = 0; _k < " + dynU.n + "u; _k++) { V _rk[" + nf + "], _rv[" + nf + "]; ");
          for (int i = 0; i < nf; i++) {
            cb.append("_rk[").append(i).append("] = ").append(str(UniqueString.uniqueStringOf(fnames[i]))).append("; ");
            cb.append("_rv[").append(i).append("] = ").append(i == dyn ? "U" + dynU.id + "v[_k]" : value(cvals[i], null)).append("; ");
          }
          cb.append(tn).append("[_k] = tl_lpos(mk_fcn(_rk, _rv, ").append(nf).append("), U").append(u.id).append("v, ").append(u.n).append("); }\n");
          consts.append(cb);
        }
        Set<Object> matched = new HashSet<>();
        for (tlc2.value.impl.Value v : u.vals) {
          if (!(v instanceof RecordValue rv) || rv.names.length != nf) continue;
          boolean m = true;
          tlc2.value.impl.Value dv = null;
          for (int i = 0; i < nf && m; i++) {
            int j = -1;
            for (int q = 0; q < nf; q++) if (rv.names[q].toString().equals(fnames[i])) { j = q; break; }
            if (j < 0) { m = false; break; }
            if (i == dyn) dv = rv.values[j];
            else if (!rv.values[j].equals(cvals[i])) m = false;
          }
          if (!m || dv == null) continue;
          if (dynU.ints && dv instanceof IntValue iv && iv.val >= dynU.lo && iv.val < dynU.lo + dynU.n) matched.add((long) iv.val);
          else if (!dynU.ints) { String a = atomOf(dv); if (a != null && dynU.at.contains(a)) matched.add(a); }
        }
        allIn[0] = matched.size() == dynU.n && !x.primed && !x.init;
        String dp = directPos(dynU, dynExpr, x);
        if (dp != null) return tn + "[" + dp + "]";
        if (dynU.ints) return "({ int64_t _q = " + dynTx.c + " - " + dynU.lo + "ll; (_q >= 0 && _q < " + dynU.n + ") ? " + tn + "[_q] : -1; })";
        if (dynTx.c.startsWith("AT_")) return tn + "[" + dynU.pos(dynTx.c.substring(3)) + "]";
        return "({ int _q = U" + dynU.id + "p[" + dynTx.c + "]; _q >= 0 ? " + tn + "[_q] : -1; })";
      }
    }
    return "tl_lpos(" + ev(e, x) + ", U" + u.id + "v, " + u.n + ")";
  }

  boolean layClosed(Lay l, Set<String> dom) {
    switch (l.kind) {
    case LLEAF: return l.t == null || closedUnder(l.t.fixed, dom);
    case LFCN: return closedUnder(l.dom, dom) && layClosed(l.el, dom);
    default: for (Lay f : l.fl) if (!layClosed(f, dom)) return false; return true;
    }
  }

  void layIds(Lay l) {
    if (l.kind == LLEAF || l.id >= 0) return;
    l.id = lays.size();
    lays.add(l);
    if (l.kind == LFCN) layIds(l.el); else for (Lay f : l.fl) layIds(f);
  }

  String rawTx(Ty t, String raw) {
    switch (t.k) {
    case TB: return "((int)" + raw + ")";
    case TI: return "((int64_t)" + raw + " + " + t.lo + "ll)";
    case TE: return "((uint32_t)" + raw + ")";
    default: return "((uint64_t)" + raw + ")";
    }
  }

  TX txOfRaw(Ty t, String raw, boolean exact) {
    String c = rawTx(t, raw);
    switch (t.k) {
    case TB: return txBool(c);
    case TI: return txInt(c, exact ? t.lo : Long.MIN_VALUE, exact ? t.hi : Long.MAX_VALUE);
    case TE: return txEnum(c, exact ? t.fixed : null);
    default: { Univ u = t.fixed; return new TX(new Ty(TS, 0, 0, u, u), null, w -> w == u ? c : null); }
    }
  }

  String boxLeaf(Lay l, String raw) { return l.t == null ? raw : boxRawT(l.t, raw); }

  String boxRawT(Ty t, String r) {
    switch (t.k) {
    case TB: return r;
    case TI: return "TLBX(v_int((int64_t)" + r + " + " + t.lo + "ll))";
    case TE: return "TLBX(AT[" + r + "])";
    default: return "TLBX(" + mbox(t.fixed, r) + ")";
    }
  }

  String unboxT(Ty t, String v, String side) {
    switch (t.k) {
    case TB: return "tl_ubb(" + v + ", &" + side + ")";
    case TI: return "tl_ubi(" + v + ", " + t.lo + "ll, &" + side + ")";
    case TE: return "tl_ube(" + v + ", &" + side + ")";
    default: return "tl_ubm(" + v + ", U" + t.fixed.id + "v, " + t.fixed.n + ", &" + side + ")";
    }
  }

  String rawOfT(Ty t, SemanticNode e, Ctx x, String side) {
    TX v = tv(e, x);
    if (v != null) {
      if (t.k == TB && v.t.k == TB) return "(V)(" + v.c + ")";
      if (t.k == TI && v.t.k == TI) {
        if (v.t.lo >= t.lo && v.t.hi <= Integer.MAX_VALUE && v.t.hi - t.lo < 0x7FFFFFFFL)
          return t.lo == 0 ? "(V)(" + v.c + ")" : "(V)((" + v.c + ") - " + t.lo + "ll)";
        return "tl_rawi(" + v.c + ", " + t.lo + "ll, &" + side + ")";
      }
      if (t.k == TE && v.t.k == TE) return "(V)(" + v.c + ")";
      if (t.k == TS && v.t.k == TS) { String m = v.r.apply(t.fixed); if (m != null) return "(V)(" + m + ")"; }
    }
    if (t.k == TI && isInt(e, x)) return "tl_rawi(" + iv(e, x) + ", " + t.lo + "ll, &" + side + ")";
    if (t.k == TB && isBoolish(e)) return "(V)(" + bo(e, x) + ")";
    return unboxT(t, ev(e, x), side);
  }

  String evNorm(ExprOrOpArgNode e, Ctx x) { return "({ V _nv = " + ev(e, x) + "; VK(_nv) == K_LAZY ? v_norm(_nv) : _nv; })"; }

  String lb(Lay l) { layIds(l); return "LB" + l.id; }

  String posCode(Univ dom, ExprOrOpArgNode k, Ctx x) {
    String dp = directPos(dom, k, x);
    if (dp != null) return "(int)" + dp;
    if (dom.comps != null) {
      if (k instanceof OpApplNode ka && ka.getOperator() instanceof OpDefNode kd && BuiltInOPs.getOpCode(kd.getName()) == OPCODE_tup && ka.getArgs().length == dom.comps.size()) {
        List<String> ps = new ArrayList<>();
        for (int i = 0; i < dom.comps.size(); i++) {
          String p = posTyped(dom.comps.get(i), ka.getArgs()[i], x);
          if (p == null) return null;
          ps.add(p);
        }
        StringBuilder b = new StringBuilder("({ int _tp = 0, _tq; ");
        for (int i = 0; i < ps.size(); i++) b.append("_tq = ").append(ps.get(i)).append("; if (_tq < 0) _tp = -1; else if (_tp >= 0) _tp = _tp * ").append(dom.comps.get(i).n).append(" + _tq; ");
        return b.append("_tp; })").toString();
      }
      return null;
    }
    return posTyped(dom, k, x);
  }

  String posTyped(Univ dom, ExprOrOpArgNode k, Ctx x) {
    String dp = directPos(dom, k, x);
    if (dp != null) return "(int)" + dp;
    TX t = tv(k, x);
    if (t == null) return null;
    if (!dom.ints && t.t.k == TE) {
      if (t.c.startsWith("AT_")) return Integer.toString(dom.pos(t.c.substring(3)));
      return "U" + dom.id + "p[" + t.c + "]";
    }
    if (dom.ints && t.t.k == TI) return "({ int64_t _q = " + t.c + " - " + dom.lo + "ll; (_q >= 0 && _q < " + dom.n + ") ? (int)_q : -1; })";
    return null;
  }

  String posAny(Univ dom, ExprOrOpArgNode k, Ctx x) {
    String p = posCode(dom, k, x);
    return p != null ? p : "tl_lpos(" + ev(k, x) + ", U" + dom.id + "v, " + dom.n + ")";
  }

  final Set<Integer> demoted = new HashSet<>();
  int[] boxCount, writes;
  int failDepth;

  String locBox(Loc l) {
    if (l.lay.kind == LLEAF) return boxLeaf(l.lay, readSlot(l));
    if (failDepth == 0 && l.var >= 0) boxCount[l.var]++;
    if (!l.chk) return lb(l.lay) + "((" + l.arr + ") + (" + l.off + "))";
    return "({ int _lo = " + l.off + "; if (RV(" + l.arr + ", _lo) == VOOT) tl_oot(tl_spec.slotnames[_lo]); " + lb(l.lay) + "((" + l.arr + ") + _lo); })";
  }

  String readSlot(Loc l) {
    if (!l.chk) return "(" + l.arr + ")[" + l.off + "]";
    return "({ int _lo = " + l.off + "; V _lv = RV(" + l.arr + ", _lo); if (_lv == VOOT) tl_oot(tl_spec.slotnames[_lo]); _lv; })";
  }

  Loc loc(SemanticNode n, Ctx x) {
    if (boxedMode || vlay == null) return null;
    if (n instanceof LabelNode l) return loc(l.getBody(), x);
    if (n instanceof SubstInNode s) return loc(s.getBody(), pushSubst(s, x));
    if (!(n instanceof OpApplNode a)) return null;
    SymbolNode op = a.getOperator();
    ExprOrOpArgNode[] g = a.getArgs();
    if (op instanceof OpDeclNode d) {
      if (d.getKind() != VariableDeclKind || g.length > 0) return null;
      if (x.primed && isEnAbstractVar(d, x)) return null;
      Bind sb = lookupSubst(d, x);
      if (sb != null) return sb instanceof BSubst bs ? loc(bs.e(), x.withSubst(bs.env(), bs.subst())) : null;
      Integer i = varIndex.get(d);
      return i != null && agg(i) ? new Loc(vlay[i], x.primed ? "s1" : "s0", Integer.toString(vbase[i]), i, x.primed || x.init) : null;
    }
    if (op instanceof FormalParamNode fp) {
      if (g.length > 0) return null;
      Bind b = x.env.get(fp);
      if (b instanceof BExpr e) return loc(e.e(), x.withSubst(e.env(), e.subst()));
      if (b instanceof BLoc bl) return bl.l();
      return null;
    }
    if (!(op instanceof OpDefNode d)) return null;
    if (g.length == 0 && x.env.get(d) instanceof BLoc bl) return bl.l();
    int oc = BuiltInOPs.getOpCode(d.getName());
    if (oc == OPCODE_prime) return !x.primed && !x.init ? loc(g[0], x.prime()) : null;
    if (oc == OPCODE_fa) {
      Loc b = loc(g[0], x);
      if (b == null || b.lay.kind != LFCN) return null;
      String dp = directPos(b.lay.dom, g[1], x);
      if (dp != null) return new Loc(b.lay.el, b.arr, "(" + b.off + ") + " + b.lay.el.n + " * " + dp, b.var, b.chk);
      String p = posAny(b.lay.dom, g[1], x);
      failDepth++;
      String chk;
      try {
        chk = "({ int _dp = " + p + "; if (_dp < 0) tl_dfail(" + locBox(b) + ", " + ev(g[1], x) + "); _dp; })";
      } finally {
        failDepth--;
      }
      return new Loc(b.lay.el, b.arr, "(" + b.off + ") + " + b.lay.el.n + " * " + chk, b.var, b.chk);
    }
    if (oc == OPCODE_rs) {
      Loc b = loc(g[0], x);
      if (b == null || b.lay.kind != LREC || !(g[1] instanceof StringNode sn)) return null;
      int fi = b.lay.fn.indexOf(atomOf(new StringValue(sn.getRep())));
      if (fi < 0) return null;
      return new Loc(b.lay.fl.get(fi), b.arr, "(" + b.off + ") + " + b.lay.foff(fi), b.var, b.chk);
    }
    return null;
  }

  TX tvLoc(OpApplNode n, Ctx x) {
    Loc l = loc(n, x);
    if (l == null || l.lay.kind != LLEAF || l.lay.t == null) return null;
    return txOfRaw(l.lay.t, readSlot(l), !l.chk);
  }

  final Map<OpDefNode, Lay> activeRecShape = new HashMap<>();
  final Map<String, String> aggRecFns = new HashMap<>();
  final Set<String> aggRecSafe = new HashSet<>();
  int nAggRec = 0;

  boolean actRef(SemanticNode n, OpDefNode d) {
    if (n instanceof LabelNode l) return actRef(l.getBody(), d);
    if (n instanceof LetInNode l) return actRef(l.getBody(), d);
    if (!(n instanceof OpApplNode a)) return false;
    if (a.getOperator() == d) return a.getArgs().length == 0;
    if (!(a.getOperator() instanceof OpDefNode od)) return false;
    ExprOrOpArgNode[] g = a.getArgs();
    switch (BuiltInOPs.getOpCode(od.getName())) {
    case OPCODE_cl: case OPCODE_land: case OPCODE_dl: case OPCODE_lor:
      for (ExprOrOpArgNode b : g) if (actRef(b, d)) return true;
      return false;
    case OPCODE_be: return actRef(g[0], d);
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
          Lay sk = !md && d.getBody() != null ? shapeOf(d.getBody(), c, 0) : null;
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
          if (!md && stLets.contains(d) && d.getBody() != null && loc(d.getBody(), c) == null && shapeOf(d.getBody(), c, 0) == null) {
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
        FormalParamNode[][] ps = a.getBdedQuantSymbolLists();
        ExprNode[] bs = a.getBdedQuantBounds();
        boolean[] tup = a.isBdedQuantATuple();
        if (ps.length == 1 && !tup[0] && ps[0].length == 1 && levelOfNode(bs[0]) == 0 && stateFree(bs[0], new HashSet<>()) && domUniv(constEval(bs[0])) == L.dom) {
          String k = nm("_k"), xv = nm("_x");
          Ty et = L.dom.comps != null ? null : L.dom.ints ? tInt(L.dom.lo, L.dom.lo + L.dom.n - 1) : new Ty(TE, 0, 0, L.dom, null);
          o.append("for (uint32_t ").append(k).append(" = 0; ").append(k).append(" < ").append(L.dom.n).append("u; ").append(k).append("++) { V ").append(xv).append(" = U").append(L.dom.id).append("v[").append(k).append("];\n");
          BVal kbv = new BVal(xv, et, null, null, false, null, null, null, false, null, null, -1, L.dom, k, x.scope);
          Ctx kx = new Ctx(x.env.with(ps[0][0], kbv), x.primed, x.init, x.at, x.live, x.mayAssign, x.mustAssign, x.scope, x.s0Known, x.fcnCse, x.recCse).live(xv);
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

  boolean hasAnyAgg() {
    if (vlay == null) return false;
    for (int i = 0; i < vars.length; i++) if (agg(i)) return true;
    return false;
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
        Univ ru = setUnivTS(constEval(ra.getArgs()[0]), MAXVU);
        if (ru != null && ru == et.fixed && ru.n <= 12) { rcard = 1 << ru.n; elemExpr = ru.n < 3 ? ixVar + "[" + qVar + "]" : subsetOrder(ru.n) + "[" + ixVar + "[" + qVar + "]]"; }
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
    if (tryDirectInAgg(vi, set, x, kk, o)) return;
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

  void genLay(Lay l, StringBuilder pre, StringBuilder body) {
    String id = Integer.toString(l.id);
    pre.append("static V LB").append(id).append("(const V *p);\nstatic int LU").append(id).append("(V v, V *p);\nstatic int MK").append(id).append("(const V *p);\n");
    int n = l.kind == LFCN ? l.dom.n : l.fn.size();
    StringBuilder b = new StringBuilder("static V LB" + id + "(const V *p) {\n  V k[" + n + "], v[" + n + "];\n");
    StringBuilder u = new StringBuilder("static int LU" + id + "(V v, V *p) {\n  if (VK(v) != K_FCN || VN(v) != " + n + "u) return 0;\n  const uint32_t *k = tl_fkeys(v), *x = tl_fvals(v);\n");
    StringBuilder m = new StringBuilder("static int MK" + id + "(const V *p) {\n  V *s0 = NULL, *s1 = NULL; (void)s0; (void)s1;\n");
    if (l.kind == LFCN) {
      String d = "U" + l.dom.id + "v";
      int st = l.el.n;
      b.append("  for (uint32_t i = 0; i < ").append(n).append("u; i++) { k[i] = ").append(d).append("[i]; v[i] = ").append(elBox(l.el, "p + i * " + st)).append("; }\n");
      u.append("  for (uint32_t i = 0; i < ").append(n).append("u; i++) if (k[i] != ").append(d).append("[i]").append(l.dom.comps != null ? " && !veq(k[i], " + d + "[i])" : "").append(") return 0;\n");
      u.append("  for (uint32_t i = 0; i < ").append(n).append("u; i++) { ").append(elUnbox(l.el, "x[i]", "p + i * " + st)).append(" }\n");
      if (l.el.checks()) m.append("  for (uint32_t i = 0; i < ").append(n).append("u; i++) if (!(").append(elCheck(l.el, "p + i * " + st)).append(")) return 0;\n");
    } else {
      for (int i = 0; i < n; i++) {
        Lay f = l.fl.get(i);
        String fp = "p + " + l.foff(i);
        b.append("  k[").append(i).append("] = ").append(l.fn.get(i)).append("; v[").append(i).append("] = ").append(elBox(f, fp)).append(";\n");
        u.append("  if (k[").append(i).append("] != ").append(l.fn.get(i)).append(") return 0;\n");
        u.append("  { ").append(elUnbox(f, "x[" + i + "]", fp)).append(" }\n");
        if (f.checks()) m.append("  if (!(").append(elCheck(f, fp)).append(")) return 0;\n");
      }
    }
    b.append("  return mk_fcn(k, v, ").append(n).append(");\n}\n");
    u.append("  return 1;\n}\n");
    m.append("  return 1;\n}\n");
    body.append(b).append(u).append(m);
  }

  String elBox(Lay l, String p) {
    if (l.kind == LLEAF) return boxLeaf(l, "(" + p + ")[0]");
    layIds(l);
    return "LB" + l.id + "(" + p + ")";
  }

  String elUnbox(Lay l, String v, String p) {
    if (l.kind != LLEAF) { layIds(l); return "if (!LU" + l.id + "(" + v + ", " + p + ")) return 0;"; }
    if (l.t == null) return "(" + p + ")[0] = " + v + ";";
    return "V sd = VNONE; V r = " + unboxT(l.t, v, "sd") + "; if (r == VOOT) return 0; (" + p + ")[0] = r;";
  }

  String elCheck(Lay l, String p) {
    if (l.kind != LLEAF) { layIds(l); return "MK" + l.id + "(" + p + ")"; }
    if (l.exact) return "1";
    if (l.packU != null) return "(PU" + l.packU.id + "_idx((" + p + ")[0]) >= 0)";
    String s = ev(l.src, new Ctx(new Env(null), false, false, null, new ArrayList<>()));
    return "set_mem(" + s + ", " + boxLeaf(l, "(" + p + ")[0]") + ")";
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
    try {
      for (Context k = c; k != null; k = (Context) field(k, "next")) {
        SymbolNode s = (SymbolNode) field(k, "name");
        if (s == null) continue;
        boolean isDecl = s instanceof OpDeclNode;
        if (isDecl ? (se != null && se.m.containsKey(s)) : e.m.containsKey(s)) continue;
        Bind b = bindOfCtxVal(s, field(k, "value"), where);
        if (isDecl) {
          if (se == null) se = new Env(null);
          se.m.put(s, b);
        } else {
          e.m.put(s, b);
        }
      }
    } catch (ReflectiveOperationException ex) {
      throw new RuntimeException(ex);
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

  void assumeCode(StringBuilder pre) {
    ExprNode[] as = tool.getAssumptions();
    boolean[] ax = tool.getAssumptionIsAxiom();
    for (int i = 0; i < as.length; i++) {
      if (ax[i]) continue;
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
    for (Leaf x : l.init()) if (levelOfNode(x.e()) == 0) throw refuse("constant predicate in temporal property " + l.name(), x.e());
    if (levelOfNode(l.p().e()) == 0 || (l.q() != null && levelOfNode(l.q().e()) == 0)) throw refuse("constant predicate in temporal property " + l.name(), l.p().e());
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

  static Object rf(Object o, String f) {
    for (Class<?> c = o.getClass(); c != null; c = c.getSuperclass()) {
      try {
        java.lang.reflect.Field fl = c.getDeclaredField(f);
        fl.setAccessible(true);
        return fl.get(o);
      } catch (NoSuchFieldException e) {
      } catch (IllegalAccessException e) {
        throw new RuntimeException(e);
      }
    }
    throw new RuntimeException("no field " + f);
  }

  static Object rm(Object o, String m, Object... a) {
    for (Class<?> c = o.getClass(); c != null; c = c.getSuperclass()) {
      for (java.lang.reflect.Method mt : c.getDeclaredMethods()) {
        if (!mt.getName().equals(m) || mt.getParameterCount() != a.length) continue;
        try {
          mt.setAccessible(true);
          return mt.invoke(o, a);
        } catch (ReflectiveOperationException e) {
          throw new RuntimeException(e);
        }
      }
    }
    throw new RuntimeException("no method " + m);
  }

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
          tlcLoops(o, ps, bs, tup, cx, null, () ->
            "if (!(" + invIncBo(g[0], cx[0], allMask, seen) + ")) { " + r + " = 0; goto " + r + "_d; } ");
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

  String gen(String specName) {
    tlc2.tool.impl.ModelConfig mc = tool.getModelConfig();
    SemanticNode viewSpec = tool.getViewSpec();
    if (viewSpec != null && (!(viewSpec instanceof ExprNode ve) || ve.getLevel() > 1)) throw new Refuse("VIEW is not a state-level expression");
    deriveTypes();
    String sym = mc.getSymmetry();
    String symInit = "";
    if (sym != null && !sym.isEmpty()) {
      if (viewSpec != null) throw new Refuse("VIEW with SYMMETRY");
      OpDefNode sd = null;
      for (OpDefNode od : tool.getSpecProcessor().getRootModule().getOpDefs()) if (od.getName().toString().equals(sym)) sd = od;
      if (sd == null || sd.getArity() != 0) throw new Refuse("SYMMETRY " + sym + " is not a definition without arguments");
      symInit = "  tl_sym_init(" + cdef(sd) + "());\n";
      for (int i = 0; i < vars.length && !symTables; i++) symTables = typed(i) || agg(i);
      if (symTables) { symInit += "  tl_sym_tables();\n"; protos.append("static void tl_sym_tables(void);\n"); }
    }
    Action[] its = tool.getImpliedTemporals();
    boolean liveTaut = false;
    if (its.length > 0) {
      if (!symInit.isEmpty()) throw new Refuse("SYMMETRY with temporal properties");
      tlc2.tool.liveness.OrderOfSolution[] tlcOss;
      try {
        tlcOss = tlc2.tool.liveness.Liveness.processLiveness(tool);
      } catch (RuntimeException e) {
        throw new Refuse("temporal formula TLC cannot check: " + e.getMessage());
      }
      if (tlcOss.length == 0) {
        liveTaut = true;
      } else {
        try {
          for (Action f : tool.getTemporals()) fairness(unlabel(f.pred), f.con);
          String[] names = tool.getImpliedTemporalNames();
          for (int i = 0; i < its.length; i++) prop(unlabel(its[i].pred), its[i].con, List.of(), names[i], true);
          if (lives.isEmpty()) throw new Refuse("temporal properties that are all TRUE");
        } catch (Refuse r) {
          fairs.clear();
          lives.clear();
          gOss = tlcOss;
        }
      }
    }

    StringBuilder initB = new StringBuilder();
    Vect<Action> inits = tool.getInitStateSpec();
    for (int i = 0; i < inits.size(); i++) lazyInfWalk(inits.elementAt(i).pred, true, new HashSet<>(), 0);
    if (tool.getNextStateSpec() != null) lazyInfWalk(tool.getNextStateSpec().pred, false, new HashSet<>(), 0);
    ExprOrOpArgNode[] ig = new ExprOrOpArgNode[inits.size()];
    for (int i = 0; i < ig.length; i++) {
      Action ac = inits.elementAt(i);
      if (ac.con != Context.Empty) throw refuse("initial predicate with a context", ac.pred);
      ig[i] = unlabel(ac.pred);
    }
    Ctx ix = new Ctx(new Env(null), false, true, null, new ArrayList<>(), 0L, 0L);
    curSite = site("Init");
    if (ig.length > 0) conj(ig, 0, ix, simpleK((o, y) -> o.append("tl_emit_init(s0);\n")), initB);

    Action next = tool.getNextStateSpec();
    StringBuilder nextB = new StringBuilder();
    Ctx nx = new Ctx(new Env(null), false, false, null, new ArrayList<>(), 0L, 0L).knownS0();
    if (next != null && next.con != Context.Empty) throw refuse("next-state action with a context", next.pred);
    curSite = site("Next");
    actPreds = new java.util.IdentityHashMap<>();
    Map<String, Integer> actOps = new LinkedHashMap<>();
    for (Action ac : tool.getActions()) {
      String an = ac.getName() != null ? ac.getName().toString() : (ac.getOpDef() != null ? ac.getOpDef().getName().toString() : "Action");
      Integer aid = actOps.get(an);
      if (aid == null) { aid = actOps.size(); actOps.put(an, aid); }
      actPreds.put(ac.pred, aid);
      actPreds.put(unlabel(ac.pred), aid);
    }
    if (next != null && tool.getActions().length > 0) {
      String nn = next.getName() != null ? next.getName().toString() : (next.getOpDef() != null ? next.getOpDef().getName().toString() : "Next");
      collectActOpNames(next.pred, nn, actOps, new HashSet<>());
    }
    inAct = false;
    long fullMask = vars.length < 63 ? (1L << vars.length) - 1L : Long.MAX_VALUE;
    if (next != null) act(unlabel(next.pred), nx, simpleK((o, y) -> o.append(!NOFAST && vars.length <= 63 && y.mustAssign == fullMask ? "tl_emit_full(s0, s1);\n" : tool.getActions().length > 1 && curActId >= 0 ? "tl_emit_a(s0, s1, " + curActId + ");\n" : "tl_emit(s0, s1);\n")), nextB);
    actPreds = null;

    StringBuilder invB = new StringBuilder();
    StringBuilder invcB = new StringBuilder();
    Action[] invs = tool.getInvariants();
    String[] invNames = tool.getInvNames();
    long allMask = nslots > 0 && nslots <= 63 ? (1L << nslots) - 1L : -1L;
    boolean anyBox = false;
    for (int i = 0; i < vars.length; i++) if (!typed(i) && !(agg(i) && !vlay[i].hasBox())) { anyBox = true; break; }
    int skipWork = 0;
    if (anyBox && invs.length > 0 && nslots > 0 && nslots <= 63) {
      for (int i = 0; i < invs.length; i++) if (invs[i].con == Context.Empty) skipWork += invIncWork(unlabel(invs[i].pred), allMask, new HashSet<>());
    }
    boolean hasInvc = !NOFAST && viewSpec == null && anyBox && invs.length > 0 && nslots > 0 && nslots <= 63 && skipWork >= 6;
    if (hasInvc) {
      for (int i = 0; i < invs.length; i++) {
        Ctx ci = ctxOf(invs[i].con, invs[i].pred, true);
        invcB.append("  TL_SITE(").append(site("invariant " + invNames[i])).append(");\n");
        invcB.append("  tl_curk = ").append(i).append(";\n");
        boolCtx = nbAt(unlabel(invs[i].pred));
        invcB.append("  if (!(").append(invs[i].con == Context.Empty ? invIncBo(unlabel(invs[i].pred), ci, allMask, new HashSet<>()) : bo(unlabel(invs[i].pred), ci)).append(")) return ").append(i).append(";\n");
        boolCtx = null;
      }
    } else {
      for (int i = 0; i < invs.length; i++) {
        Ctx c = ctxOf(invs[i].con, invs[i].pred, true);
        invB.append("  TL_SITE(").append(site("invariant " + invNames[i])).append(");\n");
        invB.append("  tl_curk = ").append(i).append(";\n");
        invB.append("  if (!(").append(bc(unlabel(invs[i].pred), c, nbAt(unlabel(invs[i].pred)))).append(")) return ").append(i).append(";\n");
      }
    }
    StringBuilder maxB = new StringBuilder();
    List<String> maxNames = new ArrayList<>();
    String mxe = System.getenv("TLAC_MAX");
    if (mxe != null) for (String nm : mxe.split(",")) {
      nm = nm.trim();
      if (nm.isEmpty()) continue;
      OpDefNode md = null;
      for (OpDefNode od : tool.getSpecProcessor().getRootModule().getOpDefs()) if (od.getName().toString().equals(nm)) md = od;
      if (md == null || md.getArity() != 0 || md.getKind() != UserDefinedOpKind || md.getBody() == null || levelOf(md) > 1)
        throw new Refuse("TLAC_MAX " + nm + " is not a state-level definition without arguments");
      if (!symInit.isEmpty()) throw new Refuse("SYMMETRY with TLAC_MAX");
      Ctx c = new Ctx(new Env(null), false, false, null, new ArrayList<>()).knownS0();
      maxB.append("  TL_SITE(").append(site("maximum " + nm)).append(");\n");
      maxB.append("  r[").append(maxNames.size()).append("] = ").append(iv(md.getBody(), c)).append(";\n");
      maxNames.add(nm);
    }
    StringBuilder actB = new StringBuilder();
    Action[] acts = tool.getImpliedActions();
    String[] actNames = tool.getImpliedActNames();
    for (int i = 0; i < acts.length; i++) {
      Ctx c = ctxOf(acts[i].con, acts[i].pred, true);
      actB.append("  TL_SITE(").append(site("property " + actNames[i])).append(");\n");
      actB.append("  tl_curk = ").append(i).append(";\n");
      actB.append("  if (!(").append(bc(unlabel(acts[i].pred), c, nbAt(acts[i].pred))).append(")) return ").append(i).append(";\n");
    }
    StringBuilder consB = new StringBuilder(), aconsB = new StringBuilder();
    for (ExprNode e : tool.getModelConstraints()) {
      Ctx c = new Ctx(new Env(null), false, false, null, new ArrayList<>());
      consB.append("  TL_SITE(").append(site("constraint")).append(");\n  if (!(").append(bc(unlabel(e), c, nbAt(e))).append(")) return 0;\n");
    }
    for (ExprNode e : tool.getActionConstraints()) {
      Ctx c = new Ctx(new Env(null), false, false, null, new ArrayList<>()).knownS0();
      aconsB.append("  TL_SITE(").append(site("action constraint")).append(");\n  if (!(").append(bc(unlabel(e), c, nbAt(e))).append(")) return 0;\n");
    }
    boolean cons = consB.length() > 0 || aconsB.length() > 0;
    if (cons && !maxNames.isEmpty()) throw new Refuse("CONSTRAINT or ACTION_CONSTRAINT with TLAC_MAX");
    StringBuilder ipB = new StringBuilder();
    Action[] ips = tool.getImpliedInits();
    for (int i = 0; i < ips.length; i++) {
      Ctx c = ctxOf(ips[i].con, ips[i].pred, true);
      ipB.append("  if (!(").append(bc(unlabel(ips[i].pred), c, nbAt(ips[i].pred))).append(")) return ").append(i).append(";\n");
    }

    StringBuilder viewB = new StringBuilder();
    if (viewSpec != null) {
      Ctx c = new Ctx(new Env(null), false, false, null, new ArrayList<>()).knownS0();
      viewB.append("  TL_SITE(").append(site("VIEW")).append(");\n");
      viewB.append("  return ").append(ev((ExprNode)viewSpec, c)).append(";\n");
    }
    StringBuilder assumePre = new StringBuilder();
    if (liveTaut) assumePre.append("  tl_oskip = 1; tl_fail(77, \"%s\", ").append(cq(trimNl(MP.getMessage(EC.TLC_LIVE_FORMULA_TAUTOLOGY)))).append(");\n");
    else assumeCode(assumePre);

    String liveDefs = liveB() + (gOss != null ? gLive(gOss) : "");
    boolean anyTyped = hasAnyTyped();
    StringBuilder invbB = new StringBuilder();
    if (anyTyped) {
      Map<OpDefNode, String> saveOps = new HashMap<>(opFns);
      opFns.clear();
      boxedMode = true;
      for (int i = 0; i < invs.length; i++) {
        Ctx c = ctxOf(invs[i].con, invs[i].pred, true);
        invbB.append("  if (!(").append(bc(unlabel(invs[i].pred), c, nbAt(invs[i].pred))).append(")) return ").append(i).append(";\n");
      }
      boxedMode = false;
      opFns.clear();
      opFns.putAll(saveOps);
    }
    for (String k : new ArrayList<>(strings))
      for (char ch : k.toCharArray()) if (ch < 128) str(UniqueString.uniqueStringOf(String.valueOf(ch)));
    List<String> sorted = new ArrayList<>(strings);
    sorted.sort(Comparator.comparingInt(s -> UniqueString.uniqueStringOf(s).getTok()));
    StringBuilder strInit = new StringBuilder();
    for (int r = 0; r < sorted.size(); r++)
      strInit.append("  ").append(strVars.get(sorted.get(r))).append(" = v_str(").append(r).append(", ").append(cstr(sorted.get(r))).append(");\n");
    for (String k : sorted) if (k.length() == 1 && k.charAt(0) < 128) strInit.append("  tl_chr[").append((int) k.charAt(0)).append("] = ").append(strVars.get(k)).append(";\n");
    List<String> mvs = new ArrayList<>(mvVars.keySet());
    mvs.sort(Comparator.comparingInt(s -> UniqueString.uniqueStringOf(s).getTok()));
    for (int r = 0; r < mvs.size(); r++)
      strInit.append("  ").append(mvVars.get(mvs.get(r))).append(" = v_mv(").append(r).append(", ").append(cstr(mvs.get(r))).append(");\n");

    StringBuilder out = new StringBuilder();
    if (anyUsed) out.append("#define TLAC_ANY 1\n");
    out.append("#include \"tlac.h\"\n#include <stdlib.h>\n#include <string.h>\n");
    out.append("#if defined(__GNUC__) && !defined(__clang__)\n#define TL_HOT __attribute__((optimize(\"O3\")))\n#else\n#define TL_HOT\n#endif\n");
    out.append("#define RV(s, i) ({ V _rv = (s)[i]; if (__builtin_expect(_rv == VNONE, 0)) tl_fail(75, tl_msgs[TL_MSG_UNDEF_ID], tl_spec.slotnames[i]); _rv; })\n");
    out.append("#define RVB(s, i) ({ V _rv = (s)[i]; if (__builtin_expect(_rv == VNONE, 0)) tl_fail(75, tl_msgs[TL_MSG_UNDEF_ID], tl_spec.varnames[i]); _rv; })\n");
    out.append(emitMsgs());
    out.append("V tl_merge(V f, V g);\nstatic __thread int tl_en_flag;\n");
    for (String s : strVars.values()) out.append("static V ").append(s).append(";\n");
    for (String s : mvVars.values()) out.append("static V ").append(s).append(";\n");
    StringBuilder tcon = new StringBuilder();
    out.append(typedPre(sorted, mvs, tcon));
    out.append(protos);
    out.append("static void tl_consts(void) {\n").append(assumePre).append(strInit).append(tcon).append(consts).append(symInit).append("}\n");
    out.append(bodies);
    out.append("static void tl_init(V *s0) {\n  V *s1 = NULL; (void)s1;\n  TL_SITE(").append(site("Init")).append(");\n").append(initB).append("}\n");
    out.append("static void tl_next(V *s0, V *s1) {\n  TL_SITE(").append(site("Next")).append(");\n  const V *_eps = tl_ep_s0; tl_ep_s0 = s0;\n").append(nextB).append("  tl_ep_s0 = _eps;\n}\n");
    if (hasInvc) {
      out.append("static int tl_invc(V *s0, const V *p0) {\n  V *s1 = NULL; (void)s1;\n  uint64_t _d = ~0ull;\n");
      out.append("  if (p0) {\n    _d = 0;\n    for (int _j = 0; _j < ").append(nslots).append("; _j++) if (s0[_j] != p0[_j]) _d |= 1ull << _j;\n  }\n");
      out.append(invcB).append("  return -1;\n}\n");
      out.append("static int tl_inv(V *s0) { return tl_invc(s0, NULL); }\n");
    } else {
      out.append("static int tl_inv(V *s0) {\n  V *s1 = NULL; (void)s1;\n").append(invB).append("  return -1;\n}\n");
    }
    out.append("static int tl_act(V *s0, V *s1) {\n").append(actB).append("  return -1;\n}\n");
    out.append("static int tl_initprop(V *s0) {\n  V *s1 = NULL; (void)s1;\n").append(ipB).append("  return -1;\n}\n");
    if (cons) out.append("static int tl_cons(V *s0) {\n  V *s1 = NULL; (void)s1;\n").append(consB).append("  return 1;\n}\nstatic int tl_acons(V *s0, V *s1) {\n").append(aconsB).append("  return 1;\n}\n");
    if (!maxNames.isEmpty()) out.append("static void tl_max(V *s0, int64_t *r) {\n  V *s1 = NULL; (void)s1;\n").append(maxB).append("}\n");
    if (viewSpec != null) out.append("static V tl_view(V *s0) {\n  V *s1 = NULL; (void)s1;\n").append(viewB).append("}\n");
    out.append(liveDefs);
    out.append("static const char *const tl_varnames[] = {");
    for (OpDeclNode v : vars) out.append(cstr(v.getName().toString())).append(", ");
    out.append("NULL};\n");
    String layout = anyTyped ? typedPost(invbB, !symInit.isEmpty(), out) : null;
    out.append("static const char *const tl_slotnames_[] = {");
    for (int i = 0; i < vars.length; i++) for (int j = agg(i) ? vlay[i].n : 1; j > 0; j--) out.append(cstr(vars[i].getName().toString())).append(", ");
    out.append("NULL};\nstatic const char *const tl_invnames[] = {");
    for (String s : tool.getInvNames()) out.append(cstr(s)).append(", ");
    out.append("NULL};\nstatic const char *const tl_actnames[] = {");
    for (String s : tool.getImpliedActNames()) out.append(cstr(s)).append(", ");
    out.append("NULL};\nstatic const char *const tl_initnames[] = {");
    for (String s : tool.getImpliedInitNames()) out.append(cstr(s)).append(", ");
    out.append("NULL};\nstatic const char *const tl_maxnames[] = {");
    for (String s : maxNames) out.append(cstr(s)).append(", ");
    out.append("NULL};\nstatic const char *const tl_sitenames[] = {");
    for (String s : sites.keySet()) out.append(cstr(s)).append(", ");
    out.append("NULL};\nstatic const char *const tl_actopnames[] = {");
    for (String s : actOps.keySet()) out.append(cstr(s)).append(", ");
    out.append("NULL};\n");
    out.append("const tl_model tl_spec = {").append(vars.length).append(", tl_varnames, ").append(invs.length).append(", ").append(acts.length).append(", ")
       .append(ips.length).append(", tl_invnames, tl_actnames, tl_initnames, ").append(mc.getCheckDeadlock() ? 1 : 0)
       .append(", tl_consts, tl_init, tl_next, tl_inv, tl_act, tl_initprop, ").append(symInit.isEmpty() ? "0, NULL" : anyTyped ? "1, tl_canon_t" : "1, tl_sym_canon").append(", ").append(fairs.size())
       .append(", tl_fstrong, tl_fen, tl_fstep, ").append(lives.size()).append(", tl_lives, ")
       .append(layout != null ? layout : nslots + ", " + nslots + ", tl_slotnames_, NULL, NULL, NULL, NULL, tl_inv")
       .append(", ").append(sites.size()).append(", tl_sitenames, ").append(maxNames.size()).append(maxNames.isEmpty() ? ", tl_maxnames, NULL" : ", tl_maxnames, tl_max")
       .append(hasCanonPack ? ", tl_canon_pack" : ", NULL").append(cons ? ", tl_cons, tl_acons" : ", NULL, NULL").append(gOss != null ? ", &tl_gl" : ", NULL")
       .append(hasInvc ? ", tl_invc" : ", NULL").append(tool.getActions().length == 0 ? ", 1" : ", 0")
       .append(", ").append(actOps.size()).append(", tl_actopnames").append(viewSpec != null ? ", tl_view" : ", NULL").append("};\n");
    return out.toString();
  }

  static SimpleFilenameToStream resolver(String specDir) {
    String lib = System.getProperty(SimpleFilenameToStream.TLA_LIBRARY);
    if (lib == null || lib.isEmpty()) lib = System.getenv("TLA_LIBRARY");
    if (lib == null || lib.isEmpty()) return new SimpleFilenameToStream(specDir);
    List<String> paths = new ArrayList<>();
    paths.add(specDir);
    for (String p : lib.split(java.util.regex.Pattern.quote(File.pathSeparator)))
      if (!p.isEmpty()) paths.add(p);
    return new SimpleFilenameToStream(paths.toArray(new String[0]));
  }

  public static void main(String[] a) throws Exception {
    if (a.length == 4 && a[0].equals("--oracle")) { Oracle.main(a); return; }
    if (a.length != 4) {
      System.err.println("usage: Tlac SPECDIR MODULE CFG OUT.c");
      System.exit(2);
    }
    PrintStream realOut = System.out;
    System.setOut(new PrintStream(new ByteArrayOutputStream()));
    FastTool tool;
    try {
      tool = new FastTool(a[0], a[1], new java.io.File(a[0], a[2]).getAbsolutePath(), resolver(a[0]));
    } catch (Throwable t) {
      System.setOut(realOut);
      System.err.println("tlac: TLC front end failed: " + t);
      System.exit(3);
      return;
    }
    System.setOut(realOut);
    Tlac t;
    try {
      instances(tool);
      t = new Tlac(tool);
      String c = t.gen(a[1]);
      Set<Integer> dm = new HashSet<>();
      for (int i = 0; i < t.vars.length; i++) if (t.agg(i) && (t.boxCount[i] > 0 || (t.writes[i] == 0 && t.vlay[i].hasBox()))) dm.add(i);
      if (!dm.isEmpty()) {
        t = new Tlac(tool);
        t.demoted.addAll(dm);
        c = t.gen(a[1]);
      }
      try (Writer w = new FileWriter(a[3])) { w.write(c); }
    } catch (Refuse r) {
      System.err.println("tlac: refused: " + r.getMessage());
      if (System.getenv("TLAC_DEBUG") != null) r.printStackTrace();
      System.exit(4);
    } catch (RuntimeException r) {
      System.err.println("tlac: front end crash: " + r);
      r.printStackTrace();
      System.exit(6);
    }
  }

  static final class Oracle {
    final FastTool tool;
    final PrintStream out;
    UniqueString[] names;
    final Map<Long, TLCState> inits = new HashMap<>();
    long states, succs;
    String line;

    Oracle(FastTool tool, PrintStream out) { this.tool = tool; this.out = out; }

    static void main(String[] a) throws Exception {
      PrintStream realOut = System.out;
      System.setOut(new PrintStream(OutputStream.nullOutputStream()));
      FastTool tool;
      try {
        tool = new FastTool(a[1], a[2], new java.io.File(a[1], a[3]).getAbsolutePath(), resolver(a[1]));
      } catch (Throwable t) {
        realOut.println("Error: oracle: TLC front end failed: " + t);
        realOut.flush();
        System.exit(8);
        return;
      }
      tlc2.util.FP64.Init(0);
      Oracle o = new Oracle(tool, realOut);
      int rc;
      try {
        rc = o.run(new BufferedReader(new InputStreamReader(System.in), 1 << 20));
      } catch (Throwable t) {
        realOut.println("Error: oracle: " + t + (o.line != null ? " at: " + o.line : ""));
        rc = 8;
      }
      realOut.flush();
      System.exit(rc);
    }

    final class P {
      final String s;
      int i;
      P(String s) { this.s = s; }
      boolean at(String t) {
        if (!s.startsWith(t, i)) return false;
        i += t.length();
        return true;
      }
      void need(String t) { if (!at(t)) throw new IllegalArgumentException("expected " + t + " at " + i + " in " + s); }
      String ident() {
        int j = i;
        while (i < s.length() && (Character.isLetterOrDigit(s.charAt(i)) || s.charAt(i) == '_')) i++;
        if (j == i) throw new IllegalArgumentException("bad value at " + i + " in " + s);
        return s.substring(j, i);
      }
      String str() {
        need("\"");
        StringBuilder b = new StringBuilder();
        for (;;) {
          char c = s.charAt(i++);
          if (c == '"') return b.toString();
          if (c == '\\') {
            c = s.charAt(i++);
            b.append(c == 'n' ? '\n' : c == 't' ? '\t' : c == 'r' ? '\r' : c == 'f' ? '\f' : c);
          } else b.append(c);
        }
      }
      Value val() {
        if (at("{")) {
          List<Value> e = new ArrayList<>();
          if (!at("}")) { do e.add(val()); while (at(", ")); need("}"); }
          return new SetEnumValue(e.toArray(new Value[0]), false).normalize();
        }
        if (at("<<")) {
          List<Value> e = new ArrayList<>();
          if (!at(">>")) { do e.add(val()); while (at(", ")); need(">>"); }
          return new TupleValue(e.toArray(new Value[0]));
        }
        if (at("[")) {
          List<UniqueString> k = new ArrayList<>();
          List<Value> v = new ArrayList<>();
          do {
            k.add(UniqueString.uniqueStringOf(i < s.length() && s.charAt(i) == '"' ? str() : ident()));
            need(" |-> ");
            v.add(val());
          } while (at(", "));
          need("]");
          return new RecordValue(k.toArray(new UniqueString[0]), v.toArray(new Value[0]), false).normalize();
        }
        if (at("(")) {
          List<Value> k = new ArrayList<>(), v = new ArrayList<>();
          do { k.add(val()); need(" :> "); v.add(val()); } while (at(" @@ "));
          need(")");
          return new FcnRcdValue(k.toArray(new Value[0]), v.toArray(new Value[0]), false).normalize();
        }
        if (i < s.length() && s.charAt(i) == '"') return new StringValue(str());
        if (i < s.length() && (s.charAt(i) == '-' || Character.isDigit(s.charAt(i)))) {
          int j = i++;
          while (i < s.length() && Character.isDigit(s.charAt(i))) i++;
          return IntValue.gen(Integer.parseInt(s.substring(j, i)));
        }
        String id = ident();
        if (id.equals("TRUE")) return BoolValue.ValTrue;
        if (id.equals("FALSE")) return BoolValue.ValFalse;
        return ModelValue.make(id);
      }
    }

    TLCState state(String[] f, int from) {
      if (f.length < from + names.length) throw new IllegalArgumentException("short record");
      TLCState s = TLCState.Empty.createEmpty();
      for (int i = 0; i < names.length; i++) {
        P p = new P(f[from + i]);
        Value v = p.val();
        if (p.i != p.s.length()) throw new IllegalArgumentException("trailing text in " + p.s);
        s.bind(names[i], v);
      }
      s.deepNormalize();
      return s;
    }

    Map<Long, TLCState> next(TLCState s) {
      Map<Long, TLCState> r = new LinkedHashMap<>();
      for (Action a : tool.getActions()) {
        StateVec sv = tool.getNextStates(a, s);
        for (int i = 0; i < sv.size(); i++) {
          TLCState t = sv.elementAt(i);
          if (!t.allAssigned()) throw new RuntimeException("successor state is not completely specified");
          t.deepNormalize();
          r.putIfAbsent(t.fingerPrint(), t);
        }
      }
      return r;
    }

    static final class StepFound extends RuntimeException {
      private static final long serialVersionUID = 1L;
    }

    boolean hasStep(TLCState s0, TLCState s1) {
      long want = s1.fingerPrint();
      try {
        tool.getNextStates(new tlc2.tool.INextStateFunctor() {
          @Override public Object addElement(TLCState s) { return addElement(s0, null, s); }
          @Override public Object addElement(TLCState cur, Action a, TLCState nxt) {
            if (!nxt.allAssigned()) throw new RuntimeException("successor state is not completely specified");
            nxt.deepNormalize();
            if (tool.getViewSpec() != null ? nxt.equals(s1) : nxt.fingerPrint() == want) throw new StepFound();
            return null;
          }
        }, s0);
        return false;
      } catch (StepFound e) {
        return true;
      }
    }

    String err(Throwable t) { return t.getMessage() != null ? t.getMessage().trim() : t.toString(); }

    int fail(String what, TLCState s, String detail) {
      out.println("Error: oracle mismatch: " + what);
      if (s != null) out.print("State:\n" + s);
      if (detail != null && !detail.isEmpty()) out.print(detail.endsWith("\n") ? detail : detail + "\n");
      return 7;
    }

    int sample(TLCState s, List<TLCState> tsucc, List<String> raw) {
      states++;
      succs += tsucc.size();
      Map<Long, TLCState> mine = new LinkedHashMap<>();
      Map<Long, String> rep = new HashMap<>();
      for (int i = 0; i < tsucc.size(); i++) {
        TLCState t = tsucc.get(i);
        long fp = t.fingerPrint();
        mine.put(fp, t);
        String o = rep.putIfAbsent(fp, raw.get(i));
        if (tool.getViewSpec() == null && o != null && !o.equals(raw.get(i))) return fail("tlac stores two different successors that are one state in TLC", s, "Successor:\n" + t);
      }
      Map<Long, TLCState> tlc;
      try {
        tlc = next(s);
      } catch (Throwable t) {
        return fail("TLC raises an error computing the successors, tlac does not", s, err(t));
      }
      StringBuilder d = new StringBuilder();
      for (Map.Entry<Long, TLCState> e : tlc.entrySet()) if (!mine.containsKey(e.getKey())) d.append("Successor only in TLC:\n").append(e.getValue());
      for (Map.Entry<Long, TLCState> e : mine.entrySet()) if (!tlc.containsKey(e.getKey())) d.append("Successor only in tlac:\n").append(e.getValue());
      if (d.length() > 0) return fail("successor sets differ (TLC " + tlc.size() + ", tlac " + mine.size() + ")", s, d.toString());
      Action[] invs = tool.getInvariants();
      String[] in = tool.getInvNames();
      for (int k = 0; k < invs.length; k++) {
        try {
          if (!tool.isValid(invs[k], s)) return fail("invariant " + in[k] + " is FALSE in TLC, TRUE in tlac", s, null);
        } catch (Throwable t) {
          return fail("TLC raises an error evaluating invariant " + in[k] + ", tlac does not", s, err(t));
        }
      }
      Action[] acts = tool.getImpliedActions();
      String[] an = tool.getImpliedActNames();
      for (TLCState t : tlc.values()) for (int k = 0; k < acts.length; k++) {
        try {
          if (!tool.isValid(acts[k], s, t)) return fail("action property " + an[k] + " is FALSE in TLC, TRUE in tlac", s, "Successor:\n" + t);
        } catch (Throwable x) {
          return fail("TLC raises an error evaluating action property " + an[k] + ", tlac does not", s, "Successor:\n" + t + err(x));
        }
      }
      return 0;
    }

    int firstFalse(Action[] ps, TLCState s0, TLCState s1) {
      for (int k = 0; k < ps.length; k++) if (!(s1 == null ? tool.isValid(ps[k], s0) : tool.isValid(ps[k], s0, s1))) return k;
      return -1;
    }

    int violation(String what, Action[] ps, String[] pn, int k, TLCState s0, TLCState s1) {
      int g;
      try {
        g = firstFalse(ps, s0, s1);
      } catch (Throwable t) {
        return fail("tlac reports " + what + " " + pn[k] + " violated, TLC raises an error", s0, (s1 != null ? "Successor:\n" + s1 : "") + err(t));
      }
      if (g != k) return fail("tlac reports " + what + " " + pn[k] + " violated, TLC " + (g < 0 ? "finds it TRUE" : "reports " + pn[g]), s0, s1 != null ? "Successor:\n" + s1 : null);
      return 0;
    }

    boolean errors(TLCState s) {
      try {
        if (s == null) {
          StateVec iv = tool.getInitStates();
          for (int i = 0; i < iv.size(); i++) {
            TLCState t = iv.elementAt(i);
            if (!t.allAssigned()) return true;
            t.deepNormalize();
            t.fingerPrint();
            tool.isInModel(t);
            firstFalse(tool.getInvariants(), t, null);
            firstFalse(tool.getImpliedInits(), t, null);
          }
          return false;
        }
        Map<Long, TLCState> n = next(s);
        firstFalse(tool.getInvariants(), s, null);
        for (TLCState t : n.values()) {
          tool.isInModel(t);
          tool.isInActions(s, t);
          firstFalse(tool.getInvariants(), t, null);
          firstFalse(tool.getImpliedActions(), s, t);
        }
        return false;
      } catch (Throwable t) {
        return true;
      }
    }

    int run(BufferedReader r) throws IOException {
      TLCState cur = null;
      List<TLCState> succ = new ArrayList<>();
      List<String> raw = new ArrayList<>();
      int rc = 0;
      while (rc == 0 && (line = r.readLine()) != null) {
        String[] f = line.split("\t", -1);
        switch (f[0]) {
          case "H" -> {
            names = new UniqueString[f.length - 1];
            for (int i = 1; i < f.length; i++) names[i - 1] = UniqueString.uniqueStringOf(f[i]);
          }
          case "I" -> { TLCState s = state(f, 1); inits.put(s.fingerPrint(), s); }
          case "IE" -> {
            Map<Long, TLCState> t = new LinkedHashMap<>();
            try {
              StateVec iv = tool.getInitStates();
              for (int i = 0; i < iv.size(); i++) { TLCState s = iv.elementAt(i); s.deepNormalize(); if (tool.isInModel(s)) t.putIfAbsent(s.fingerPrint(), s); }
            } catch (Throwable x) {
              rc = fail("TLC raises an error computing the initial states, tlac does not", null, err(x));
              break;
            }
            StringBuilder d = new StringBuilder();
            for (Map.Entry<Long, TLCState> e : t.entrySet()) if (!inits.containsKey(e.getKey())) d.append("Initial state only in TLC:\n").append(e.getValue());
            for (Map.Entry<Long, TLCState> e : inits.entrySet()) if (!t.containsKey(e.getKey())) d.append("Initial state only in tlac:\n").append(e.getValue());
            if (d.length() > 0) rc = fail("initial states differ (TLC " + t.size() + ", tlac " + inits.size() + ")", null, d.toString());
          }
          case "S" -> { cur = state(f, 1); succ.clear(); raw.clear(); }
          case "N" -> { succ.add(state(f, 1)); raw.add(line); }
          case "." -> rc = sample(cur, succ, raw);
          case "V" -> rc = violation("invariant", tool.getInvariants(), tool.getInvNames(), Integer.parseInt(f[1]), state(f, 2), null);
          case "P" -> rc = violation("property", tool.getImpliedInits(), tool.getImpliedInitNames(), Integer.parseInt(f[1]), state(f, 2), null);
          case "A" -> {
            TLCState s0 = state(f, 2), s1 = state(f, 2 + names.length);
            boolean ok;
            try {
              ok = hasStep(s0, s1);
            } catch (Throwable t) {
              rc = fail("TLC raises an error computing the successors, tlac does not", s0, err(t));
              break;
            }
            if (!ok) rc = fail("tlac's violating step is not a TLC step", s0, "Successor:\n" + s1);
            else rc = violation("action property", tool.getImpliedActions(), tool.getImpliedActNames(), Integer.parseInt(f[1]), s0, s1);
          }
          case "D" -> {
            TLCState s = state(f, 1);
            try {
              Map<Long, TLCState> n = next(s);
              if (!n.isEmpty()) rc = fail("tlac reports a deadlock, TLC finds " + n.size() + " successors", s, null);
            } catch (Throwable t) {
              rc = fail("tlac reports a deadlock, TLC raises an error", s, err(t));
            }
          }
          case "E" -> {
            TLCState s = f.length > 1 ? state(f, 1) : null;
            if (!errors(s)) rc = fail("tlac raises an error, TLC does not", s, null);
          }
          default -> throw new IllegalArgumentException("bad record");
        }
      }
      line = null;
      if (rc == 0) out.println("Oracle: " + states + " states and " + succs + " successors checked against TLC" + (inits.isEmpty() ? "" : ", " + inits.size() + " initial states") + ", no mismatch.");
      return rc;
    }
  }
}
