import tla2sany.semantic.*;
import tlc2.output.EC;
import tlc2.output.MP;
import tlc2.tool.Action;
import tlc2.tool.BuiltInOPs;
import tlc2.tool.TLCState;
import tlc2.tool.ToolGlobals;
import tlc2.tool.impl.FastTool;
import tlc2.util.Context;
import tlc2.util.Vect;
import tlc2.value.impl.*;
import util.UniqueString;

import java.io.*;
import java.util.*;
import java.util.function.*;

abstract class TlacFront implements ToolGlobals, ASTConstants {
  abstract String ev(SemanticNode n, Ctx x);
  abstract String bo(SemanticNode n, Ctx x);
  abstract boolean captures(SemanticNode n, Ctx x, Map<SymbolNode, Bind> caps, int pr);

  static class Refuse extends RuntimeException {
    Refuse(String m) { super(m); }
  }

  static final class InitForallRefuse extends Refuse {
    InitForallRefuse(String m) { super(m); }
  }

  static final class Cancelled extends RuntimeException {}

  BooleanSupplier cancelled;

  void checkCancel() {
    if (cancelled != null && cancelled.getAsBoolean()) throw new Cancelled();
  }

  static Refuse refuse(String what, SemanticNode n) {
    return new Refuse(what + (n != null && n.getLocation() != null ? " at " + n.getLocation() : ""));
  }

  interface Bind {}
  record BVal(String c, TlacTypes.Ty t, ExprOrOpArgNode domFn, Env domEnv, boolean domPrimed, String domV,
      ExprOrOpArgNode setExpr, Env setEnv, boolean setPrimed, String setV, String setIdx, int setScope,
      TlacTypes.Univ idxUniv, String idxVar, int idxScope) implements Bind {
    BVal(String c, TlacTypes.Ty t) { this(c, t, null, null, false, null, null, null, false, null, null, -1, null, null, -1); }
    BVal(String c, TlacTypes.Ty t, ExprOrOpArgNode domFn, Env domEnv, boolean domPrimed, String domV) {
      this(c, t, domFn, domEnv, domPrimed, domV, null, null, false, null, null, -1, null, null, -1);
    }
  }
  static BVal bv(String c) { return new BVal(c, null); }
  record BLet(OpDefNode def, Env env, Env subst, String memo, String th, boolean pr, boolean in, boolean s1, List<String> deps) implements Bind {
    BLet(OpDefNode def, Env env, String memo) { this(def, env, null, memo, null, false, false, false, List.of()); }
    BLet(OpDefNode def, Env env, Env subst, String memo) { this(def, env, subst, memo, null, false, false, false, List.of()); }
    BLet(OpDefNode def, Env env, String memo, String th, boolean pr, boolean in, boolean s1, List<String> deps) {
      this(def, env, null, memo, th, pr, in, s1, deps);
    }
  }
  record BLetFn(OpDefNode def, Env env, Env subst) implements Bind {
    BLetFn(OpDefNode def, Env env) { this(def, env, null); }
  }
  record BOpArg(ExprOrOpArgNode arg, Env env, Env subst) implements Bind {
    BOpArg(ExprOrOpArgNode arg, Env env) { this(arg, env, null); }
  }
  record BExpr(ExprOrOpArgNode e, Env env, Env subst, String memo) implements Bind {
    BExpr(ExprOrOpArgNode e, Env env, String memo) { this(e, env, null, memo); }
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
      for (String v : vs) if (!l.contains(v)) l.add(v);
      return new Ctx(env, primed, init, at, l, mayAssign, mustAssign, scope, s0Known, fcnCse, recCse, subst, en);
    }
    Ctx bindVal(SymbolNode s, String c) { return bindValT(s, c, null); }
    Ctx bindValT(SymbolNode s, String c, TlacTypes.Ty t) { return new Ctx(env.with(s, new BVal(c, t)), primed, init, at, live, mayAssign, mustAssign, scope, s0Known, fcnCse, recCse, subst, en).live(c); }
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
    checkCancel();
    Integer k = sites.get(name);
    if (k == null) { k = sites.size(); sites.put(name, k); }
    return k;
  }

  static final Set<String> STD = Set.of("Naturals", "Integers", "Sequences", "FiniteSets", "TLC", "Randomization");
  static boolean NOFAST = System.getenv("TLAC_NOFAST") != null;

  static OpDeclNode[] stateVars() throws Exception {
    java.lang.reflect.Field f = tlc2.tool.TLCState.class.getDeclaredField("vars");
    f.setAccessible(true);
    return (OpDeclNode[]) f.get(null);
  }

  TlacFront(FastTool tool) throws Exception {
    this.tool = tool;
    this.vars = stateVars();
    for (int i = 0; i < vars.length; i++) varIndex.put(vars[i], i);
    for (OpDeclNode d : substs.keySet()) {
      if (d.getKind() != VariableDeclKind) continue;
      OpDeclNode r = resolveSubstVar(d, varIndex.keySet());
      if (r != null) varIndex.put(d, varIndex.get(r));
    }
  }

  static final Map<OpDeclNode, ExprOrOpArgNode> substs = new HashMap<>();
  static final Set<OpDeclNode> badSubsts = new HashSet<>();
  static final Set<OpDeclNode> aliasedVars = new HashSet<>();

  static OpDeclNode substVar(OpDeclNode d) {
    if (badSubsts.contains(d)) return null;
    return substs.get(d) instanceof OpApplNode a && a.getArgs().length == 0 && a.getOperator() instanceof OpDeclNode v && v.getKind() == VariableDeclKind ? v : null;
  }

  static OpDeclNode resolveSubstVar(OpDeclNode d, Set<OpDeclNode> roots) {
    OpDeclNode r = d;
    for (int k = 0; k < 64 && r != null && !roots.contains(r); k++) r = substVar(r);
    return r != null && roots.contains(r) ? r : null;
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

  static boolean isSimpleSubst(SubstInNode s, int id, Predicate<OpDeclNode> varOk) {
    for (Subst u : s.getSubsts()) {
      OpDeclNode op = u.getOp();
      if (badSubsts.contains(op) || aliasedVars.contains(op)) return false;
      if (op.getKind() == VariableDeclKind) { if (!varOk.test(op)) return false; }
      else if (op.getKind() == ConstantDeclKind) { if (op.getToolObject(id) == null) return false; }
      else return false;
    }
    return true;
  }

  static void instances(FastTool tool) throws Exception {
    substs.clear();
    badSubsts.clear();
    aliasedVars.clear();
    int id = tool.getId();
    Set<OpDeclNode> rootVars = new HashSet<>(Arrays.asList(stateVars()));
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
        if (resolveSubstVar(d, rootVars) == null) { badSubsts.add(d); ch = true; }
      }
    }
    Map<OpDeclNode, List<OpDeclNode>> by = new HashMap<>();
    for (OpDeclNode d : substs.keySet()) {
      if (d.getKind() != VariableDeclKind || badSubsts.contains(d)) continue;
      OpDeclNode r = resolveSubstVar(d, rootVars);
      if (r != null) by.computeIfAbsent(r, k -> new ArrayList<>()).add(d);
    }
    for (List<OpDeclNode> l : by.values()) if (l.size() > 1) aliasedVars.addAll(l);
    Set<OpDeclNode> done = new HashSet<>();
    for (OpDeclNode d : substs.keySet()) substConst(tool, id, d, done);
    for (OpDefNode d : defs) {
      boolean ok = true;
      for (ExprNode e = d.getBody(); e instanceof SubstInNode s; e = s.getBody()) ok &= isSimpleSubst(s, id, op -> resolveSubstVar(op, rootVars) != null);
      if (ok) d.setBody(unsub(d.getBody()));
    }
  }

  boolean isSimpleSubst(SubstInNode s, Ctx x) {
    return (x == null || (x.subst == null && x.en == null)) && isSimpleSubst(s, tool.getId(), varIndex::containsKey);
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

  String enSlotRead(OpDeclNode d, Ctx x, SemanticNode where) {
    int idx = x.en.slot(d);
    return "({ V _rv = s1[2 * NS + " + idx + "]; if (__builtin_expect(_rv == VNONE, 0)) tl_fail(75, tl_msgs[TL_MSG_UNDEF_ID], " + cq(d.getName().toString()) + ", " + cq(where.toString()) + "); _rv; })";
  }

  static void substConst(FastTool tool, int id, OpDeclNode d, Set<OpDeclNode> done) {
    if (d.getKind() != ConstantDeclKind || badSubsts.contains(d) || !done.add(d) || d.getToolObject(id) != null) return;
    ExprOrOpArgNode e = substs.get(d);
    if (d.getArity() > 0 || !(e instanceof ExprNode x) || x.getLevel() > 0 || !pure(tool, x, new HashSet<>(), SIDE_EFFECTS)
        || !smallAst(tool, x, Map.of(), new HashSet<>(), new int[]{512}, 65536, 0, false)) { badSubsts.add(d); return; }
    if (e instanceof OpApplNode a && a.getArgs().length == 0) {
      if (a.getOperator() instanceof OpDeclNode c) {
        substConst(tool, id, c, done);
        if (badSubsts.contains(c)) { badSubsts.add(d); return; }
      }
      Object v = tool.lookup(a.getOperator(), Context.Empty, false);
      if (v instanceof OpDefNode || (v instanceof tlc2.value.impl.Value && !(v instanceof tlc2.value.impl.MethodValue))) { d.setToolObject(id, v); return; }
    }
    try {
      d.setToolObject(id, tool.eval(x, Context.Empty, TLCState.Empty));
    } catch (RuntimeException ex) {
      badSubsts.add(d);
    }
  }

  String nm(String p) { checkCancel(); return p + (fresh++); }

  String str(UniqueString s) {
    String k = s.toString();
    strings.add(k);
    return strVars.computeIfAbsent(k, kk -> "S" + strVars.size());
  }

  String userSetExpr(tlc2.value.impl.Value v) {
    if (!(v instanceof UserValue uv)) return null;
    if (uv.userObj instanceof tlc2.module.AnySet) return anyVal();
    if (uv.userObj instanceof tlc2.module.Naturals) return "mk_lazy(L_NAT, NULL, 0)";
    if (uv.userObj instanceof tlc2.module.Integers) return "mk_lazy(L_INT, NULL, 0)";
    if (uv.userObj instanceof tlc2.module.Strings) return "mk_lazy(L_STRING, NULL, 0)";
    return null;
  }

  static boolean isScalarUserSet(tlc2.value.impl.Value v) {
    return v instanceof UserValue uv && (uv.userObj instanceof tlc2.module.AnySet || uv.userObj instanceof tlc2.module.Naturals
        || uv.userObj instanceof tlc2.module.Integers || uv.userObj instanceof tlc2.module.Strings);
  }

  String valArr(int n, IntFunction<String> el, String fn) {
    StringBuilder b = new StringBuilder("({ V _e[" + n + "]; ");
    for (int i = 0; i < n; i++) b.append("_e[").append(i).append("] = ").append(el.apply(i)).append("; ");
    return b.append(fn).append("(_e, ").append(n).append("); })").toString();
  }

  String valMap(int n, IntFunction<String> k, IntFunction<String> v, String fn) {
    StringBuilder b = new StringBuilder("({ V _k[" + Math.max(1, n) + "], _v[" + Math.max(1, n) + "]; ");
    for (int i = 0; i < n; i++) b.append("_k[").append(i).append("] = ").append(k.apply(i)).append("; _v[").append(i).append("] = ").append(v.apply(i)).append("; ");
    return b.append(fn).append("(_k, _v, ").append(n).append("); })").toString();
  }

  String value(tlc2.value.impl.Value v, SemanticNode where) {
    if (v instanceof BoolValue bv) return bv.val ? "VTRUE" : "VFALSE";
    if (v instanceof IntValue iv) return "v_int(" + iv.val + ")";
    if (v instanceof StringValue sv) return str(sv.getVal());
    if (v instanceof ModelValue mv) return mvVars.computeIfAbsent(mv.val.toString(), kk -> "M" + mvVars.size());
    if (v instanceof IntervalValue in) return "v_interval(" + in.low + ", " + in.high + ")";
    if (v instanceof TupleValue tv) return tv.elems.length == 0 ? "VEMPTY_SEQ" : valArr(tv.elems.length, i -> value(tv.elems[i], where), "mk_seq");
    if (v instanceof RecordValue rv) return valMap(rv.names.length, i -> str(rv.names[i]), i -> value(rv.values[i], where), "mk_fcn");
    if (v instanceof SetEnumValue se) {
      se.normalize();
      return se.elems.size() == 0 ? "VEMPTY_SET" : valArr(se.elems.size(), i -> value(se.elems.elementAt(i), where), "mk_set");
    }
    if (v instanceof FcnRcdValue fv) {
      fv.normalize();
      return valMap(fv.values.length, i -> fv.intv != null ? "v_int(" + (fv.intv.low + i) + ")" : value(fv.domain[i], where), i -> value(fv.values[i], where), "mk_fcn");
    }
    if (v instanceof UserValue uv) {
      String us = userSetExpr(v);
      if (us != null) return us;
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
      if (v instanceof SetOfTuplesValue st) return valArr(st.sets.length, i -> value(st.sets[i], where), "set_prod");
      if (v instanceof SetOfRcdsValue sr) return valMap(sr.names.length, i -> str(sr.names[i]), i -> value(sr.values[i], where), "set_rcds");
    }
    if (v instanceof Enumerable) return value((tlc2.value.impl.Value) v.toSetEnum(), where);
    throw refuse("constant value of kind " + v.getClass().getSimpleName(), where);
  }

  static boolean safeNormalize(SetEnumValue se) {
    try { se.normalize(); return true; } catch (RuntimeException e) { return false; }
  }

  static final Set<String> NON_CONST = Set.of("TLCSet", "TLCGet", "RandomElement", "JavaTime", "RandomSubset", "RandomSetOfSubsets", "RandomSubsetSet");
  static final Set<String> PRINT_OPS = Set.of("Print", "PrintT");
  static final Set<String> ANY_OPS = Set.of("Any");
  static final int MAX_CONST_NODES = 64;
  static final int MAX_CONST_STR = 4096;
  static final Object PROBE_OK = new Object();
  final Map<SemanticNode, Object> constProbeMemo = new IdentityHashMap<>();
  String startupPrint = "";

  record EvalRes(tlc2.value.impl.Value val, RuntimeException err, String printed) {}

  static String captureTlcOut(Runnable r) {
    StringBuilder sb = new StringBuilder();
    PrintStream prev = util.ToolIO.out;
    util.ToolIO.out = new PrintStream(OutputStream.nullOutputStream()) {
      public void println(String s) {
        if (StackWalker.getInstance().walk(f -> f.skip(1).findFirst().map(fr -> fr.getClassName().equals("tlc2.module.TLC")).orElse(false)))
          sb.append(s).append('\n');
      }
    };
    try { r.run(); } finally { util.ToolIO.out = prev; }
    return sb.toString();
  }

  static void emitPrintC(StringBuilder out, String s) {
    for (int off = 0; off < s.length(); off += MAX_CONST_STR)
      out.append("  fputs(").append(cq(s.substring(off, Math.min(s.length(), off + MAX_CONST_STR)))).append(", stdout);\n");
  }

  RuntimeException fpCheck(SemanticNode n, RuntimeException ex, boolean forceFp) {
    if (n == null || ex instanceof tlc2.tool.FingerprintException || !(ex instanceof tlc2.tool.EvalException)) return ex;
    RuntimeException[] res = { ex };
    captureTlcOut(() -> {
      try {
        Object o = new tlc2.tool.impl.CallStackTool(tool).eval(n, Context.Empty, TLCState.Empty);
        if (forceFp && o instanceof tlc2.value.impl.Value v) v.fingerPrint(0L);
      } catch (tlc2.tool.FingerprintException fe) { res[0] = fe; } catch (RuntimeException ignored) {}
    });
    return res[0];
  }

  EvalRes evalConstCap(SemanticNode n) {
    tlc2.value.impl.Value[] val = { null };
    RuntimeException[] err = { null };
    String printed = captureTlcOut(() -> {
      try {
        Object o = tool.eval(n, Context.Empty, TLCState.Empty);
        if (o instanceof tlc2.value.impl.Value v) val[0] = v;
      } catch (RuntimeException ex) {
        err[0] = ex;
      }
    });
    if (err[0] != null) err[0] = fpCheck(n, err[0], false);
    return new EvalRes(val[0], err[0], printed);
  }

  String deferredFail(RuntimeException ex, String printed, boolean isBool) {
    boolean fromFcn = false;
    if (ex instanceof tlc2.tool.FingerprintException fe && fe.getRootCause() instanceof RuntimeException re) {
      ex = re;
      fromFcn = true;
    }
    int code = 75;
    String msg;
    if (ex instanceof tlc2.tool.EvalException ee) {
      boolean isAssert = ee.getErrorCode() == EC.TLC_VALUE_ASSERT_FAILED && ee.hasParameters() && ee.getParameters().length > 0;
      code = isAssert ? 14 : 255;
      msg = isAssert ? ee.getParameters()[0] : (ee.getMessage() != null ? ee.getMessage() : ee.toString());
    } else {
      Throwable rc = ex instanceof tlc2.tool.FingerprintException fe && fe.getRootCause() != null ? fe.getRootCause() : ex;
      msg = rc.getMessage() != null ? rc.getMessage() : ex.toString();
    }
    return "({ " + (printed != null && !printed.isEmpty() ? "fputs(" + cq(printed) + ", stdout); " : "")
        + (fromFcn ? "tl_in_fcn++; " : "") + "tl_fail(" + code + ", \"%s\", " + cq(trimNl(msg)) + "); " + (isBool ? "0; })" : "VNONE; })");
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
    if (v instanceof SubsetValue sv) { long s = fastFinSize(sv.set); return s < 0 || s > 20 ? -1L : 1L << s; }
    if (v instanceof SetOfFcnsValue sf) {
      long d = fastFinSize(sf.domain), r = fastFinSize(sf.range);
      if (d < 0 || r < 0) return -1L;
      if (d == 0 || r == 1) return 1L;
      if (r == 0) return 0L;
      if (d > 20 || r > 1000) return -1L;
      long p = 1;
      for (int i = 0; i < d; i++) if ((p *= r) > 100000L) return -1L;
      return p;
    }
    if (v instanceof SetOfTuplesValue st) return fastProdSize(st.sets);
    if (v instanceof SetOfRcdsValue sr) return fastProdSize(sr.values);
    if (v instanceof SetPredValue spv) return fastFinSize(spv.inVal);
    if (v instanceof SetCupValue sc) { long a = fastFinSize(sc.set1), b = fastFinSize(sc.set2); return a < 0 || b < 0 ? -1L : Math.min(1000000L, a + b); }
    if (v instanceof SetCapValue sc) { long a = fastFinSize(sc.set1), b = fastFinSize(sc.set2); return a >= 0 && b >= 0 ? Math.min(a, b) : Math.max(a, b); }
    return v instanceof SetDiffValue sd ? fastFinSize(sd.set1) : -1L;
  }

  static long fastProdSize(tlc2.value.impl.Value[] arr) {
    long p = 1;
    for (tlc2.value.impl.Value s : arr) {
      long sz = fastFinSize(s);
      if (sz < 0 || (sz > 0 && p > 100000L / sz)) return -1L;
      if ((p *= sz) == 0) return 0L;
    }
    return p;
  }

  static boolean smallVals(tlc2.value.impl.Value[] a, int[] rem, boolean intvOk) {
    if (a.length > rem[0]) return false;
    for (tlc2.value.impl.Value e : a) if (!smallVal(e, rem, intvOk)) return false;
    return true;
  }

  static boolean smallVal(tlc2.value.impl.Value v, int[] rem, boolean intvOk) {
    if (v == null || --rem[0] < 0) return false;
    if (v instanceof BoolValue || v instanceof IntValue || v instanceof ModelValue) return true;
    if (v instanceof IntervalValue iv) return intvOk || iv.high < iv.low || (long) iv.high - iv.low < rem[0];
    if (v instanceof StringValue sv) return sv.getVal().length() <= MAX_CONST_STR;
    if (v instanceof UserValue uv) return !(uv.userObj instanceof tlc2.module.Sequences) || smallVal((tlc2.value.impl.Value) rf(uv.userObj, "range"), rem, intvOk);
    if (v instanceof TupleValue tv) return smallVals(tv.elems, rem, intvOk);
    if (v instanceof RecordValue rv) return smallVals(rv.values, rem, intvOk);
    if (v instanceof SetEnumValue se) { if (se.elems.size() > rem[0]) return false; for (int i = 0; i < se.elems.size(); i++) if (!smallVal(se.elems.elementAt(i), rem, intvOk)) return false; return true; }
    if (v instanceof FcnRcdValue fv) return (fv.intv != null || smallVals(fv.domain, rem, intvOk)) && smallVals(fv.values, rem, intvOk);
    if (v instanceof FcnLambdaValue flv) {
      if (flv.fcnRcd != null) return smallVal(flv.fcnRcd, rem, intvOk);
      if (flv.params == null) return false;
      for (tlc2.value.impl.Value dv : flv.params.domains) if (!isFinVal(dv)) return true;
      long sz = fastProdSize(flv.params.domains);
      return sz >= 0 && sz <= rem[0];
    }
    if (!isFinVal(v)) return true;
    long sz = fastFinSize(v);
    return sz >= 0 && sz <= rem[0];
  }

  static boolean anyIn(tlc2.value.impl.Value[] a) {
    if (a != null) for (tlc2.value.impl.Value e : a) if (valHasAny(e)) return true;
    return false;
  }

  static boolean valHasAny(tlc2.value.impl.Value v) {
    if (v instanceof UserValue uv) return uv.userObj instanceof tlc2.module.AnySet || (uv.userObj instanceof tlc2.module.Sequences && valHasAny((tlc2.value.impl.Value) rf(uv.userObj, "range")));
    if (v instanceof TupleValue tv) return anyIn(tv.elems);
    if (v instanceof RecordValue rv) return anyIn(rv.values);
    if (v instanceof SetEnumValue se) { for (int i = 0; i < se.elems.size(); i++) if (valHasAny(se.elems.elementAt(i))) return true; return false; }
    if (v instanceof FcnRcdValue fv) return anyIn(fv.domain) || anyIn(fv.values);
    if (v instanceof SubsetValue sv) return valHasAny(sv.set);
    if (v instanceof SetCupValue sc) return valHasAny(sc.set1) || valHasAny(sc.set2);
    if (v instanceof SetCapValue sc) return valHasAny(sc.set1) || valHasAny(sc.set2);
    if (v instanceof SetDiffValue sd) return valHasAny(sd.set1) || valHasAny(sd.set2);
    if (v instanceof SetOfFcnsValue sf) return valHasAny(sf.domain) || valHasAny(sf.range);
    if (v instanceof SetOfTuplesValue st) return anyIn(st.sets);
    return v instanceof SetOfRcdsValue sr && anyIn(sr.values);
  }

  boolean mentionsAny(SemanticNode n) { return !pure(n, new HashSet<>(), ANY_OPS); }

  record AstRef(SemanticNode n, Map<SymbolNode, AstRef> env) {}

  static final Set<String> EAGER_STD = Set.of("\\o", "\\circ", "@@", "Append", "Tail", "Head", "Len", "SubSeq", "SelectSeq", "SortSeq", "TLCEval", "Cardinality", "IsFiniteSet");

  static Long intLit(FastTool tool, SemanticNode n) {
    if (n instanceof LabelNode l) return intLit(tool, l.getBody());
    if (n instanceof NumeralNode nn) return nn.bigVal() == null ? (long) nn.val() : null;
    if (!(n instanceof OpApplNode a)) return null;
    SymbolNode op = a.getOperator();
    ExprOrOpArgNode[] g = a.getArgs();
    if (g.length == 1 && op instanceof OpDefNode d && d.getName().toString().equals("-.")) { Long v = intLit(tool, g[0]); return v == null ? null : -v; }
    return g.length == 0 && op instanceof OpDeclNode cd && cd.getKind() == ConstantDeclKind && pureSym(tool, cd, new HashSet<>(), SIDE_EFFECTS)
        && tool.lookup(cd, Context.Empty, false) instanceof IntValue iv ? (long) iv.val : null;
  }

  static boolean isIntvNode(FastTool tool, SemanticNode n) {
    if (n instanceof LabelNode l) return isIntvNode(tool, l.getBody());
    if (!(n instanceof OpApplNode a)) return false;
    SymbolNode op = a.getOperator();
    return (op instanceof OpDefNode d && d.getName().toString().equals("..") && cfgOverrideName(tool, d) == null)
        || (a.getArgs().length == 0 && (op instanceof OpDefNode || (op instanceof OpDeclNode cd && cd.getKind() == ConstantDeclKind))
            && tool.lookup(op, Context.Empty, false) instanceof IntervalValue);
  }

  static boolean isStdStatic(FastTool tool, OpDefNode d) {
    ModuleNode m = d.getOriginallyDefinedInModuleNode();
    return m != null && STD.contains(m.getName().toString()) && !(tool.lookup(d, Context.Empty, false) instanceof OpDefNode o && o != d) && cfgOverrideName(tool, d) == null;
  }

  static boolean callAst(FastTool tool, OpDefNode dd, SemanticNode body, Map<SymbolNode, AstRef> baseEnv, ExprOrOpArgNode[] g,
      Map<SymbolNode, AstRef> env, Set<OpDefNode> stack, int[] budget, int maxElem, int depth, boolean force) {
    FormalParamNode[] fp = dd.getParams();
    if (fp.length != g.length) return false;
    Map<SymbolNode, AstRef> ce = new HashMap<>(baseEnv);
    for (int i = 0; i < fp.length; i++) { if (fp[i].getArity() > 0) return false; ce.put(fp[i], new AstRef(g[i], env)); }
    if (!stack.add(dd)) return false;
    try { return smallAst(tool, body, ce, stack, budget, maxElem, depth + 1, force); } finally { stack.remove(dd); }
  }

  static boolean smallAst(FastTool tool, SemanticNode n, Map<SymbolNode, AstRef> env, Set<OpDefNode> stack, int[] budget, int maxElem, int depth, boolean force) {
    if (n == null || --budget[0] < 0 || depth > 32) return false;
    if (n instanceof NumeralNode nn) return nn.bigVal() == null;
    if (n instanceof StringNode sn) return sn.getRep().length() <= MAX_CONST_STR;
    if (n instanceof LabelNode l) return smallAst(tool, l.getBody(), env, stack, budget, maxElem, depth + 1, force);
    if (n instanceof SubstInNode s) {
      Map<SymbolNode, AstRef> se = new HashMap<>(env);
      for (Subst u : s.getSubsts()) se.put(u.getOp(), new AstRef(u.getExpr(), env));
      return smallAst(tool, s.getBody(), se, stack, budget, maxElem, depth + 1, force);
    }
    if (n instanceof LetInNode l) {
      Map<SymbolNode, AstRef> le = new HashMap<>(env);
      for (OpDefNode d : l.getLets()) { if (d.getInRecursive() || d.getBody() == null) return false; le.put(d, new AstRef(d.getBody(), le)); }
      return smallAst(tool, l.getBody(), le, stack, budget, maxElem, depth + 1, force);
    }
    if (n instanceof OpArgNode oa) {
      if (!pureSym(tool, oa.getOp(), new HashSet<>(), NON_CONST)) return false;
      if (oa.getOp() instanceof OpDefNode d) {
        String ovn = cfgOverrideName(tool, d);
        OpDefNode dd = ovn != null && rootOp(tool, ovn) != null ? rootOp(tool, ovn) : d;
        if (dd.getInRecursive() || rfsBody(dd) != null) return false;
      }
      return true;
    }
    if (!(n instanceof OpApplNode a)) return false;
    SymbolNode op = a.getOperator();
    ExprOrOpArgNode[] g = a.getArgs();
    ExprNode[] bs = a.getBdedQuantBounds();
    AstRef ref = env.get(op);
    if (ref != null) {
      if (g.length == 0) return smallAst(tool, ref.n(), ref.env(), stack, budget, maxElem, depth + 1, force);
      return op instanceof OpDefNode ld && callAst(tool, ld, ref.n(), ref.env(), g, env, stack, budget, maxElem, depth, force);
    }
    if (op instanceof FormalParamNode) return g.length == 0;
    OpDefNode defOp = null;
    if (op instanceof OpDeclNode cd) {
      if (cd.getKind() != ConstantDeclKind || !pureSym(tool, cd, new HashSet<>(), NON_CONST)) return false;
      String ovn = cfgOverrideName(tool, cd);
      Object o = tool.lookup(cd, Context.Empty, false);
      defOp = ovn != null ? rootOp(tool, ovn) : null;
      if (defOp == null && o instanceof OpDefNode od) defOp = od;
      if (defOp == null) return g.length == 0 && (!force || !(o instanceof tlc2.value.impl.Value v) || smallVal(v, new int[]{maxElem}, false));
    } else if (op instanceof OpDefNode d) defOp = d;
    else return false;
    String ovn = cfgOverrideName(tool, defOp);
    if (ovn != null) {
      if (NON_CONST.contains(ovn)) return false;
      OpDefNode ov = rootOp(tool, ovn);
      if (ov != null) defOp = ov;
    }
    int oc = BuiltInOPs.getOpCode(defOp.getName());
    if (oc == OPCODE_rfs || oc == OPCODE_uc || oc == OPCODE_ue || oc == OPCODE_uf
        || oc == OPCODE_prime || oc == OPCODE_enabled || oc == OPCODE_unchanged || oc == OPCODE_sa || oc == OPCODE_aa) return false;
    if (oc != 0) {
      boolean bForce = force || oc == OPCODE_be || oc == OPCODE_bf || oc == OPCODE_bc || oc == OPCODE_soa;
      if (bs != null) for (ExprNode b : bs) if (!smallAst(tool, b, env, stack, budget, maxElem, depth + 1, bForce)) return false;
      Map<SymbolNode, AstRef> be = env;
      FormalParamNode[][] qs = a.getBdedQuantSymbolLists();
      if (qs != null && qs.length > 0) { be = new HashMap<>(env); for (FormalParamNode[] q : qs) for (FormalParamNode p : q) be.remove(p); }
      int logCap = 31 - Integer.numberOfLeadingZeros(Math.max(1, maxElem));
      if (oc == OPCODE_subset) return smallAst(tool, g[0], be, stack, budget, force ? logCap : maxElem, depth + 1, force);
      if (oc == OPCODE_sof) return smallAst(tool, g[0], be, stack, budget, force ? logCap : maxElem, depth + 1, force) && smallAst(tool, g[1], be, stack, budget, force ? Math.min(maxElem, 4) : maxElem, depth + 1, force);
      if ((oc == OPCODE_cp || oc == OPCODE_sor) && force && g.length > 1) {
        int cap = Math.max(1, (int) Math.pow(maxElem, 1.0 / g.length));
        for (ExprOrOpArgNode y : g) if (y != null && !smallAst(tool, y, be, stack, budget, cap, depth + 1, true)) return false;
        return true;
      }
      if ((oc == OPCODE_se || oc == OPCODE_tup || oc == OPCODE_rc) && g.length > maxElem) return false;
      for (int i = 0; i < g.length; i++) if (g[i] != null) {
        boolean gf = switch (oc) {
          case OPCODE_eq, OPCODE_noteq, OPCODE_subseteq, OPCODE_union -> true;
          case OPCODE_se -> force || g.length > 1;
          case OPCODE_exc, OPCODE_in, OPCODE_notin -> i == 0;
          case OPCODE_fa -> i == 1 || force;
          case OPCODE_be, OPCODE_bf, OPCODE_bc, OPCODE_land, OPCODE_lor, OPCODE_lnot, OPCODE_implies, OPCODE_equiv, OPCODE_cl, OPCODE_dl -> false;
          default -> force;
        };
        if (!smallAst(tool, g[i], be, stack, budget, maxElem, depth + 1, gf)) return false;
      }
      return true;
    }
    if (isStdStatic(tool, defOp)) {
      String sn = defOp.getName().toString();
      if (NON_CONST.contains(sn)) return false;
      if (sn.equals("..")) {
        if (!smallAst(tool, g[0], env, stack, budget, maxElem, depth + 1, true) || !smallAst(tool, g[1], env, stack, budget, maxElem, depth + 1, true)) return false;
        if (!force) return true;
        Long lo = intLit(tool, g[0]), hi = intLit(tool, g[1]);
        return lo != null && hi != null && (hi < lo || hi - lo + 1L <= maxElem);
      }
      if (sn.equals("Permutations")) return smallAst(tool, g[0], env, stack, budget, 5, depth + 1, true);
      if (sn.equals("ToString") || sn.equals("PrintT") || sn.equals("Print")) {
        for (ExprOrOpArgNode y : g) if (!smallAst(tool, y, env, stack, budget, maxElem, depth + 1, !isIntvNode(tool, y))) return false;
        return true;
      }
      boolean ef = EAGER_STD.contains(sn);
      for (int i = 0; i < g.length; i++) if (g[i] != null && !smallAst(tool, g[i], env, stack, budget, maxElem, depth + 1, ef && (i == 0 || (i == 1 && (sn.equals("\\o") || sn.equals("\\circ") || sn.equals("@@")))))) return false;
      return true;
    }
    if (defOp.getKind() == BuiltInKind) return true;
    if (defOp.getKind() != UserDefinedOpKind) return false;
    Object o = tool.lookup(defOp, Context.Empty, false);
    if (o instanceof tlc2.value.impl.Value v && g.length == 0) return !force || smallVal(v, new int[]{maxElem}, false);
    OpDefNode dd = o instanceof OpDefNode od ? od : defOp;
    return !dd.getInRecursive() && rfsBody(dd) == null && dd.getBody() != null && callAst(tool, dd, dd.getBody(), Map.of(), g, env, stack, budget, maxElem, depth, force);
  }

  boolean probeSafe(SemanticNode n) {
    return pure(n, new HashSet<>(), NON_CONST) && smallAst(tool, n, Map.of(), new HashSet<>(), new int[]{256}, MAX_CONST_NODES, 0, false);
  }

  String valExpr(tlc2.value.impl.Value v, SemanticNode where) {
    return (v instanceof BoolValue || v instanceof IntValue || v instanceof StringValue || v instanceof ModelValue || v instanceof IntervalValue || isScalarUserSet(v))
        ? value(v, where) : klConst(v, where);
  }

  String emitConstVal(tlc2.value.impl.Value v, SemanticNode where, boolean isBool) {
    if (isBool) return v instanceof BoolValue bv ? (bv.val ? "1" : "0") : null;
    if (!smallVal(v, new int[]{MAX_CONST_NODES}, true)) return null;
    try { return valExpr(v, where); } catch (Refuse r) { return null; }
  }

  String narrowStdConst(String s, ExprOrOpArgNode[] g, Ctx x, SemanticNode n, boolean isBool) {
    boolean isTstr = s.equals("ToString"), isPr = s.equals("Print");
    if ((!isTstr && !isPr && !s.equals("PrintT")) || (isTstr && isBool)) return null;
    Set<String> bad = isTstr ? SIDE_EFFECTS : NON_CONST;
    StringBuilder prePr = new StringBuilder();
    for (int i = 0; i < (isPr ? 2 : 1); i++) {
      if (!isClosedConst(g[i], x) || !pure(g[i], new HashSet<>(), bad)
          || !smallAst(tool, g[i], Map.of(), new HashSet<>(), new int[]{256}, MAX_CONST_NODES, 0, !isIntvNode(tool, g[i]))) return null;
      EvalRes r = evalConstCap(g[i]);
      if (r.err != null) return deferredFail(r.err, isTstr ? null : prePr + r.printed, isBool);
      if (r.val == null || !smallVal(r.val, new int[]{MAX_CONST_NODES}, true)) return null;
      prePr.append(r.printed);
    }
    EvalRes rn = evalConstCap(n);
    if (rn.err != null) return deferredFail(rn.err, isTstr ? null : rn.printed, isBool);
    if (isTstr) return rn.val instanceof StringValue sv && sv.getVal().length() <= MAX_CONST_STR ? str(sv.getVal()) : null;
    if (rn.printed.length() > MAX_CONST_STR || (isPr && rn.val == null)) return null;
    String res = !isPr ? (isBool ? "1" : "VTRUE")
        : isBool && rn.val instanceof BoolValue bv ? (bv.val ? "1" : "0")
        : emitConstVal(rn.val, n, false);
    if (res == null) return null;
    if (isPr && isBool && !(rn.val instanceof BoolValue)) res = boolCtx == null ? "truth(" + res + ")" : "truth_m(" + res + ", " + cq(boolCtx) + ")";
    return "({ fputs(" + cq(rn.printed) + ", stdout); " + res + "; })";
  }

  String narrowConst(OpApplNode n, Ctx x, boolean isBool) {
    SymbolNode op = n.getOperator();
    ExprOrOpArgNode[] g = n.getArgs();
    if (op instanceof OpDefNode d && x.env.get(d) == null) {
      int oc = BuiltInOPs.getOpCode(d.getName());
      if ((oc == OPCODE_fc || oc == OPCODE_nrfs) && !mentionsAny(n)) return null;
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
    boolean any = mentionsAny(n);
    if (!any) {
      Object m = constProbeMemo.get(n);
      if (m == PROBE_OK) return null;
      if (m instanceof RuntimeException ex) return deferredFail(ex, null, isBool);
    }
    if (!probeSafe(n)) { if (!any) constProbeMemo.put(n, PROBE_OK); return null; }
    EvalRes r = evalConstCap(n);
    if (r.err != null) { if (!any) constProbeMemo.put(n, r.err); return deferredFail(r.err, null, isBool); }
    if (!any) { constProbeMemo.put(n, PROBE_OK); return null; }
    return r.val == null ? null : emitConstVal(r.val, n, isBool);
  }

  static boolean isFinVal(tlc2.value.impl.Value v) {
    try { return v.isFinite(); } catch (RuntimeException e) { return false; }
  }

  String constValOf(tlc2.value.impl.Value v, SemanticNode where) {
    String us = userSetExpr(v);
    return us != null ? us : klConst(v, where);
  }

  String emitConstSlot(Supplier<String> nameFn, tlc2.value.impl.Value v, SemanticNode where) {
    String valC;
    try {
      valC = value(v, where);
    } catch (Refuse r) {
      throw r;
    } catch (RuntimeException ex) {
      return deferredFail(fpCheck(where, ex, true), null, false);
    }
    String name = nameFn.get();
    protos.append("static V ").append(name).append(";\n");
    consts.append("  ").append(name).append(" = ").append(valC).append(";\n");
    return name;
  }

  String klConst(tlc2.value.impl.Value v, SemanticNode where) {
    return emitConstSlot(() -> "KL" + (nkl++), v, where);
  }

  String constOf(SymbolNode s, SemanticNode where) {
    String c = constVals.get(s);
    if (c != null) return c;
    if (!pureSym(tool, s, new HashSet<>(), NON_CONST)) throw refuse("non-constant override " + s.getName(), where);
    Object o = tool.lookup(s, Context.Empty, false);
    if (o instanceof OpDefNode od && od.getArity() == 0) return cdef(od) + "()";
    if (!(o instanceof tlc2.value.impl.Value v)) throw refuse("constant " + s.getName() + " has no value", where);
    return emitConstSlot(() -> { String k = "K" + constVals.size(); constVals.put(s, k); return k; }, v, where);
  }

  String boolCtx;
  boolean boolCtxVal;
  static final String NB_NOT = "Attempted to apply the operator ~ to a non-boolean\n(%s)";
  static final String NB_AND_P = "Attempted to evaluate an expression of form P /\\ Q when P was\n%s.", NB_AND_Q = "Attempted to evaluate an expression of form P /\\ Q when Q was\n%s.";
  static final String NB_OR_P = "Attempted to evaluate an expression of form P \\/ Q when P was\n%s.", NB_OR_Q = "Attempted to evaluate an expression of form P \\/ Q when Q was\n%s.";
  static final String NB_IMP_P = "Attempted to evaluate an expression of form P => Q when P was\n%s.", NB_IMP_Q = "Attempted to evaluate an expression of form P => Q when Q was\n%s.";
  static final String NB_IF = "A non-boolean expression (%s) was used as the condition of an IF.", NB_CASE = "A non-boolean expression (%s) was used as a condition of a CASE. ";
  static final String NB_EQUIV = "Attempted to evaluate an expression of form P <=> Q when P or Q was not a boolean.";

  static String nbLoc(String msg, SemanticNode n) { return n == null ? msg : msg + "\n" + cFmtEscape(n.toString()); }

  String javaOvSig(OpDefNode d) {
    if (d != null) {
      Object o = tool.lookup(d, Context.Empty, false);
      if (o instanceof tlc2.value.impl.MethodValue mv) return ((java.lang.reflect.Method) rf(mv, "md")).toString();
    }
    return JAVA_OV;
  }

  static final String NPE_EXPR_KIND = npeExprKind();

  static String npeExprKind() {
    try {
      SemanticNode expr = null;
      if (System.nanoTime() != 0L) expr.getKind();
      return "null";
    } catch (NullPointerException e) {
      String m = e.getMessage();
      return m != null ? m.replace("\"<local0>\"", "\"expr\"") : "null";
    }
  }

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
    boolean svv = boolCtxVal;
    boolCtx = ctx;
    boolCtxVal = false;
    try { return bo(n, x); } finally { boolCtx = sv; boolCtxVal = svv; }
  }

  String bcVal(SemanticNode n, Ctx x, String ctx) {
    String sv = boolCtx;
    boolean svv = boolCtxVal;
    boolCtx = ctx;
    boolCtxVal = true;
    try { return bo(n, x); } finally { boolCtx = sv; boolCtxVal = svv; }
  }

  static final String JAVA_OV = mpFirstLine(EC.TLC_MODULE_VALUE_JAVA_METHOD_OVERRIDE, "", "");
  static final String NB_SSO = "Attempted to evaluate an expression of form {x \\in S : P(x)} when P was %s.";

  static String cq(String m) { return "\"" + m.replace("\\", "\\\\").replace("\"", "\\\"").replace("\n", "\\n").replace("\r", "\\r") + "\""; }

  static String emitMsgs() {
    StringBuilder b = new StringBuilder("const char *const tl_msgs[TL_MSG_COUNT] = {\n");
    String checkMem = mpFmt(false, EC.TLC_MODULE_CHECK_MEMBER_OF, "%s", "%s");
    String[][] ms = {
      {"TL_MSG_UNDEF_ID", mpFmt(false, EC.TLC_CONFIG_UNDEFINED_OR_NO_OPERATOR, "%s", "%s")},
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
      {"TL_MSG_CHECK_MEM", checkMem},
      {"TL_MSG_CHECK_MEM_VAL", checkMem.endsWith(".") ? checkMem.substring(0, checkMem.length() - 1) : checkMem},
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

  static String arithFn(String s) {
    return switch (s) {
      case "+" -> "i_add";
      case "-" -> "i_sub";
      case "*" -> "i_mul";
      case "\\div" -> "i_div";
      case "%" -> "i_mod";
      case "^" -> "i_pow";
      default -> null;
    };
  }

  static String cmpOp(String s) {
    return switch (s) {
      case "<" -> "<";
      case ">" -> ">";
      case "\\leq", "=<", "<=" -> "<=";
      case "\\geq", ">=" -> ">=";
      default -> null;
    };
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

  static <T> T findSource(OpDefNode d, Function<OpDefNode, T> f) {
    for (OpDefNode cur = d; cur != null; ) {
      T r = f.apply(cur);
      if (r != null) return r;
      OpDefNode nxt = cur.getSource();
      if (nxt == cur) break;
      cur = nxt;
    }
    return null;
  }

  boolean isCfgValued(OpDefNode d) {
    Set<String> cv = cfgValued();
    return findSource(d, cur -> cv.contains(cur.getName().toString())
        || cur.getOriginallyDefinedInModuleNode() != null && cv.contains(cur.getOriginallyDefinedInModuleNode().getName() + "!" + cur.getName()) ? Boolean.TRUE : null) != null;
  }

  static OpDefNode rootOp(FastTool tool, String name) {
    for (OpDefNode od : tool.getSpecProcessor().getRootModule().getOpDefs()) if (od.getName().toString().equals(name)) return od;
    return null;
  }

  static String cfgOverrideName(FastTool tool, SymbolNode sym) {
    Map<?, ?> ov = tool.getModelConfig().getOverrides();
    String tgt = ov != null ? (String) ov.get(sym.getName().toString()) : null;
    if (tgt == null) {
      Map<?, ?> mov = tool.getModelConfig().getModOverrides();
      if (mov != null) {
        if (sym instanceof OpDefNode od) {
          tgt = findSource(od, cur -> cur.getOriginallyDefinedInModuleNode() != null
              && mov.get(cur.getOriginallyDefinedInModuleNode().getName().toString()) instanceof Map<?, ?> mm
              && mm.get(cur.getName().toString()) instanceof String s ? s : null);
        } else if (sym instanceof OpDefOrDeclNode od && od.getOriginallyDefinedInModuleNode() != null
            && mov.get(od.getOriginallyDefinedInModuleNode().getName().toString()) instanceof Map<?, ?> mm
            && mm.get(od.getName().toString()) instanceof String s) {
          tgt = s;
        }
      }
    }
    return tgt;
  }

  OpDefNode cfgOverrideOp(SymbolNode sym) {
    String tgt = cfgOverrideName(tool, sym);
    return tgt == null ? null : rootOp(tool, tgt);
  }

  boolean isStd(OpDefNode d) {
    return stdDefs.computeIfAbsent(d, k -> {
      ModuleNode m = k.getOriginallyDefinedInModuleNode();
      if (m == null || !STD.contains(m.getName().toString())) return false;
      if (tool.lookup(k, Context.Empty, false) instanceof OpDefNode o && o != k) return false;
      return cfgOverrideOp(k) == null;
    });
  }

  static OpApplNode rfsBody(OpDefNode d) {
    return d.getArity() == 0 && d.getBody() instanceof OpApplNode b && b.getOperator() instanceof OpDefNode bd && BuiltInOPs.getOpCode(bd.getName()) == OPCODE_rfs ? b : null;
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
    checkCancel();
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

  static boolean tsValSafe(tlc2.value.impl.Value v) {
    if (v instanceof IntValue || v instanceof BoolValue || v instanceof StringValue || v instanceof ModelValue) return true;
    if (v instanceof IntervalValue iv) return iv.size() == 0;
    if (v instanceof SetEnumValue se) { for (int i = 0; i < se.elems.size(); i++) if (!tsValSafe(se.elems.elementAt(i))) return false; return true; }
    if (v instanceof TupleValue tv) { for (tlc2.value.impl.Value e : tv.elems) if (!tsValSafe(e)) return false; return true; }
    if (v instanceof RecordValue rv) {
      int prev = -1;
      for (int i = 0; i < rv.names.length; i++) {
        int tok = rv.names[i].getTok();
        if (tok <= prev) return false;
        prev = tok;
        if (!tsValSafe(rv.values[i])) return false;
      }
      return true;
    }
    return false;
  }

  static final Set<String> TS_SCALAR_OPS = Set.of("+", "-", "*", "\\div", "%", "^", "-.", "<", ">", "\\leq", "\\geq", "Len", "Cardinality", "IsFiniteSet");

  boolean tsScalar(TlacTypes.Ty t) { return t != null && (t.k == TB || t.k == TI || t.k == TE); }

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
    return tsSafe(e, x, ps, depth, new int[]{512});
  }

  boolean tsSafe(ExprOrOpArgNode e, Ctx x, Map<SymbolNode, Boolean> ps, int depth, int[] budget) {
    if (depth > 64 || --budget[0] < 0) return false;
    if (e instanceof LabelNode l) return tsSafe(unlabel(l), x, ps, depth + 1, budget);
    if (e instanceof SubstInNode s) return x != null && tsSafe(s.getBody(), pushSubst(s, x), ps, depth + 1, budget);
    if (e instanceof LetInNode l) return tsSafe(l.getBody(), x, ps, depth + 1, budget);
    if (e instanceof NumeralNode || e instanceof StringNode) return true;
    if (!(e instanceof OpApplNode a)) return false;
    if ((x == null || x.subst == null) && ps.isEmpty() && levelOfNode(e) == 0 && stateFree(e, new HashSet<>()) && pure(e, new HashSet<>())) {
      tlc2.value.impl.Value v = constEval(e);
      if (v != null) return tsValSafe(v);
    }
    SymbolNode op = a.getOperator();
    ExprOrOpArgNode[] g = a.getArgs();
    if (ps.containsKey(op)) return ps.get(op);
    if (op instanceof OpDeclNode od) {
      if (g.length == 0 && x != null && x.subst != null) {
        Bind sb = lookupSubst(od, x);
        if (sb instanceof BSubst bs) return tsSafe(bs.e(), x.withSubst(bs.env(), bs.subst()), Map.of(), depth + 1, budget);
        if (sb != null) return false;
      }
      if (od.getKind() == VariableDeclKind) {
        Integer i = varIndex.get(od);
        if (i == null) return false;
        if (tsVars == null) tsVarsFix();
        return tsVars[i];
      }
      return false;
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
      for (ExprOrOpArgNode y : g) if (!tsSafe(y, x, ps, depth + 1, budget)) return false;
      return true;
    case OPCODE_rc: {
      int prev = -1;
      for (ExprOrOpArgNode y : g) {
        if (!(y instanceof OpApplNode p && p.getArgs().length == 2 && p.getArgs()[0] instanceof StringNode sn)) return false;
        int tok = sn.getRep().getTok();
        if (tok <= prev) return false;
        prev = tok;
        if (!tsSafe(p.getArgs()[1], x, ps, depth + 1, budget)) return false;
      }
      return true;
    }
    case OPCODE_ite: return tsSafe(g[1], x, ps, depth + 1, budget) && tsSafe(g[2], x, ps, depth + 1, budget);
    case 0: break;
    default: return false;
    }
    String nm = d.getName().toString();
    if (isStd(d)) {
      if (TS_SCALAR_OPS.contains(nm)) return true;
      if (nm.equals("PrintT")) return true;
      if (nm.equals("Print") && g.length == 2) return tsSafe(g[1], x, ps, depth + 1, budget);
      if ((nm.equals("\\o") || nm.equals("\\circ")) && g.length == 2) return tsSafe(g[0], x, ps, depth + 1, budget) && tsSafe(g[1], x, ps, depth + 1, budget);
      return false;
    }
    Bind lb = x == null ? null : x.env.get(d);
    if (lb instanceof BLet bl && bl.def().getArity() == 0 && bl.def().getBody() != null) return tsSafe(bl.def().getBody(), x, Map.of(), depth + 1, budget);
    if (d.getKind() != UserDefinedOpKind || d.getBody() == null || d.getInRecursive() || lb != null) return false;
    if (cfgOverrideName(tool, d) != null) return false;
    if (tool.lookup(d, Context.Empty, false) instanceof OpDefNode od && od != d) return false;
    Map<SymbolNode, Boolean> np = new HashMap<>(ps);
    FormalParamNode[] fp = d.getParams();
    for (int i = 0; i < fp.length && i < g.length; i++) { if (fp[i].getArity() > 0) return false; np.put(fp[i], tsSafe(g[i], x, ps, depth + 1, budget)); }
    return tsSafe(d.getBody(), x, np, depth + 1, budget);
  }

  int s0Unsure = 0;
  boolean anyUsed = false;

  String anyVal() {
    anyUsed = true;
    return "mk_lazy(L_ANY, NULL, 0)";
  }

  int recActDepth = 0, nra = 0;
  final Set<OpDefNode> rpStack = new HashSet<>();
  static int levelOf(OpDefNode d) { return d.getBody() == null ? 0 : d.getBody().getLevel(); }
  static int levelOfNode(ExprOrOpArgNode e) { return e instanceof LevelNode l ? l.getLevel() : 0; }
  static final int TB = 0, TI = 1, TE = 2, TS = 3;
  tlc2.value.impl.Value constEval(SemanticNode e) {
    if (!pure(e, new HashSet<>(), SIDE_EFFECTS)) return null;
    if (!smallAst(tool, e, Map.of(), new HashSet<>(), new int[]{512}, 65536, 0, false)) return null;
    try {
      Object o = tool.eval(e, Context.Empty, TLCState.Empty);
      return o instanceof tlc2.value.impl.Value v ? v : null;
    } catch (Throwable t) {
      return null;
    }
  }
  final Map<OpDefNode, Optional<tlc2.value.impl.Value>> foldMemo = new HashMap<>();
  static final Set<String> IMPURE = Set.of("Print", "PrintT", "Assert", "TLCSet", "TLCGet", "RandomElement", "JavaTime", "TLCEval", "RandomSubset", "RandomSetOfSubsets", "RandomSubsetSet");

  boolean pure(SemanticNode n, Set<OpDefNode> seen) { return pure(tool, n, seen, IMPURE); }

  static final Set<String> SIDE_EFFECTS = Set.of("Print", "PrintT", "TLCSet", "TLCGet", "RandomElement", "JavaTime", "RandomSubset", "RandomSetOfSubsets", "RandomSubsetSet");

  boolean pure(SemanticNode n, Set<OpDefNode> seen, Set<String> bad) { return pure(tool, n, seen, bad); }

  static boolean pureSym(FastTool tool, SymbolNode op, Set<OpDefNode> seen, Set<String> bad) {
    if (op == null) return true;
    if (bad == ANY_OPS ? (op instanceof OpDefNode d0 && isStdStatic(tool, d0) && d0.getName().toString().equals("Any")) : bad.contains(op.getName().toString())) return false;
    String tgt = cfgOverrideName(tool, op);
    if (tgt != null) {
      if (bad.contains(tgt)) return false;
      OpDefNode ov = rootOp(tool, tgt);
      if (ov != null && ov != op && !pureSym(tool, ov, seen, bad)) return false;
    }
    if (op instanceof OpDefNode || (op instanceof OpDeclNode cd && cd.getKind() == ConstantDeclKind)) {
      Object o = tool.lookup(op, Context.Empty, false);
      if (bad == ANY_OPS && o instanceof tlc2.value.impl.Value cv && valHasAny(cv)) return false;
      if (o instanceof tlc2.value.impl.MethodValue mv && bad.contains(((java.lang.reflect.Method) rf(mv, "md")).getName())) return false;
      if (o instanceof OpDefNode od && od != op && !pureSym(tool, od, seen, bad)) return false;
    }
    if (op instanceof OpDefNode d) {
      OpDefNode src = d.getSource();
      if (src != null && src != d && !pureSym(tool, src, seen, bad)) return false;
      if (d.getKind() == UserDefinedOpKind && d.getBody() != null && seen.add(d) && !pure(tool, d.getBody(), seen, bad)) return false;
    }
    return true;
  }

  static boolean pure(FastTool tool, SemanticNode n, Set<OpDefNode> seen, Set<String> bad) {
    if (n instanceof LabelNode l) return pure(tool, l.getBody(), seen, bad);
    if (n instanceof SubstInNode s) {
      if (!pure(tool, s.getBody(), seen, bad)) return false;
      for (Subst u : s.getSubsts()) if (!pure(tool, u.getExpr(), seen, bad)) return false;
      return true;
    }
    if (n instanceof LetInNode l) {
      for (OpDefNode d : l.getLets()) if (d.getBody() != null && !pure(tool, d.getBody(), seen, bad)) return false;
      return pure(tool, l.getBody(), seen, bad);
    }
    if (n instanceof OpArgNode oa) return pureSym(tool, oa.getOp(), seen, bad);
    if (!(n instanceof OpApplNode a)) return true;
    if (!pureSym(tool, a.getOperator(), seen, bad)) return false;
    for (ExprOrOpArgNode g : a.getArgs()) if (g != null && !pure(tool, g, seen, bad)) return false;
    ExprNode[] bs = a.getBdedQuantBounds();
    if (bs != null) for (ExprNode b : bs) if (!pure(tool, b, seen, bad)) return false;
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
  int nkl = 0;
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
}
