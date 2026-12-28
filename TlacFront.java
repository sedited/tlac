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
import java.nio.charset.StandardCharsets;
import java.security.MessageDigest;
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
  boolean inWork;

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
  record BLet(OpDefNode def, Env env, Env subst, String memo, String th, boolean pr, boolean in, boolean s1, List<String> deps, String lzt, String at) implements Bind {
    BLet(OpDefNode def, Env env, String memo) { this(def, env, null, memo, null, false, false, false, List.of(), null, null); }
    BLet(OpDefNode def, Env env, Env subst, String memo) { this(def, env, subst, memo, null, false, false, false, List.of(), null, null); }
    BLet(OpDefNode def, Env env, Env subst, String memo, String at) { this(def, env, subst, memo, null, false, false, false, List.of(), null, at); }
    BLet(OpDefNode def, Env env, String memo, String th, boolean pr, boolean in, boolean s1, List<String> deps) {
      this(def, env, null, memo, th, pr, in, s1, deps, null, null);
    }
    BLet(OpDefNode def, Env env, Env subst, String memo, String th, boolean pr, boolean in, boolean s1, List<String> deps) {
      this(def, env, subst, memo, th, pr, in, s1, deps, null, null);
    }
    BLet(OpDefNode def, Env env, Env subst, String memo, String th, boolean pr, boolean in, boolean s1, List<String> deps, String lzt) {
      this(def, env, subst, memo, th, pr, in, s1, deps, lzt, null);
    }
  }
  record BLetFn(OpDefNode def, Env env, Env subst, String at) implements Bind {
    BLetFn(OpDefNode def, Env env) { this(def, env, null, null); }
    BLetFn(OpDefNode def, Env env, Env subst) { this(def, env, subst, null); }
  }
  record BOpArg(ExprOrOpArgNode arg, Env env, Env subst, String at) implements Bind {
    BOpArg(ExprOrOpArgNode arg, Env env) { this(arg, env, null, null); }
    BOpArg(ExprOrOpArgNode arg, Env env, Env subst) { this(arg, env, subst, null); }
  }
  record BExpr(ExprOrOpArgNode e, Env env, Env subst, String memo, String at) implements Bind {
    BExpr(ExprOrOpArgNode e, Env env, String memo) { this(e, env, null, memo, null); }
    BExpr(ExprOrOpArgNode e, Env env, Env subst, String memo) { this(e, env, subst, memo, null); }
  }
  record BSubst(ExprOrOpArgNode e, Env env, Env subst, String at) implements Bind {
    BSubst(ExprOrOpArgNode e, Env env, Env subst) { this(e, env, subst, null); }
  }
  record BSubstOp(ExprOrOpArgNode arg, Env env, Env subst, String at) implements Bind {
    BSubstOp(ExprOrOpArgNode arg, Env env, Env subst) { this(arg, env, subst, null); }
  }
  record BSubstOpDef(OpDefNode def, Env env, Env subst) implements Bind {}
  record BLetRec(OpDefNode def, String fn, List<String> live) implements Bind {}
  record BRecFn(OpDefNode def, String fn, List<String> live, int np) implements Bind {}
  record BThunk(String p, boolean actLv) implements Bind {
    BThunk(String p) { this(p, false); }
  }
  record BLzt(String v, boolean actLv) implements Bind {
    BLzt(String v) { this(v, false); }
  }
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
    Env(Env up, boolean branch) { this.up = up; this.m = new LinkedHashMap<>(); this.branch = branch; }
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
    Ctx withSubstAt(Env e, Env s, String a) {
      boolean same = s == subst;
      return new Ctx(e, primed, init, a != null ? a : at, live, mayAssign, mustAssign, scope, s0Known, same ? fcnCse : Map.of(), same ? recCse : Map.of(), s, en);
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

  enum UnitKind { OP, ACT, LIVE }

  record CodeUnit(String name, String bucketKey, UnitKind kind, String sig, String def, String extraPre, String structName, boolean inlineHint) {
    CodeUnit(String name, String bucketKey, UnitKind kind, String sig, String def) {
      this(name, bucketKey, kind, sig, def, "", null, false);
    }
    String externDecl() {
      return extraPre + "extern " + sig + ";\n";
    }
    String staticProto() {
      return extraPre + (inlineHint ? "static inline " : "static ") + sig + ";\n";
    }
    String staticDef() {
      return (inlineHint ? "static inline " : "static ") + def;
    }
  }

  private MessageDigest sha256Md;

  private byte[] sha256Bytes(String s) {
    try {
      if (sha256Md == null) sha256Md = MessageDigest.getInstance("SHA-256");
      sha256Md.reset();
      return sha256Md.digest(s.getBytes(StandardCharsets.UTF_8));
    } catch (Exception e) {
      throw new RuntimeException(e);
    }
  }

  String sha256Hex(String s) {
    byte[] d = sha256Bytes(s);
    char[] hex = "0123456789abcdef".toCharArray();
    char[] out = new char[d.length * 2];
    for (int i = 0; i < d.length; i++) {
      int v = d[i] & 0xFF;
      out[i * 2] = hex[v >>> 4];
      out[i * 2 + 1] = hex[v & 0xF];
    }
    return new String(out);
  }

  String hash8(String s) {
    byte[] d = sha256Bytes(s);
    char[] hex = "0123456789abcdef".toCharArray();
    char[] out = new char[8];
    for (int i = 0; i < 4; i++) {
      int v = d[i] & 0xFF;
      out[i * 2] = hex[v >>> 4];
      out[i * 2 + 1] = hex[v & 0xF];
    }
    return new String(out);
  }

  String hash16(String s) {
    byte[] d = sha256Bytes(s);
    char[] hex = "0123456789abcdef".toCharArray();
    char[] out = new char[16];
    for (int i = 0; i < 8; i++) {
      int v = d[i] & 0xFF;
      out[i * 2] = hex[v >>> 4];
      out[i * 2 + 1] = hex[v & 0xF];
    }
    return new String(out);
  }

  int hashBucket(String key, int nBuckets) {
    if (nBuckets <= 1) return 0;
    byte[] d = sha256Bytes(key);
    int v = ((d[0] & 0xFF) << 24) | ((d[1] & 0xFF) << 16) | ((d[2] & 0xFF) << 8) | (d[3] & 0xFF);
    return Integer.remainderUnsigned(v, nBuckets);
  }

  String canonId(Map<String, String> used, String prefix, String key) {
    return claimName(used, prefix + hash8(key), key);
  }

  String canonUniqueId(Map<String, String> used, String prefix, String key) {
    return claimUniqueName(used, prefix + hash8(key), key);
  }

  static String claimName(Map<String, String> used, String base, String key) {
    String cur = base;
    int suf = 1;
    for (;;) {
      String prev = used.get(cur);
      if (prev == null) { used.put(cur, key); return cur; }
      if (prev.equals(key)) return cur;
      cur = base + "_" + (suf++);
    }
  }

  static String claimUniqueName(Map<String, String> used, String base, String key) {
    String cur = base;
    int suf = 1;
    for (;;) {
      if (!used.containsKey(cur)) { used.put(cur, key); return cur; }
      cur = base + "_" + (suf++);
    }
  }

  static String safeShort(String s) {
    String r = safe(s);
    if (r.isEmpty()) return "op";
    return r.length() > 24 ? r.substring(0, 24) : r;
  }

  static String astKey(SemanticNode n) {
    StringBuilder sb = new StringBuilder();
    astKeyRec(n, sb, 0, new IdentityHashMap<>());
    return sb.toString();
  }

  private static void astKeyRec(SemanticNode n, StringBuilder sb, int depth, IdentityHashMap<SemanticNode, Boolean> active) {
    if (n == null || depth > 500) { sb.append('.'); return; }
    if (active.put(n, Boolean.TRUE) != null) { sb.append("CYC;"); return; }
    try {
      if (n instanceof NumeralNode nn) { sb.append('N').append(nn.bigVal() != null ? nn.bigVal().toString() : nn.val()).append(';'); return; }
      if (n instanceof DecimalNode dn) { sb.append('D').append(dn.bigVal() != null ? dn.bigVal().toString() : (dn.mantissa() + "e" + dn.exponent())).append(';'); return; }
      if (n instanceof StringNode sn) { sb.append('S').append(sn.getRep().toString().length()).append(':').append(sn.getRep().toString()).append(';'); return; }
      if (n instanceof AtNode) { sb.append("@;"); return; }
      if (n instanceof FormalParamNode fp) { sb.append("FP(").append(fp.getName()).append('/').append(fp.getArity()).append(')'); return; }
      if (n instanceof OpDeclNode od) { sb.append("OD(").append(od.getName()).append('/').append(od.getKind()).append(')'); return; }
      if (n instanceof OpDefNode df) {
        ModuleNode m = df.getOriginallyDefinedInModuleNode();
        sb.append("DF(").append(m != null ? m.getName() : "").append('!').append(df.getName()).append('/').append(df.getArity()).append(')');
        return;
      }
      if (n instanceof LabelNode l) {
        sb.append("L(").append(l.getName()).append('/').append(l.getArity()).append(',');
        astKeyRec(l.getBody(), sb, depth + 1, active);
        sb.append(')');
        return;
      }
      if (n instanceof OpArgNode oa) {
        sb.append("OA(");
        astKeyRec(oa.getOp(), sb, depth + 1, active);
        sb.append(')');
        return;
      }
      if (n instanceof SubstInNode s) {
        sb.append("SI(");
        for (Subst u : s.getSubsts()) { sb.append(u.getOp().getName()).append('='); astKeyRec(u.getExpr(), sb, depth + 1, active); sb.append(','); }
        astKeyRec(s.getBody(), sb, depth + 1, active);
        sb.append(')');
        return;
      }
      if (n instanceof LetInNode l) {
        sb.append("LET(");
        for (OpDefNode d : l.getLets()) {
          sb.append(d.getName());
          FormalParamNode[] dps = d.getParams();
          if (dps != null && dps.length > 0) {
            sb.append('(');
            for (FormalParamNode p : dps) sb.append(p.getName()).append(',');
            sb.append(')');
          }
          sb.append('=');
          astKeyRec(d.getBody(), sb, depth + 1, active);
          sb.append(',');
        }
        astKeyRec(l.getBody(), sb, depth + 1, active);
        sb.append(')');
        return;
      }
      if (n instanceof OpApplNode a) {
        sb.append("A(");
        SymbolNode op = a.getOperator();
        if (op instanceof OpDefNode od) {
          ModuleNode m = od.getOriginallyDefinedInModuleNode();
          if (m != null) sb.append(m.getName()).append('!');
          sb.append(od.getName());
        } else {
          sb.append(op.getName());
        }
        FormalParamNode[][] qs = a.getBdedQuantSymbolLists();
        ExprNode[] bs = a.getBdedQuantBounds();
        boolean[] qt = a.isBdedQuantATuple();
        if (qs != null && bs != null) {
          sb.append('[');
          for (int i = 0; i < qs.length; i++) {
            sb.append(qt != null && i < qt.length && qt[i] ? 'T' : 'V');
            for (FormalParamNode p : qs[i]) sb.append(p.getName()).append(',');
            sb.append(':');
            astKeyRec(bs[i], sb, depth + 1, active);
            sb.append(';');
          }
          sb.append(']');
        }
        FormalParamNode[] uq = a.getUnbdedQuantSymbols();
        if (uq != null && uq.length > 0) {
          sb.append('{');
          for (FormalParamNode p : uq) sb.append(p.getName()).append(',');
          sb.append('}');
        }
        for (ExprOrOpArgNode g : a.getArgs()) { sb.append(','); astKeyRec(g, sb, depth + 1, active); }
        sb.append(')');
        return;
      }
      sb.append(n.getClass().getSimpleName()).append(':').append(n.toString()).append(';');
    } finally {
      active.remove(n);
    }
  }

  static String canonValKey(tlc2.value.impl.Value v) {
    if (v instanceof BoolValue bv) return bv.val ? "B1" : "B0";
    if (v instanceof IntValue iv) return "I" + iv.val;
    if (v instanceof StringValue sv) { String s = sv.getVal().toString(); return "S" + s.length() + ":" + s; }
    if (v instanceof ModelValue mv) { String s = mv.val.toString(); return "M" + s.length() + ":" + s; }
    if (v instanceof IntervalValue iv) return "V" + iv.low + ":" + iv.high;
    if (v instanceof TupleValue tv) {
      StringBuilder sb = new StringBuilder("Q(");
      for (int i = 0; i < tv.elems.length; i++) { if (i > 0) sb.append(','); sb.append(canonValKey(tv.elems[i])); }
      return sb.append(')').toString();
    }
    if (v instanceof SetEnumValue se) {
      int n = se.elems.size();
      List<String> ks = new ArrayList<>(n);
      for (int i = 0; i < n; i++) ks.add(canonValKey(se.elems.elementAt(i)));
      Collections.sort(ks);
      return "E(" + String.join(",", ks) + ")";
    }
    if (v instanceof RecordValue rv) {
      int n = rv.names.length;
      List<String> ks = new ArrayList<>(n);
      for (int i = 0; i < n; i++) { String fn = rv.names[i].toString(); ks.add(fn.length() + ":" + fn + "=" + canonValKey(rv.values[i])); }
      Collections.sort(ks);
      return "R(" + String.join(",", ks) + ")";
    }
    if (v instanceof FcnRcdValue fv) {
      int n = fv.values.length;
      List<String> ks = new ArrayList<>(n);
      for (int i = 0; i < n; i++) {
        String dk = fv.intv != null ? "I" + ((long) fv.intv.low + i) : canonValKey(fv.domain[i]);
        ks.add(dk + "->" + canonValKey(fv.values[i]));
      }
      Collections.sort(ks);
      return "F(" + String.join(",", ks) + ")";
    }
    return v.getClass().getSimpleName() + ":" + v.toString();
  }

  String bindKey(Bind b, IdentityHashMap<Env, Boolean> active, int depth) {
    if (b instanceof BVal bv) return "v:" + bv.c()
        + ":" + (bv.t() != null ? bv.t().key() : "")
        + ":" + (bv.domFn() != null ? astKey(bv.domFn()) : "")
        + ":" + canonEnvKeyRec(bv.domEnv(), active, depth + 1)
        + ":" + (bv.domPrimed() ? "1" : "0")
        + ":" + (bv.domV() != null ? bv.domV() : "")
        + ":" + (bv.setExpr() != null ? astKey(bv.setExpr()) : "")
        + ":" + canonEnvKeyRec(bv.setEnv(), active, depth + 1)
        + ":" + (bv.setPrimed() ? "1" : "0")
        + ":" + (bv.setV() != null ? bv.setV() : "")
        + ":" + (bv.setIdx() != null ? bv.setIdx() : "")
        + ":" + (bv.idxUniv() != null ? bv.idxUniv().hid : "")
        + ":" + (bv.idxVar() != null ? bv.idxVar() : "");
    if (b instanceof BLet l) return "l:" + defKey(l.def())
        + ":" + (l.memo() != null ? l.memo() : "")
        + ":" + (l.th() != null ? l.th() : "")
        + ":" + (l.lzt() != null ? l.lzt() : "")
        + ":" + (l.pr() ? "1" : "0") + (l.in() ? "1" : "0") + (l.s1() ? "1" : "0")
        + ":" + (l.at() != null ? l.at() : "")
        + ":" + String.join(",", l.deps())
        + ":" + canonEnvKeyRec(l.env(), active, depth + 1)
        + ":" + canonEnvKeyRec(l.subst(), active, depth + 1);
    if (b instanceof BLetFn lf) return "lf:" + defKey(lf.def()) + ":" + (lf.at() != null ? lf.at() : "") + ":" + canonEnvKeyRec(lf.env(), active, depth + 1) + ":" + canonEnvKeyRec(lf.subst(), active, depth + 1);
    if (b instanceof BOpArg oa) return "oa:" + astKey(oa.arg()) + ":" + (oa.at() != null ? oa.at() : "") + ":" + canonEnvKeyRec(oa.env(), active, depth + 1) + ":" + canonEnvKeyRec(oa.subst(), active, depth + 1);
    if (b instanceof BExpr be) return "e:" + astKey(be.e()) + ":" + (be.memo() != null ? be.memo() : "") + ":" + (be.at() != null ? be.at() : "") + ":" + canonEnvKeyRec(be.env(), active, depth + 1) + ":" + canonEnvKeyRec(be.subst(), active, depth + 1);
    if (b instanceof BSubst bs) return "s:" + astKey(bs.e()) + ":" + (bs.at() != null ? bs.at() : "") + ":" + canonEnvKeyRec(bs.env(), active, depth + 1) + ":" + canonEnvKeyRec(bs.subst(), active, depth + 1);
    if (b instanceof BSubstOp bso) return "so:" + astKey(bso.arg()) + ":" + (bso.at() != null ? bso.at() : "") + ":" + canonEnvKeyRec(bso.env(), active, depth + 1) + ":" + canonEnvKeyRec(bso.subst(), active, depth + 1);
    if (b instanceof BSubstOpDef bsd) return "sd:" + defKey(bsd.def()) + ":" + canonEnvKeyRec(bsd.env(), active, depth + 1) + ":" + canonEnvKeyRec(bsd.subst(), active, depth + 1);
    if (b instanceof BLetRec lr) return "lr:" + lr.fn() + ":" + String.join(",", lr.live());
    if (b instanceof BRecFn rf) return "rf:" + rf.fn() + ":" + String.join(",", rf.live()) + ":" + rf.np();
    if (b instanceof BRecAct ra) return "ra:" + ra.fn() + ":" + String.join(",", ra.capLive());
    if (b instanceof BThunk th) return "th:" + th.p();
    if (b instanceof BLzt lz) return "lz:" + (lz.actLv() ? "a:" : "") + lz.v();
    if (b instanceof BSetPred sp) return "sp:" + astKey(sp.spv().pred) + ":" + canonEnvKeyRec(sp.env(), active, depth + 1) + ":" + canonEnvKeyRec(sp.subst(), active, depth + 1);
    if (b instanceof BFcnLambda fl) return "fl:" + astKey(fl.flv().body) + ":" + canonEnvKeyRec(fl.env(), active, depth + 1) + ":" + canonEnvKeyRec(fl.subst(), active, depth + 1);
    return b.getClass().getSimpleName();
  }

  String canonEnvKey(Env e) {
    return canonEnvKeyRec(e, new IdentityHashMap<>(), 0);
  }

  String canonEnvKeyRec(Env e, IdentityHashMap<Env, Boolean> active, int depth) {
    if (e == null || depth > 64) return "";
    if (active.put(e, Boolean.TRUE) != null) return "CYC";
    try {
      StringBuilder sb = new StringBuilder();
      if (e.branch) sb.append('B');
      if (!e.m.isEmpty()) {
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
        for (Map.Entry<SymbolNode, Bind> me : entries) {
          sb.append(me.getKey().getName()).append('=').append(bindKey(me.getValue(), active, depth + 1)).append(';');
        }
      }
      sb.append('|').append(canonEnvKeyRec(e.up, active, depth + 1));
      return sb.toString();
    } finally {
      active.remove(e);
    }
  }

  int selfPhDepth = 0;

  static String enScopeKey(EnScope en) {
    if (en == null) return "X";
    StringBuilder sb = new StringBuilder("E(");
    for (Map.Entry<OpDeclNode, Integer> e : en.slots.entrySet()) {
      OpDeclNode d = e.getKey();
      ModuleNode m = d.getOriginallyDefinedInModuleNode();
      if (m != null) sb.append(m.getName()).append('!');
      sb.append(d.getName()).append('=').append(e.getValue()).append(',');
    }
    return sb.append(')').toString();
  }

  void appendRecCtx(StringBuilder sb, EnScope en) {
    sb.append(inWork ? "W1:" : "W0:")
      .append(s0Unsure > 0 ? "U1:" : "U0:")
      .append(recActDepth > 0 ? "R1:" : "R0:")
      .append(enScopeKey(en)).append(':');
  }

  String recContextKey(EnScope en) {
    StringBuilder sb = new StringBuilder();
    appendRecCtx(sb, en);
    return sb.toString();
  }

  static boolean unitHasSelf(CodeUnit u) {
    return u.sig().contains("__SELF_") || u.def().contains("__SELF_") || u.extraPre().contains("__SELF_");
  }

  String makeSelfPh(String preKey) {
    return "__SELF_" + selfPhDepth + "_" + hash16(preKey) + "__";
  }

  void patchNestedSelfPh(int unitStart, String ph, String fn) {
    int w = unitStart;
    for (int i = unitStart; i < codeUnits.size(); i++) {
      CodeUnit u = codeUnits.get(i);
      if (u.sig().contains(ph) || u.def().contains(ph) || u.extraPre().contains(ph)) {
        CodeUnit nu = new CodeUnit(u.name(), u.bucketKey(), u.kind(),
            u.sig().replace(ph, fn), u.def().replace(ph, fn), u.extraPre().replace(ph, fn),
            u.structName(), u.inlineHint());
        if (unitHasSelf(nu)) {
          codeUnits.set(w++, nu);
        } else {
          CodeUnit prev = codeUnitByName.putIfAbsent(nu.name(), nu);
          if (prev == null) {
            codeUnits.set(w++, nu);
          } else if (!prev.sig().equals(nu.sig()) || !prev.def().equals(nu.def()) || !prev.extraPre().equals(nu.extraPre())) {
            throw new IllegalStateException("tlac: duplicate unit name with differing body: " + nu.name());
          }
        }
      } else {
        codeUnits.set(w++, u);
      }
    }
    if (w < codeUnits.size()) codeUnits.subList(w, codeUnits.size()).clear();
  }

  static String defBucketKey(OpDefNode d) {
    ModuleNode m = d.getOriginallyDefinedInModuleNode();
    return (m != null ? m.getName().toString() : "") + "!" + d.getName().toString() + "/" + d.getArity();
  }

  static String defKey(OpDefNode d) {
    StringBuilder sb = new StringBuilder(defBucketKey(d));
    FormalParamNode[] ps = d.getParams();
    if (ps != null && ps.length > 0) {
      sb.append('(');
      for (int i = 0; i < ps.length; i++) {
        if (i > 0) sb.append(',');
        sb.append(ps[i].getName()).append('/').append(ps[i].getArity());
      }
      sb.append(')');
    }
    sb.append(':');
    if (d.getBody() != null) sb.append(astKey(d.getBody()));
    return sb.toString();
  }

  static String liveParamDecl(String v) {
    if (v.endsWith("->memo")) return "tl_th *" + v.substring(0, v.length() - 6);
    if (v.endsWith("[0]")) return "V *" + v.substring(0, v.length() - 3);
    return "V " + v;
  }

  static String liveArgExpr(String v) {
    if (v.endsWith("->memo")) return v.substring(0, v.length() - 6);
    if (v.endsWith("[0]")) return v.substring(0, v.length() - 3);
    return v;
  }

  static int maxLiveSuffix(List<String> live) {
    int max = -1;
    for (String v : live) {
      String s = liveArgExpr(v);
      int i = s.length();
      while (i > 0 && Character.isDigit(s.charAt(i - 1))) i--;
      if (i < s.length()) {
        try {
          int val = Integer.parseInt(s.substring(i));
          if (val > max) max = val;
        } catch (NumberFormatException ignored) {}
      }
    }
    return max + 1;
  }

  final FastTool tool;
  final OpDeclNode[] vars;
  final Map<OpDeclNode, Integer> varIndex = new HashMap<>();
  final StringBuilder protos = new StringBuilder();
  final StringBuilder bodies = new StringBuilder();
  final StringBuilder consts = new StringBuilder();
  final List<CodeUnit> codeUnits = new ArrayList<>();
  final Map<String, CodeUnit> codeUnitByName = new LinkedHashMap<>();
  final Map<String, String> usedUnitNames = new HashMap<>();
  final Map<String, String> usedAtomSyms = new HashMap<>();
  final Map<String, String> usedConstSyms = new HashMap<>();
  final Map<String, String> usedRecShapes = new HashMap<>();
  final Map<String, String> usedSiteSyms = new HashMap<>();
  final Map<String, String> usedActIdSyms = new HashMap<>();
  final Map<String, String> strVars = new LinkedHashMap<>();
  final Map<OpDefNode, String> opFns = new HashMap<>();
  final Map<OpDefNode, String> cdefs = new HashMap<>();
  final Map<SymbolNode, String> constVals = new HashMap<>();
  final Set<String> strings = new TreeSet<>();
  final Map<String, String> mvVars = new LinkedHashMap<>();
  final Map<List<String>, String> recShapes = new LinkedHashMap<>();

  void addUnit(CodeUnit u) {
    if (unitHasSelf(u)) {
      codeUnits.add(u);
      return;
    }
    CodeUnit prev = codeUnitByName.putIfAbsent(u.name(), u);
    if (prev == null) {
      codeUnits.add(u);
    } else if (!prev.sig().equals(u.sig()) || !prev.def().equals(u.def()) || !prev.extraPre().equals(u.extraPre())) {
      throw new IllegalStateException("tlac: duplicate unit name with differing body: " + u.name());
    }
  }

  boolean hasTypedMv() {
    if (ModelValue.mvs != null) for (ModelValue mv : ModelValue.mvs) if (mv != null && mv.type != 0) return true;
    for (String nm : mvVars.keySet()) if (nm.length() > 2 && nm.charAt(1) == '_') return true;
    return false;
  }
  final Set<String> usedAt = new HashSet<>();
  int fresh = 0;

  String recShape(List<String> keys) {
    String r = recShapes.get(keys);
    if (r != null) return r;
    List<String> canon = new ArrayList<>(keys);
    Collections.sort(canon);
    r = canonId(usedRecShapes, "RS_", String.join(",", canon));
    recShapes.put(keys, r);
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
  final Map<String, Integer> sites = new LinkedHashMap<>();
  final Map<String, String> siteSyms = new LinkedHashMap<>();
  String curSite;

  String site(String name) {
    checkCancel();
    sites.computeIfAbsent(name, k -> sites.size());
    return siteSyms.computeIfAbsent(name, k -> canonId(usedSiteSyms, "TLS_", k));
  }

  static final Set<String> STD = Set.of("Naturals", "Integers", "Sequences", "FiniteSets", "TLC", "Randomization");
  boolean NOFAST = System.getenv("TLAC_NOFAST") != null;

  static OpDeclNode[] stateVars() throws Exception {
    java.lang.reflect.Field f = tlc2.tool.TLCState.class.getDeclaredField("vars");
    f.setAccessible(true);
    return (OpDeclNode[]) f.get(null);
  }

  TlacFront(FastTool tool) throws Exception {
    this.tool = tool;
    this.vars = stateVars();
    for (int i = 0; i < vars.length; i++) varIndex.put(vars[i], i);
    this.curSite = site("(runtime)");
  }

  final Map<OpDeclNode, ExprOrOpArgNode> substs = new HashMap<>();
  final Set<OpDeclNode> badSubsts = new HashSet<>();
  final Set<OpDeclNode> aliasedVars = new HashSet<>();
  final Map<OpDefNode, ExprNode> unsubBody = new IdentityHashMap<>();

  ExprNode bodyOf(OpDefNode d) {
    return unsubBody.getOrDefault(d, d.getBody());
  }

  static final class InstInfo {
    final Map<OpDeclNode, ExprOrOpArgNode> substs = new HashMap<>();
    final Set<OpDeclNode> badSubsts = new HashSet<>();
    final Set<OpDeclNode> aliasedVars = new HashSet<>();
    final Map<OpDefNode, ExprNode> unsubBody = new IdentityHashMap<>();
    final Map<OpDefNode, ExprNode> origBody = new IdentityHashMap<>();

    void restore() {
      for (Map.Entry<OpDefNode, ExprNode> e : origBody.entrySet()) e.getKey().setBody(e.getValue());
    }
  }

  static OpDeclNode substVar(Map<OpDeclNode, ExprOrOpArgNode> substs, Set<OpDeclNode> badSubsts, OpDeclNode d) {
    if (badSubsts.contains(d)) return null;
    return substs.get(d) instanceof OpApplNode a && a.getArgs().length == 0 && a.getOperator() instanceof OpDeclNode v && v.getKind() == VariableDeclKind ? v : null;
  }

  static OpDeclNode resolveSubstVar(Map<OpDeclNode, ExprOrOpArgNode> substs, Set<OpDeclNode> badSubsts, OpDeclNode d, Set<OpDeclNode> roots) {
    OpDeclNode r = d;
    for (int k = 0; k < 64 && r != null && !roots.contains(r); k++) r = substVar(substs, badSubsts, r);
    return r != null && roots.contains(r) ? r : null;
  }

  OpDeclNode substVar(OpDeclNode d) {
    return substVar(substs, badSubsts, d);
  }

  OpDeclNode resolveSubstVar(OpDeclNode d, Set<OpDeclNode> roots) {
    return resolveSubstVar(substs, badSubsts, d, roots);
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

  static boolean isSimpleSubst(Set<OpDeclNode> badSubsts, Set<OpDeclNode> aliasedVars, SubstInNode s, int id, Predicate<OpDeclNode> varOk) {
    for (Subst u : s.getSubsts()) {
      OpDeclNode op = u.getOp();
      if (badSubsts.contains(op) || aliasedVars.contains(op)) return false;
      if (op.getKind() == VariableDeclKind) { if (!varOk.test(op)) return false; }
      else if (op.getKind() == ConstantDeclKind) { if (op.getToolObject(id) == null) return false; }
      else return false;
    }
    return true;
  }

  static InstInfo analyzeInstances(FastTool tool) throws Exception {
    InstInfo info = new InstInfo();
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
            if (d.getArity() > 0) info.badSubsts.add(u.getOp());
            ExprOrOpArgNode o = info.substs.putIfAbsent(u.getOp(), u.getExpr());
            if (o != null && !sameSubst(o, u.getExpr())) info.badSubsts.add(u.getOp());
          }
        }
        if (!tagged && d.getArity() == 0) defs.add(d);
      }
    boolean ch = true;
    while (ch) {
      ch = false;
      for (OpDeclNode d : info.substs.keySet()) {
        if (d.getKind() != VariableDeclKind || info.badSubsts.contains(d)) continue;
        if (resolveSubstVar(info.substs, info.badSubsts, d, rootVars) == null) { info.badSubsts.add(d); ch = true; }
      }
    }
    Map<OpDeclNode, List<OpDeclNode>> by = new HashMap<>();
    for (OpDeclNode d : info.substs.keySet()) {
      if (d.getKind() != VariableDeclKind || info.badSubsts.contains(d)) continue;
      OpDeclNode r = resolveSubstVar(info.substs, info.badSubsts, d, rootVars);
      if (r != null) by.computeIfAbsent(r, k -> new ArrayList<>()).add(d);
    }
    for (List<OpDeclNode> l : by.values()) if (l.size() > 1) info.aliasedVars.addAll(l);
    Set<OpDeclNode> done = new HashSet<>();
    for (OpDeclNode d : info.substs.keySet()) substConst(tool, id, info, d, done);
    for (OpDefNode d : defs) {
      boolean ok = true;
      for (ExprNode e = d.getBody(); e instanceof SubstInNode s; e = s.getBody())
        ok &= isSimpleSubst(info.badSubsts, info.aliasedVars, s, id, op -> resolveSubstVar(info.substs, info.badSubsts, op, rootVars) != null);
      if (ok) {
        ExprNode orig = d.getBody();
        ExprNode u = unsub(orig);
        info.origBody.put(d, orig);
        info.unsubBody.put(d, u);
        d.setBody(u);
      }
    }
    return info;
  }

  void applyInstances(InstInfo info) {
    substs.clear();
    badSubsts.clear();
    aliasedVars.clear();
    unsubBody.clear();
    if (info == null) return;
    substs.putAll(info.substs);
    badSubsts.addAll(info.badSubsts);
    aliasedVars.addAll(info.aliasedVars);
    unsubBody.putAll(info.unsubBody);
    for (OpDeclNode d : substs.keySet()) {
      if (d.getKind() != VariableDeclKind) continue;
      OpDeclNode r = resolveSubstVar(d, varIndex.keySet());
      if (r != null) varIndex.put(d, varIndex.get(r));
    }
  }

  boolean isSimpleSubst(SubstInNode s, Ctx x) {
    return (x == null || (x.subst == null && x.en == null)) && isSimpleSubst(badSubsts, aliasedVars, s, tool.getId(), varIndex::containsKey);
  }

  Ctx pushSubst(SubstInNode s, Ctx x) {
    if (isSimpleSubst(s, x)) return x;
    Env se = new Env(x.subst);
    for (Subst u : s.getSubsts()) {
      OpDeclNode op = u.getOp();
      ExprOrOpArgNode expr = u.getExpr();
      se.m.put(op, op.getArity() > 0 || expr instanceof OpArgNode ? new BSubstOp(expr, x.env, x.subst, x.at) : new BSubst(expr, x.env, x.subst, x.at));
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
    return "({ V _rv = s1[2 * NS + " + idx + "]; if (__builtin_expect(_rv == VNONE, 0)) tl_fail(75, \"undefined identifier\"); _rv; })";
  }

  static void substConst(FastTool tool, int id, InstInfo info, OpDeclNode d, Set<OpDeclNode> done) {
    if (d.getKind() != ConstantDeclKind || info.badSubsts.contains(d) || !done.add(d) || d.getToolObject(id) != null) return;
    ExprOrOpArgNode e = info.substs.get(d);
    if (d.getArity() > 0 || !(e instanceof ExprNode x) || x.getLevel() > 0 || !pure(tool, x, new HashSet<>(), SIDE_EFFECTS)
        || !smallAst(tool, x, Map.of(), new HashSet<>(), new int[]{512}, 65536, 0, false)) { info.badSubsts.add(d); return; }
    if (e instanceof OpApplNode a && a.getArgs().length == 0) {
      if (a.getOperator() instanceof OpDeclNode c) {
        substConst(tool, id, info, c, done);
        if (info.badSubsts.contains(c)) { info.badSubsts.add(d); return; }
      }
      Object v = tool.lookup(a.getOperator(), Context.Empty, false);
      if (v instanceof OpDefNode || (v instanceof tlc2.value.impl.Value && !(v instanceof tlc2.value.impl.MethodValue))) { d.setToolObject(id, v); return; }
    }
    try {
      d.setToolObject(id, tool.eval(x, Context.Empty, TLCState.Empty));
    } catch (RuntimeException | StackOverflowError ex) {
      info.badSubsts.add(d);
    }
  }

  String nm(String p) { checkCancel(); return p + (fresh++); }

  String str(UniqueString s) {
    String k = s.toString();
    strings.add(k);
    return strVars.computeIfAbsent(k, kk -> canonId(usedAtomSyms, "S_", "S:" + kk));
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

  static final int CO_BOOL0 = 0, CO_BOOL1 = 1, CO_EMPTY_SET = 2, CO_EMPTY_SEQ = 3,
      CO_INT_SM = 4, CO_INT64 = 5, CO_ATOM = 6, CO_INTV = 7,
      CO_USER_NAT = 8, CO_USER_INT = 9, CO_USER_STR = 10, CO_USER_ANY = 11,
      CO_MK_SET = 12, CO_MK_SEQ = 13, CO_MK_FCN = 14, CO_MK_REC = 15,
      CO_SET_SEQS = 16, CO_SET_SUBSET = 17, CO_SET_UNION = 18, CO_SET_INTER = 19,
      CO_SET_DIFF = 20, CO_SET_FCNS = 21, CO_SET_PROD = 22, CO_SET_RCDS = 23,
      CO_STORE = 24, CO_STR_TMP = 30, CO_MV_TMP = 31;

  static final class IntBuf {
    int[] data = new int[64];
    int len = 0;
    void add(int w) {
      if (len == data.length) data = Arrays.copyOf(data, data.length * 2);
      data[len++] = w;
    }
    void addAll(IntBuf o) {
      if (len + o.len > data.length) data = Arrays.copyOf(data, Math.max(data.length * 2, len + o.len));
      System.arraycopy(o.data, 0, data, len, o.len);
      len += o.len;
    }
    int[] toArray() { return Arrays.copyOf(data, len); }
  }

  final IntBuf cprog = new IntBuf();
  final Map<String, String> cvalDedup = new HashMap<>();
  final List<String> cvalNames = new ArrayList<>();
  final List<String> cprogStrSyms = new ArrayList<>();
  final Map<String, Integer> cprogStrIdx = new HashMap<>();
  final List<String> cprogMvSyms = new ArrayList<>();
  final Map<String, Integer> cprogMvIdx = new HashMap<>();
  int cvalCount = 0;

  String mvVar(String name) {
    return mvVars.computeIfAbsent(name, kk -> canonId(usedAtomSyms, "M_", "M:" + kk));
  }

  private static void encodeInt(long val, IntBuf b, StringBuilder ck) {
    if (val >= -67108864L && val <= 67108863L) {
      b.add(CO_INT_SM | ((int) val << 5));
    } else {
      b.add(CO_INT64);
      b.add((int) val);
      b.add((int) (val >>> 32));
    }
    ck.append('I').append(val).append(';');
  }

  private void encodeStr(UniqueString s, IntBuf b, StringBuilder ck) {
    String sym = str(s);
    int id = cprogStrIdx.computeIfAbsent(sym, kk -> {
      int idx = cprogStrSyms.size();
      cprogStrSyms.add(kk);
      return idx;
    });
    if (id > 0x07FFFFFF) throw refuse("too many strings", null);
    b.add(CO_STR_TMP | (id << 5));
    ck.append('s').append(sym).append(';');
  }

  private void encodeMv(String name, IntBuf b, StringBuilder ck) {
    String sym = mvVar(name);
    int id = cprogMvIdx.computeIfAbsent(sym, kk -> {
      int idx = cprogMvSyms.size();
      cprogMvSyms.add(kk);
      return idx;
    });
    if (id > 0x07FFFFFF) throw refuse("too many model values", null);
    b.add(CO_MV_TMP | (id << 5));
    ck.append('m').append(sym).append(';');
  }

  private void encodeValue(tlc2.value.impl.Value v, SemanticNode where, IntBuf b, StringBuilder ck) {
    checkCancel();
    if (v instanceof BoolValue bv) { b.add(bv.val ? CO_BOOL1 : CO_BOOL0); ck.append(bv.val ? "B1;" : "B0;"); return; }
    if (v instanceof IntValue iv) { encodeInt(iv.val, b, ck); return; }
    if (v instanceof StringValue sv) { encodeStr(sv.getVal(), b, ck); return; }
    if (v instanceof ModelValue mv) { encodeMv(mv.val.toString(), b, ck); return; }
    if (v instanceof IntervalValue in) { b.add(CO_INTV); b.add(in.low); b.add(in.high); ck.append('V').append(in.low).append(':').append(in.high).append(';'); return; }
    if (v instanceof TupleValue tv) {
      int n = tv.elems.length;
      if (n == 0) { b.add(CO_EMPTY_SEQ); ck.append("EQ;"); return; }
      if (n > 0x07FFFFFF) throw refuse("constant sequence too large", where);
      for (int i = 0; i < n; i++) encodeValue(tv.elems[i], where, b, ck);
      b.add(CO_MK_SEQ | (n << 5));
      ck.append("]Q").append(n).append(';');
      return;
    }
    if (v instanceof RecordValue rv) {
      int n = rv.names.length;
      if (n > 0x07FFFFFF) throw refuse("constant record too large", where);
      String[] fks = new String[n];
      for (int i = 0; i < n; i++) {
        StringBuilder fk = new StringBuilder();
        encodeStr(rv.names[i], b, fk);
        fks[i] = fk.toString();
      }
      List<String> pairs = new ArrayList<>(n);
      for (int i = 0; i < n; i++) {
        StringBuilder vk = new StringBuilder();
        encodeValue(rv.values[i], where, b, vk);
        pairs.add(fks[i] + "=" + vk);
      }
      Collections.sort(pairs);
      b.add(CO_MK_REC | (n << 5));
      for (String p : pairs) ck.append(p);
      ck.append("]R").append(n).append(';');
      return;
    }
    if (v instanceof SetEnumValue se) {
      se.normalize();
      int n = se.elems.size();
      if (n == 0) { b.add(CO_EMPTY_SET); ck.append("ES;"); return; }
      if (n > 0x07FFFFFF) throw refuse("constant set too large", where);
      List<String> eks = new ArrayList<>(n);
      for (int i = 0; i < n; i++) {
        StringBuilder ek = new StringBuilder();
        encodeValue(se.elems.elementAt(i), where, b, ek);
        eks.add(ek.toString());
      }
      Collections.sort(eks);
      b.add(CO_MK_SET | (n << 5));
      for (String ek : eks) ck.append(ek);
      ck.append("]S").append(n).append(';');
      return;
    }
    if (v instanceof FcnRcdValue fv) {
      fv.normalize();
      int n = fv.values.length;
      if (n > 0x07FFFFFF) throw refuse("constant function too large", where);
      String[] dks = new String[n];
      if (fv.intv != null) {
        long lo = fv.intv.low;
        for (int i = 0; i < n; i++) {
          StringBuilder dk = new StringBuilder();
          encodeInt(lo + i, b, dk);
          dks[i] = dk.toString();
        }
      } else {
        for (int i = 0; i < n; i++) {
          StringBuilder dk = new StringBuilder();
          encodeValue(fv.domain[i], where, b, dk);
          dks[i] = dk.toString();
        }
      }
      List<String> pairs = new ArrayList<>(n);
      for (int i = 0; i < n; i++) {
        StringBuilder vk = new StringBuilder();
        encodeValue(fv.values[i], where, b, vk);
        pairs.add(dks[i] + "->" + vk);
      }
      Collections.sort(pairs);
      b.add(CO_MK_FCN | (n << 5));
      for (String p : pairs) ck.append(p);
      ck.append("]F").append(n).append(';');
      return;
    }
    if (v instanceof UserValue uv) {
      if (uv.userObj instanceof tlc2.module.AnySet) { anyUsed = true; b.add(CO_USER_ANY); ck.append("UA;"); return; }
      if (uv.userObj instanceof tlc2.module.Naturals) { b.add(CO_USER_NAT); ck.append("UN;"); return; }
      if (uv.userObj instanceof tlc2.module.Integers) { b.add(CO_USER_INT); ck.append("UI;"); return; }
      if (uv.userObj instanceof tlc2.module.Strings) { b.add(CO_USER_STR); ck.append("US;"); return; }
      if (uv.userObj instanceof tlc2.module.Sequences) {
        encodeValue((tlc2.value.impl.Value) rf(uv.userObj, "range"), where, b, ck);
        b.add(CO_SET_SEQS);
        ck.append("]SQ;");
        return;
      }
    }
    if (v instanceof FcnLambdaValue flv) {
      tlc2.value.impl.Value fr = flv.fcnRcd != null ? flv.fcnRcd : (tlc2.value.impl.Value) flv.toFcnRcd();
      if (fr != null) { encodeValue(fr, where, b, ck); return; }
    }
    if (!isFinVal(v)) {
      if (v instanceof SubsetValue sv) { encodeValue(sv.set, where, b, ck); b.add(CO_SET_SUBSET); ck.append("]SB;"); return; }
      if (v instanceof SetCupValue sc) { encodeValue(sc.set1, where, b, ck); encodeValue(sc.set2, where, b, ck); b.add(CO_SET_UNION); ck.append("]SU;"); return; }
      if (v instanceof SetCapValue sc) { encodeValue(sc.set1, where, b, ck); encodeValue(sc.set2, where, b, ck); b.add(CO_SET_INTER); ck.append("]SI;"); return; }
      if (v instanceof SetDiffValue sd) { encodeValue(sd.set1, where, b, ck); encodeValue(sd.set2, where, b, ck); b.add(CO_SET_DIFF); ck.append("]SD;"); return; }
      if (v instanceof SetOfFcnsValue sf) { encodeValue(sf.domain, where, b, ck); encodeValue(sf.range, where, b, ck); b.add(CO_SET_FCNS); ck.append("]SF;"); return; }
      if (v instanceof SetOfTuplesValue st) {
        int n = st.sets.length;
        if (n > 0x07FFFFFF) throw refuse("constant product too large", where);
        for (int i = 0; i < n; i++) encodeValue(st.sets[i], where, b, ck);
        b.add(CO_SET_PROD | (n << 5));
        ck.append("]SP").append(n).append(';');
        return;
      }
      if (v instanceof SetOfRcdsValue sr) {
        int n = sr.names.length;
        if (n > 0x07FFFFFF) throw refuse("constant record set too large", where);
        String[] fks = new String[n];
        for (int i = 0; i < n; i++) {
          StringBuilder fk = new StringBuilder();
          encodeStr(sr.names[i], b, fk);
          fks[i] = fk.toString();
        }
        List<String> pairs = new ArrayList<>(n);
        for (int i = 0; i < n; i++) {
          StringBuilder vk = new StringBuilder();
          encodeValue(sr.values[i], where, b, vk);
          pairs.add(fks[i] + "=" + vk);
        }
        Collections.sort(pairs);
        b.add(CO_SET_RCDS | (n << 5));
        for (String p : pairs) ck.append(p);
        ck.append("]SR").append(n).append(';');
        return;
      }
    }
    if (v instanceof Enumerable) { encodeValue((tlc2.value.impl.Value) v.toSetEnum(), where, b, ck); return; }
    throw refuse("constant value of kind " + v.getClass().getSimpleName(), where);
  }

  private static void emitProgWord(StringBuilder sb, int w, int idx) {
    if (idx > 0) sb.append((idx & 15) == 0 ? ",\n  " : ", ");
    sb.append(Integer.toUnsignedString(w)).append('u');
  }

  void emitConstProg(Map<String, Integer> ax, StringBuilder declOut, StringBuilder initOut) {
    if (cprog.len == 0) return;
    int[] s2a = new int[cprogStrSyms.size()];
    for (int i = 0; i < s2a.length; i++) s2a[i] = ax.get(cprogStrSyms.get(i));
    int[] m2a = new int[cprogMvSyms.size()];
    for (int i = 0; i < m2a.length; i++) m2a[i] = ax.get(cprogMvSyms.get(i));
    declOut.append("static const uint32_t tl_cprog[] = {\n  ");
    for (int i = 0; i < cprog.len; ) {
      int w = cprog.data[i];
      int op = w & 0x1F;
      if (op == CO_INT64 || op == CO_INTV) {
        emitProgWord(declOut, w, i);
        emitProgWord(declOut, cprog.data[i + 1], i + 1);
        emitProgWord(declOut, cprog.data[i + 2], i + 2);
        i += 3;
        continue;
      }
      if (op == CO_STR_TMP) w = CO_ATOM | (s2a[w >>> 5] << 5);
      else if (op == CO_MV_TMP) w = CO_ATOM | (m2a[w >>> 5] << 5);
      emitProgWord(declOut, w, i);
      i++;
    }
    declOut.append("\n};\n");
    if (cvalCount <= 1024) {
      initOut.append("  { V _cvals[").append(cvalCount).append("]; tl_const_eval(tl_cprog, ").append(cprog.len).append("u, AT, NATOMS, _cvals, ").append(cvalCount).append("u);\n");
      for (int i = 0; i < cvalCount; i++) initOut.append("    ").append(cvalNames.get(i)).append(" = _cvals[").append(i).append("];\n");
      initOut.append("  }\n");
    } else {
      initOut.append("  { V *_cvals = malloc(").append(cvalCount).append("u * sizeof(V)); if (!_cvals) tl_fail(75, \"out of memory\"); tl_const_eval(tl_cprog, ").append(cprog.len).append("u, AT, NATOMS, _cvals, ").append(cvalCount).append("u);\n");
      for (int i = 0; i < cvalCount; i++) initOut.append("    ").append(cvalNames.get(i)).append(" = _cvals[").append(i).append("];\n");
      initOut.append("    free(_cvals); }\n");
    }
  }

  String value(tlc2.value.impl.Value v, SemanticNode where) {
    if (v instanceof BoolValue bv) return bv.val ? "VTRUE" : "VFALSE";
    if (v instanceof IntValue iv) return "v_int(" + iv.val + ")";
    if (v instanceof StringValue sv) return str(sv.getVal());
    if (v instanceof ModelValue mv) return mvVar(mv.val.toString());
    if (v instanceof IntervalValue in) return "v_interval(" + in.low + ", " + in.high + ")";
    if (v instanceof TupleValue tv) return tv.elems.length == 0 ? "VEMPTY_SEQ" : valArr(tv.elems.length, i -> value(tv.elems[i], where), "mk_seq");
    if (v instanceof RecordValue rv) return valMap(rv.names.length, i -> str(rv.names[i]), i -> value(rv.values[i], where), "mk_rec_kv");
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

  record EvalRes(tlc2.value.impl.Value val, Throwable err, String printed) {}

  static void captureTlcOut(StringBuilder sb, Runnable r) {
    PrintStream prev = util.ToolIO.out;
    util.ToolIO.out = new PrintStream(OutputStream.nullOutputStream()) {
      public void println(String s) {
        if (StackWalker.getInstance().walk(f -> f.skip(1).findFirst().map(fr -> fr.getClassName().equals("tlc2.module.TLC")).orElse(false)))
          sb.append(s).append('\n');
      }
    };
    try { r.run(); } finally { util.ToolIO.out = prev; }
  }

  static String captureTlcOut(Runnable r) {
    StringBuilder sb = new StringBuilder();
    captureTlcOut(sb, r);
    return sb.toString();
  }

  static void emitPrintC(StringBuilder out, String s) {
    for (int off = 0; off < s.length(); off += MAX_CONST_STR)
      out.append("  fputs(").append(cq(s.substring(off, Math.min(s.length(), off + MAX_CONST_STR)))).append(", stdout);\n");
  }

  EvalRes evalConstCap(SemanticNode n) {
    tlc2.value.impl.Value[] val = { null };
    Throwable[] err = { null };
    String printed = captureTlcOut(() -> {
      try {
        Object o = tool.eval(n, Context.Empty, TLCState.Empty);
        if (o instanceof tlc2.value.impl.Value v) val[0] = v;
      } catch (RuntimeException | StackOverflowError ex) {
        err[0] = ex;
      }
    });
    return new EvalRes(val[0], err[0], printed);
  }

  String deferredFail(String printed, boolean isBool) {
    return "({ " + (printed != null && !printed.isEmpty() ? "fputs(" + cq(printed) + ", stdout); " : "")
        + "tl_fail(75, \"eval\"); " + (isBool ? "0; })" : "VNONE; })");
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
    if (defOp.getInRecursive() || rfsBody(defOp) != null) return false;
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
      if (r.err != null) return deferredFail(isTstr ? null : prePr + r.printed, isBool);
      if (r.val == null || !smallVal(r.val, new int[]{MAX_CONST_NODES}, true)) return null;
      prePr.append(r.printed);
    }
    EvalRes rn = evalConstCap(n);
    if (rn.err != null) return deferredFail(isTstr ? null : rn.printed, isBool);
    if (isTstr) return rn.val instanceof StringValue sv && sv.getVal().length() <= MAX_CONST_STR ? str(sv.getVal()) : null;
    if (rn.printed.length() > MAX_CONST_STR || (isPr && rn.val == null)) return null;
    String res = !isPr ? (isBool ? "1" : "VTRUE")
        : isBool && rn.val instanceof BoolValue bv ? (bv.val ? "1" : "0")
        : emitConstVal(rn.val, n, false);
    if (res == null) return null;
    if (isPr && isBool && !(rn.val instanceof BoolValue)) res = "truth(" + res + ")";
    return "({ fputs(" + cq(rn.printed) + ", stdout); " + res + "; })";
  }

  String narrowConst(OpApplNode n, Ctx x, boolean isBool) {
    if (inWork) return null;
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
    if (hasFcnCtor(n, new HashSet<>(), 0)) return null;
    if (!isClosedConst(n, x) || !pure(n, new HashSet<>(), SIDE_EFFECTS)) return null;
    boolean any = mentionsAny(n);
    if (!any) {
      Object m = constProbeMemo.get(n);
      if (m == PROBE_OK) return null;
      if (m instanceof Throwable) return deferredFail(null, isBool);
    }
    if (!probeSafe(n)) { if (!any) constProbeMemo.put(n, PROBE_OK); return null; }
    EvalRes r = evalConstCap(n);
    if (r.err != null) { if (!any) constProbeMemo.put(n, r.err); return deferredFail(null, isBool); }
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

  String emitConstSlot(tlc2.value.impl.Value v, SemanticNode where) {
    IntBuf tmp = new IntBuf();
    StringBuilder ck = new StringBuilder();
    try {
      if (v instanceof BoolValue bv) return bv.val ? "VTRUE" : "VFALSE";
      if (v instanceof IntValue iv && iv.val >= -67108864 && iv.val <= 67108863) return "v_int(" + iv.val + ")";
      if (v instanceof StringValue sv) return str(sv.getVal());
      if (v instanceof ModelValue mv) return mvVar(mv.val.toString());
      if (v instanceof TupleValue tv && tv.elems.length == 0) return "VEMPTY_SEQ";
      if (v instanceof SetEnumValue se) {
        se.normalize();
        if (se.elems.size() == 0) return "VEMPTY_SET";
      }
      encodeValue(v, where, tmp, ck);
    } catch (Refuse r) {
      throw r;
    } catch (RuntimeException | StackOverflowError ex) {
      return deferredFail(null, false);
    }
    String key = ck.toString();
    String prev = cvalDedup.get(key);
    if (prev != null) return prev;
    int slot = cvalCount++;
    if (slot > 0x07FFFFFF) throw refuse("too many constants", where);
    String kn = canonId(usedConstSyms, "K_", key);
    cvalDedup.put(key, kn);
    cvalNames.add(kn);
    cprog.addAll(tmp);
    cprog.add(CO_STORE | (slot << 5));
    return kn;
  }

  String klConst(tlc2.value.impl.Value v, SemanticNode where) {
    return emitConstSlot(v, where);
  }

  String constOf(SymbolNode s, SemanticNode where) {
    String c = constVals.get(s);
    if (c != null) return c;
    if (!pureSym(tool, s, new HashSet<>(), NON_CONST)) throw refuse("non-constant override " + s.getName(), where);
    Object o = tool.lookup(s, Context.Empty, false);
    if (o instanceof OpDefNode od && od.getArity() == 0) {
      if (!constDef(od)) throw refuse("non-constant override " + s.getName(), where);
      return cdef(od) + "()";
    }
    if (!(o instanceof tlc2.value.impl.Value v)) throw refuse("constant " + s.getName() + " has no value", where);
    String expr = emitConstSlot(v, where);
    if (!expr.startsWith("({ ")) constVals.put(s, expr);
    return expr;
  }

  static String trimNl(String s) { return s.endsWith("\n") ? s.substring(0, s.length() - 1) : s; }

  static String cq(String m) { return "\"" + m.replace("\\", "\\\\").replace("\"", "\\\"").replace("\n", "\\n").replace("\r", "\\r") + "\""; }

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

  boolean isCfgValued(OpDefNode d) { return isCfgValued(d, new HashSet<>()); }

  boolean isCfgValued(OpDefNode d, Set<OpDefNode> seen) {
    if (d == null || !seen.add(d)) return false;
    Set<String> cv = cfgValued();
    if (findSource(d, cur -> cv.contains(cur.getName().toString())
        || cur.getOriginallyDefinedInModuleNode() != null && cv.contains(cur.getOriginallyDefinedInModuleNode().getName() + "!" + cur.getName()) ? Boolean.TRUE : null) != null) return true;
    String ov = cfgOverrideName(tool, d);
    if (ov != null && cv.contains(ov)) return true;
    OpDefNode ovd = cfgOverrideOp(d);
    return ovd != null && isCfgValued(ovd, seen);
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
    if (n instanceof OpArgNode oa) return stateFreeOpSym(oa.getOp(), seen);
    if (n instanceof AtNode) return false;
    if (!(n instanceof OpApplNode a)) return true;
    SymbolNode op = a.getOperator();
    if (op instanceof FormalParamNode && a.getArgs().length > 0) return false;
    if (op instanceof ThmOrAssumpDefNode td) {
      ExprNode tb = thmBody(td);
      if (tb != null && !stateFree(tb, seen)) return false;
    }
    if (op instanceof OpDeclNode d) {
      if (d.getKind() != ConstantDeclKind) return false;
      Object o = tool.lookup(d, Context.Empty, false);
      OpDefNode dd = o instanceof OpDefNode od ? od : cfgOverrideOp(d);
      if (dd != null && dd.getBody() != null && seen.add(dd) && !stateFree(dd.getBody(), seen)) return false;
    }
    if (op instanceof OpDefNode d) {
      int oc = BuiltInOPs.getOpCode(d.getName());
      if (oc == OPCODE_prime || oc == OPCODE_enabled || oc == OPCODE_unchanged || oc == OPCODE_sa || oc == OPCODE_aa) return false;
      if (oc == 0 && d.getKind() == UserDefinedOpKind && !isStd(d)) {
        Object o = tool.lookup(d, Context.Empty, false);
        OpDefNode dd = o instanceof OpDefNode od ? od : cfgOverrideOp(d);
        if (dd == null) dd = d;
        if (dd.getBody() != null && seen.add(dd) && !stateFree(dd.getBody(), seen)) return false;
      }
    }
    for (ExprOrOpArgNode g : a.getArgs()) if (g != null && !(g instanceof OpArgNode) && !stateFree(g, seen)) return false;
    for (ExprOrOpArgNode g : a.getArgs()) if (g instanceof OpArgNode oa && !stateFreeOpSym(oa.getOp(), seen)) return false;
    ExprNode[] bs = a.getBdedQuantBounds();
    if (bs != null) for (ExprNode b : bs) if (!stateFree(b, seen)) return false;
    return true;
  }

  boolean stateFreeOpSym(SymbolNode os, Set<OpDefNode> seen) {
    if (os instanceof FormalParamNode) return false;
    if (os instanceof OpDeclNode cd) {
      if (cd.getKind() != ConstantDeclKind) return false;
      Object o = tool.lookup(cd, Context.Empty, false);
      OpDefNode dd = o instanceof OpDefNode od ? od : cfgOverrideOp(cd);
      return dd == null || dd.getBody() == null || !seen.add(dd) || stateFree(dd.getBody(), seen);
    }
    if (os instanceof OpDefNode od) {
      int oc = BuiltInOPs.getOpCode(od.getName());
      if (oc == OPCODE_prime || oc == OPCODE_enabled || oc == OPCODE_unchanged || oc == OPCODE_sa || oc == OPCODE_aa) return false;
      if (oc == 0 && od.getKind() == UserDefinedOpKind && !isStd(od)) {
        Object o = tool.lookup(od, Context.Empty, false);
        OpDefNode dd = o instanceof OpDefNode ood ? ood : cfgOverrideOp(od);
        if (dd == null) dd = od;
        return dd.getBody() == null || !seen.add(dd) || stateFree(dd.getBody(), seen);
      }
    }
    return true;
  }

  abstract boolean hasFcnCtor(SemanticNode n, Set<OpDefNode> seen, int depth);

  final Map<OpDefNode, Boolean> constDefs = new HashMap<>();

  boolean constDef(OpDefNode d) {
    return constDefs.computeIfAbsent(d, k -> levelOf(k) == 0 && (k.getBody() == null || stateFree(k.getBody(), new HashSet<>())));
  }

  String cdef(OpDefNode d) {
    checkCancel();
    String c = cdefs.get(d);
    if (c != null) return c;
    String key = "cd:" + defKey(d);
    c = canonUniqueId(usedUnitNames, "cd_" + safeShort(d.getName().toString()) + "_", key);
    if (System.getenv("TLAC_DEBUG") != null) System.err.println("cdef " + d.getName() + " " + d.getLocation());
    cdefs.put(d, c);
    int svFresh = fresh;
    fresh = 0;
    String body;
    try {
      Ctx x = new Ctx(new Env(null), false, false, null, new ArrayList<>());
      body = ev(d.getBody(), x);
    } finally {
      fresh = svFresh;
    }
    String sig = "V " + c + "(void)";
    String bkt = "cd:" + defBucketKey(d);
    String def = sig + " {\n  static V _m = VNONE;\n  V *s0 = NULL, *s1 = NULL; (void)s0; (void)s1;\n  V m = __atomic_load_n(&_m, __ATOMIC_ACQUIRE);\n  if (m == VNONE) { TL_ENTER(" + site("constant " + d.getName()) + "); V _r = " + body + "; TL_LEAVE(); if (VHASLAZY(_r)) return _r; m = tl_persist(_r); __atomic_store_n(&_m, m, __ATOMIC_RELEASE); }\n  return m;\n}\n";
    addUnit(new CodeUnit(c, bkt, UnitKind.OP, sig, def));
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
  record LevelSubst(ExprOrOpArgNode expr, Map<SymbolNode, LevelSubst> subst, Set<OpDefNode> lets, int minLv) {
    LevelSubst(ExprOrOpArgNode expr, Map<SymbolNode, LevelSubst> subst, Set<OpDefNode> lets) { this(expr, subst, lets, 0); }
  }
  static final LevelSubst LV_STATE = new LevelSubst(null, null, null, 1);
  static final LevelSubst LV_ACTION = new LevelSubst(null, null, null, 2);

  int bindMinLevel(Bind b) { return 0; }
  final Map<OpDefNode, Integer> opLevelMemo = new HashMap<>();
  final Map<OpDefNode, Integer> opLevelMemoPrime = new HashMap<>();
  Set<OpDefNode> modOpDefs;

  boolean isModuleLevelOp(OpDefNode d) {
    if (modOpDefs == null) {
      modOpDefs = Collections.newSetFromMap(new IdentityHashMap<>());
      for (ModuleNode m : tool.getSpecProcessor().getModuleTbl().getModuleNodes())
        for (OpDefNode od : m.getOpDefs()) modOpDefs.add(od);
    }
    return modOpDefs.contains(d);
  }

  private static boolean hasDeclSubst(Map<SymbolNode, LevelSubst> m) {
    if (m == null) return false;
    for (SymbolNode k : m.keySet()) if (k instanceof OpDeclNode) return true;
    return false;
  }

  static ExprNode thmBody(ThmOrAssumpDefNode td) {
    LevelNode b = td.getBody();
    if (b instanceof ExprNode e) return e;
    if (b instanceof TheoremNode tn && tn.getTheorem() instanceof ExprNode e) return e;
    if (b instanceof AssumeNode an && an.getAssume() instanceof ExprNode e) return e;
    return null;
  }

  static int sanyLevel(SemanticNode n) {
    if (!(n instanceof LevelNode l)) return 0;
    try {
      return l.getLevel();
    } catch (RuntimeException e) {
      return 0;
    }
  }

  private OpDefNode resolveLevelOp(OpDefNode d, Set<OpDefNode> lets) {
    if (lets != null && lets.contains(d)) return d;
    Object lo = tool.lookup(d, Context.Empty, false);
    if (lo instanceof OpDefNode od) return od;
    OpDefNode ov = cfgOverrideOp(d);
    return ov != null ? ov : d;
  }

  private static final class LocalLevelKey {
    final OpDefNode dd;
    final Map<SymbolNode, LevelSubst> subst;
    final Set<OpDefNode> lets;
    final boolean inPrime;
    final int hash;
    LocalLevelKey(OpDefNode dd, Map<SymbolNode, LevelSubst> subst, Set<OpDefNode> lets, boolean inPrime) {
      this.dd = dd; this.subst = subst; this.lets = lets; this.inPrime = inPrime;
      int h = System.identityHashCode(dd) * 31 + System.identityHashCode(subst);
      h = h * 31 + System.identityHashCode(lets);
      this.hash = h * 31 + (inPrime ? 1 : 0);
    }
    @Override public int hashCode() { return hash; }
    @Override public boolean equals(Object o) {
      return o instanceof LocalLevelKey k && dd == k.dd && subst == k.subst && lets == k.lets && inPrime == k.inPrime;
    }
  }

  private int calcOpDefLevel(OpDefNode d, Map<SymbolNode, LevelSubst> subst, Set<OpDefNode> lets,
      boolean inPrime, Set<OpDefNode> active, Set<OpDefNode> cycles, Map<LocalLevelKey, Integer> localMemo) {
    if (d == null) return 0;
    OpDefNode dd = resolveLevelOp(d, lets);
    if (isStd(dd)) return sanyLevel(dd);
    Map<SymbolNode, LevelSubst> dSubst = dd == d ? subst : null;
    Set<OpDefNode> dLets = dd == d ? lets : null;
    if (dSubst != null && isModuleLevelOp(dd) && !hasDeclSubst(dSubst)) dSubst = null;
    boolean canMemo = dSubst == null && (dLets == null || !dLets.contains(dd));
    Map<OpDefNode, Integer> memo = inPrime ? opLevelMemoPrime : opLevelMemo;
    LocalLevelKey lkey = null;
    if (canMemo) {
      Integer m = memo.get(dd);
      if (m != null) return m;
    } else if (localMemo != null) {
      lkey = new LocalLevelKey(dd, dSubst, dLets, inPrime);
      Integer m = localMemo.get(lkey);
      if (m != null) return m;
    }
    int lv = sanyLevel(dd);
    if (dd.getKind() == UserDefinedOpKind && dd.getBody() != null) {
      if (!active.add(dd)) {
        cycles.add(dd);
        return lv;
      }
      try {
        lv = Math.max(lv, calcLevel(dd.getBody(), dSubst, dLets, inPrime, active, cycles, localMemo));
      } finally {
        active.remove(dd);
      }
      cycles.remove(dd);
      if (cycles.isEmpty()) {
        if (canMemo) memo.put(dd, lv);
        else if (lkey != null) localMemo.put(lkey, lv);
      }
    } else if (dd.getKind() == UserDefinedOpKind) {
      OpDefNode src = dd.getSource();
      if (src != null && src != dd) {
        if (!active.add(dd)) {
          cycles.add(dd);
          return lv;
        }
        try {
          lv = Math.max(lv, calcOpDefLevel(src, dSubst, dLets, inPrime, active, cycles, localMemo));
        } finally {
          active.remove(dd);
        }
        cycles.remove(dd);
        if (cycles.isEmpty()) {
          if (canMemo) memo.put(dd, lv);
          else if (lkey != null) localMemo.put(lkey, lv);
        }
      } else if (cycles.isEmpty()) {
        if (canMemo) memo.put(dd, lv);
        else if (lkey != null) localMemo.put(lkey, lv);
      }
    }
    return lv;
  }

  private int calcOpSymLevel(SymbolNode op, Map<SymbolNode, LevelSubst> subst, Set<OpDefNode> lets,
      boolean inPrime, Set<OpDefNode> active, Set<OpDefNode> cycles, Map<LocalLevelKey, Integer> localMemo) {
    if (op == null) return 0;
    if (subst != null && subst.containsKey(op)) {
      LevelSubst sb = subst.get(op);
      if (sb.expr() == null) return sb.minLv();
      if (op instanceof OpDefNode od) {
        if (!active.add(od)) return sanyLevel(od);
        try { return calcLevel(sb.expr(), sb.subst(), sb.lets(), inPrime, active, cycles, localMemo); }
        finally { active.remove(od); }
      }
      return calcLevel(sb.expr(), sb.subst(), sb.lets(), inPrime, active, cycles, localMemo);
    }
    if (op instanceof OpDeclNode d) {
      if (d.getKind() == VariableDeclKind) return 1;
      if (d.getKind() == ConstantDeclKind) {
        Object lo = tool.lookup(d, Context.Empty, false);
        if (lo instanceof OpDefNode od) return calcOpDefLevel(od, null, null, inPrime, active, cycles, localMemo);
        OpDefNode ov = cfgOverrideOp(d);
        if (ov != null) return calcOpDefLevel(ov, null, null, inPrime, active, cycles, localMemo);
      }
      return 0;
    }
    if (op instanceof FormalParamNode) return inPrime ? 1 : 0;
    if (op instanceof ThmOrAssumpDefNode td) {
      ExprNode tb = thmBody(td);
      return tb != null ? calcLevel(tb, subst, lets, inPrime, active, cycles, localMemo) : sanyLevel(td);
    }
    if (op instanceof OpDefNode d) {
      int oc = BuiltInOPs.getOpCode(d.getName());
      if (oc == 0 && d.getKind() == UserDefinedOpKind && !isStd(d))
        return calcOpDefLevel(d, subst, lets, inPrime, active, cycles, localMemo);
      return sanyLevel(d);
    }
    return 0;
  }

  private int calcLevel(SemanticNode n, Map<SymbolNode, LevelSubst> subst, Set<OpDefNode> lets,
      boolean inPrime, Set<OpDefNode> active, Set<OpDefNode> cycles, Map<LocalLevelKey, Integer> localMemo) {
    if (n == null) return 0;
    checkCancel();
    int sany = sanyLevel(n);
    if (n instanceof LabelNode l)
      return Math.max(sany, calcLevel(l.getBody(), subst, lets, inPrime, active, cycles, localMemo));
    if (n instanceof SubstInNode s) {
      Map<SymbolNode, LevelSubst> ns = subst == null ? new HashMap<>() : new HashMap<>(subst);
      for (Subst u : s.getSubsts()) ns.put(u.getOp(), new LevelSubst(u.getExpr(), subst, lets));
      return Math.max(sany, calcLevel(s.getBody(), ns, lets, inPrime, active, cycles, localMemo));
    }
    if (n instanceof LetInNode l) {
      Set<OpDefNode> nl = lets == null ? new HashSet<>() : new HashSet<>(lets);
      for (OpDefNode d : l.getLets()) nl.add(d);
      return Math.max(sany, calcLevel(l.getBody(), subst, nl, inPrime, active, cycles, localMemo));
    }
    if (n instanceof OpArgNode oa)
      return Math.max(sany, calcOpSymLevel(oa.getOp(), subst, lets, inPrime, active, cycles, localMemo));
    if (!(n instanceof OpApplNode a)) return sany;

    int lv = sany;
    ExprNode[] bs = a.getBdedQuantBounds();
    if (bs != null) for (ExprNode b : bs)
      if (b != null) lv = Math.max(lv, calcLevel(b, subst, lets, inPrime, active, cycles, localMemo));
    SymbolNode op = a.getOperator();
    ExprOrOpArgNode[] g = a.getArgs();

    if (subst != null && subst.containsKey(op)) {
      LevelSubst sb = subst.get(op);
      if (sb.expr() == null) {
        lv = Math.max(lv, sb.minLv());
      } else if (op instanceof OpDefNode od) {
        if (active.add(od)) {
          try { lv = Math.max(lv, calcLevel(sb.expr(), sb.subst(), sb.lets(), inPrime, active, cycles, localMemo)); }
          finally { active.remove(od); }
        }
      } else {
        lv = Math.max(lv, calcLevel(sb.expr(), sb.subst(), sb.lets(), inPrime, active, cycles, localMemo));
      }
      for (ExprOrOpArgNode arg : g) if (arg != null) lv = Math.max(lv, calcLevel(arg, subst, lets, inPrime, active, cycles, localMemo));
      return lv;
    }

    if (op instanceof OpDeclNode d) {
      if (d.getKind() == VariableDeclKind) lv = Math.max(lv, 1);
      else if (d.getKind() == ConstantDeclKind) {
        Object lo = tool.lookup(d, Context.Empty, false);
        if (lo instanceof OpDefNode od) lv = Math.max(lv, calcOpDefLevel(od, null, null, inPrime, active, cycles, localMemo));
        else {
          OpDefNode ov = cfgOverrideOp(d);
          if (ov != null) lv = Math.max(lv, calcOpDefLevel(ov, null, null, inPrime, active, cycles, localMemo));
        }
      }
      for (ExprOrOpArgNode arg : g) if (arg != null) lv = Math.max(lv, calcLevel(arg, subst, lets, inPrime, active, cycles, localMemo));
      return lv;
    }

    if (op instanceof FormalParamNode) {
      if (inPrime) lv = Math.max(lv, 1);
      for (ExprOrOpArgNode arg : g) if (arg != null) lv = Math.max(lv, calcLevel(arg, subst, lets, inPrime, active, cycles, localMemo));
      return lv;
    }

    if (op instanceof ThmOrAssumpDefNode td) {
      ExprNode tb = thmBody(td);
      if (tb != null) lv = Math.max(lv, calcLevel(tb, subst, lets, inPrime, active, cycles, localMemo));
      for (ExprOrOpArgNode arg : g) if (arg != null) lv = Math.max(lv, calcLevel(arg, subst, lets, inPrime, active, cycles, localMemo));
      return lv;
    }

    if (op instanceof OpDefNode d) {
      int oc = BuiltInOPs.getOpCode(d.getName());
      if (oc == OPCODE_prime || oc == OPCODE_unchanged) {
        int inner = g.length > 0 && g[0] != null ? calcLevel(g[0], subst, lets, true, active, cycles, localMemo) : 0;
        int prLv = inner >= 3 ? 3 : inner >= 1 ? 2 : inner;
        return Math.max(lv, prLv);
      }
      if (oc == OPCODE_enabled) {
        int inner = g.length > 0 && g[0] != null ? calcLevel(g[0], subst, lets, false, active, cycles, localMemo) : 0;
        int enLv = inner >= 3 ? 3 : Math.min(1, inner);
        return Math.max(lv, enLv);
      }
      if (oc == OPCODE_sa || oc == OPCODE_aa) {
        int aLv = g.length > 0 && g[0] != null ? calcLevel(g[0], subst, lets, inPrime, active, cycles, localMemo) : 0;
        int vLv = g.length > 1 && g[1] != null ? calcLevel(g[1], subst, lets, true, active, cycles, localMemo) : 0;
        if (vLv == 1) vLv = 2;
        return Math.max(lv, Math.max(aLv, vLv));
      }
      for (ExprOrOpArgNode arg : g) if (arg != null) lv = Math.max(lv, calcLevel(arg, subst, lets, inPrime, active, cycles, localMemo));
      if (oc == 0 && d.getKind() == UserDefinedOpKind && !isStd(d))
        lv = Math.max(lv, calcOpDefLevel(d, subst, lets, inPrime, active, cycles, localMemo));
      return lv;
    }

    for (ExprOrOpArgNode arg : g) if (arg != null) lv = Math.max(lv, calcLevel(arg, subst, lets, inPrime, active, cycles, localMemo));
    return lv;
  }

  int levelOf(OpDefNode d) { return d == null ? 0 : calcOpDefLevel(d, null, null, false, new HashSet<>(), new HashSet<>(), new HashMap<>()); }
  int levelOfNode(SemanticNode e) { return e == null ? 0 : calcLevel(e, null, null, false, new HashSet<>(), new HashSet<>(), new HashMap<>()); }

  private static final class EnvPair {
    final Env env, subst;
    final int hash;
    EnvPair(Env env, Env subst) {
      this.env = env; this.subst = subst;
      this.hash = System.identityHashCode(env) * 31 + System.identityHashCode(subst);
    }
    @Override public int hashCode() { return hash; }
    @Override public boolean equals(Object o) { return o instanceof EnvPair p && env == p.env && subst == p.subst; }
  }

  private Map<SymbolNode, LevelSubst> ctxLevelSubst(Env env, Env subst, int depth, boolean[] truncated,
      Map<EnvPair, Map<SymbolNode, LevelSubst>> envMemo) {
    if (depth > 32) { truncated[0] = true; return null; }
    if (env == null && subst == null) return null;
    EnvPair ep = new EnvPair(env, subst);
    if (envMemo.containsKey(ep)) return envMemo.get(ep);
    Map<SymbolNode, LevelSubst> m = null;
    for (Env e = env; e != null; e = e.up) {
      for (Map.Entry<SymbolNode, Bind> me : e.m.entrySet()) {
        SymbolNode k = me.getKey();
        if (m != null && m.containsKey(k)) continue;
        Bind b = me.getValue();
        LevelSubst ls = null;
        if (b instanceof BExpr be) ls = new LevelSubst(be.e(), ctxLevelSubst(be.env(), be.subst(), depth + 1, truncated, envMemo), null);
        else if (b instanceof BLet bl) {
          if (bl.env() == null || (bl.th() != null && bl.s1())) ls = LV_ACTION;
          else if (bl.def().getBody() != null)
            ls = new LevelSubst(bl.def().getBody(), ctxLevelSubst(bl.env().up, bl.subst(), depth + 1, truncated, envMemo), null);
        } else if (b instanceof BLetFn lf && lf.def().getBody() != null)
          ls = new LevelSubst(lf.def().getBody(), ctxLevelSubst(lf.env() != null ? lf.env().up : null, lf.subst(), depth + 1, truncated, envMemo), null);
        else if (b instanceof BOpArg oa) ls = new LevelSubst(oa.arg(), ctxLevelSubst(oa.env(), oa.subst(), depth + 1, truncated, envMemo), null);
        else if (b instanceof BThunk th) { if (th.actLv()) ls = LV_ACTION; }
        else if (b instanceof BLzt lz) { if (lz.actLv()) ls = LV_ACTION; }
        else {
          int ml = bindMinLevel(b);
          if (ml >= 2) ls = LV_ACTION;
          else if (ml == 1) ls = LV_STATE;
        }
        if (ls != null) { if (m == null) m = new HashMap<>(); m.put(k, ls); }
      }
    }
    for (Env e = subst; e != null; e = e.up) {
      for (Map.Entry<SymbolNode, Bind> me : e.m.entrySet()) {
        SymbolNode k = me.getKey();
        if (m != null && m.containsKey(k)) continue;
        Bind b = me.getValue();
        LevelSubst ls = null;
        if (b instanceof BSubst bs) ls = new LevelSubst(bs.e(), ctxLevelSubst(bs.env(), bs.subst(), depth + 1, truncated, envMemo), null);
        else if (b instanceof BSubstOp bso) ls = new LevelSubst(bso.arg(), ctxLevelSubst(bso.env(), bso.subst(), depth + 1, truncated, envMemo), null);
        else if (b instanceof BSubstOpDef bsd && bsd.def().getBody() != null)
          ls = new LevelSubst(bsd.def().getBody(), ctxLevelSubst(bsd.env(), bsd.subst(), depth + 1, truncated, envMemo), null);
        if (ls != null) { if (m == null) m = new HashMap<>(); m.put(k, ls); }
      }
    }
    envMemo.put(ep, m);
    return m;
  }

  int levelInCtx(SemanticNode e, Ctx x) {
    if (e == null) return 0;
    boolean[] truncated = {false};
    Map<SymbolNode, LevelSubst> s = x == null ? null : ctxLevelSubst(x.env, x.subst, 0, truncated, new HashMap<>());
    if (truncated[0]) return 2;
    return s == null ? levelOfNode(e) : calcLevel(e, s, null, false, new HashSet<>(), new HashSet<>(), new HashMap<>());
  }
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
