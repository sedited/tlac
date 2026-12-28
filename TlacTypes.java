import tla2sany.semantic.*;
import tlc2.tool.Action;
import tlc2.tool.BuiltInOPs;
import tlc2.tool.impl.FastTool;
import tlc2.util.Context;
import tlc2.value.impl.*;
import util.UniqueString;

import java.util.*;
import java.util.function.*;

abstract class TlacTypes extends TlacFront {
  TlacTypes(FastTool tool) throws Exception { super(tool); }
  abstract boolean isInt(SemanticNode n, Ctx x);
  abstract String iv(SemanticNode n, Ctx x);
  abstract BVal resolveBVal(ExprOrOpArgNode e, Env env, int depth);

  boolean hasAnyTyped() {
    if (vty == null && vlay == null && vpack == null) return false;
    for (int i = 0; i < vars.length; i++) if (typed(i) || agg(i) || (vpack != null && vpack[i] != null)) return true;
    return false;
  }

  Univ exactConstUniv(ExprNode b, Ctx x) {
    if (x.subst != null || boxedMode || !hasAnyTyped() || levelOfNode(b) != 0 || !stateFree(b, new HashSet<>()) || !pure(b, new HashSet<>())) return null;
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


  final class Univ {
    final int id;
    final String hid;
    final boolean ints;
    final long lo;
    final List<String> at;
    final int n;
    List<Univ> comps;
    List<tlc2.value.impl.Value> vals;
    List<String> elemCode;
    Univ(int id, String hid, boolean ints, long lo, int n, List<String> at) { this.id = id; this.hid = hid; this.ints = ints; this.lo = lo; this.n = n; this.at = at; }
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
    String key() { return k + ":" + lo + ":" + hi + ":" + (el == null ? "-" : el.hid) + ":" + (fixed == null ? "-" : fixed.hid); }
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
    final String hid;
    final List<Long> ints;
    final long lo;
    final boolean contig;
    final List<String> atoms;
    final int falseIdx, trueIdx;
    PackU(int id, String hid, List<Long> ints, long lo, boolean contig, List<String> atoms, int falseIdx, int trueIdx) {
      this.id = id;
      this.hid = hid;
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
  final Map<String, Univ> univByHid = new HashMap<>();
  final Map<String, String> usedUnivSyms = new HashMap<>();
  final List<PackU> packUs = new ArrayList<>();
  final Map<String, PackU> packUByKey = new HashMap<>();
  final Map<String, String> usedPackSyms = new HashMap<>();
  final Map<String, String> usedLaySyms = new HashMap<>();
  final Map<String, String> usedGpcSyms = new HashMap<>();
  final Map<String, String> usedGptSyms = new HashMap<>();
  final Map<String, Integer> gptSizes = new LinkedHashMap<>();
  final Map<String, String> atomText = new HashMap<>();
  Ty[] vty;
  PackU[] vpack;
  boolean hasCons, hasSym;
  boolean boxedMode = NOFAST;
  int nslots;

  @Override
  void appendRecCtx(StringBuilder sb, EnScope en) {
    super.appendRecCtx(sb, en);
    sb.append(boxedMode ? "B:" : "T:").append("IL").append(inlining).append(':');
  }

  String a2v(String a) { return a; }

  int atomCmp(String a, String b) {
    boolean ma = a.startsWith("M"), mb = b.startsWith("M");
    if (ma != mb) return ma ? -1 : 1;
    return Integer.compare(UniqueString.uniqueStringOf(atomText.get(a)).getTok(), UniqueString.uniqueStringOf(atomText.get(b)).getTok());
  }

  int atomTextCmp(String a, String b) {
    boolean ma = a.startsWith("M"), mb = b.startsWith("M");
    if (ma != mb) return ma ? -1 : 1;
    String ta = atomText.get(a), tb = atomText.get(b);
    if (ta != null && tb != null) return ta.compareTo(tb);
    return a.compareTo(b);
  }

  Univ univAtoms(Collection<String> names) {
    List<String> l = new ArrayList<>(new TreeSet<>(names));
    l.sort(this::atomCmp);
    List<String> canon = new ArrayList<>(l);
    canon.sort(this::atomTextCmp);
    String k = "a" + canon;
    Univ u = univByKey.get(k);
    if (u == null) {
      String hid = canonId(usedUnivSyms, "U_", k);
      u = new Univ(univs.size(), hid, false, 0, l.size(), l);
      univs.add(u);
      univByKey.put(k, u);
      univByHid.put(hid, u);
    }
    return u;
  }

  Univ univInts(long lo, long hi) {
    String k = "i" + lo + ":" + hi;
    Univ u = univByKey.get(k);
    if (u == null) {
      String hid = canonId(usedUnivSyms, "U_", k);
      u = new Univ(univs.size(), hid, true, lo, (int) (hi - lo + 1), null);
      univs.add(u);
      univByKey.put(k, u);
      univByHid.put(hid, u);
    }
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
    List<String> cks = new ArrayList<>(vs.size());
    for (tlc2.value.impl.Value e : vs) cks.add(canonValKey(e));
    Collections.sort(cks);
    String ks = "v" + vs.size() + ":" + String.join(";", cks);
    Univ u = univByKey.get(ks);
    if (u == null) {
      List<String> ec = new ArrayList<>(vs.size());
      for (tlc2.value.impl.Value e : vs) ec.add(emitConstSlot(e, null));
      String hid = canonId(usedUnivSyms, "U_", ks);
      u = new Univ(univs.size(), hid, false, 0, vs.size(), null);
      u.vals = vs;
      u.elemCode = ec;
      univs.add(u);
      univByKey.put(ks, u);
      univByHid.put(hid, u);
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


  PackU packUniv(tlc2.value.impl.Value v) {
    if (NOFAST || hasSym || !(v instanceof SetEnumValue se) || !safeNormalize(se)) return null;
    int n = se.elems.size();
    if (n == 0 || n > 256) return null;
    TreeSet<Long> iset = new TreeSet<>();
    TreeSet<String> aset = new TreeSet<>(this::atomTextCmp);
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
      String hid = canonId(usedPackSyms, "PU_", k);
      u = new PackU(packUs.size(), hid, ints, lo, contig, atoms, fi, ti);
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
    prescanDemote();
    int b = 0;
    for (int i = 0; i < vars.length; i++) { vbase[i] = b; b += agg(i) ? vlay[i].n : 1; }
    nslots = b;
  }

  record VarLay(int vi, Lay lay) {}

  private OpDefNode psResolveOp(OpDefNode d) {
    Object lo = tool.lookup(d, Context.Empty, false);
    if (lo instanceof OpDefNode od && od != d) return od;
    OpDefNode ov = cfgOverrideOp(d);
    return ov != null ? ov : d;
  }

  private VarLay psVarLay(SemanticNode n, Map<SymbolNode, VarLay> env, int depth) {
    if (n == null || depth > 24) return null;
    if (n instanceof LabelNode l) return psVarLay(l.getBody(), env, depth + 1);
    if (n instanceof SubstInNode s) return isSimpleSubst(s, null) ? psVarLay(s.getBody(), env, depth + 1) : null;
    if (!(n instanceof OpApplNode a)) return null;
    SymbolNode op = a.getOperator();
    ExprOrOpArgNode[] g = a.getArgs();
    if (op instanceof OpDeclNode d) {
      if (d.getKind() != VariableDeclKind || g.length > 0) return null;
      if (env.containsKey(d)) return env.get(d);
      Integer i = varIndex.get(d);
      return i != null && agg(i) ? new VarLay(i, vlay[i]) : null;
    }
    if (op instanceof FormalParamNode fp) return g.length == 0 ? env.get(fp) : null;
    if (!(op instanceof OpDefNode d)) return null;
    if (g.length == 0 && env.containsKey(d)) return env.get(d);
    int oc = BuiltInOPs.getOpCode(d.getName());
    if (oc == OPCODE_prime) return psVarLay(g[0], env, depth + 1);
    if (oc == OPCODE_fa) {
      VarLay b = psVarLay(g[0], env, depth + 1);
      return b != null && b.lay.kind == LFCN ? new VarLay(b.vi, b.lay.el) : null;
    }
    if (oc == OPCODE_rs) {
      VarLay b = psVarLay(g[0], env, depth + 1);
      if (b == null || b.lay.kind != LREC || !(g[1] instanceof StringNode sn)) return null;
      int fi = b.lay.fn.indexOf(atomOf(new StringValue(sn.getRep())));
      return fi >= 0 ? new VarLay(b.vi, b.lay.fl.get(fi)) : null;
    }
    return null;
  }

  private void psScanIdxArgs(SemanticNode n, Map<SymbolNode, VarLay> env, boolean[] mustBox, Set<String> seen, int depth) {
    if (n == null || depth > 40) return;
    if (n instanceof LabelNode l) { psScanIdxArgs(l.getBody(), env, mustBox, seen, depth + 1); return; }
    if (n instanceof SubstInNode s) { if (isSimpleSubst(s, null)) psScanIdxArgs(s.getBody(), env, mustBox, seen, depth + 1); return; }
    if (!(n instanceof OpApplNode a) || !(a.getOperator() instanceof OpDefNode d)) return;
    int oc = BuiltInOPs.getOpCode(d.getName());
    ExprOrOpArgNode[] g = a.getArgs();
    if (oc == OPCODE_prime) { psScanIdxArgs(g[0], env, mustBox, seen, depth + 1); return; }
    if (oc == OPCODE_fa) { psScanIdxArgs(g[0], env, mustBox, seen, depth + 1); psExpr(g[1], env, mustBox, seen, depth + 1, false); return; }
    if (oc == OPCODE_rs) { psScanIdxArgs(g[0], env, mustBox, seen, depth + 1); }
  }

  private void psExpr(SemanticNode n, Map<SymbolNode, VarLay> env, boolean[] mustBox, Set<String> seen, int depth, boolean inRhs) {
    if (n == null || depth > 48) return;
    if (n instanceof LabelNode l) { psExpr(l.getBody(), env, mustBox, seen, depth + 1, inRhs); return; }
    if (n instanceof SubstInNode s) {
      if (isSimpleSubst(s, null)) { psExpr(s.getBody(), env, mustBox, seen, depth + 1, inRhs); return; }
      Map<SymbolNode, VarLay> se = new HashMap<>(env);
      for (Subst u : s.getSubsts()) {
        VarLay svl = psVarLay(u.getExpr(), env, 0);
        if (svl != null) se.put(u.getOp(), svl);
        else se.remove(u.getOp());
      }
      psExpr(s.getBody(), se, mustBox, seen, depth + 1, inRhs);
      return;
    }
    if (n instanceof LetInNode l) {
      Map<SymbolNode, VarLay> le = new HashMap<>(env);
      for (OpDefNode ld : l.getLets()) {
        if (ld.getBody() == null) continue;
        VarLay lvl = ld.getArity() == 0 ? psVarLay(ld.getBody(), le, 0) : null;
        if (lvl != null && lvl.lay.kind != LLEAF) {
          psScanIdxArgs(ld.getBody(), le, mustBox, seen, depth + 1);
          le.put(ld, lvl);
        } else {
          psExpr(ld.getBody(), le, mustBox, seen, depth + 1, false);
          if (ld.getArity() == 0) le.put(ld, null);
        }
      }
      psExpr(l.getBody(), le, mustBox, seen, depth + 1, inRhs);
      return;
    }
    if (!(n instanceof OpApplNode a)) return;
    VarLay self = psVarLay(a, env, 0);
    if (self != null) {
      psScanIdxArgs(a, env, mustBox, seen, depth + 1);
      return;
    }
    SymbolNode op = a.getOperator();
    ExprOrOpArgNode[] g = a.getArgs();
    ExprNode[] bs = a.getBdedQuantBounds();
    if (bs != null) {
      for (ExprNode b : bs) {
        if (b instanceof OpApplNode ba && ba.getOperator() instanceof OpDefNode bd && BuiltInOPs.getOpCode(bd.getName()) == OPCODE_domain) {
          VarLay dvl = psVarLay(ba.getArgs()[0], env, 0);
          if (dvl != null && dvl.lay.kind != LLEAF) {
            psScanIdxArgs(ba.getArgs()[0], env, mustBox, seen, depth + 1);
            mustBox[dvl.vi] = true;
            continue;
          }
        }
        psExpr(b, env, mustBox, seen, depth + 1, false);
      }
    }
    if (!(op instanceof OpDefNode d)) {
      for (ExprOrOpArgNode arg : g) psExpr(arg, env, mustBox, seen, depth + 1, false);
      return;
    }
    int oc = BuiltInOPs.getOpCode(d.getName());
    if (oc == OPCODE_unchanged) return;
    if (oc == OPCODE_sa || oc == OPCODE_aa) { psExpr(g[0], env, mustBox, seen, depth + 1, false); return; }
    if (oc == OPCODE_enabled) { psAct(g[0], env, false, mustBox, new boolean[vars.length], new boolean[]{true}, new HashSet<>(), depth + 1); return; }
    if (oc == OPCODE_domain) {
      VarLay dvl = psVarLay(g[0], env, 0);
      if (dvl != null && dvl.lay.kind == LFCN) { psScanIdxArgs(g[0], env, mustBox, seen, depth + 1); return; }
      psExpr(g[0], env, mustBox, seen, depth + 1, false);
      return;
    }
    if (oc == OPCODE_in || oc == OPCODE_notin) {
      VarLay lvl = psVarLay(g[0], env, 0);
      if (lvl != null && lvl.lay == vlay[lvl.vi] && g[1] == vsrc[lvl.vi]) return;
      psExpr(g[0], env, mustBox, seen, depth + 1, false);
      psExpr(g[1], env, mustBox, seen, depth + 1, false);
      return;
    }
    if (oc == OPCODE_eq || oc == OPCODE_noteq) {
      psExpr(g[0], env, mustBox, seen, depth + 1, true);
      psExpr(g[1], env, mustBox, seen, depth + 1, true);
      return;
    }
    if (oc == OPCODE_ite) {
      psExpr(g[0], env, mustBox, seen, depth + 1, false);
      psExpr(g[1], env, mustBox, seen, depth + 1, inRhs);
      psExpr(g[2], env, mustBox, seen, depth + 1, inRhs);
      return;
    }
    if (oc == OPCODE_exc) {
      VarLay bvl = psVarLay(g[0], env, 0);
      if (bvl != null && bvl.lay.kind != LLEAF && inRhs) {
        psScanIdxArgs(g[0], env, mustBox, seen, depth + 1);
        for (int k = 1; k < g.length; k++) {
          if (!(g[k] instanceof OpApplNode pa) || pa.getArgs().length < 2) continue;
          ExprOrOpArgNode[] steps = pa.getArgs()[0] instanceof OpApplNode tup ? tup.getArgs() : new ExprOrOpArgNode[0];
          Lay cur = bvl.lay;
          for (ExprOrOpArgNode stp : steps) {
            psExpr(stp, env, mustBox, seen, depth + 1, false);
            if (cur == null) continue;
            if (cur.kind == LLEAF) { if (cur.t != null) mustBox[bvl.vi] = true; cur = null; continue; }
            if (cur.kind == LFCN) cur = cur.el;
            else if (cur.kind == LREC && stp instanceof StringNode sn) {
              int fi = cur.fn.indexOf(atomOf(new StringValue(sn.getRep())));
              if (fi < 0) { mustBox[bvl.vi] = true; cur = null; continue; }
              cur = cur.fl.get(fi);
            } else { mustBox[bvl.vi] = true; cur = null; }
          }
          psExpr(pa.getArgs()[1], env, mustBox, seen, depth + 1, cur != null && cur.kind != LLEAF);
        }
        return;
      }
      for (ExprOrOpArgNode arg : g) psExpr(arg, env, mustBox, seen, depth + 1, false);
      return;
    }
    if (oc == OPCODE_rc) {
      for (ExprOrOpArgNode p : g)
        if (p instanceof OpApplNode pa && pa.getArgs().length >= 2) {
          ExprOrOpArgNode fv = pa.getArgs()[1];
          if (!inRhs) {
            VarLay fvl = psVarLay(fv, env, 0);
            if (fvl != null && fvl.lay.kind != LLEAF) mustBox[fvl.vi] = true;
          }
          psExpr(fv, env, mustBox, seen, depth + 1, inRhs);
        }
      return;
    }
    if (oc == OPCODE_tup || oc == OPCODE_se) {
      for (ExprOrOpArgNode arg : g) {
        VarLay avl = psVarLay(arg, env, 0);
        if (avl != null && avl.lay.kind != LLEAF) mustBox[avl.vi] = true;
        psExpr(arg, env, mustBox, seen, depth + 1, false);
      }
      return;
    }
    if (oc == OPCODE_fc) {
      psExpr(g[0], env, mustBox, seen, depth + 1, inRhs);
      return;
    }
    if (oc == 0 && d.getKind() == UserDefinedOpKind && !isStd(d)) {
      if (g.length == 0 && env.containsKey(d)) return;
      OpDefNode dd = psResolveOp(d);
      if (dd.getKind() == UserDefinedOpKind && !dd.getInRecursive() && dd.getBody() != null && dd.getParams().length == g.length) {
        FormalParamNode[] fp = dd.getParams();
        Map<SymbolNode, VarLay> ce = new HashMap<>();
        StringBuilder key = new StringBuilder().append(dd.myUID).append(inRhs ? 'r' : 'e');
        boolean ho = false;
        for (int j = 0; j < fp.length; j++) if (fp[j].getArity() > 0) ho = true;
        if (!ho) {
          for (int j = 0; j < g.length; j++) {
            VarLay avl = psVarLay(g[j], env, 0);
            if (avl != null && avl.lay.kind != LLEAF) {
              psScanIdxArgs(g[j], env, mustBox, seen, depth + 1);
              ce.put(fp[j], avl);
              key.append(',').append(j).append(':').append(avl.vi).append(':').append(avl.lay.shapeKey());
            } else {
              psExpr(g[j], env, mustBox, seen, depth + 1, false);
            }
          }
          if (seen.add(key.toString())) psExpr(dd.getBody(), ce, mustBox, seen, depth + 1, inRhs);
          return;
        }
      }
    }
    for (ExprOrOpArgNode arg : g) psExpr(arg, env, mustBox, seen, depth + 1, false);
  }

  private Integer psAssignVar(ExprOrOpArgNode lhs, boolean init) {
    if (lhs instanceof LabelNode l) return psAssignVar(unlabel(l), init);
    if (!(lhs instanceof OpApplNode a)) return null;
    if (!init) {
      if (!(a.getOperator() instanceof OpDefNode d) || BuiltInOPs.getOpCode(d.getName()) != OPCODE_prime) return null;
      return psAssignVar(a.getArgs()[0], true);
    }
    return a.getArgs().length == 0 && a.getOperator() instanceof OpDeclNode od && od.getKind() == VariableDeclKind ? varIndex.get(od) : null;
  }

  private void psAct(SemanticNode n, Map<SymbolNode, VarLay> env, boolean init, boolean[] mustBox, boolean[] hasWrite, boolean[] complete, Set<String> seen, int depth) {
    if (n == null || depth > 48) { complete[0] = false; return; }
    if (n instanceof LabelNode l) { psAct(l.getBody(), env, init, mustBox, hasWrite, complete, seen, depth + 1); return; }
    if (n instanceof SubstInNode s) {
      if (isSimpleSubst(s, null)) psAct(s.getBody(), env, init, mustBox, hasWrite, complete, seen, depth + 1);
      else complete[0] = false;
      return;
    }
    if (n instanceof LetInNode l) {
      Map<SymbolNode, VarLay> le = new HashMap<>(env);
      for (OpDefNode ld : l.getLets()) {
        if (ld.getBody() == null) continue;
        VarLay lvl = ld.getArity() == 0 ? psVarLay(ld.getBody(), le, 0) : null;
        if (lvl != null && lvl.lay.kind != LLEAF) {
          psScanIdxArgs(ld.getBody(), le, mustBox, seen, depth + 1);
          le.put(ld, lvl);
        } else {
          psExpr(ld.getBody(), le, mustBox, seen, depth + 1, false);
          if (ld.getArity() == 0) le.put(ld, null);
        }
      }
      psAct(l.getBody(), le, init, mustBox, hasWrite, complete, seen, depth + 1);
      return;
    }
    if (!(n instanceof OpApplNode a)) return;
    SymbolNode op = a.getOperator();
    ExprOrOpArgNode[] g = a.getArgs();
    ExprNode[] bs = a.getBdedQuantBounds();
    if (bs != null) {
      for (ExprNode b : bs) {
        if (b instanceof OpApplNode ba && ba.getOperator() instanceof OpDefNode bd && BuiltInOPs.getOpCode(bd.getName()) == OPCODE_domain) {
          VarLay dvl = psVarLay(ba.getArgs()[0], env, 0);
          if (dvl != null && dvl.lay.kind != LLEAF) { mustBox[dvl.vi] = true; continue; }
        }
        psExpr(b, env, mustBox, seen, depth + 1, false);
      }
    }
    if (!(op instanceof OpDefNode d)) { complete[0] = false; return; }
    int oc = BuiltInOPs.getOpCode(d.getName());
    switch (oc) {
    case OPCODE_cl: case OPCODE_land: case OPCODE_dl: case OPCODE_lor:
      for (ExprOrOpArgNode arg : g) psAct(arg, env, init, mustBox, hasWrite, complete, seen, depth + 1);
      return;
    case OPCODE_be:
      psAct(g[0], env, init, mustBox, hasWrite, complete, seen, depth + 1);
      return;
    case OPCODE_ite:
      psExpr(g[0], env, mustBox, seen, depth + 1, false);
      psAct(g[1], env, init, mustBox, hasWrite, complete, seen, depth + 1);
      psAct(g[2], env, init, mustBox, hasWrite, complete, seen, depth + 1);
      return;
    case OPCODE_case:
      for (ExprOrOpArgNode p : g)
        if (p instanceof OpApplNode pa && pa.getArgs().length >= 2) {
          if (pa.getArgs()[0] != null) psExpr(pa.getArgs()[0], env, mustBox, seen, depth + 1, false);
          psAct(pa.getArgs()[1], env, init, mustBox, hasWrite, complete, seen, depth + 1);
        }
      return;
    case OPCODE_unchanged:
      return;
    case OPCODE_nop: case OPCODE_aa: case OPCODE_sa:
      psAct(g[0], env, init, mustBox, hasWrite, complete, seen, depth + 1);
      return;
    case OPCODE_implies:
      psExpr(g[0], env, mustBox, seen, depth + 1, false);
      psAct(g[1], env, init, mustBox, hasWrite, complete, seen, depth + 1);
      return;
    case OPCODE_fa:
      complete[0] = false;
      psExpr(a, env, mustBox, seen, depth + 1, false);
      return;
    case OPCODE_eq: {
      Integer vi = psAssignVar(g[0], init);
      if (vi != null && agg(vi)) {
        if (!init && !(g[1] instanceof OpApplNode ra && ra.getOperator() instanceof OpDeclNode)) hasWrite[vi] = true;
        psExpr(g[1], env, mustBox, seen, depth + 1, true);
        return;
      }
      if (!init && vi == null && g[0].getLevel() >= 2) complete[0] = false;
      psExpr(a, env, mustBox, seen, depth + 1, false);
      return;
    }
    case OPCODE_in: {
      Integer vi = psAssignVar(g[0], init);
      if (vi != null && agg(vi)) {
        if (!init) hasWrite[vi] = true;
        psExpr(g[1], env, mustBox, seen, depth + 1, false);
        return;
      }
      if (!init && vi == null && g[0].getLevel() >= 2) complete[0] = false;
      psExpr(a, env, mustBox, seen, depth + 1, false);
      return;
    }
    case 0:
      if (d.getKind() == UserDefinedOpKind && !isStd(d)) {
        OpDefNode dd = psResolveOp(d);
        if (dd.getKind() == UserDefinedOpKind && !dd.getInRecursive() && dd.getBody() != null && dd.getParams().length == g.length) {
          FormalParamNode[] fp = dd.getParams();
          for (FormalParamNode p : fp) if (p.getArity() > 0) { complete[0] = false; return; }
          Map<SymbolNode, VarLay> ce = new HashMap<>();
          StringBuilder key = new StringBuilder().append(init ? 'I' : 'N').append(dd.myUID);
          for (int j = 0; j < g.length; j++) {
            VarLay avl = psVarLay(g[j], env, 0);
            if (avl != null && avl.lay.kind != LLEAF) {
              psScanIdxArgs(g[j], env, mustBox, seen, depth + 1);
              ce.put(fp[j], avl);
              key.append(',').append(j).append(':').append(avl.vi).append(':').append(avl.lay.shapeKey());
            } else {
              psExpr(g[j], env, mustBox, seen, depth + 1, false);
            }
          }
          if (seen.add(key.toString())) psAct(dd.getBody(), ce, init, mustBox, hasWrite, complete, seen, depth + 1);
          return;
        }
        complete[0] = false;
      }
      psExpr(a, env, mustBox, seen, depth + 1, false);
      return;
    default:
      if (!init && a.getLevel() >= 2) complete[0] = false;
      psExpr(a, env, mustBox, seen, depth + 1, false);
    }
  }

  void prescanDemote() {
    if (!hasAnyAgg()) return;
    boolean[] mustBox = new boolean[vars.length];
    boolean[] hasWrite = new boolean[vars.length];
    boolean[] completeNext = { true };
    Set<String> seen = new HashSet<>();
    tlc2.util.Vect<Action> inits = tool.getInitStateSpec();
    for (int i = 0; i < inits.size(); i++)
      if (inits.elementAt(i).con == Context.Empty)
        psAct(unlabel(inits.elementAt(i).pred), Map.of(), true, mustBox, hasWrite, new boolean[]{true}, seen, 0);
    Action next = tool.getNextStateSpec();
    if (next != null && next.con == Context.Empty)
      psAct(unlabel(next.pred), Map.of(), false, mustBox, hasWrite, completeNext, seen, 0);
    else if (next != null)
      completeNext[0] = false;
    for (Action a : tool.getInvariants()) if (a.con == Context.Empty) psExpr(unlabel(a.pred), Map.of(), mustBox, seen, 0, false);
    for (Action a : tool.getImpliedActions()) if (a.con == Context.Empty) psExpr(unlabel(a.pred), Map.of(), mustBox, seen, 0, false);
    for (Action a : tool.getImpliedInits()) if (a.con == Context.Empty) psExpr(unlabel(a.pred), Map.of(), mustBox, seen, 0, false);
    for (ExprNode e : tool.getModelConstraints()) psExpr(unlabel(e), Map.of(), mustBox, seen, 0, false);
    for (ExprNode e : tool.getActionConstraints()) psExpr(unlabel(e), Map.of(), mustBox, seen, 0, false);
    SemanticNode vs = tool.getViewSpec();
    if (vs instanceof ExprNode ve) psExpr(unlabel(ve), Map.of(), mustBox, seen, 0, false);
    for (int i = 0; i < vars.length; i++) {
      if (agg(i) && (mustBox[i] || (completeNext[0] && !hasWrite[i] && vlay[i].hasBox()))) {
        vlay[i] = null;
        vsrc[i] = null;
        demoted.add(i);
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

  String readTyped(int vi, Ctx x, SemanticNode where) {
    Ty t = vty[vi];
    int i = vbase[vi];
    if (!x.primed && x.s0Known && s0Unsure == 0) {
      switch (t.k) {
      case TB: return "((int)s0[" + i + "])";
      case TI: return t.lo == 0 ? "((int64_t)s0[" + i + "])" : "((int64_t)s0[" + i + "] + " + t.lo + "ll)";
      default: return "((" + rawType(vi) + ")s0[" + i + "])";
      }
    }
    String s = x.primed ? "s1" : "s0";
    boolean chk = x.primed || x.init || s0Unsure > 0;
    switch (t.k) {
    case TB: return chk ? "TRB(" + s + ", " + i + ")" : "((int)RV(" + s + ", " + i + "))";
    case TI: return chk ? "TRI(" + s + ", " + i + ", " + t.lo + "ll)" : "((int64_t)RV(" + s + ", " + i + ") + " + t.lo + "ll)";
    default: return chk ? "((" + rawType(vi) + ")TRC(" + s + ", " + i + "))" : "((" + rawType(vi) + ")RV(" + s + ", " + i + "))";
    }
  }

  String boxRaw(int i, String r) { return boxRawT(vty[i], r); }

  String mbox(Univ u, String m) {
    return u.n <= 8 ? u.hid + "b[" + m + "]" : "tl_mbox(" + m + ", " + u.hid + "v, " + u.n + ")";
  }

  String unboxTo(int i, String v, String side) {
    Ty t = vty[i];
    switch (t.k) {
    case TB: return "tl_ubb(" + v + ", &" + side + ")";
    case TI: return "tl_ubi(" + v + ", " + t.lo + "ll, &" + side + ")";
    case TE: return "tl_ube(" + v + ", &" + side + ")";
    default: return "tl_ubm(" + v + ", " + t.fixed.hid + "v, " + t.fixed.n + ", &" + side + ")";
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
      return isStd(d) && cmpOp(s) != null;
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
    if (b instanceof BExpr e && e.memo() == null) { TX r = tv(e.e(), x.withSubstAt(e.env(), e.subst(), e.at())); return r == null || (r.c != null && r.c.length() > 300) ? null : r; }
    return null;
  }

  TX tv(SemanticNode n, Ctx x) {
    if (boxedMode) return null;
    switch (n.getKind()) {
    case NumeralKind: {
      NumeralNode nn = (NumeralNode) n;
      if (nn.bigVal() != null) {
        if (!inWork) return null;
        try {
          long v = nn.bigVal().longValueExact();
          String lit = v == Long.MIN_VALUE ? "(-9223372036854775807ll - 1)" : v + "ll";
          return txInt("((int64_t)" + lit + ")", v, v);
        } catch (ArithmeticException e) {
          return null;
        }
      }
      return txInt("((int64_t)" + nn.val() + ")", nn.val(), nn.val());
    }
    case StringKind: return constTx(new StringValue(((StringNode) n).getRep()));
    case AtNodeKind: return x.at == null ? null : atTx.get(x.scope + ":" + x.at);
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
        if (sb instanceof BSubst bs) return tv(bs.e(), x.withSubstAt(bs.env(), bs.subst(), bs.at()));
        return null;
      }
      if (d.getKind() == VariableDeclKind) {
        Integer i = varIndex.get(d);
        if (i == null || !typed(i)) return null;
        Ty t = vty[i];
        String c = readTyped(i, x, n);
        boolean unsure = x.primed || x.init || s0Unsure > 0;
        switch (t.k) {
        case TB: return txBool(c);
        case TI: return txInt(c, unsure ? Long.MIN_VALUE : t.lo, unsure ? Long.MAX_VALUE : t.hi);
        case TE: return txEnum(c, unsure ? null : t.fixed);
        default: { Univ u = t.fixed; return new TX(new Ty(TS, 0, 0, u, u), null, w -> w == u ? c : null); }
        }
      }
      if (d.getKind() == ConstantDeclKind) {
        if (!pureSym(tool, d, new HashSet<>(), SIDE_EFFECTS)) return null;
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
    if (!pureSym(tool, d, new HashSet<>(), SIDE_EFFECTS)) return null;
    Object o = tool.lookup(d, Context.Empty, false);
    OpDefNode dd = o instanceof OpDefNode od ? od : d;
    if (o instanceof tlc2.value.impl.Value v) return g.length == 0 ? constTx(v) : null;
    if (dd.getKind() != UserDefinedOpKind || dd.getInRecursive() || dd.getBody() == null) return null;
    if (g.length == 0 && constDef(dd)) { tlc2.value.impl.Value v = fold(dd); return v == null ? null : constTx(v); }
    FormalParamNode[] ps = dd.getParams();
    if (ps.length != g.length) return null;
    Env e = new Env(null);
    for (int i = 0; i < ps.length; i++) {
      if (ps[i].getArity() > 0 || !pureInCtx(g[i], x)) return null;
      TX a = tv(g[i], x);
      if (a == null) {
        Loc l = loc(g[i], x);
        if (l == null || l.lay.kind == LLEAF || l.chk || !l.off.matches("[0-9]+")) return null;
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

  private static final class PureKey {
    final Object node;
    final Env env, subst;
    final int hash;
    PureKey(Object node, Env env, Env subst) {
      this.node = node; this.env = env; this.subst = subst;
      this.hash = (System.identityHashCode(node) * 31 + System.identityHashCode(env)) * 31 + System.identityHashCode(subst);
    }
    @Override public int hashCode() { return hash; }
    @Override public boolean equals(Object o) {
      return o instanceof PureKey k && node == k.node && env == k.env && subst == k.subst;
    }
  }

  boolean pureInCtx(SemanticNode n, Ctx c) {
    return pureInCtx(n, c, IMPURE);
  }

  boolean pureInCtx(SemanticNode n, Ctx c, Set<String> bad) {
    return pureInCtx(n, c, new HashSet<>(), bad);
  }

  boolean pureInCtx(SemanticNode n, Ctx c, Set<PureKey> seen, Set<String> bad) {
    if (n == null) return true;
    if (n instanceof LabelNode l) return pureInCtx(l.getBody(), c, seen, bad);
    if (n instanceof SubstInNode s) {
      Ctx sc = pushSubst(s, c);
      if (!pureInCtx(s.getBody(), sc, seen, bad)) return false;
      for (Subst u : s.getSubsts()) if (!pureInCtx(u.getExpr(), c, seen, bad)) return false;
      return true;
    }
    if (n instanceof LetInNode l) {
      for (OpDefNode d : l.getLets()) if (d.getBody() != null && !pureInCtx(d.getBody(), c, seen, bad)) return false;
      return pureInCtx(l.getBody(), c, seen, bad);
    }
    if (n instanceof OpArgNode oa) return pureSymInCtx(oa.getOp(), c, seen, bad);
    if (!(n instanceof OpApplNode a)) return true;
    if (!pureSymInCtx(a.getOperator(), c, seen, bad)) return false;
    for (ExprOrOpArgNode g : a.getArgs()) if (g != null && !pureInCtx(g, c, seen, bad)) return false;
    ExprNode[] bs = a.getBdedQuantBounds();
    if (bs != null) for (ExprNode b : bs) if (!pureInCtx(b, c, seen, bad)) return false;
    return true;
  }

  boolean pureSymInCtx(SymbolNode op, Ctx c, Set<PureKey> seen, Set<String> bad) {
    if (op == null) return true;
    if (op instanceof FormalParamNode) {
      Bind b = c.env.get(op);
      if (b == null || b instanceof BVal || b instanceof BTyped) return true;
      if (b instanceof BLoc l) return !l.l().chk && l.l().off.matches("[0-9]+");
      if (b instanceof BExpr be) return !seen.add(new PureKey(b, null, null)) || pureInCtx(be.e(), c.withSubst(be.env(), be.subst()), seen, bad);
      return false;
    }
    if (op instanceof OpDeclNode cd) {
      if (c.subst != null) {
        Bind sb = lookupSubst(cd, c);
        if (sb != null) {
          if (sb instanceof BVal || sb instanceof BTyped) return true;
          if (sb instanceof BSubst bs) return !seen.add(new PureKey(sb, null, null)) || pureInCtx(bs.e(), c.withSubst(bs.env(), bs.subst()), seen, bad);
          if (sb instanceof BSubstOp bso) return !seen.add(new PureKey(sb, null, null)) || pureInCtx(bso.arg(), c.withSubst(bso.env(), bso.subst()), seen, bad);
          if (sb instanceof BSubstOpDef bsd) return bsd.def().getBody() == null || !seen.add(new PureKey(sb, null, null)) || pureInCtx(bsd.def().getBody(), c.withSubst(bsd.env(), bsd.subst()), seen, bad);
          return false;
        }
      }
      OpDefNode ov = cfgOverrideOp(cd);
      if (ov != null) return pureSymInCtx(ov, c, seen, bad);
      return pureSym(tool, cd, new HashSet<>(), bad);
    }
    Bind lb = c.env.get(op);
    if (lb != null) {
      if (lb instanceof BVal || lb instanceof BTyped) return true;
      if (lb instanceof BLoc l) return !l.l().chk && l.l().off.matches("[0-9]+");
      if (lb instanceof BLet bl) return bl.env() != null && (bl.def().getBody() == null || !seen.add(new PureKey(lb, null, null)) || pureInCtx(bl.def().getBody(), c.withSubst(bl.env(), bl.subst()), seen, bad));
      if (lb instanceof BExpr be) return !seen.add(new PureKey(lb, null, null)) || pureInCtx(be.e(), c.withSubst(be.env(), be.subst()), seen, bad);
      if (lb instanceof BLetFn lf) return lf.def().getBody() == null || !seen.add(new PureKey(lb, null, null)) || pureInCtx(lf.def().getBody(), c.withSubst(lf.env(), lf.subst()), seen, bad);
      if (lb instanceof BOpArg oa) return !seen.add(new PureKey(lb, null, null)) || pureInCtx(oa.arg(), c.withSubst(oa.env(), oa.subst()), seen, bad);
      return false;
    }
    if (bad.contains(op.getName().toString())) return false;
    String tgt = cfgOverrideName(tool, op);
    if (tgt != null) {
      if (bad.contains(tgt)) return false;
      OpDefNode ov = rootOp(tool, tgt);
      if (ov != null && ov != op && !pureSymInCtx(ov, c, seen, bad)) return false;
    }
    if (op instanceof OpDefNode d) {
      Object o = tool.lookup(d, Context.Empty, false);
      if (o instanceof tlc2.value.impl.MethodValue mv && bad.contains(((java.lang.reflect.Method) rf(mv, "md")).getName())) return false;
      if (o instanceof OpDefNode od && od != d && !pureSymInCtx(od, c, seen, bad)) return false;
      OpDefNode src = d.getSource();
      if (src != null && src != d && !pureSymInCtx(src, c, seen, bad)) return false;
      if (d.getKind() == UserDefinedOpKind && d.getBody() != null && seen.add(new PureKey(d, c.env, c.subst)) && !pureInCtx(d.getBody(), c, seen, bad)) return false;
    }
    return true;
  }

  int inlining;

  TX tvStd(OpDefNode d, ExprOrOpArgNode[] g, Ctx x) {
    String s = d.getName().toString();
    switch (s) {
    case "+": case "-": case "*": case "\\div": case "%": {
      TX a = tv(g[0], x), b = tv(g[1], x);
      if (a == null || b == null || a.t.k != TI || b.t.k != TI) return null;
      boolean seq = seqDom(g[0], g[1], x);
      if (a.t.lo >= Integer.MIN_VALUE && a.t.hi <= Integer.MAX_VALUE && b.t.lo >= Integer.MIN_VALUE && b.t.hi <= Integer.MAX_VALUE) {
        if (s.equals("+")) {
          long lo = a.t.lo + b.t.lo, hi = a.t.hi + b.t.hi;
          if (lo >= Integer.MIN_VALUE && hi <= Integer.MAX_VALUE)
            return txInt(seq ? tvSeq2("int64_t", a.c, b.c, " + ") : "(" + a.c + " + " + b.c + ")", lo, hi);
        } else if (s.equals("-")) {
          long lo = a.t.lo - b.t.hi, hi = a.t.hi - b.t.lo;
          if (lo >= Integer.MIN_VALUE && hi <= Integer.MAX_VALUE)
            return txInt(seq ? tvSeq2("int64_t", a.c, b.c, " - ") : "(" + a.c + " - " + b.c + ")", lo, hi);
        }
      }
      if (seq) {
        String o1 = nm("_o"), o2 = nm("_o");
        return txInt("({ int64_t " + o1 + " = " + a.c + "; int64_t " + o2 + " = " + b.c + "; " + arithFn(s) + "(" + o1 + ", " + o2 + "); })", Long.MIN_VALUE, Long.MAX_VALUE);
      }
      return txInt(arithFn(s) + "(" + a.c + ", " + b.c + ")", Long.MIN_VALUE, Long.MAX_VALUE);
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
      return txBool(seqDom(g[0], g[1], x) ? tvSeq2("int64_t", a.c, b.c, " " + o + " ") : "(" + a.c + " " + o + " " + b.c + ")");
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

  TX tvSetOp(int oc, TX a, TX b, boolean seq) {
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
      return ma == null || mb == null ? null : seq ? tvSeq2("uint64_t", ma, mb, op) : "(" + ma + op + mb + ")";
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
          if (cu.at != null) return txEnum(cu.hid + "a[" + idx + "]", cu);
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
      Univ u = base != null && base.t.k == TS ? (base.t.fixed != null ? base.t.fixed : base.t.el) : exactConstUniv(bs[0], x);
      if (u == null || u.n == 0 || u.n > 64) return null;
      String bm = base != null && base.t.k == TS ? base.r.apply(u) : "((uint64_t)" + Long.toUnsignedString(u.n == 64 ? -1L : (1L << u.n) - 1L) + "ull)";
      if (bm == null) return null;
      Ty et = u.comps != null || u.vals != null ? null : u.ints ? tInt(u.lo, u.lo + u.n - 1) : new Ty(TE, 0, 0, u, null);
      Univ fx = base != null && base.t.k == TS ? base.t.fixed : (u.comps != null || u.vals != null ? u : null);
      return new TX(new Ty(TS, 0, 0, u, fx), null, w -> {
        if (w != u) return null;
        String tm = nm("_sm"), om = nm("_om"), iv = nm("_si"), xv = nm("_sx");
        BVal kbv = new BVal(xv, et, null, null, false, null, null, null, false, null, null, -1, u, iv, x.scope);
        Ctx kx = x.env(x.env.with(ps[0][0], kbv)).live(xv);
        String pr = bo(g[0], kx);
        return "({ uint64_t " + om + " = 0; for (uint64_t " + tm + " = " + bm + "; " + tm + "; " + tm + " &= " + tm + " - 1) { uint32_t " + iv + " = (uint32_t)__builtin_ctzll(" + tm + "); V " + xv + " = " + u.hid + "v[" + iv + "]; if (" + pr + ") " + om + " |= 1ull << " + iv + "; } " + om + "; })";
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
      if (oc == OPCODE_implies) return txBool("(!" + a.c + " || " + b.c + ")");
      return txBool(seqDom(g[0], g[1], x) ? tvSeq2("int", a.c, b.c, " == ") : "(" + a.c + " == " + b.c + ")");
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
      if (x.subst == null && a.t.fixed != null && (a.t.fixed.vals != null || a.t.fixed.comps != null) && levelOfNode(g[1]) == 0 && stateFree(g[1], new HashSet<>())) {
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
      if (ma == null || mb == null) return null;
      if (seqDom(g[0], g[1], x)) {
        String o1 = nm("_o"), o2 = nm("_o");
        return txBool("({ uint64_t " + o1 + " = " + ma + "; uint64_t " + o2 + " = " + mb + "; (" + o1 + " & ~" + o2 + ") == 0; })");
      }
      return txBool("((" + ma + " & ~" + mb + ") == 0)");
    }
    case OPCODE_cup: case OPCODE_cap: case OPCODE_setdiff: {
      TX a = tv(g[0], x), b = tv(g[1], x);
      TX r = tvSetOp(oc, a, b, seqDom(g[0], g[1], x));
      if (r != null || oc == OPCODE_cap || a == null || a.t.k != TS) return r;
      Univ u = a.t.fixed != null ? a.t.fixed : a.t.el;
      if (u != null && (u.vals != null || u.comps != null)
          && g[1] instanceof OpApplNode se && se.getOperator() instanceof OpDefNode sd
          && BuiltInOPs.getOpCode(sd.getName()) == OPCODE_se && se.getArgs().length == 1) {
        boolean[] allIn = {false};
        String p = posInGen(u, se.getArgs()[0], x, allIn);
        boolean seq1 = seqDom(g[0], se.getArgs()[0], x);
        if (oc == OPCODE_cup && allIn[0]) {
          return new TX(new Ty(TS, 0, 0, u, a.t.fixed), null, w -> {
            if (w != u) return null;
            String ma = a.r.apply(w);
            if (ma == null) return null;
            if (seq1) {
              String o1 = nm("_o"), o2 = nm("_o");
              return "({ uint64_t " + o1 + " = " + ma + "; uint32_t " + o2 + " = (uint32_t)(" + p + "); " + o1 + " | (1ull << " + o2 + "); })";
            }
            return "(" + ma + " | (1ull << (" + p + ")))";
          });
        }
        if (oc == OPCODE_setdiff) {
          return new TX(new Ty(TS, 0, 0, u, a.t.fixed), null, w -> {
            if (w != u) return null;
            String ma = a.r.apply(w);
            if (ma == null) return null;
            if (allIn[0]) {
              if (seq1) {
                String o1 = nm("_o"), o2 = nm("_o");
                return "({ uint64_t " + o1 + " = " + ma + "; uint32_t " + o2 + " = (uint32_t)(" + p + "); " + o1 + " & ~(1ull << " + o2 + "); })";
              }
              return "(" + ma + " & ~(1ull << (" + p + ")))";
            }
            return "({ int _dp = " + p + "; _dp >= 0 ? (" + ma + " & ~(1ull << _dp)) : " + ma + "; })";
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
      boolean seqSe = seqDomAny(g, x);
      return new TX(new Ty(TS, 0, 0, fel, null), null, u -> {
        if (!u.has(fel)) return null;
        if (seqSe) {
          String m = nm("_se");
          StringBuilder b = new StringBuilder("({ uint64_t ").append(m).append(" = 0; ");
          for (int k = 0; k < es.size(); k++) {
            TX t = es.get(k);
            String dp = directPos(u, g[k], x);
            if (dp != null) b.append(m).append(" |= 1ull << ").append(dp).append("; ");
            else if (u.ints) b.append(m).append(" |= 1ull << (").append(t.c).append(" - ").append(u.lo).append("ll); ");
            else if (t.c.startsWith("AT_")) b.append(m).append(" |= 1ull << ").append(u.pos(t.c.substring(3))).append("; ");
            else b.append(m).append(" |= 1ull << ").append(u.hid).append("p[").append(t.c).append("]; ");
          }
          return b.append(m).append("; })").toString();
        }
        StringBuilder b = new StringBuilder("(0");
        for (int k = 0; k < es.size(); k++) {
          TX t = es.get(k);
          String dp = directPos(u, g[k], x);
          if (dp != null) b.append(" | (1ull << ").append(dp).append(")");
          else if (u.ints) b.append(" | (1ull << (").append(t.c).append(" - ").append(u.lo).append("ll))");
          else if (t.c.startsWith("AT_")) b.append(" | (1ull << ").append(u.pos(t.c.substring(3))).append(")");
          else b.append(" | (1ull << ").append(u.hid).append("p[").append(t.c).append("])");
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

  abstract boolean seqDom(ExprOrOpArgNode a, ExprOrOpArgNode b, Ctx x);
  abstract boolean seqDomAny(ExprOrOpArgNode[] g, Ctx x);

  String tvSeq2(String ct, String a, String b, String op) {
    String o1 = nm("_o"), o2 = nm("_o");
    return "({ " + ct + " " + o1 + " = " + a + "; " + ct + " " + o2 + " = " + b + "; " + o1 + op + o2 + "; })";
  }

  String tvEq(ExprOrOpArgNode l, ExprOrOpArgNode r, Ctx x) {
    TX a = tv(l, x);
    if (a == null) return null;
    TX b = tv(r, x);
    if (b == null || a.t.k != b.t.k) return null;
    if (a.t.k == TE && hasTypedMv()) return null;
    if (a.t.k != TS) {
      String ct = a.t.k == TI ? "int64_t" : a.t.k == TB ? "int" : "uint32_t";
      return seqDom(l, r, x) ? tvSeq2(ct, a.c, b.c, " == ") : "(" + a.c + " == " + b.c + ")";
    }
    Univ u = pickU(a, b);
    if (u == null) return null;
    String ma = a.r.apply(u), mb = b.r.apply(u);
    if (ma == null || mb == null) return null;
    return seqDom(l, r, x) ? tvSeq2("uint64_t", ma, mb, " == ") : "(" + ma + " == " + mb + ")";
  }

  String tvIn(ExprOrOpArgNode e, ExprOrOpArgNode s, Ctx x) {
    if (!boxedMode && !x.primed && !x.init && s0Unsure == 0 && x.subst == null && e instanceof OpApplNode ea && ea.getOperator() instanceof OpDeclNode ed && ed.getKind() == VariableDeclKind && ea.getArgs().length == 0) {
      Integer vio = varIndex.get(ed);
      if (vio != null && agg(vio) && vsrc[vio] == s) { layIds(vlay[vio]); return "MK_" + vlay[vio].hid + "(s0 + " + vbase[vio] + ")"; }
      if (vio != null && vpack != null && vpack[vio] != null && vsrc[vio] == s)
        return !hasCons ? "1" : "(" + vpack[vio].hid + "_idx(s0[" + vbase[vio] + "]) >= 0)";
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
      if (allIn[0]) {
        if (seqDom(e, s, x)) {
          String ip = nm("_ip"), im = nm("_im");
          return "({ uint32_t " + ip + " = (uint32_t)(" + p + "); uint64_t " + im + " = " + m + "; ((" + im + " >> " + ip + ") & 1); })";
        }
        return "((" + m + " >> (" + p + ")) & 1)";
      }
      String ip = nm("_ip"), im = nm("_im");
      return "({ int " + ip + " = " + p + "; uint64_t " + im + " = " + m + "; " + ip + " >= 0 && ((" + im + " >> " + ip + ") & 1); })";
    }
    if (s instanceof OpApplNode sa && sa.getOperator() instanceof OpDefNode sd) {
      String nm = sd.getName().toString();
      if (a.t.k == TI && isStd(sd) && nm.equals("..")) {
        TX lo = tv(sa.getArgs()[0], x), hi = tv(sa.getArgs()[1], x);
        if (lo == null || hi == null || lo.t.k != TI || hi.t.k != TI) return null;
        String ie = nm("_ie"), il = nm("_lo"), ih = nm("_hi");
        return "({ int64_t " + ie + " = " + a.c + ", " + il + " = " + lo.c + ", " + ih + " = " + hi.c + "; " + ie + " >= " + il + " && " + ie + " <= " + ih + "; })";
      }
      if (a.t.k == TI && isStd(sd) && nm.equals("Nat")) return "(" + a.c + " >= 0)";
      if (a.t.k == TI && isStd(sd) && nm.equals("Int")) return "({ (void)" + a.c + "; 1; })";
      if (a.t.k == TB && sd.getKind() == BuiltInKind && nm.equals("BOOLEAN")) return "({ (void)" + a.c + "; 1; })";
    }
    TX b = tv(s, x);
    if (b == null || b.t.k != TS) return null;
    if (a.t.k == TE) {
      if (hasTypedMv()) return null;
      Univ u = pickU(b, null);
      if (u == null || u.ints || u.at == null) return null;
      String m = b.r.apply(u);
      if (m == null) return null;
      String dp = directPos(u, e, x);
      if (dp != null) return "((" + m + " >> " + dp + ") & 1)";
      if (a.c.startsWith("AT_")) { int p = u.pos(a.c.substring(3)); return p < 0 ? "({ (void)" + m + "; 0; })" : "((" + m + " >> " + p + ") & 1)"; }
      String ip = nm("_ip"), im = nm("_im");
      return "({ int " + ip + " = " + u.hid + "p[" + a.c + "]; uint64_t " + im + " = " + m + "; " + ip + " >= 0 && ((" + im + " >> " + ip + ") & 1); })";
    }
    if (a.t.k == TI) {
      Univ u = pickU(b, null);
      if (u == null || !u.ints) return null;
      String m = b.r.apply(u);
      if (m == null) return null;
      String dp = directPos(u, e, x);
      if (dp != null) return "((" + m + " >> " + dp + ") & 1)";
      String ie = nm("_ie"), im = nm("_im");
      return "({ int64_t " + ie + " = " + a.c + " - " + u.lo + "ll; uint64_t " + im + " = " + m + "; " + ie + " >= 0 && " + ie + " < " + u.n + " && ((" + im + " >> " + ie + ") & 1); })";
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

  private static boolean isIdentChar(char ch) {
    return Character.isLetterOrDigit(ch) || ch == '_';
  }

  static void scanUsedUnivs(CharSequence cs, Map<String, Univ> byHid, BitSet uv, BitSet us, BitSet up, BitSet ua, BitSet ub) {
    if (byHid.isEmpty()) return;
    int n = cs.length();
    for (int i = 0; i < n; i++) {
      char c = cs.charAt(i);
      if (c == '"' || c == '\'') {
        i++;
        while (i < n) {
          char sc = cs.charAt(i);
          if (sc == '\\') { i += 2; continue; }
          if (sc == c) break;
          i++;
        }
        continue;
      }
      if (c != 'U' || i + 2 >= n || cs.charAt(i + 1) != '_') continue;
      if (i > 0 && isIdentChar(cs.charAt(i - 1))) continue;
      int j = i + 2;
      while (j < n && isIdentChar(cs.charAt(j))) j++;
      if (j - i < 4) { i = j - 1; continue; }
      char sf = cs.charAt(j - 1);
      if (sf == 'v' || sf == 's' || sf == 'p' || sf == 'a' || sf == 'b') {
        Univ u = byHid.get(cs.subSequence(i, j - 1).toString());
        if (u != null) {
          switch (sf) {
          case 'v': uv.set(u.id); break;
          case 's': us.set(u.id); break;
          case 'p': up.set(u.id); break;
          case 'a': ua.set(u.id); break;
          case 'b': ub.set(u.id); break;
          default: break;
          }
        }
      }
      i = j - 1;
    }
  }

  final List<String> layPreSigs = new ArrayList<>();
  final List<String> layDefBodies = new ArrayList<>();
  final List<String> gqPreSigs = new ArrayList<>();
  final List<String> gqDefBodies = new ArrayList<>();
  final StringBuilder tqInlineB = new StringBuilder();

  void layPrepare() {
    layPreSigs.clear();
    layDefBodies.clear();
    gqPreSigs.clear();
    gqDefBodies.clear();
    tqInlineB.setLength(0);
    for (int i = 0; i < vars.length; i++) if (agg(i)) layIds(vlay[i]);
    List<Lay> sortedLays = new ArrayList<>(lays);
    sortedLays.sort(Comparator.comparing(l -> l.hid));
    Map<String, String[]> seenLay = new HashMap<>();
    for (Lay l : sortedLays) {
      String[] bodies3 = buildLayBodies(l);
      String[] prev = seenLay.putIfAbsent(l.hid, bodies3);
      if (prev == null) {
        layPreSigs.add("V LB_" + l.hid + "(const V *p)");
        layPreSigs.add("int LU_" + l.hid + "(V v, V *p)");
        layPreSigs.add("int MK_" + l.hid + "(const V *p)");
        layDefBodies.add(bodies3[0]);
        layDefBodies.add(bodies3[1]);
        layDefBodies.add(bodies3[2]);
      } else if (!Arrays.equals(prev, bodies3)) {
        throw new IllegalStateException("tlac: duplicate layout id with differing body: " + l.hid);
      }
    }
    for (int i = 0; i < vars.length; i++) {
      if (!typed(i)) continue;
      tqInlineB.append("static inline int TQ").append(i).append("(V a, V sa, V b, V sb) { if (a != VOOT && b != VOOT) return a == b; return veq(a == VOOT ? sa : ")
         .append(boxRaw(i, "a")).append(", b == VOOT ? sb : ").append(boxRaw(i, "b")).append("); }\n");
    }
    for (int i = 0; i < vars.length; i++) {
      if (!agg(i)) continue;
      String lbf = lb(vlay[i]);
      gqPreSigs.add("int GQ" + i + "(const V *a, V sa, const V *b, V sb)");
      StringBuilder gb = new StringBuilder();
      gb.append("int GQ").append(i).append("(const V *a, V sa, const V *b, V sb) {\n  if (a[0] == VOOT || b[0] == VOOT) return veq(a[0] == VOOT ? sa : ").append(lbf).append("(a), b[0] == VOOT ? sb : ").append(lbf).append("(b));\n");
      List<Ty> sl = new ArrayList<>();
      slotMeta(vlay[i], sl, null);
      for (int j = 0; j < sl.size(); j++) {
        if (sl.get(j) != null) gb.append("  if (a[").append(j).append("] != b[").append(j).append("]) return 0;\n");
        else gb.append("  if (!veq(a[").append(j).append("], b[").append(j).append("])) return 0;\n");
      }
      gb.append("  return 1;\n}\n");
      gqDefBodies.add(gb.toString());
    }
  }

  String renderLayDecls(boolean sharded) {
    StringBuilder sb = new StringBuilder();
    sb.append(tqInlineB);
    String pfx = sharded ? "extern " : "static ";
    for (String sig : layPreSigs) sb.append(pfx).append(sig).append(";\n");
    if (sharded) {
      for (String sig : gqPreSigs) sb.append("extern ").append(sig).append(";\n");
    } else {
      for (String def : gqDefBodies) sb.append("static ").append(def);
    }
    return sb.toString();
  }

  String renderLayBodies(boolean sharded) {
    StringBuilder sb = new StringBuilder();
    String pfx = sharded ? "" : "static ";
    for (String def : layDefBodies) sb.append(pfx).append(def);
    if (sharded) {
      for (String def : gqDefBodies) sb.append(def);
    }
    return sb.toString();
  }

  void emitTypedPre(List<String> sorted, int[] strRanks, List<String> mvs, int[] mvRanks, Map<String, Integer> ax,
      BitSet uv, BitSet us, BitSet up, BitSet ua, BitSet ub, boolean sharded,
      StringBuilder hdrOut, StringBuilder globOut, StringBuilder constDeclOut, StringBuilder atomInit, StringBuilder tc,
      Map<String, String> symDecl) {
    hdrOut.append("#define NS ").append(nslots).append("\n");
    for (int r = 0; r < mvs.size(); r++) ax.put(mvVars.get(mvs.get(r)), r);
    for (int r = 0; r < sorted.size(); r++) ax.put(strVars.get(sorted.get(r)), mvs.size() + r);
    int na = ax.size();
    hdrOut.append("enum { NATOMS = ").append(na);
    for (Map.Entry<String, Integer> e : ax.entrySet()) hdrOut.append(", AT_").append(e.getKey()).append(" = ").append(e.getValue());
    hdrOut.append(" };\n#define NMV ").append(mvs.size()).append("u\n#define NSTR ").append(sorted.size()).append("u\n");
    if (sharded) {
      hdrOut.append("extern V AT[NATOMS + 1];\nextern uint32_t AT_mv_ix[NMV + 1];\nextern uint32_t AT_str_ix[NSTR + 1];\n");
      globOut.append("V AT[NATOMS + 1];\nuint32_t AT_mv_ix[NMV + 1];\nuint32_t AT_str_ix[NSTR + 1];\n");
    } else {
      hdrOut.append("static V AT[NATOMS + 1];\nstatic uint32_t AT_mv_ix[NMV + 1];\nstatic uint32_t AT_str_ix[NSTR + 1];\n");
    }
    for (String k : ax.keySet()) hdrOut.append("#define ").append(k).append(" AT[AT_").append(k).append("]\n");
    String mvBranch = mvs.isEmpty() ? "NATOMS" : "(_i < NMV ? AT_mv_ix[_i] : NATOMS)";
    String strBranch = sorted.isEmpty() ? "NATOMS" : "(_i < NSTR ? AT_str_ix[_i] : NATOMS)";
    hdrOut.append("static inline uint32_t AIX(V v) { uint32_t _i = v & VIDX; (void)_i; return ((v >> VKSHIFT) == K_MV) ? ").append(mvBranch).append(" : ").append(strBranch).append("; }\n");
    hdrOut.append("#define TRB(s, i) ({ V _tv = RV(s, i); _tv == VOOT ? truth((s)[NS + (i)]) : (int)_tv; })\n");
    hdrOut.append("#define TRI(s, i, lo) ({ V _tv = RV(s, i); _tv == VOOT ? int_of((s)[NS + (i)]) : (int64_t)_tv + (lo); })\n");
    hdrOut.append("#define TRC(s, i) ({ V _tv = RV(s, i); if (_tv == VOOT) tl_oot(tl_spec.slotnames[i]); _tv; })\n");
    hdrOut.append("#define BXV(s, i, e) ({ V _v = RV(s, i); _v == VOOT ? (s)[NS + (i)] : (e); })\n");
    hdrOut.append("static inline V tl_ubb(V v, V *sd) { TLC(TLC_UNBOX); if (v == VTRUE || v == VFALSE) return v; *sd = v; return VOOT; }\n");
    hdrOut.append("static inline V tl_rawi(int64_t x, int64_t lo, V *sd) { int64_t d = x - lo; if (d >= 0 && d < 0x7FFFFFFFll) return (V)d; *sd = v_int(x); return VOOT; }\n");
    hdrOut.append("static inline V tl_ubi(V v, int64_t lo, V *sd) { TLC(TLC_UNBOX); if (VK(v) == K_INT) { int64_t d = int_of(v) - lo; if (d >= 0 && d < 0x7FFFFFFFll) return (V)d; } *sd = v; return VOOT; }\n");
    hdrOut.append("static inline V tl_ube(V v, V *sd) { TLC(TLC_UNBOX); uint32_t k = VK(v); if (k == K_STR || k == K_MV) { uint32_t r = AIX(v); if (r < NATOMS && AT[r] == v) return r; } *sd = v; return VOOT; }\n");
    hdrOut.append("static inline V tl_ubm(V v, const V *u, uint32_t n, V *sd) { TLC(TLC_UNBOX); V r = tl_munbox(v, u, n); if (r == VOOT) *sd = v; return r; }\n");
    if (!sorted.isEmpty()) {
      constDeclOut.append("static const char *const tl_str_names[] = {");
      for (int r = 0; r < sorted.size(); r++) constDeclOut.append(r > 0 ? ", " : "").append(cq(sorted.get(r)));
      constDeclOut.append("};\nstatic const uint32_t tl_str_ranks[] = {");
      for (int r = 0; r < sorted.size(); r++) constDeclOut.append(r > 0 ? ", " : "").append(strRanks[r]).append("u");
      constDeclOut.append("};\n");
    }
    if (!mvs.isEmpty()) {
      constDeclOut.append("static const char *const tl_mv_names[] = {");
      for (int r = 0; r < mvs.size(); r++) constDeclOut.append(r > 0 ? ", " : "").append(cq(mvs.get(r)));
      constDeclOut.append("};\nstatic const uint32_t tl_mv_ranks[] = {");
      for (int r = 0; r < mvs.size(); r++) constDeclOut.append(r > 0 ? ", " : "").append(mvRanks[r]).append("u");
      constDeclOut.append("};\n");
    }
    if (!sorted.isEmpty() || !mvs.isEmpty()) {
      atomInit.append("  tl_init_atoms(").append(sorted.isEmpty() ? "NULL, NULL" : "tl_str_names, tl_str_ranks").append(", ").append(sorted.size()).append("u, ")
              .append(mvs.isEmpty() ? "NULL, NULL" : "tl_mv_names, tl_mv_ranks").append(", ").append(mvs.size()).append("u, AT, AT_mv_ix, AT_str_ix);\n");
    }
    hdrOut.append("#define BXG(s, i, f) ({ V _g = RV(s, i); _g == VOOT ? (s)[NS + (i)] : f((s) + (i)); })\n");
    BitSet hdrUv = new BitSet(), hdrUs = new BitSet(), hdrUp = new BitSet(), hdrUa = new BitSet(), hdrUb = new BitSet();
    if (sharded) scanUsedUnivs(tqInlineB, univByHid, hdrUv, hdrUs, hdrUp, hdrUa, hdrUb);
    List<Univ> sortedUnivs = new ArrayList<>(univs);
    sortedUnivs.sort(Comparator.comparing(u -> u.hid));
    String gPfx = sharded ? "" : "static ";
    for (Univ u : sortedUnivs) {
      String id = u.hid;
      boolean isAtoms = !u.ints && u.comps == null && u.vals == null;
      boolean needB = u.n <= 8 && ub.get(u.id);
      boolean needS = us.get(u.id);
      boolean needV = uv.get(u.id) || needB || needS;
      boolean needP = isAtoms && up.get(u.id);
      boolean needA = isAtoms && (ua.get(u.id) || needP || (needV && u.n > 0));
      if (!needV && !needS && !needP && !needA && !needB) continue;
      if (needA) {
        StringBuilder def = new StringBuilder(gPfx).append("const uint32_t ").append(id).append("a[").append(Math.max(1, u.n)).append("] = {");
        for (int k = 0; k < u.n; k++) def.append(k > 0 ? ", " : "").append("AT_").append(u.at.get(k));
        def.append(u.n == 0 ? "0" : "").append("};\n");
        if (sharded) {
          globOut.append(def);
          String ext = "extern const uint32_t " + id + "a[" + Math.max(1, u.n) + "];\n";
          if (hdrUa.get(u.id)) hdrOut.append(ext);
          else symDecl.put(id + "a", ext);
        } else hdrOut.append(def);
      }
      if (needV) {
        String def = gPfx + "V " + id + "v[" + Math.max(1, u.n) + "];\n";
        if (sharded) {
          globOut.append(def);
          String ext = "extern V " + id + "v[" + Math.max(1, u.n) + "];\n";
          if (hdrUv.get(u.id)) hdrOut.append(ext);
          else symDecl.put(id + "v", ext);
        } else hdrOut.append(def);
        if (u.ints && u.n > 0) {
          tc.append("  for (int k = 0; k < ").append(u.n).append("; k++) ").append(id).append("v[k] = v_int(").append(u.lo).append("ll + k);\n");
        } else if (isAtoms && u.n > 0) {
          tc.append("  for (int k = 0; k < ").append(u.n).append("; k++) ").append(id).append("v[k] = AT[").append(id).append("a[k]];\n");
        } else {
          for (int k = 0; k < u.n; k++) tc.append("  ").append(id).append("v[").append(k).append("] = ").append(u.elem(k)).append(";\n");
          if (u.vals != null) tc.append("  tl_sort_univ(").append(id).append("v, ").append(u.n).append(");\n");
        }
      }
      if (needS) {
        String def = gPfx + "V " + id + "s;\n";
        if (sharded) {
          globOut.append(def);
          String ext = "extern V " + id + "s;\n";
          if (hdrUs.get(u.id)) hdrOut.append(ext);
          else symDecl.put(id + "s", ext);
        } else hdrOut.append(def);
        tc.append("  ").append(id).append("s = ").append(u.n == 0 ? "mk_set_sorted(NULL, 0)" : "mk_set_sorted(" + id + "v, " + u.n + ")").append(";\n");
      }
      if (needP) {
        String def = gPfx + "int " + id + "p[NATOMS + 1];\n";
        if (sharded) {
          globOut.append(def);
          String ext = "extern int " + id + "p[NATOMS + 1];\n";
          if (hdrUp.get(u.id)) hdrOut.append(ext);
          else symDecl.put(id + "p", ext);
        } else hdrOut.append(def);
        tc.append("  for (int k = 0; k <= NATOMS; k++) ").append(id).append("p[k] = -1;\n");
        if (u.n > 0) tc.append("  for (int k = 0; k < ").append(u.n).append("; k++) ").append(id).append("p[").append(id).append("a[k]] = k;\n");
      }
      if (needB) {
        String def = gPfx + "V " + id + "b[" + (1 << u.n) + "];\n";
        if (sharded) {
          globOut.append(def);
          String ext = "extern V " + id + "b[" + (1 << u.n) + "];\n";
          if (hdrUb.get(u.id)) hdrOut.append(ext);
          else symDecl.put(id + "b", ext);
        } else hdrOut.append(def);
        tc.append("  for (uint32_t m = 0; m < ").append(1 << u.n).append("u; m++) ").append(id).append("b[m] = tl_mbox(m, ").append(id).append("v, ").append(u.n).append(");\n");
      }
    }
    List<PackU> sortedPackUs = new ArrayList<>(packUs);
    sortedPackUs.sort(Comparator.comparing(pu -> pu.hid));
    for (PackU pu : sortedPackUs) {
      String id = pu.hid;
      if (sharded) {
        globOut.append("V ").append(id).append("v[").append(Math.max(1, pu.n)).append("];\n");
        hdrOut.append("extern V ").append(id).append("v[").append(Math.max(1, pu.n)).append("];\n");
      } else {
        hdrOut.append("static V ").append(id).append("v[").append(Math.max(1, pu.n)).append("];\n");
      }
      int idx = 0;
      for (long iv : pu.ints) tc.append("  ").append(id).append("v[").append(idx++).append("] = v_int(").append(iv).append("ll);\n");
      if (!pu.atoms.isEmpty()) {
        if (pu.atoms.size() > 2) {
          if (sharded) {
            globOut.append("int ").append(id).append("p[NATOMS + 1];\n");
            hdrOut.append("extern int ").append(id).append("p[NATOMS + 1];\n");
          } else {
            hdrOut.append("static int ").append(id).append("p[NATOMS + 1];\n");
          }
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
      hdrOut.append("TL_HOT static inline __attribute__((always_inline)) int ").append(id).append("_idx(V v) {\n");
      if (pu.atoms.size() > 0 && pu.atoms.size() <= 2) {
        int ai = pu.ints.size();
        for (String a : pu.atoms) hdrOut.append("  if (v == ").append(a).append(") return ").append(ai++).append(";\n");
      }
      if (!pu.ints.isEmpty()) {
        hdrOut.append("  if ((v >> 27) == (K_INT << 1)) {\n    int64_t _x = (int64_t)((int32_t)((v & 0x07FFFFFFu) << 5) >> 5);\n");
        if (pu.contig) {
          hdrOut.append("    uint64_t _d = (uint64_t)(_x - ").append(pu.lo).append("ll);\n    return _d < ").append(pu.ints.size()).append("ull ? (int)_d : -1;\n");
        } else {
          hdrOut.append("    switch (_x) {\n");
          for (int k = 0; k < pu.ints.size(); k++) hdrOut.append("    case ").append(pu.ints.get(k)).append("ll: return ").append(k).append(";\n");
          hdrOut.append("    default: return -1;\n    }\n");
        }
        hdrOut.append("  }\n");
      }
      if (pu.atoms.size() > 2) {
        hdrOut.append("  uint32_t _k = VK(v);\n  if (_k == K_STR || _k == K_MV) {\n    uint32_t _r = AIX(v);\n    if (_r < NATOMS && AT[_r] == v) return ").append(id).append("p[_r];\n  }\n");
      }
      if (pu.falseIdx >= 0) hdrOut.append("  if (v == VFALSE) return ").append(pu.falseIdx).append(";\n");
      if (pu.trueIdx >= 0) hdrOut.append("  if (v == VTRUE) return ").append(pu.trueIdx).append(";\n");
      hdrOut.append("  return -1;\n}\n");
    }
    hdrOut.append(renderLayDecls(sharded));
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
    return t.k == TE ? "(V)" + t.fixed.hid + "p[" + raw + "]" : raw;
  }

  void permPackLay(Lay l, String src, int dst, int[] wi, int[] sh, int[] bits, StringBuilder o) {
    switch (l.kind) {
    case LLEAF: {
      if (bits[dst] <= 0) return;
      String expr;
      if (l.t.k == TE && l.t.fixed.hasMv()) expr = "(V)" + l.t.fixed.hid + "p[SPA[(size_t)p * NATOMS + (" + src + ")[0]]]";
      else if (l.t.k == TE) expr = "(V)" + l.t.fixed.hid + "p[(" + src + ")[0]]";
      else if (l.t.k == TS && l.t.fixed.hasMv()) {
        upUnivs.add(l.t.fixed);
        if (l.t.fixed.n <= 8) {
          pmUnivs.add(l.t.fixed);
          expr = "UPM_" + l.t.fixed.hid + "[((size_t)p << " + l.t.fixed.n + ") | (" + src + ")[0]]";
        } else {
          expr = "tl_pmask(UP_" + l.t.fixed.hid + " + (size_t)p * " + l.t.fixed.n + ", (" + src + ")[0])";
        }
      } else expr = "(" + src + ")[0]";
      int pos = wi[dst] * 32 + sh[dst];
      o.append("    cur |= (uint64_t)(").append(expr).append(") << ").append(pos).append(";\n");
      return;
    }
    case LFCN: {
      if (l.dom.hasMv()) upUnivs.add(l.dom);
      for (int q = 0; q < l.dom.n; q++) {
        String k = l.dom.hasMv() ? "UPI_" + l.dom.hid + "[(size_t)p * " + l.dom.n + " + " + q + "]" : Integer.toString(q);
        permPackLay(l.el, "(" + src + " + (" + k + ") * " + l.el.n + ")", dst + q * l.el.n, wi, sh, bits, o);
      }
      return;
    }
    default:
      for (int i = 0; i < l.fl.size(); i++) permPackLay(l.fl.get(i), "(" + src + " + " + l.foff(i) + ")", dst + l.foff(i), wi, sh, bits, o);
    }
  }

  String filtKey(int v) {
    Ty t = vty[v];
    return t.k == TE ? "(uint32_t)" + t.fixed.hid + "p[s[" + vbase[v] + "]]" : "s[" + vbase[v] + "]";
  }

  String filtImg(int v, String idx) {
    Ty t = vty[v];
    return t.k == TE ? "SPA[(size_t)p * NATOMS + " + t.fixed.hid + "a[" + idx + "]]" : "UPM_" + t.fixed.hid + "[((size_t)p << " + t.fixed.n + ") | " + idx + "]";
  }

  String symCanon(Ty[] st, int[] wi, int[] sh, int[] bits, int nbox, int nw, boolean sharded) {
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
      if (!agg(i) && vty[i] == null) {
        boxSlots.add(vbase[i]);
      } else {
        hasCheap = true;
        Lay ly = agg(i) ? vlay[i] : new Lay(LLEAF, vty[i], null, null, null, null, 1, null, true);
        permLay(ly, src, dst, f, false);
        permLay(ly, src, dst, f0, true);
      }
    }
    boolean hasBox = !boxSlots.isEmpty(), twoPass = hasCheap && hasBox;
    StringBuilder boxCols = new StringBuilder();
    for (int sl : boxSlots) {
      boxCols.append("  if (_nc == 1) { best[").append(sl).append("] = tl_sym_perm(_cands[0], s[").append(sl).append("]); } else {\n")
             .append("    V _mn = UINT32_MAX; uint32_t _n2 = 0;\n")
             .append("    for (uint32_t _ci = 0; _ci < _nc; _ci++) { int p = _cands[_ci]; V _v = tl_sym_perm(p, s[").append(sl).append("]); if (_v < _mn) { _mn = _v; _cands[0] = p; _n2 = 1; } else if (_v == _mn) _cands[_n2++] = p; }\n")
             .append("    best[").append(sl).append("] = _mn; _nc = _n2;\n  }\n");
    }
    String fkExpr = nfilt == 0 ? null : nfilt == 1 ? filtKey(filt[0]) : filtKey(filt[0]) + " * " + symFiltCard(filt[1]) + "u + " + filtKey(filt[1]);
    StringBuilder cb = new StringBuilder("TL_HOT " + (sharded ? "" : "static ") + "void tl_canon_t(V *s) {\n  int np = SYM_NP;\n  if (np <= 0) return;\n  V best[NS], cur[NS];\n");
    if (nfilt > 0) {
      cb.append("  uint32_t _fk = ").append(fkExpr).append(";\n");
      for (int k = 0; k < nfilt; k++)
        cb.append("  best[").append(vbase[filt[k]]).append("] = cur[").append(vbase[filt[k]]).append("] = SYM_FB").append(k).append("[_fk];\n");
    }
    cb.append(invInit);
    if (hasCheap || hasBox) {
      if (nfilt > 0) cb.append("  uint32_t _foff = SYM_FOFF[_fk], _flen = SYM_FLEN[_fk];\n");
      if (hasBox) cb.append("  int _cands[np]; uint32_t _nc = ").append(twoPass ? "0" : (nfilt > 0 ? "_flen" : "(uint32_t)np")).append(";\n");
      if (hasCheap) {
        cb.append(nfilt > 0 ? "  if (_flen) { int p = SYM_FLIST[_foff];\n" : "  { int p = 0;\n").append(f0);
        if (twoPass) cb.append("    _cands[_nc++] = p;\n");
        cb.append("  }\n").append(nfilt > 0 ? "  for (uint32_t _fi = 1; _fi < _flen; _fi++) {\n    int p = SYM_FLIST[_foff + _fi];\n" : "  for (int p = 1; p < np; p++) {\n");
        cb.append("    int lt = 0;\n").append(f);
        cb.append("    if (lt) { memcpy(best, cur, sizeof best);").append(twoPass ? " _nc = 0;" : "").append(" }\n");
        if (twoPass) cb.append("    _cands[_nc++] = p;\n");
        cb.append("  next_p: ;\n  }\n");
      } else {
        cb.append(nfilt > 0 ? "  for (uint32_t _fi = 0; _fi < _flen; _fi++) _cands[_fi] = SYM_FLIST[_foff + _fi];\n" : "  for (int p = 0; p < np; p++) _cands[p] = p;\n");
      }
      if (hasBox) cb.append(boxCols);
    }
    cb.append("  memcpy(s, best, sizeof best);\n}\n");
    boolean canPack = nbox == 0 && nw >= 1 && nw <= 2 && !hasBox;
    for (int i = 0; i < vars.length && canPack; i++) if (agg(i) && !laySmallDom(vlay[i])) canPack = false;
    hasCanonPack = canPack;
    if (canPack) {
      StringBuilder cp = new StringBuilder("TL_HOT " + (sharded ? "" : "static ") + "int tl_canon_pack(const V *s, uint32_t *w) {\n");
      for (int j = 0; j < nslots; j++) {
        Ty t = st[j];
        cp.append("  { V r = s[").append(j).append("]; ");
        switch (t.k) {
        case TB: cp.append("if (r > 1u) return 0; }\n"); break;
        case TI: cp.append("if (r > ").append(t.hi - t.lo).append("u) return 0; }\n"); break;
        case TE: cp.append("if (r >= NATOMS || ").append(t.fixed.hid).append("p[r] < 0) return 0; }\n"); break;
        default: cp.append("if (r >> ").append(t.fixed.n).append(") return 0; }\n");
        }
      }
      cp.append("  int np = SYM_NP;\n  if (np <= 0) return tl_pack(s, w);\n  uint64_t base = 0;\n");
      if (nfilt > 0) {
        cp.append("  uint32_t _fk = ").append(fkExpr).append(";\n");
        for (int k = 0; k < nfilt; k++) {
          int sl = vbase[filt[k]];
          if (bits[sl] > 0) cp.append("  base |= (uint64_t)(").append(packFieldExpr(vty[filt[k]], "SYM_FB" + k + "[_fk]")).append(") << ").append(wi[sl] * 32 + sh[sl]).append(";\n");
        }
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
      String resVar = "base";
      if (pf.length() > 0) {
        resVar = "best";
        cp.append("  uint64_t best = UINT64_MAX;\n");
        if (nfilt > 0) cp.append("  uint32_t _foff = SYM_FOFF[_fk], _flen = SYM_FLEN[_fk];\n  for (uint32_t _fi = 0; _fi < _flen; _fi++) {\n    int p = SYM_FLIST[_foff + _fi];\n");
        else cp.append("  for (int p = 0; p < np; p++) {\n");
        cp.append("    uint64_t cur = base;\n").append(pf).append("    if (cur < best) best = cur;\n  }\n");
      }
      cp.append("  w[0] = (uint32_t)").append(resVar).append(";\n");
      if (nw == 2) cp.append("  w[1] = (uint32_t)(").append(resVar).append(" >> 32);\n");
      cb.append(cp).append("  return 1;\n}\n");
    }
    boolean keepSpa = mentions(cb, "SPA");
    boolean buildSpa = keepSpa || (nfilt >= 1 && vty[filt[0]].k == TE) || (nfilt == 2 && vty[filt[1]].k == TE);
    boolean needFlist = mentions(cb, "SYM_FLIST");
    StringBuilder o = new StringBuilder("static int SYM_NP;\n");
    if (keepSpa) o.append("static uint32_t *SPA;\n");
    for (Univ u : upUnivs) {
      if (mentions(cb, "UP_" + u.hid)) o.append("static int *UP_").append(u.hid).append(";\n");
      if (mentions(cb, "UPI_" + u.hid)) o.append("static int *UPI_").append(u.hid).append(";\n");
    }
    for (Univ u : pmUnivs) if (mentions(cb, "UPM_" + u.hid)) o.append("static V *UPM_").append(u.hid).append(";\n");
    if (nfilt > 0) {
      int nc = nfilt == 1 ? symFiltCard(filt[0]) : symFiltCard(filt[0]) * symFiltCard(filt[1]);
      if (needFlist) o.append("static uint32_t SYM_FOFF[").append(nc).append("], SYM_FLEN[").append(nc).append("];\n");
      for (int k = 0; k < nfilt; k++) o.append("static V SYM_FB").append(k).append("[").append(nc).append("];\n");
      if (needFlist) o.append("static int *SYM_FLIST;\n");
    }
    o.append("static inline __attribute__((unused)) V tl_pmask(const int *up, V m) { V r = 0; while (m) { r |= 1u << up[__builtin_ctz(m)]; m &= m - 1; } return r; }\n");
    o.append(sharded ? "void tl_sym_tables(void) {\n  int np = SYM_NP = tl_sym_nperms();\n" : "static void tl_sym_tables(void) {\n  int np = SYM_NP = tl_sym_nperms();\n");
    if (buildSpa) {
      o.append(keepSpa ? "  SPA" : "  uint32_t *SPA").append(" = malloc((size_t)(np > 0 ? np : 1) * NATOMS * sizeof(uint32_t));\n");
      o.append("  for (int p = 0; p < np; p++) for (uint32_t a = 0; a < NATOMS; a++) { V e = tl_sym_perm(p, AT[a]); uint32_t k = VK(e); SPA[(size_t)p * NATOMS + a] = (k == K_STR || k == K_MV) && AIX(e) < NATOMS && AT[AIX(e)] == e ? AIX(e) : 0xFFFFFFFFu; }\n");
    }
    List<String> localFrees = new ArrayList<>();
    if (buildSpa && !keepSpa) localFrees.add("SPA");
    for (Univ u : upUnivs) {
      String id = u.hid;
      boolean keepUp = mentions(cb, "UP_" + id), keepUpi = mentions(cb, "UPI_" + id);
      boolean buildUpm = (pmUnivs.contains(u) && mentions(cb, "UPM_" + id)) || (nfilt >= 1 && vty[filt[0]].k == TS && vty[filt[0]].fixed == u) || (nfilt == 2 && vty[filt[1]].k == TS && vty[filt[1]].fixed == u);
      boolean needUp = keepUp || buildUpm;
      if (needUp) {
        o.append(keepUp ? "  UP_" : "  int *UP_").append(id).append(" = malloc((size_t)(np > 0 ? np : 1) * ").append(u.n).append(" * sizeof(int));\n");
        if (!keepUp) localFrees.add("UP_" + id);
      }
      if (keepUpi) o.append("  UPI_").append(id).append(" = malloc((size_t)(np > 0 ? np : 1) * ").append(u.n).append(" * sizeof(int));\n");
      o.append("  for (int p = 0; p < np; p++) for (uint32_t k = 0; k < ").append(u.n).append("u; k++) { V e = tl_sym_perm(p, ").append(id).append("v[k]); uint32_t q = 0; while (q < ").append(u.n).append("u && !veq(").append(id).append("v[q], e)) q++; if (q == ").append(u.n).append("u) {");
      for (String lf : localFrees) o.append(" free(").append(lf).append(");");
      o.append(" tl_fail(75, \"a symmetry permutation leaves the type of a state variable\"); }");
      if (needUp) o.append(" UP_").append(id).append("[(size_t)p * ").append(u.n).append(" + k] = (int)q;");
      if (keepUpi) o.append(" UPI_").append(id).append("[(size_t)p * ").append(u.n).append(" + q] = (int)k;");
      o.append(" }\n");
    }
    for (Univ u : pmUnivs) {
      String id = u.hid;
      boolean keepUpm = mentions(cb, "UPM_" + id);
      boolean buildUpm = keepUpm || (nfilt >= 1 && vty[filt[0]].k == TS && vty[filt[0]].fixed == u) || (nfilt == 2 && vty[filt[1]].k == TS && vty[filt[1]].fixed == u);
      if (!buildUpm) continue;
      o.append(keepUpm ? "  UPM_" : "  V *UPM_").append(id).append(" = malloc((size_t)(np > 0 ? np : 1) * ").append(1 << u.n).append("u * sizeof(V));\n");
      if (!keepUpm) localFrees.add("UPM_" + id);
      o.append("  for (int p = 0; p < np; p++) for (uint32_t m = 0; m < ").append(1 << u.n).append("u; m++) UPM_").append(id).append("[((size_t)p << ").append(u.n).append(") | m] = tl_pmask(UP_").append(id).append(" + (size_t)p * ").append(u.n).append(", m);\n");
    }
    if (nfilt > 0) {
      int c0 = symFiltCard(filt[0]), c1 = nfilt == 2 ? symFiltCard(filt[1]) : 1;
      String img0 = filtImg(filt[0], "x0"), img1 = nfilt == 2 ? filtImg(filt[1], "x1") : null;
      if (needFlist) o.append("  SYM_FLIST = malloc((size_t)(np > 0 ? np : 1) * ").append(c0 * c1).append(" * sizeof(int));\n  uint32_t _fw = 0;\n");
      o.append("  for (uint32_t x0 = 0; x0 < ").append(c0).append("u; x0++)");
      if (nfilt == 2) o.append(" for (uint32_t x1 = 0; x1 < ").append(c1).append("u; x1++)");
      o.append(" {\n    uint32_t _fk = ").append(nfilt == 2 ? "x0 * " + c1 + "u + x1" : "x0").append(";\n");
      o.append("    V b0 = 0xFFFFFFFFu").append(nfilt == 2 ? ", b1 = 0xFFFFFFFFu" : "").append(";\n");
      if (nfilt == 2) o.append("    for (int p = 0; p < np; p++) { V v0 = ").append(img0).append(", v1 = ").append(img1).append("; if (v0 < b0 || (v0 == b0 && v1 < b1)) { b0 = v0; b1 = v1; } }\n    SYM_FB0[_fk] = b0; SYM_FB1[_fk] = b1;");
      else o.append("    for (int p = 0; p < np; p++) { V v0 = ").append(img0).append("; if (v0 < b0) b0 = v0; }\n    SYM_FB0[_fk] = b0;");
      if (needFlist) {
        o.append(" SYM_FOFF[_fk] = _fw;\n    for (int p = 0; p < np; p++) if (").append(img0).append(" == b0");
        if (nfilt == 2) o.append(" && ").append(img1).append(" == b1");
        o.append(") SYM_FLIST[_fw++] = p;\n    SYM_FLEN[_fk] = _fw - SYM_FOFF[_fk];\n");
      } else o.append("\n");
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
          expr = "UPM_" + l.t.fixed.hid + "[((size_t)p << " + l.t.fixed.n + ") | (" + src + ")[0]]";
        } else {
          expr = "tl_pmask(UP_" + l.t.fixed.hid + " + (size_t)p * " + l.t.fixed.n + ", (" + src + ")[0])";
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
          String k = l.dom.hasMv() ? "UPI_" + l.dom.hid + "[(size_t)p * " + l.dom.n + " + " + q + "]" : Integer.toString(q);
          permLay(l.el, "(" + src + " + (" + k + ") * " + l.el.n + ")", "(" + dst + " + " + (q * l.el.n) + ")", o, first);
        }
        return;
      }
      String q = nm("_q"), k = q;
      if (l.dom.hasMv()) k = "UPI_" + l.dom.hid + "[(size_t)p * " + l.dom.n + " + " + q + "]";
      o.append("    for (uint32_t ").append(q).append(" = 0; ").append(q).append(" < ").append(l.dom.n).append("u; ").append(q).append("++) {\n");
      permLay(l.el, "(" + src + " + (" + k + ") * " + l.el.n + ")", "(" + dst + " + " + q + " * " + l.el.n + ")", o, first);
      o.append("    }\n");
      return;
    }
    default:
      for (int i = 0; i < l.fl.size(); i++) permLay(l.fl.get(i), "(" + src + " + " + l.foff(i) + ")", "(" + dst + " + " + l.foff(i) + ")", o, first);
    }
  }

  void slotMeta(Lay l, List<Ty> tys, List<PackU> packs) {
    if (l.kind == LLEAF) { tys.add(l.t); if (packs != null) packs.add(l.packU); return; }
    if (l.kind == LFCN) { for (int i = 0; i < l.dom.n; i++) slotMeta(l.el, tys, packs); return; }
    for (Lay f : l.fl) slotMeta(f, tys, packs);
  }

  static void packSlotCheck(StringBuilder pk, int j, Ty t, PackU pu) {
    if (pu != null) {
      pk.append("  { int _px = ").append(pu.hid).append("_idx(s[").append(j).append("]); if (_px < 0) return 0; V r = (V)_px; ");
      return;
    }
    pk.append("  { V r = s[").append(j).append("]; ");
    switch (t.k) {
    case TB: pk.append("if (r > 1u) return 0; "); break;
    case TI: pk.append("if (r > ").append(t.hi - t.lo).append("u) return 0; "); break;
    case TE: pk.append("if (r >= NATOMS) return 0; r = (V)").append(t.fixed.hid).append("p[r]; if (r == VNONE) return 0; "); break;
    default: pk.append("if (r >> ").append(t.fixed.n).append(") return 0; ");
    }
  }

  static String unpackVal(Ty t, PackU pu, String rv) {
    return pu != null ? pu.hid + "v[" + rv + "]" : (t.k == TE ? t.fixed.hid + "a[" + rv + "]" : rv);
  }

  int lastNw;

  String typedPost(StringBuilder invbB, boolean sym, StringBuilder o, boolean sharded) {
    Ty[] st = new Ty[nslots];
    PackU[] sp = new PackU[nslots];
    boolean[] ag = new boolean[nslots];
    for (int i = 0; i < vars.length; i++) {
      if (agg(i)) {
        List<Ty> l = new ArrayList<>();
        List<PackU> pl = new ArrayList<>();
        slotMeta(vlay[i], l, pl);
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
    String vPfx = sharded ? "" : "static ";
    StringBuilder pk = new StringBuilder("TL_HOT " + vPfx + "int tl_pack(const V *s, uint32_t *w) {\n");
    StringBuilder up = new StringBuilder("TL_HOT " + vPfx + "void tl_unpack(const uint32_t *w, V *s) {\n");
    int bw = 0;
    for (int j = 0; j < nslots; j++) {
      if (st[j] != null || sp[j] != null) continue;
      if (ag[j]) pk.append("  if (s[").append(j).append("] == VOOT) return 0;\n");
      pk.append("  w[").append(bw).append("] = s[").append(j).append("];\n");
      up.append("  s[").append(j).append("] = w[").append(bw).append("];\n");
      bw++;
    }
    if (mixedRadix) {
      pk.append("  uint32_t _acc = 0;\n");
      for (int j = 0; j < nslots; j++) {
        if (st[j] == null && sp[j] == null) continue;
        packSlotCheck(pk, j, st[j], sp[j]);
        if (j == firstTyped) pk.append("_acc = r; }\n");
        else if (card[j] > 1) pk.append("_acc = _acc * ").append(card[j]).append("u + r; }\n");
        else pk.append("}\n");
      }
      pk.append("  w[").append(nb).append("] = _acc;\n");
      up.append("  uint32_t _acc = w[").append(nb).append("];\n");
      for (int j = nslots - 1; j >= 0; j--) {
        if (st[j] == null && sp[j] == null) continue;
        String rv = j == firstTyped ? "_acc" : card[j] > 1 ? "_r" : "0u";
        if (j != firstTyped && card[j] > 1) up.append("  { uint32_t _r = _acc % ").append(card[j]).append("u; _acc /= ").append(card[j]).append("u; ");
        else up.append("  ");
        up.append("s[").append(j).append("] = ").append(unpackVal(st[j], sp[j], rv)).append(j != firstTyped && card[j] > 1 ? "; }\n" : ";\n");
      }
    } else {
      for (int k = nb; k < nw; k++) pk.append("  w[").append(k).append("] = 0;\n");
      for (int j = 0; j < nslots; j++) {
        if (st[j] == null && sp[j] == null) continue;
        String m = Long.toString((1L << bits[j]) - 1) + "u", word = "w[" + wi[j] + "]";
        packSlotCheck(pk, j, st[j], sp[j]);
        if (bits[j] > 0) pk.append(word).append(" |= r << ").append(sh[j]).append("; ");
        pk.append("}\n");
        String fld = bits[j] > 0 ? "((" + word + " >> " + sh[j] + ") & " + m + ")" : "0u";
        up.append("  s[").append(j).append("] = ").append(unpackVal(st[j], sp[j], fld)).append(";\n");
      }
    }
    StringBuilder bx = new StringBuilder(vPfx + "void tl_boxall(const V *s, V *b) {\n");
    for (int i = 0; i < vars.length; i++) {
      int sl = vbase[i];
      if (agg(i)) bx.append("  b[").append(i).append("] = s[").append(sl).append("] == VNONE ? VNONE : BXG(s, ").append(sl).append(", ").append(lb(vlay[i])).append(");\n");
      else if (typed(i)) bx.append("  b[").append(i).append("] = s[").append(sl).append("] == VNONE ? VNONE : BXV(s, ").append(sl).append(", ").append(boxRaw(i, "_v")).append(");\n");
      else bx.append("  b[").append(i).append("] = s[").append(sl).append("];\n");
    }
    StringBuilder ru = new StringBuilder(vPfx + "int tl_reunbox(V *s) {\n  int chg = 0;\n");
    for (int i = 0; i < vars.length; i++) {
      int b = vbase[i];
      if (agg(i)) {
        layIds(vlay[i]);
        Lay l = vlay[i];
        int n = l.kind == LFCN ? l.dom.n : l.fn.size();
        ru.append("  if (s[").append(b).append("] == VOOT) {\n    V v = s[NS + ").append(b).append("], ov = v;\n");
        ru.append("    if (VK(v) == K_LAZY) v = tl_force_fin_lazy(v);\n");
        ru.append("    if (VLAZYF(v)) {\n      V _d = tl_lazy_dom_force(v, ").append(n).append("u);\n      if (_d != VNONE) {\n        int _ok = 1;\n");
        if (l.kind == LFCN) {
          String d = l.dom.hid + "v";
          ru.append("        for (uint32_t _i = 0; _i < ").append(n).append("u; _i++) if (VD(_d)[_i] != ").append(d).append("[_i]").append(l.dom.comps != null ? " && !veq_safe(VD(_d)[_i], " + d + "[_i])" : "").append(") { _ok = 0; break; }\n");
        } else {
          for (int fi = 0; fi < n; fi++)
            ru.append("        if (VD(_d)[").append(fi).append("] != ").append(l.fn.get(fi)).append(") _ok = 0;\n");
        }
        ru.append("        if (_ok) v = fcn_force(v);\n      }\n    }\n");
        ru.append("    if (!VLAZYF(v)) v = tl_force_fin_deep(v);\n");
        ru.append("    if (v != ov) {\n      s[NS + ").append(b).append("] = v;\n      V _lt[").append(l.n).append("];\n      if (LU_").append(l.hid).append("(v, _lt)) { memcpy(s + ").append(b).append(", _lt, ").append(l.n).append(" * sizeof(V)); s[NS + ").append(b).append("] = VNONE; chg = 1; }\n    }\n  }\n");
      } else if (vpack != null && vpack[i] != null) {
        ru.append("  if (VK(s[").append(b).append("]) == K_LAZY) {\n    V nv = tl_force_fin_lazy(s[").append(b).append("]);\n    if (nv != s[").append(b).append("]) { s[").append(b).append("] = tl_persist(nv); chg = 1; }\n  }\n");
      } else if (typed(i)) {
        ru.append("  if (s[").append(b).append("] == VOOT) {\n    V v = s[NS + ").append(b).append("];\n");
        ru.append("    if (VK(v) == K_LAZY) {\n      V nv = tl_force_fin_lazy(v);\n      if (nv != v) {\n        s[NS + ").append(b).append("] = nv;\n        V _sd = VNONE;\n        V _r = ").append(unboxT(vty[i], "nv", "_sd")).append(";\n        if (_r != VOOT) { s[").append(b).append("] = _r; s[NS + ").append(b).append("] = VNONE; chg = 1; }\n      }\n    }\n  }\n");
      }
    }
    ru.append("  return chg;\n}\n");
    o.append(renderLayBodies(sharded));
    o.append(pk).append("  return 1;\n}\n").append(up).append("}\n").append(bx).append("}\n").append(ru);
    if (sym) o.append(symCanon(st, wi, sh, bits, nb, nw, sharded));
    o.append(vPfx).append("int tl_invb(V *s0) {\n  V *s1 = NULL; (void)s1;\n").append(invbB).append("  return -1;\n}\n");
    o.append(vPfx).append("const unsigned char tl_typed[] = {");
    for (int j = 0; j < nslots; j++) o.append(st[j] != null || sp[j] != null ? "1, " : "0, ");
    o.append("};\n");
    lastNw = nw;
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
    String hid;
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
      case LLEAF: return t == null ? (packU == null ? "B" : "P" + packU.hid) : "T" + t.key();
      case LFCN: return "F" + dom.hid + "(" + el.key() + ")";
      default: {
        Integer[] ord = new Integer[fn.size()];
        for (int i = 0; i < ord.length; i++) ord[i] = i;
        Arrays.sort(ord, Comparator.comparing(i -> fn.get(i)));
        StringBuilder b = new StringBuilder("R(");
        for (int i : ord) b.append(fn.get(i)).append(":").append(fl.get(i).key()).append(",");
        return b.append(")").toString();
      }
      }
    }
    String shapeKey() {
      switch (kind) {
      case LLEAF: return "L";
      case LFCN: return "F" + dom.hid + "(" + el.shapeKey() + ")";
      default: {
        Integer[] ord = new Integer[fn.size()];
        for (int i = 0; i < ord.length; i++) ord[i] = i;
        Arrays.sort(ord, Comparator.comparing(i -> fn.get(i)));
        StringBuilder b = new StringBuilder("R(");
        for (int i : ord) b.append(fn.get(i)).append(":").append(fl.get(i).shapeKey()).append(",");
        return b.append(")").toString();
      }
      }
    }
    String canonKey() {
      switch (kind) {
      case LLEAF: return key() + (exact ? "" : (packU != null ? ":P" : ":S" + astKey(src)));
      case LFCN: return "F" + dom.hid + "(" + el.canonKey() + ")";
      default: {
        Integer[] ord = new Integer[fn.size()];
        for (int i = 0; i < ord.length; i++) ord[i] = i;
        Arrays.sort(ord, Comparator.comparing(i -> fn.get(i)));
        StringBuilder b = new StringBuilder("R(");
        for (int i : ord) b.append(fn.get(i)).append(":").append(fl.get(i).canonKey()).append(",");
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

  @Override
  int bindMinLevel(Bind b) {
    if (b instanceof BLoc bl) return bl.l().arr.equals("s1") ? 2 : bl.l().arr.equals("s0") ? 1 : 0;
    return 0;
  }

  @Override
  String bindKey(Bind b, IdentityHashMap<Env, Boolean> active, int depth) {
    if (b instanceof BTyped bt) return "bt:" + (bt.v().t != null ? bt.v().t.key() : "") + ":" + (bt.v().c != null ? bt.v().c : "");
    if (b instanceof BLoc bl) return "bl:" + bl.l().lay.canonKey() + ":" + bl.l().arr + ":" + bl.l().off + ":" + bl.l().var + ":" + bl.l().chk;
    return super.bindKey(b, active, depth);
  }
  static final class Loc {
    final Lay lay;
    final String arr, off;
    final int var;
    final boolean chk;
    Loc(Lay lay, String arr, String off, int var, boolean chk) {
      this.lay = lay; this.arr = arr; this.off = off; this.var = var; this.chk = chk;
    }
  }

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
    for (Univ c : cs) { k.append(c.hid).append(","); n *= c.n; }
    String ks = k.toString();
    Univ u = univByKey.get(ks);
    if (u == null) {
      String hid = canonId(usedUnivSyms, "U_", ks);
      u = new Univ(univs.size(), hid, false, 0, n, null);
      u.comps = cs;
      univs.add(u);
      univByKey.put(ks, u);
      univByHid.put(hid, u);
    }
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
        tlc2.value.impl.Value sv = constEval(g[0]);
        Univ u = setUnivTS(sv, MAXVU);
        if (u != null) {
          boolean ex = !u.ints || sv instanceof IntervalValue || (sv instanceof SetEnumValue se && safeNormalize(se) && se.elems.size() == u.n);
          return new Lay(LLEAF, new Ty(TS, 0, 0, u, u), null, null, null, null, 1, s, ex);
        }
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
        if (e instanceof OpApplNode ka && ka.getOperator() instanceof OpDefNode kd && BuiltInOPs.getOpCode(kd.getName()) == OPCODE_tup && ka.getArgs().length == u.comps.size()) {
          boolean ok = true;
          for (int c = 0; c < u.comps.size() && ok; c++) {
            Univ cu = u.comps.get(c);
            TX tc = tv(ka.getArgs()[c], x);
            if (tc == null) ok = false;
            else if (cu.ints) ok = tc.t.k == TI && tc.t.lo >= cu.lo && tc.t.hi < cu.lo + cu.n;
            else ok = tc.t.k == TE && tc.t.el != null && cu.has(tc.t.el);
          }
          allIn[0] = ok && !x.primed && !x.init && s0Unsure == 0;
        }
        return pc;
      }
      return "tl_lpos(" + ev(e, x) + ", " + u.hid + "v, " + u.n + ")";
    }
    if (x.subst == null && levelOfNode(e) == 0 && stateFree(e, new HashSet<>()) && pure(e, new HashSet<>())) {
      tlc2.value.impl.Value cv = constEval(e);
      if (cv != null && valueSupported(cv)) {
        boolean found = false;
        for (tlc2.value.impl.Value v : u.vals) if (v.equals(cv)) { found = true; break; }
        if (!found) return "-1";
        allIn[0] = true;
        String key = u.hid + ":" + canonValKey(cv);
        String nm = genPosConst.get(key);
        if (nm == null) {
          nm = canonId(usedGpcSyms, "GPC_", key);
          genPosConst.put(key, nm);
          consts.append("  ").append(nm).append(" = tl_lpos(").append(emitConstSlot(cv, null)).append(", ").append(u.hid).append("v, ").append(u.n).append(");\n");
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
        tlc2.value.impl.Value cv = x.subst == null && levelOfNode(pa[1]) == 0 && stateFree(pa[1], new HashSet<>()) && pure(pa[1], new HashSet<>()) ? constEval(pa[1]) : null;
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
        List<String> fparts = new ArrayList<>(nf);
        for (int i = 0; i < nf; i++) fparts.add(fnames[i] + "=" + (i == dyn ? "*" : canonValKey(cvals[i])));
        Collections.sort(fparts);
        String ks = u.hid + ":" + dynU.hid + ":" + String.join(",", fparts);
        String tn = genPosTab.get(ks);
        if (tn == null) {
          tn = canonId(usedGptSyms, "GPT_", ks);
          genPosTab.put(ks, tn);
          gptSizes.put(tn, dynU.n);
          StringBuilder cb = new StringBuilder("  for (uint32_t _k = 0; _k < " + dynU.n + "u; _k++) { V _rk[" + nf + "], _rv[" + nf + "]; ");
          for (int i = 0; i < nf; i++) {
            cb.append("_rk[").append(i).append("] = ").append(str(UniqueString.uniqueStringOf(fnames[i]))).append("; ");
            cb.append("_rv[").append(i).append("] = ").append(i == dyn ? dynU.hid + "v[_k]" : emitConstSlot(cvals[i], null)).append("; ");
          }
          cb.append(tn).append("[_k] = tl_lpos(mk_rec_kv(_rk, _rv, ").append(nf).append("), ").append(u.hid).append("v, ").append(u.n).append("); }\n");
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
        allIn[0] = matched.size() == dynU.n && !x.primed && !x.init && s0Unsure == 0;
        String dp = directPos(dynU, dynExpr, x);
        if (dp != null) return tn + "[" + dp + "]";
        if (dynU.ints) return "({ int64_t _q = " + dynTx.c + " - " + dynU.lo + "ll; (_q >= 0 && _q < " + dynU.n + ") ? " + tn + "[_q] : -1; })";
        if (dynTx.c.startsWith("AT_")) return tn + "[" + dynU.pos(dynTx.c.substring(3)) + "]";
        return "({ int _q = " + dynU.hid + "p[" + dynTx.c + "]; _q >= 0 ? " + tn + "[_q] : -1; })";
      }
    }
    return "tl_lpos(" + ev(e, x) + ", " + u.hid + "v, " + u.n + ")";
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
    l.hid = canonId(usedLaySyms, "", l.canonKey());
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
    default: return "tl_ubm(" + v + ", " + t.fixed.hid + "v, " + t.fixed.n + ", &" + side + ")";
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

  String evNorm(ExprOrOpArgNode e, Ctx x) { return ev(e, x); }

  String lb(Lay l) { layIds(l); return "LB_" + l.hid; }

  boolean fastCompUniv(Univ cu) {
    return cu.ints || (cu.at != null && !hasTypedMv());
  }

  String posCompFast(List<Univ> comps, String[] kvs, String tpVar, String fallback) {
    StringBuilder cond = new StringBuilder();
    StringBuilder body = new StringBuilder();
    StringBuilder inB = new StringBuilder();
    String[] qs = new String[comps.size()];
    for (int i = 0; i < comps.size(); i++) {
      Univ cu = comps.get(i);
      String kv = kvs[i];
      if (i > 0) cond.append(" && ");
      qs[i] = nm("_q");
      if (cu.ints) {
        cond.append("VK(").append(kv).append(") == K_INT");
        body.append("uint64_t ").append(qs[i]).append(" = (uint64_t)int_of(").append(kv).append(") - (uint64_t)(").append(cu.lo).append("ll); ");
        if (i > 0) inB.append(" && ");
        inB.append(qs[i]).append(" < ").append(cu.n).append("ull");
      } else {
        cond.append("((VK(").append(kv).append(") == K_STR || VK(").append(kv).append(") == K_MV) && AIX(").append(kv).append(") < NATOMS && AT[AIX(").append(kv).append(")] == ").append(kv).append(")");
        body.append("int ").append(qs[i]).append(" = ").append(cu.hid).append("p[AIX(").append(kv).append(")]; ");
        if (i > 0) inB.append(" && ");
        inB.append(qs[i]).append(" >= 0");
      }
    }
    StringBuilder idx = new StringBuilder();
    for (int i = 0; i < comps.size(); i++) {
      if (i == 0) idx.append(qs[i]);
      else idx.insert(0, "(").append(") * ").append(comps.get(i).n).append("ll + ").append(qs[i]);
    }
    return "if (__builtin_expect(" + cond + ", 1)) { " + body + tpVar + " = (" + inB + ") ? (int)(" + idx + ") : -1; } else { " + tpVar + " = " + fallback + "; } ";
  }

  String posCode(Univ dom, ExprOrOpArgNode k, Ctx x) {
    String dp = directPos(dom, k, x);
    if (dp != null) return "(int)" + dp;
    if (dom.comps != null) {
      int m = dom.comps.size();
      boolean allFast = m > 0;
      for (Univ cu : dom.comps) if (!fastCompUniv(cu)) { allFast = false; break; }
      if (k instanceof OpApplNode ka && ka.getOperator() instanceof OpDefNode kd && BuiltInOPs.getOpCode(kd.getName()) == OPCODE_tup && ka.getArgs().length == m) {
        List<String> ps = new ArrayList<>();
        boolean allTyped = true;
        for (int i = 0; i < m; i++) {
          String p = posTyped(dom.comps.get(i), ka.getArgs()[i], x);
          if (p == null) { allTyped = false; break; }
          ps.add(p);
        }
        if (allTyped) {
          String tp = nm("_tp"), tq = nm("_tq");
          StringBuilder b = new StringBuilder("({ int " + tp + " = 0, " + tq + "; ");
          for (int i = 0; i < ps.size(); i++) b.append(tq).append(" = ").append(ps.get(i)).append("; if (").append(tq).append(" < 0) ").append(tp).append(" = -1; else if (").append(tp).append(" >= 0) ").append(tp).append(" = ").append(tp).append(" * ").append(dom.comps.get(i).n).append(" + ").append(tq).append("; ");
          return b.append(tp).append("; })").toString();
        }
        if (allFast) {
          String tp = nm("_tp"), ek = nm("_ek");
          String[] kvs = new String[m];
          StringBuilder b = new StringBuilder("({ ");
          Ctx cx = x;
          for (int i = 0; i < m; i++) {
            kvs[i] = nm("_kv");
            b.append("V ").append(kvs[i]).append(" = ").append(ev(ka.getArgs()[i], cx)).append("; ");
            cx = cx.live(kvs[i]);
          }
          b.append("int ").append(tp).append("; ");
          String fb = "({ V " + ek + "[" + m + "] = {" + String.join(", ", kvs) + "}; tl_lpos(mk_seq(" + ek + ", " + m + "), " + dom.hid + "v, " + dom.n + "); })";
          b.append(posCompFast(dom.comps, kvs, tp, fb));
          return b.append(tp).append("; })").toString();
        }
      } else if (allFast) {
        String tk = nm("_tk"), tp = nm("_tp");
        String[] kvs = new String[m];
        StringBuilder b = new StringBuilder("({ V " + tk + " = " + ev(k, x) + "; int " + tp + "; if (__builtin_expect(VK(" + tk + ") == K_FCN && VSEQ(" + tk + ") && VN(" + tk + ") == " + m + "u && !VLAZYF(" + tk + "), 1)) { ");
        for (int i = 0; i < m; i++) {
          kvs[i] = nm("_kv");
          b.append("V ").append(kvs[i]).append(" = VD(").append(tk).append(")[").append(m + i).append("]; ");
        }
        String fb = "tl_lpos(" + tk + ", " + dom.hid + "v, " + dom.n + ")";
        b.append(posCompFast(dom.comps, kvs, tp, fb)).append("} else { ").append(tp).append(" = ").append(fb).append("; } ").append(tp).append("; })");
        return b.toString();
      }
      return null;
    }
    String pt = posTyped(dom, k, x);
    if (pt != null) return pt;
    if (dom.ints) {
      String kv = nm("_kv"), q = nm("_q");
      return "({ V " + kv + " = " + ev(k, x) + "; __builtin_expect(VK(" + kv + ") == K_INT, 1) ? ({ uint64_t " + q + " = (uint64_t)int_of(" + kv + ") - (uint64_t)(" + dom.lo + "ll); " + q + " < " + dom.n + "ull ? (int)" + q + " : -1; }) : tl_lpos(" + kv + ", " + dom.hid + "v, " + dom.n + "); })";
    }
    return null;
  }

  String posTyped(Univ dom, ExprOrOpArgNode k, Ctx x) {
    String dp = directPos(dom, k, x);
    if (dp != null) return "(int)" + dp;
    TX t = tv(k, x);
    if (t == null) return null;
    if (!dom.ints && t.t.k == TE) {
      if (t.c.startsWith("AT_")) return Integer.toString(dom.pos(t.c.substring(3)));
      return dom.hid + "p[" + t.c + "]";
    }
    if (dom.ints && t.t.k == TI) return "({ uint64_t _q = (uint64_t)(" + t.c + ") - (uint64_t)(" + dom.lo + "ll); _q < " + dom.n + "ull ? (int)_q : -1; })";
    return null;
  }

  String posAny(Univ dom, ExprOrOpArgNode k, Ctx x) {
    String p = posCode(dom, k, x);
    return p != null ? p : "tl_lpos(" + ev(k, x) + ", " + dom.hid + "v, " + dom.n + ")";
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
      return i != null && agg(i) ? new Loc(vlay[i], x.primed ? "s1" : "s0", Integer.toString(vbase[i]), i, x.primed || x.init || s0Unsure > 0) : null;
    }
    if (op instanceof FormalParamNode fp) {
      if (g.length > 0) return null;
      Bind b = x.env.get(fp);
      if (b instanceof BExpr e && e.memo() == null) return loc(e.e(), x.withSubst(e.env(), e.subst()));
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
        chk = "({ int _dp = " + p + "; if (_dp < 0) tl_fail(75, \"domain\"); _dp; })";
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

  boolean hasAnyAgg() {
    if (vlay == null) return false;
    for (int i = 0; i < vars.length; i++) if (agg(i)) return true;
    return false;
  }
  String[] buildLayBodies(Lay l) {
    int svFresh = fresh;
    fresh = 0;
    try {
      String id = l.hid;
      int n = l.kind == LFCN ? l.dom.n : l.fn.size();
      StringBuilder b = new StringBuilder("V LB_" + id + "(const V *p) {\n  V k[" + n + "], v[" + n + "];\n");
      StringBuilder u = new StringBuilder("int LU_" + id + "(V v, V *p) {\n");
      u.append("  if (VLAZYF(v)) {\n    V _ld = tl_lazy_dom_set(v, ").append(n).append("u);\n    if (_ld == VNONE) return 0;\n");
      if (l.kind == LFCN) {
        String d = l.dom.hid + "v";
        u.append("    for (uint32_t i = 0; i < ").append(n).append("u; i++) if (VD(_ld)[i] != ").append(d).append("[i]").append(l.dom.comps != null ? " && !veq_safe(VD(_ld)[i], " + d + "[i])" : "").append(") return 0;\n");
      } else {
        for (int i = 0; i < n; i++) u.append("    if (VD(_ld)[").append(i).append("] != ").append(l.fn.get(i)).append(") return 0;\n");
      }
      u.append("    v = fcn_force(v);\n  }\n");
      u.append("  if (VK(v) != K_FCN || VN(v) != ").append(n).append("u) return 0;\n  const uint32_t *k = tl_fkeys(v), *x = tl_fvals(v);\n");
      StringBuilder m = new StringBuilder("int MK_" + id + "(const V *p) {\n  V *s0 = NULL, *s1 = NULL; (void)s0; (void)s1;\n");
      if (l.kind == LFCN) {
        String d = l.dom.hid + "v";
        int st = l.el.n;
        b.append("  for (uint32_t i = 0; i < ").append(n).append("u; i++) { k[i] = ").append(d).append("[i]; v[i] = ").append(elBox(l.el, "p + i * " + st)).append("; }\n");
        u.append("  for (uint32_t i = 0; i < ").append(n).append("u; i++) if (k[i] != ").append(d).append("[i]").append(l.dom.comps != null ? " && !veq_safe(k[i], " + d + "[i])" : "").append(") return 0;\n");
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
      b.append("  return ").append(l.kind == LFCN ? "mk_fcn" : "mk_rec_kv").append("(k, v, ").append(n).append(");\n}\n");
      u.append("  return 1;\n}\n");
      m.append("  return 1;\n}\n");
      return new String[] { b.toString(), u.toString(), m.toString() };
    } finally {
      fresh = svFresh;
    }
  }

  String elBox(Lay l, String p) {
    if (l.kind == LLEAF) return boxLeaf(l, "(" + p + ")[0]");
    layIds(l);
    return "LB_" + l.hid + "(" + p + ")";
  }

  String elUnbox(Lay l, String v, String p) {
    if (l.kind != LLEAF) { layIds(l); return "if (!LU_" + l.hid + "(" + v + ", " + p + ")) return 0;"; }
    if (l.t == null) return "(" + p + ")[0] = " + v + ";";
    return "V sd = VNONE; V r = " + unboxT(l.t, v, "sd") + "; if (r == VOOT) return 0; (" + p + ")[0] = r;";
  }

  String elCheck(Lay l, String p) {
    if (l.kind != LLEAF) { layIds(l); return "MK_" + l.hid + "(" + p + ")"; }
    if (l.exact) return "1";
    if (l.packU != null) return "(" + l.packU.hid + "_idx((" + p + ")[0]) >= 0)";
    String s = ev(l.src, new Ctx(new Env(null), false, false, null, new ArrayList<>()));
    return "set_mem(" + s + ", " + boxLeaf(l, "(" + p + ")[0]") + ")";
  }

}
