import tla2sany.drivers.SANY;
import tla2sany.modanalyzer.SpecObj;
import tla2sany.parser.TLAplusParserTokenManager;
import tla2sany.semantic.*;
import tlc2.TLCGlobals;
import tlc2.output.EC;
import tlc2.output.MP;
import tlc2.tool.Action;
import tlc2.tool.BuiltInOPs;
import tlc2.tool.TLCState;
import tlc2.tool.TLCStateMut;
import tlc2.tool.distributed.InternRMI;
import tlc2.tool.impl.FastTool;
import tlc2.tool.impl.ModelConfig;
import tlc2.util.Context;
import tlc2.util.FP64;
import tlc2.util.IdThread;
import tlc2.util.Vect;
import tlc2.value.RandomEnumerableValues;
import tlc2.value.impl.ModelValue;
import util.InternTable;
import util.SimpleFilenameToStream;
import util.ToolIO;
import util.UniqueString;

import java.io.*;
import java.lang.reflect.Constructor;
import java.lang.reflect.Field;
import java.lang.reflect.Method;
import java.lang.reflect.Modifier;
import java.nio.charset.StandardCharsets;
import java.nio.file.*;
import java.util.*;
import java.util.concurrent.atomic.AtomicInteger;
import java.util.function.*;

public class Tlac extends TlacLive {
  private static final int MAX_AST_DEPTH = 5000;

  Tlac(FastTool tool) throws Exception { super(tool); }

  Tlac(FastTool tool, boolean nofast, InstInfo inst) throws Exception {
    super(tool);
    this.NOFAST = nofast;
    this.boxedMode = nofast;
    applyInstances(inst);
  }

  private void checkDepthNode(SemanticNode root) {
    if (root == null) return;
    ArrayDeque<SemanticNode> ns = new ArrayDeque<>();
    ArrayDeque<Integer> ds = new ArrayDeque<>();
    IdentityHashMap<SemanticNode, Boolean> vis = new IdentityHashMap<>();
    ns.add(root);
    ds.add(1);
    vis.put(root, Boolean.TRUE);
    while (!ns.isEmpty()) {
      checkCancel();
      SemanticNode cur = ns.poll();
      int d = ds.poll();
      if (d > MAX_AST_DEPTH) throw new Refuse("expression nesting too deep");
      SemanticNode[] ch = cur.getChildren();
      if (ch == null) continue;
      for (SemanticNode c : ch) {
        if (c != null && vis.put(c, Boolean.TRUE) == null) {
          ns.add(c);
          ds.add(d + 1);
        }
      }
    }
  }

  private void checkDepth() {
    for (ModuleNode mn : tool.getSpecProcessor().getModuleTbl().getModuleNodes()) {
      for (OpDefNode od : mn.getOpDefs())
        if (od.getKind() == UserDefinedOpKind && od.getBody() != null) checkDepthNode(od.getBody());
      for (AssumeNode an : mn.getAssumptions()) checkDepthNode(an.getAssume());
    }
    Vect<Action> inits = tool.getInitStateSpec();
    for (int i = 0; i < inits.size(); i++) checkDepthNode(inits.elementAt(i).pred);
    Action next = tool.getNextStateSpec();
    if (next != null) checkDepthNode(next.pred);
    for (Action a : tool.getInvariants()) checkDepthNode(a.pred);
    for (Action a : tool.getImpliedActions()) checkDepthNode(a.pred);
    for (Action a : tool.getImpliedInits()) checkDepthNode(a.pred);
    for (Action a : tool.getImpliedTemporals()) checkDepthNode(a.pred);
    for (Action a : tool.getTemporals()) checkDepthNode(a.pred);
    for (ExprNode e : tool.getModelConstraints()) checkDepthNode(e);
    for (ExprNode e : tool.getActionConstraints()) checkDepthNode(e);
    checkDepthNode(tool.getViewSpec());
  }

  private String compileWorkInt(String nm, String flag, Map<String, String> cache, StringBuilder workB) {
    String prev = cache.get(nm);
    if (prev != null) return prev;
    String fn = "tl_work_i" + cache.size();
    OpDefNode md = rootOp(tool, nm);
    if (md == null) {
      if (nm.matches("-?[0-9]+")) {
        long val;
        try { val = Long.parseLong(nm); } catch (NumberFormatException e) { throw new Refuse(flag + " integer literal out of range: " + nm); }
        String lit = val == Long.MIN_VALUE ? "(-9223372036854775807ll - 1)" : val + "ll";
        workB.append("static int64_t ").append(fn).append("(V *s0, V *s1) {\n  (void)s0; (void)s1;\n  return ").append(lit).append(";\n}\n");
        cache.put(nm, fn);
        return fn;
      }
      throw new Refuse(flag + " " + nm + " is not a state/action definition without arguments");
    }
    if (tool.lookup(md, Context.Empty, false) instanceof OpDefNode ov) md = ov;
    if (md.getArity() != 0 || md.getKind() != UserDefinedOpKind || md.getBody() == null)
      throw new Refuse(flag + " " + nm + " is not a state/action definition without arguments");
    int lv = levelOf(md);
    if (lv > 2)
      throw new Refuse(flag + " " + nm + " is not a state/action definition without arguments");
    Ctx c = new Ctx(new Env(null), false, false, null, new ArrayList<>()).knownS0();
    inWork = true;
    String expr;
    try {
      expr = iv(md.getBody(), c);
    } finally {
      inWork = false;
    }
    workB.append("static int64_t ").append(fn).append("(V *s0, V *s1) {\n");
    if (lv <= 1) workB.append("  s0 = s1; s1 = NULL; (void)s1;\n");
    workB.append("  TL_SITE(").append(site("work " + nm)).append(");\n");
    workB.append("  return ").append(expr).append(";\n}\n");
    cache.put(nm, fn);
    return fn;
  }

  String gen(String maxSpec) { return gen(maxSpec, null, null, null); }

  String gen(String maxSpec, String workCycle, String workMacro, String workAction) {
    checkCancel();
    checkDepth();
    tlc2.tool.impl.ModelConfig mc = tool.getModelConfig();
    SemanticNode viewSpec = tool.getViewSpec();
    if (viewSpec != null && (!(viewSpec instanceof ExprNode ve) || levelOfNode(ve) > 1)) throw new Refuse("VIEW is not a state-level expression");
    deriveTypes();
    scanLazyFcns();
    String sym = mc.getSymmetry();
    String symInit = "";
    if (sym != null && !sym.isEmpty()) {
      if (viewSpec != null) throw new Refuse("VIEW with SYMMETRY");
      OpDefNode sd = rootOp(tool, sym);
      if (sd == null || sd.getArity() != 0) throw new Refuse("SYMMETRY " + sym + " is not a definition without arguments");
      symInit = "  tl_sym_init(" + cdef(sd) + "());\n";
      for (int i = 0; i < vars.length && !symTables; i++) symTables = typed(i) || agg(i);
      if (symTables) { symInit += "  tl_sym_tables();\n"; protos.append("static void tl_sym_tables(void);\n"); }
    }
    Action[] its = tool.getImpliedTemporals();
    boolean liveTaut = false;
    if (its.length > 0) {
      if (!symInit.isEmpty()) throw new Refuse("SYMMETRY with temporal properties");
      if (viewSpec != null) throw new Refuse("VIEW with temporal properties");
      tlc2.tool.liveness.OrderOfSolution[] tlcOss;
      try {
        tlcOss = tlc2.tool.liveness.Liveness.processLiveness(tool);
      } catch (RuntimeException e) {
        throw new Refuse("temporal formula TLC cannot check: " + e.getMessage());
      }
      if (tlcOss.length == 0) liveTaut = true;
      else gOss = tlcOss;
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
    if (ig.length > 0) emitInit(ig, ix, initB);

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
        invcB.append("  if (!(").append(invs[i].con == Context.Empty ? invIncBo(unlabel(invs[i].pred), ci, allMask, new HashSet<>()) : bo(unlabel(invs[i].pred), ci)).append(")) return ").append(i).append(";\n");
      }
    } else {
      for (int i = 0; i < invs.length; i++) {
        Ctx c = ctxOf(invs[i].con, invs[i].pred, true);
        invB.append("  TL_SITE(").append(site("invariant " + invNames[i])).append(");\n");
        invB.append("  if (!(").append(bo(unlabel(invs[i].pred), c)).append(")) return ").append(i).append(";\n");
      }
    }
    StringBuilder maxB = new StringBuilder();
    List<String> maxNames = new ArrayList<>();
    String mxe = maxSpec;
    if (mxe != null) for (String nm : mxe.split(",")) {
      nm = nm.trim();
      if (nm.isEmpty()) continue;
      OpDefNode md = rootOp(tool, nm);
      if (md != null && tool.lookup(md, Context.Empty, false) instanceof OpDefNode ov) md = ov;
      if (md == null || md.getArity() != 0 || md.getKind() != UserDefinedOpKind || md.getBody() == null || levelOf(md) > 1)
        throw new Refuse("TLAC_MAX " + nm + " is not a state-level definition without arguments");
      if (!symInit.isEmpty()) throw new Refuse("SYMMETRY with TLAC_MAX");
      Ctx c = new Ctx(new Env(null), false, false, null, new ArrayList<>()).knownS0();
      maxB.append("  TL_SITE(").append(site("maximum " + nm)).append(");\n");
      maxB.append("  r[").append(maxNames.size()).append("] = ").append(iv(md.getBody(), c)).append(";\n");
      maxNames.add(nm);
    }
    StringBuilder workB = new StringBuilder();
    boolean hasWorkCycle = workCycle != null && !workCycle.trim().isEmpty();
    boolean hasWorkMacro = workMacro != null && !workMacro.trim().isEmpty();
    boolean hasWorkAction = workAction != null && !workAction.trim().isEmpty();
    boolean hasWork = hasWorkCycle || hasWorkMacro || hasWorkAction;
    String cwName = null, ccName = null, mwName = null, miName = null, awName = null;
    String cwFn = "NULL", ccFn = "NULL", mwFn = "NULL", miFn = "NULL", awFn = "NULL";
    int burstK = 6;
    if (hasWork) {
      if (!symInit.isEmpty()) throw new Refuse("SYMMETRY with TLAC_WORK");
      Map<String, String> wIntCache = new LinkedHashMap<>();
      if (hasWorkCycle) {
        String s = workCycle.trim();
        int sl = s.indexOf('/');
        if (sl <= 0 || sl == s.length() - 1 || s.indexOf('/', sl + 1) >= 0)
          throw new Refuse("TLAC_WORK_CYCLE must be WorkOp/CostOp");
        cwName = s.substring(0, sl).trim();
        ccName = s.substring(sl + 1).trim();
        if (cwName.isEmpty() || ccName.isEmpty()) throw new Refuse("TLAC_WORK_CYCLE must be WorkOp/CostOp");
        cwFn = compileWorkInt(cwName, "TLAC_WORK_CYCLE", wIntCache, workB);
        ccFn = compileWorkInt(ccName, "TLAC_WORK_CYCLE", wIntCache, workB);
      }
      if (hasWorkMacro) {
        String s = workMacro.trim();
        int col = s.indexOf(':');
        if (col <= 0 || col == s.length() - 1 || s.indexOf(':', col + 1) >= 0)
          throw new Refuse("TLAC_WORK_MACRO must be WorkOp:IdlePred");
        mwName = s.substring(0, col).trim();
        miName = s.substring(col + 1).trim();
        if (mwName.isEmpty() || miName.isEmpty()) throw new Refuse("TLAC_WORK_MACRO must be WorkOp:IdlePred");
        mwFn = compileWorkInt(mwName, "TLAC_WORK_MACRO", wIntCache, workB);
        OpDefNode id = rootOp(tool, miName);
        if (id != null && tool.lookup(id, Context.Empty, false) instanceof OpDefNode ov) id = ov;
        if (id == null || id.getArity() != 0 || id.getKind() != UserDefinedOpKind || id.getBody() == null || levelOf(id) > 1)
          throw new Refuse("TLAC_WORK_MACRO " + miName + " is not a state-level predicate without arguments");
        Ctx c = new Ctx(new Env(null), false, false, null, new ArrayList<>()).knownS0();
        miFn = "tl_work_idle";
        workB.append("static int tl_work_idle(V *s0) {\n  V *s1 = NULL; (void)s1;\n  TL_SITE(").append(site("work idle " + miName)).append(");\n  return (").append(bo(id.getBody(), c)).append(") ? 1 : 0;\n}\n");
      }
      if (hasWorkAction) {
        String s = workAction.trim();
        int col = s.indexOf(':');
        if (col >= 0) {
          if (col == 0 || col == s.length() - 1 || s.indexOf(':', col + 1) >= 0)
            throw new Refuse("TLAC_WORK_ACTION must be WorkOp or WorkOp:BurstK");
          awName = s.substring(0, col).trim();
          String ks = s.substring(col + 1).trim();
          try { burstK = Integer.parseInt(ks); } catch (NumberFormatException e) { throw new Refuse("TLAC_WORK_ACTION invalid BurstK: " + ks); }
          if (burstK < 1) throw new Refuse("TLAC_WORK_ACTION BurstK must be >= 1");
        } else {
          awName = s;
        }
        if (awName.isEmpty()) throw new Refuse("TLAC_WORK_ACTION must be WorkOp or WorkOp:BurstK");
        awFn = compileWorkInt(awName, "TLAC_WORK_ACTION", wIntCache, workB);
      }
    }
    StringBuilder actB = new StringBuilder();
    Action[] acts = tool.getImpliedActions();
    String[] actNames = tool.getImpliedActNames();
    for (int i = 0; i < acts.length; i++) {
      Ctx c = ctxOf(acts[i].con, acts[i].pred, true);
      actB.append("  TL_SITE(").append(site("property " + actNames[i])).append(");\n");
      actB.append("  if (!(").append(bo(unlabel(acts[i].pred), c)).append(")) return ").append(i).append(";\n");
    }
    StringBuilder consB = new StringBuilder(), aconsB = new StringBuilder();
    for (ExprNode e : tool.getModelConstraints()) {
      Ctx c = new Ctx(new Env(null), false, false, null, new ArrayList<>()).knownS0();
      consB.append("  TL_SITE(").append(site("constraint")).append(");\n  if (!(").append(bo(unlabel(e), c)).append(")) return 0;\n");
    }
    for (ExprNode e : tool.getActionConstraints()) {
      Ctx c = new Ctx(new Env(null), false, false, null, new ArrayList<>()).knownS0();
      aconsB.append("  TL_SITE(").append(site("action constraint")).append(");\n  if (!(").append(bo(unlabel(e), c)).append(")) return 0;\n");
    }
    boolean cons = consB.length() > 0 || aconsB.length() > 0;
    if (cons && !maxNames.isEmpty()) throw new Refuse("CONSTRAINT or ACTION_CONSTRAINT with TLAC_MAX");
    StringBuilder ipB = new StringBuilder();
    Action[] ips = tool.getImpliedInits();
    for (int i = 0; i < ips.length; i++) {
      Ctx c = ctxOf(ips[i].con, ips[i].pred, true);
      ipB.append("  if (!(").append(bo(unlabel(ips[i].pred), c)).append(")) return ").append(i).append(";\n");
    }

    StringBuilder viewB = new StringBuilder();
    if (viewSpec != null) {
      Ctx c = new Ctx(new Env(null), false, false, null, new ArrayList<>()).knownS0();
      viewB.append("  TL_SITE(").append(site("VIEW")).append(");\n");
      viewB.append("  return ").append(ev((ExprNode)viewSpec, c)).append(";\n");
    }
    StringBuilder assumePre = new StringBuilder();
    emitPrintC(assumePre, startupPrint);
    if (liveTaut) assumePre.append("  tl_oskip = 1; tl_fail(77 | TL_LOCAL, \"%s\", ").append(cq(trimNl(MP.getMessage(EC.TLC_LIVE_FORMULA_TAUTOLOGY)))).append(");\n");
    else assumeCode(assumePre);

    checkCancel();
    String liveDefs = gOss != null ? gLive(gOss) : "";
    boolean anyTyped = hasAnyTyped();
    StringBuilder invbB = new StringBuilder();
    StringBuilder consbB = new StringBuilder();
    StringBuilder aconsbB = new StringBuilder();
    if (anyTyped) {
      Map<OpDefNode, String> saveOps = new HashMap<>(opFns);
      opFns.keySet().removeIf(d -> {
        if (d == null || d.getBody() == null) return true;
        Set<Integer> rv = new HashSet<>();
        if (!readVars(d.getBody(), new HashSet<>(), rv)) return true;
        for (int v : rv)
          if (typed(v) || agg(v) || (vpack != null && vpack[v] != null) || vbase[v] != v) return true;
        return false;
      });
      boxedMode = true;
      for (int i = 0; i < invs.length; i++) {
        Ctx c = ctxOf(invs[i].con, invs[i].pred, true);
        invbB.append("  if (!(").append(bo(unlabel(invs[i].pred), c)).append(")) return ").append(i).append(";\n");
      }
      for (ExprNode e : tool.getModelConstraints()) {
        Ctx c = new Ctx(new Env(null), false, false, null, new ArrayList<>()).knownS0();
        consbB.append("  TL_SITE(").append(site("constraint")).append(");\n  if (!(").append(bo(unlabel(e), c)).append(")) return 0;\n");
      }
      for (ExprNode e : tool.getActionConstraints()) {
        Ctx c = new Ctx(new Env(null), false, false, null, new ArrayList<>()).knownS0();
        aconsbB.append("  TL_SITE(").append(site("action constraint")).append(");\n  if (!(").append(bo(unlabel(e), c)).append(")) return 0;\n");
      }
      boxedMode = false;
      opFns.clear();
      opFns.putAll(saveOps);
    }
    StringBuilder lpre = new StringBuilder(), tqB = new StringBuilder();
    layPrepare(lpre, tqB);
    StringBuilder postB = new StringBuilder();
    String layout = anyTyped ? typedPost(invbB, !symInit.isEmpty(), postB) : null;
    for (String k : new ArrayList<>(strings))
      for (char ch : k.toCharArray()) if (ch < 128) str(UniqueString.uniqueStringOf(String.valueOf(ch)));
    List<String> sorted = new ArrayList<>(strings);
    sorted.sort(Comparator.comparingInt(s -> UniqueString.uniqueStringOf(s).getTok()));
    List<String> mvs = new ArrayList<>(mvVars.keySet());
    mvs.sort(Comparator.comparingInt(s -> UniqueString.uniqueStringOf(s).getTok()));

    BitSet uv = new BitSet(), us = new BitSet(), up = new BitSet(), ua = new BitSet(), ub = new BitSet();
    int maxUniv = univs.size();
    for (CharSequence cs : new CharSequence[]{protos, bodies, consts, initB, nextB, invB, invcB, actB, ipB, maxB, workB, viewB, assumePre, liveDefs, tqB, postB, consB, aconsB, consbB, aconsbB})
      scanUsedUnivs(cs, maxUniv, uv, us, up, ua, ub);

    boolean emitLazy = specHasLazyFcn && (!lzfDescs.isEmpty() || !lztFns.isEmpty());
    StringBuilder out = new StringBuilder();
    if (anyUsed) out.append("#define TLAC_ANY 1\n");
    if (emitLazy) out.append("#define TLAC_LAZY_FCN 1\n");
    out.append("#include \"tlac.h\"\n#include <stdlib.h>\n#include <string.h>\n");
    if (specHasLazyFcn && !emitLazy) {
      out.append("static __thread int tl_keep_lazy;\n#define tl_lzt_force(t, c) (t)\n#define VLAZYF(v) 0\n#define VHASLAZY(v) 0\n#define fcn_force(v) (v)\n#define tl_lazy_dom_set(v, n) VNONE\n#define tl_lazy_dom_force(v, n) VNONE\n");
    }
    out.append("#if defined(__GNUC__) && !defined(__clang__)\n#define TL_HOT __attribute__((optimize(\"O3\")))\n#else\n#define TL_HOT\n#endif\n");
    out.append("#define RV(s, i) ({ V _rv = (s)[i]; if (__builtin_expect(_rv == VNONE, 0)) tl_fail(75, \"undefined identifier\"); _rv; })\n");
    out.append("static __thread int tl_en_flag;\n");
    Map<String, Integer> ax = new LinkedHashMap<>();
    StringBuilder atomInit = new StringBuilder(), cprogDecl = new StringBuilder(), cprogInit = new StringBuilder(), tcon = new StringBuilder();
    out.append(typedPre(sorted, mvs, ax, tqB, uv, us, up, ua, ub, atomInit, tcon));
    emitConstProg(ax, cprogDecl, cprogInit);
    out.append(cprogDecl);
    out.append(protos);
    out.append("static void tl_consts(void) {\n").append(atomInit).append(cprogInit).append(tcon).append(consts).append(assumePre).append(symInit).append("}\n");
    out.append(bodies);
    if (emitLazy) {
      out.append("const tl_lzf_desc tl_lzfs[] = {").append(lzfDescs.isEmpty() ? "{NULL, NULL, 0u, 0u}" : String.join(", ", lzfDescs)).append("};\n");
      out.append("const tl_lzt_fn tl_lzts[] = {").append(lztFns.isEmpty() ? "NULL" : String.join(", ", lztFns)).append("};\n");
    }
    out.append("static void tl_init(V *s0) {\n  V *s1 = NULL; (void)s1;\n  TL_SITE(").append(site("Init")).append(");\n").append(emitLazy ? "  tl_in_init = 1;\n" : "").append(initB).append(emitLazy ? "  tl_in_init = 0;\n" : "").append("}\n");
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
    if (!maxNames.isEmpty()) out.append("static void tl_max(V *s0, int64_t *r) {\n  V *s1 = NULL; (void)s1;\n").append(maxB).append("}\n");
    if (hasWork) out.append("#ifdef TLAC_WORK\n").append(workB).append("#endif\n");
    if (viewSpec != null) out.append("static V tl_view(V *s0) {\n  V *s1 = NULL; (void)s1;\n").append(viewB).append("}\n");
    out.append(liveDefs);
    out.append("static const char *const tl_varnames[] = {");
    for (OpDeclNode v : vars) out.append(cq(v.getName().toString())).append(", ");
    out.append("NULL};\n");
    out.append(postB);
    if (cons) {
      if (anyTyped && consbB.length() > 0) out.append("static int tl_consb(V *s0) {\n  V *s1 = NULL; (void)s1;\n").append(consbB).append("  return 1;\n}\n");
      if (anyTyped && aconsbB.length() > 0) out.append("static int tl_aconsb(V *s0, V *s1) {\n").append(aconsbB).append("  return 1;\n}\n");
      out.append("static int tl_cons(V *s0) {\n  V *s1 = NULL; (void)s1;\n");
      if (anyTyped && consB.length() > 0) out.append("  uint32_t _cw[").append(Math.max(1, lastNw)).append("];\n  if (!tl_pack(s0, _cw)) { V _cb[").append(Math.max(1, vars.length)).append("]; tl_boxall(s0, _cb); return tl_consb(_cb); }\n");
      out.append(consB).append("  return 1;\n}\nstatic int tl_acons(V *s0, V *s1) {\n");
      if (anyTyped && aconsB.length() > 0) out.append("  uint32_t _cw[").append(Math.max(1, lastNw)).append("];\n  if (!tl_pack(s1, _cw)) { V _b0[").append(Math.max(1, vars.length)).append("], _b1[").append(Math.max(1, vars.length)).append("]; tl_boxall(s0, _b0); tl_boxall(s1, _b1); return tl_aconsb(_b0, _b1); }\n");
      out.append(aconsB).append("  return 1;\n}\n");
    }
    out.append("static const char *const tl_slotnames_[] = {");
    for (int i = 0; i < vars.length; i++) for (int j = agg(i) ? vlay[i].n : 1; j > 0; j--) out.append(cq(vars[i].getName().toString())).append(", ");
    out.append("NULL};\nstatic const char *const tl_invnames[] = {");
    for (String s : tool.getInvNames()) out.append(cq(s)).append(", ");
    out.append("NULL};\nstatic const char *const tl_actnames[] = {");
    for (String s : tool.getImpliedActNames()) out.append(cq(s)).append(", ");
    out.append("NULL};\nstatic const char *const tl_initnames[] = {");
    for (String s : tool.getImpliedInitNames()) out.append(cq(s)).append(", ");
    out.append("NULL};\nstatic const char *const tl_maxnames[] = {");
    for (String s : maxNames) out.append(cq(s)).append(", ");
    out.append("NULL};\nstatic const char *const tl_sitenames[] = {");
    for (String s : sites.keySet()) out.append(cq(s)).append(", ");
    out.append("NULL};\nstatic const char *const tl_actopnames[] = {");
    for (String s : actOps.keySet()) out.append(cq(s)).append(", ");
    out.append("NULL};\n");
    out.append("const tl_model tl_spec = {").append(vars.length).append(", tl_varnames, ").append(invs.length).append(", ").append(acts.length).append(", ")
       .append(ips.length).append(", tl_invnames, tl_actnames, tl_initnames, ").append(mc.getCheckDeadlock() ? 1 : 0)
       .append(", tl_consts, tl_init, tl_next, tl_inv, tl_act, tl_initprop, ").append(symInit.isEmpty() ? "0, NULL" : anyTyped ? "1, tl_canon_t" : "1, tl_sym_canon").append(", ")
       .append(layout != null ? layout : nslots + ", " + nslots + ", tl_slotnames_, NULL, NULL, NULL, NULL, tl_inv")
       .append(", ").append(sites.size()).append(", tl_sitenames, ").append(maxNames.size()).append(maxNames.isEmpty() ? ", tl_maxnames, NULL" : ", tl_maxnames, tl_max")
       .append(hasCanonPack ? ", tl_canon_pack" : ", NULL").append(cons ? ", tl_cons, tl_acons" : ", NULL, NULL").append(gOss != null ? ", &tl_gl" : ", NULL")
       .append(hasInvc ? ", tl_invc" : ", NULL").append(tool.getActions().length == 0 ? ", 1" : ", 0")
       .append(", ").append(actOps.size()).append(", tl_actopnames").append(viewSpec != null ? ", tl_view" : ", NULL").append(layout != null ? ", tl_reunbox" : ", NULL").append("};\n");
    if (hasWork) {
      out.append("#ifdef TLAC_WORK\nconst tl_work tl_work_spec = {")
         .append(hasWorkCycle ? 1 : 0).append(", ").append(hasWorkMacro ? 1 : 0).append(", ").append(hasWorkAction ? 1 : 0).append(", ").append(burstK)
         .append(", ").append(cwName != null ? cq(cwName) : "NULL").append(", ").append(ccName != null ? cq(ccName) : "NULL")
         .append(", ").append(mwName != null ? cq(mwName) : "NULL").append(", ").append(miName != null ? cq(miName) : "NULL")
         .append(", ").append(awName != null ? cq(awName) : "NULL")
         .append(", ").append(cwFn).append(", ").append(ccFn).append(", ").append(mwFn).append(", ").append(miFn).append(", ").append(awFn)
         .append("};\n#endif\n");
    }
    return out.toString();
  }

  static final class StdResolver extends SimpleFilenameToStream {
    private final String stdPrefix;
    StdResolver(String[] paths, String stdDir) {
      super(paths);
      this.stdPrefix = stdDir.endsWith(File.separator) ? stdDir : stdDir + File.separator;
    }
    @Override
    public boolean isStandardModule(String moduleName) {
      File f = resolve(moduleName, true);
      if (f != null && f.getAbsolutePath().startsWith(stdPrefix)) return true;
      return super.isStandardModule(moduleName);
    }
  }

  static SimpleFilenameToStream resolver(String specDir, String lib, String stdDir) {
    List<String> paths = new ArrayList<>();
    paths.add(specDir);
    if (lib != null && !lib.isEmpty()) {
      for (String p : lib.split(java.util.regex.Pattern.quote(File.pathSeparator)))
        if (!p.isEmpty()) paths.add(p);
    }
    if (stdDir != null && !stdDir.isEmpty()) {
      paths.add(stdDir);
      return new StdResolver(paths.toArray(new String[0]), stdDir);
    }
    return new SimpleFilenameToStream(paths.toArray(new String[0]));
  }

  private static final class TlcReset {
    private static boolean inited;
    private static Field fCount, fLength, fThresh, fTable, fTokenCnt;
    private static Method mInternPut;
    private static Constructor<UniqueString> ctorUniqueString;
    private static Field fTok, fLoc, fVarCount, fSemUid, fBracketCount, fOpCodeTable;
    private static Field fStateVars, fMutTool, fMutView, fMutPerms;
    private static Field fRandSeed, fRandTl, fIdState;
    private static Field fMpInstance, fMpWarnHist;
    private static UniqueString[] snapOrder;
    private static Map<String, UniqueString> pinnedMap;
    private static Map<String, UniqueString> lazyPinned;
    private static UniqueString[] opUs;
    private static int[] opCodes;
    private static InternRMI internSource;

    private static void captureStaticUniqueStrings(Class<?> cls, Map<String, UniqueString> dst) throws Exception {
      for (Field f : cls.getDeclaredFields()) {
        if (Modifier.isStatic(f.getModifiers()) && f.getType() == UniqueString.class) {
          f.setAccessible(true);
          UniqueString u = (UniqueString) f.get(null);
          if (u != null) dst.putIfAbsent(u.toString(), u);
        }
      }
    }

    static void ensureInit(PrintStream sink) throws Exception {
      if (inited) return;
      fCount = InternTable.class.getDeclaredField("count"); fCount.setAccessible(true);
      fLength = InternTable.class.getDeclaredField("length"); fLength.setAccessible(true);
      fThresh = InternTable.class.getDeclaredField("thresh"); fThresh.setAccessible(true);
      fTable = InternTable.class.getDeclaredField("table"); fTable.setAccessible(true);
      fTokenCnt = InternTable.class.getDeclaredField("tokenCnt"); fTokenCnt.setAccessible(true);
      mInternPut = InternTable.class.getDeclaredMethod("put", UniqueString.class); mInternPut.setAccessible(true);
      ctorUniqueString = UniqueString.class.getDeclaredConstructor(String.class, int.class); ctorUniqueString.setAccessible(true);
      fTok = UniqueString.class.getDeclaredField("tok"); fTok.setAccessible(true);
      fLoc = UniqueString.class.getDeclaredField("loc"); fLoc.setAccessible(true);
      fVarCount = UniqueString.class.getDeclaredField("varCount"); fVarCount.setAccessible(true);
      fOpCodeTable = BuiltInOPs.class.getDeclaredField("OpCodeTable"); fOpCodeTable.setAccessible(true);
      fSemUid = SemanticNode.class.getDeclaredField("uid"); fSemUid.setAccessible(true);
      fBracketCount = TLAplusParserTokenManager.class.getDeclaredField("bracketCount"); fBracketCount.setAccessible(true);
      fStateVars = TLCState.class.getDeclaredField("vars"); fStateVars.setAccessible(true);
      fMutTool = TLCStateMut.class.getDeclaredField("mytool"); fMutTool.setAccessible(true);
      fMutView = TLCStateMut.class.getDeclaredField("viewMap"); fMutView.setAccessible(true);
      fMutPerms = TLCStateMut.class.getDeclaredField("perms"); fMutPerms.setAccessible(true);
      fRandSeed = RandomEnumerableValues.class.getDeclaredField("randomSeed"); fRandSeed.setAccessible(true);
      fRandTl = RandomEnumerableValues.class.getDeclaredField("RANDOMS"); fRandTl.setAccessible(true);
      fIdState = IdThread.class.getDeclaredField("currentState"); fIdState.setAccessible(true);
      fMpInstance = MP.class.getDeclaredField("instance"); fMpInstance.setAccessible(true);
      fMpWarnHist = MP.class.getDeclaredField("warningHistory"); fMpWarnHist.setAccessible(true);

      SpecObj so = new SpecObj("dummy", new SimpleFilenameToStream());
      SANY.frontEndInitialize(so, sink);
      Class.forName("tla2sany.st.SyntaxTreeConstants");
      Class.forName("tla2sany.parser.SyntaxTreeNode");
      Class.forName("tla2sany.st.Location");
      Class.forName("tla2sany.semantic.ASTConstants");
      Class.forName("tla2sany.semantic.Generator");
      Class.forName("tlc2.tool.ToolGlobals");
      Class.forName("tlc2.tool.BuiltInOPs");

      InternTable it = UniqueString.internTbl;
      UniqueString[] tbl = (UniqueString[]) fTable.get(it);
      List<UniqueString> list = new ArrayList<>();
      Map<Integer, UniqueString> byTok = new HashMap<>();
      pinnedMap = new HashMap<>();
      for (UniqueString u : tbl) {
        if (u != null) {
          list.add(u);
          byTok.put(u.getTok(), u);
          pinnedMap.put(u.toString(), u);
        }
      }
      list.sort(Comparator.comparingInt(UniqueString::getTok));
      snapOrder = list.toArray(new UniqueString[0]);
      int[] opTbl = (int[]) fOpCodeTable.get(null);
      List<UniqueString> ou = new ArrayList<>();
      List<Integer> oc = new ArrayList<>();
      for (int i = 0; i < opTbl.length; i++) {
        if (opTbl[i] != 0) {
          UniqueString u = byTok.get(i);
          if (u != null) {
            ou.add(u);
            oc.add(opTbl[i]);
          }
        }
      }
      opUs = ou.toArray(new UniqueString[0]);
      opCodes = new int[oc.size()];
      for (int i = 0; i < oc.size(); i++) opCodes[i] = oc.get(i);

      // Post-parse classes holding static final UniqueString constants compared by ==.
      // Captured into lazyPinned (NOT snapOrder) so they are reused by identity on first
      // intern without perturbing token ordering before .tla parsing.
      lazyPinned = new HashMap<>();
      captureStaticUniqueStrings(Class.forName("tlc2.tool.Action"), lazyPinned);
      captureStaticUniqueStrings(Class.forName("tlc2.module.TLC"), lazyPinned);
      for (String k : pinnedMap.keySet()) lazyPinned.remove(k);

      internSource = s -> {
        try {
          InternTable cur = UniqueString.internTbl;
          int tok = fTokenCnt.getInt(cur) + 1;
          fTokenCnt.setInt(cur, tok);
          UniqueString u = lazyPinned.get(s);
          if (u != null) {
            fTok.setInt(u, tok);
            fLoc.setInt(u, -1);
            return u;
          }
          return ctorUniqueString.newInstance(s, tok);
        } catch (Exception e) {
          throw new RuntimeException(e);
        }
      };
      inited = true;
    }

    private static void clearInternTable() throws Exception {
      UniqueString.setSource(null);
      InternTable it = UniqueString.internTbl;
      fCount.setInt(it, 0);
      fLength.setInt(it, 1024);
      fThresh.setInt(it, 512);
      fTokenCnt.setInt(it, 0);
      fTable.set(it, new UniqueString[1024]);
      fVarCount.setInt(null, 0);
    }

    private static void rebuildInternTable(List<String> cfgStrings) throws Exception {
      clearInternTable();
      InternTable it = UniqueString.internTbl;
      Set<String> seen = new HashSet<>(512);
      int tok = 0;
      if (cfgStrings != null) {
        for (String s : cfgStrings) {
          if (!seen.add(s)) continue;
          UniqueString u = pinnedMap.get(s);
          if (u == null) u = lazyPinned.get(s);
          if (u != null) {
            fTok.setInt(u, ++tok);
            fLoc.setInt(u, -1);
            mInternPut.invoke(it, u);
            fTokenCnt.setInt(it, tok);
          } else {
            fTokenCnt.setInt(it, tok);
            it.put(s);
            tok = fTokenCnt.getInt(it);
          }
        }
      }
      for (UniqueString u : snapOrder) {
        if (!seen.add(u.toString())) continue;
        fTok.setInt(u, ++tok);
        fLoc.setInt(u, -1);
        mInternPut.invoke(it, u);
      }
      fTokenCnt.setInt(it, tok);
      int maxTok = tok + 20;
      for (UniqueString u : opUs) {
        int t = u.getTok();
        if (t >= maxTok) maxTok = t + 20;
      }
      int[] opTbl = new int[maxTok];
      for (int i = 0; i < opUs.length; i++) opTbl[opUs[i].getTok()] = opCodes[i];
      fOpCodeTable.set(null, opTbl);
      UniqueString.setSource(internSource);
    }

    private static List<String> collectCfgStrings(String cfgAbs, SimpleFilenameToStream res, PrintStream sink) throws Exception {
      clearInternTable();
      ModelValue.init();
      ToolIO.reset();
      ToolIO.setMode(ToolIO.SYSTEM);
      ToolIO.setUserDir(null);
      ToolIO.setDefaultResolver(null);
      fBracketCount.setInt(null, 0);
      ToolIO.out = sink;
      ToolIO.err = sink;
      try {
        ModelConfig mc = new ModelConfig(cfgAbs + ".cfg", res);
        mc.parse();
      } catch (Throwable ignored) {}
      InternTable it = UniqueString.internTbl;
      UniqueString[] tbl = (UniqueString[]) fTable.get(it);
      List<UniqueString> found = new ArrayList<>();
      for (UniqueString u : tbl) if (u != null) found.add(u);
      found.sort(Comparator.comparingInt(UniqueString::getTok));
      List<String> out = new ArrayList<>(found.size());
      for (UniqueString u : found) out.add(u.toString());
      return out;
    }

    static void resetTlcStatics(List<String> cfgStrings) throws Exception {
      rebuildInternTable(cfgStrings);
      ModelValue.init();
      ToolIO.reset();
      ToolIO.setMode(ToolIO.SYSTEM);
      ToolIO.setUserDir(null);
      ToolIO.setDefaultResolver(null);
      ((AtomicInteger) fSemUid.get(null)).set(0);
      SemanticNode.setError(null);
      fBracketCount.setInt(null, 0);
      TLCState.Empty = null;
      fStateVars.set(null, null);
      fMutTool.set(null, null);
      fMutView.set(null, null);
      fMutPerms.set(null, null);
      TLCGlobals.useView = false;
      TLCGlobals.warn = true;
      TLCGlobals.debug = false;
      TLCGlobals.tool = false;
      TLCGlobals.metaDir = null;
      TLCGlobals.mainChecker = null;
      TLCGlobals.simulator = null;
      TLCGlobals.continuation = false;
      TLCGlobals.printDiffsOnly = false;
      TLCGlobals.useGZIP = false;
      TLCGlobals.expand = true;
      FP64.Init(0);
      fRandSeed.setLong(null, 0L);
      ((ThreadLocal<?>) fRandTl.get(null)).remove();
      ((ThreadLocal<?>) fIdState.get(null)).remove();
      Object mp = fMpInstance.get(null);
      if (mp != null) ((util.Set) fMpWarnHist.get(mp)).clear();
      tlc2.module.TLC.OUTPUT = null;
    }

    static void prepare(String cfgAbs, SimpleFilenameToStream res, PrintStream sink) throws Exception {
      ensureInit(sink);
      List<String> cfgStrings = collectCfgStrings(cfgAbs, res, sink);
      resetTlcStatics(cfgStrings);
    }

    static void cleanup(PrintStream sink) throws Exception {
      if (!inited) return;
      resetTlcStatics(null);
      tla2sany.semantic.Context.reInit();
      ToolIO.out = sink;
      ToolIO.err = sink;
    }
  }

  static void preparePooled(String cfgAbs, SimpleFilenameToStream res, PrintStream sink) throws Exception {
    TlcReset.prepare(cfgAbs, res, sink);
  }

  static void cleanupPooled(PrintStream sink) throws Exception {
    TlcReset.cleanup(sink);
  }

  public static int runDaemon(String[] a, PrintStream out, PrintStream err,
      Consumer<PrintStream> setOut, BooleanSupplier cancel) {
    return run(a, out, err, setOut, cancel, true);
  }

  private static int run(String[] a, PrintStream out, PrintStream err,
      Consumer<PrintStream> setOut, BooleanSupplier cancel, boolean pooled) {
    String specDir = a[0], mod = a[1], cfg = a[2], outPath = a[3];
    String stdDir = a[4], tlaLib = a[5], tlacMax = a[6], nofast = a[7];
    String workCycle = a.length > 8 ? a[8] : null;
    String workMacro = a.length > 9 ? a[9] : null;
    String workAction = a.length > 10 ? a[10] : null;
    boolean nofastFlag = "1".equals(nofast);
    PrintStream psNull = new PrintStream(OutputStream.nullOutputStream(), true, StandardCharsets.UTF_8);
    setOut.accept(psNull);
    if (cancel.getAsBoolean()) return 130;
    String cfgAbs = new File(specDir, cfg).getAbsolutePath();
    InstInfo inst = null;
    Path tmp = null;
    try {
      if (pooled) preparePooled(cfgAbs, resolver(specDir, tlaLib, stdDir), psNull);
      util.ToolIO.setMode(util.ToolIO.SYSTEM);
      util.ToolIO.out = psNull;
      util.ToolIO.err = err;
      if (cancel.getAsBoolean()) return 130;
      FastTool[] toolBox = { null };
      String startupPrint;
      try {
        startupPrint = captureTlcOut(() -> {
          try {
            toolBox[0] = new FastTool(specDir, mod, cfgAbs, resolver(specDir, tlaLib, stdDir));
          } catch (RuntimeException ex) {
            throw ex;
          } catch (Error ex) {
            if (ex instanceof StackOverflowError) throw new RuntimeException(ex);
            throw ex;
          } catch (Throwable ex) {
            throw new RuntimeException(ex);
          }
        });
      } catch (Throwable t) {
        if (cancel.getAsBoolean()) return 130;
        setOut.accept(out);
        if (t instanceof Error && !(t instanceof StackOverflowError)) throw (Error) t;
        err.println("tlac: TLC front end failed: " + t);
        return 3;
      }
      FastTool tool = toolBox[0];
      setOut.accept(out);
      if (cancel.getAsBoolean()) return 130;
      inst = analyzeInstances(tool);
      Tlac t = new Tlac(tool, nofastFlag, inst);
      t.startupPrint = startupPrint;
      t.cancelled = cancel;
      String c = t.gen(tlacMax, workCycle, workMacro, workAction);
      Set<Integer> dm = new HashSet<>();
      for (int i = 0; i < t.vars.length; i++)
        if (t.agg(i) && (t.boxCount[i] > 0 || (t.writes[i] == 0 && t.vlay[i].hasBox()))) dm.add(i);
      if (!dm.isEmpty()) {
        if (cancel.getAsBoolean()) return 130;
        t = new Tlac(tool, nofastFlag, inst);
        t.startupPrint = startupPrint;
        t.cancelled = cancel;
        t.demoted.addAll(dm);
        c = t.gen(tlacMax, workCycle, workMacro, workAction);
      }
      if (cancel.getAsBoolean()) return 130;
      Path dst = Path.of(outPath);
      tmp = dst.resolveSibling(dst.getFileName() + ".tmp." + Thread.currentThread().threadId());
      Files.writeString(tmp, c, StandardCharsets.UTF_8);
      if (cancel.getAsBoolean()) return 130;
      try {
        Files.move(tmp, dst, StandardCopyOption.REPLACE_EXISTING, StandardCopyOption.ATOMIC_MOVE);
      } catch (AtomicMoveNotSupportedException e) {
        Files.move(tmp, dst, StandardCopyOption.REPLACE_EXISTING);
      }
      tmp = null;
      return 0;
    } catch (Cancelled c) {
      return 130;
    } catch (Refuse r) {
      err.println("tlac: refused: " + r.getMessage());
      if (System.getenv("TLAC_DEBUG") != null) r.printStackTrace(err);
      return 4;
    } catch (Throwable r) {
      if (cancel.getAsBoolean()) return 130;
      err.println("tlac: front end crash: " + r);
      r.printStackTrace(err);
      return 6;
    } finally {
      if (inst != null) inst.restore();
      if (tmp != null) try { Files.deleteIfExists(tmp); } catch (IOException ignored) {}
      if (pooled) {
        try {
          cleanupPooled(psNull);
        } catch (Throwable t) {
          throw new RuntimeException("tlac: pool reset failed", t);
        }
      }
    }
  }

  public static void main(String[] a) {
    if (a.length != 4) {
      System.err.println("usage: Tlac SPECDIR MODULE CFG OUT.c");
      System.exit(2);
    }
    String lib = System.getProperty(SimpleFilenameToStream.TLA_LIBRARY);
    if (lib == null || lib.isEmpty()) lib = System.getenv("TLA_LIBRARY");
    String max = System.getProperty("tlac.max", System.getenv("TLAC_MAX"));
    String nf = System.getenv("TLAC_NOFAST") != null ? "1" : "";
    String wc = System.getProperty("tlac.work.cycle", System.getenv("TLAC_WORK_CYCLE"));
    String wm = System.getProperty("tlac.work.macro", System.getenv("TLAC_WORK_MACRO"));
    String wa = System.getProperty("tlac.work.action", System.getenv("TLAC_WORK_ACTION"));
    int rc = run(new String[] {a[0], a[1], a[2], a[3], "", lib, max, nf, wc, wm, wa}, System.out, System.err, System::setOut, () -> false, false);
    if (rc != 0) System.exit(rc);
  }
}
