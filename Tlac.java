import tla2sany.semantic.*;
import tlc2.output.EC;
import tlc2.output.MP;
import tlc2.tool.Action;
import tlc2.tool.impl.FastTool;
import tlc2.util.Context;
import tlc2.util.Vect;
import util.SimpleFilenameToStream;
import util.UniqueString;

import java.io.*;
import java.nio.charset.StandardCharsets;
import java.nio.file.*;
import java.util.*;
import java.util.function.*;

public class Tlac extends TlacLive {
  private static final int MAX_AST_DEPTH = 5000;

  Tlac(FastTool tool) throws Exception { super(tool); }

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

  String gen(String specName, String maxSpec) {
    checkCancel();
    checkDepth();
    tlc2.tool.impl.ModelConfig mc = tool.getModelConfig();
    SemanticNode viewSpec = tool.getViewSpec();
    if (viewSpec != null && (!(viewSpec instanceof ExprNode ve) || ve.getLevel() > 1)) throw new Refuse("VIEW is not a state-level expression");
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
        try {
          invcB.append("  if (!(").append(invs[i].con == Context.Empty ? invIncBo(unlabel(invs[i].pred), ci, allMask, new HashSet<>()) : bo(unlabel(invs[i].pred), ci)).append(")) return ").append(i).append(";\n");
        } finally {
          boolCtx = null;
        }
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
    String mxe = maxSpec;
    if (mxe != null) for (String nm : mxe.split(",")) {
      nm = nm.trim();
      if (nm.isEmpty()) continue;
      OpDefNode md = rootOp(tool, nm);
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
    constDefPrints(assumePre);
    if (liveTaut) assumePre.append("  tl_oskip = 1; tl_fail(77, \"%s\", ").append(cq(trimNl(MP.getMessage(EC.TLC_LIVE_FORMULA_TAUTOLOGY)))).append(");\n");
    else assumeCode(assumePre);

    checkCancel();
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
      strInit.append("  ").append(strVars.get(sorted.get(r))).append(" = v_str(").append(r).append(", ").append(cq(sorted.get(r))).append(");\n");
    for (String k : sorted) if (k.length() == 1 && k.charAt(0) < 128) strInit.append("  tl_chr[").append((int) k.charAt(0)).append("] = ").append(strVars.get(k)).append(";\n");
    List<String> mvs = new ArrayList<>(mvVars.keySet());
    mvs.sort(Comparator.comparingInt(s -> UniqueString.uniqueStringOf(s).getTok()));
    for (int r = 0; r < mvs.size(); r++)
      strInit.append("  ").append(mvVars.get(mvs.get(r))).append(" = v_mv(").append(r).append(", ").append(cq(mvs.get(r))).append(");\n");

    StringBuilder out = new StringBuilder();
    if (anyUsed) out.append("#define TLAC_ANY 1\n");
    if (specHasLazyFcn) out.append("#define TLAC_LAZY_FCN 1\n");
    out.append("#include \"tlac.h\"\n#include <stdlib.h>\n#include <string.h>\n");
    out.append("#if defined(__GNUC__) && !defined(__clang__)\n#define TL_HOT __attribute__((optimize(\"O3\")))\n#else\n#define TL_HOT\n#endif\n");
    out.append("#define RVL(s, i, l) ({ V _rv = (s)[i]; if (__builtin_expect(_rv == VNONE, 0)) tl_fail(75, tl_msgs[TL_MSG_UNDEF_ID], tl_spec.slotnames[i], (l)); _rv; })\n");
    out.append("#define RVBL(s, i, l) ({ V _rv = (s)[i]; if (__builtin_expect(_rv == VNONE, 0)) tl_fail(75, tl_msgs[TL_MSG_UNDEF_ID], tl_spec.varnames[i], (l)); _rv; })\n");
    out.append("#define RV(s, i) RVL(s, i, \"\")\n");
    out.append("#define RVB(s, i) RVBL(s, i, \"\")\n");
    out.append(emitMsgs());
    out.append("V tl_merge(V f, V g);\nstatic __thread int tl_en_flag;\n");
    for (String s : strVars.values()) out.append("static V ").append(s).append(";\n");
    for (String s : mvVars.values()) out.append("static V ").append(s).append(";\n");
    StringBuilder tcon = new StringBuilder();
    out.append(typedPre(sorted, mvs, tcon));
    out.append(protos);
    out.append("static void tl_consts(void) {\n").append(strInit).append(tcon).append(consts).append(assumePre).append(symInit).append("}\n");
    out.append(bodies);
    if (specHasLazyFcn) {
      out.append("const tl_lzf_desc tl_lzfs[] = {").append(lzfDescs.isEmpty() ? "{NULL, NULL, 0u}" : String.join(", ", lzfDescs)).append("};\n");
      out.append("const tl_lzt_fn tl_lzts[] = {").append(lztFns.isEmpty() ? "NULL" : String.join(", ", lztFns)).append("};\n");
    }
    out.append("static void tl_init(V *s0) {\n  V *s1 = NULL; (void)s1;\n  TL_SITE(").append(site("Init")).append(");\n").append(specHasLazyFcn ? "  tl_in_init = 1;\n" : "").append(initB).append(specHasLazyFcn ? "  tl_in_init = 0;\n" : "").append("}\n");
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
    for (OpDeclNode v : vars) out.append(cq(v.getName().toString())).append(", ");
    out.append("NULL};\n");
    String layout = anyTyped ? typedPost(invbB, !symInit.isEmpty(), out) : null;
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
       .append(", tl_consts, tl_init, tl_next, tl_inv, tl_act, tl_initprop, ").append(symInit.isEmpty() ? "0, NULL" : anyTyped ? "1, tl_canon_t" : "1, tl_sym_canon").append(", ").append(fairs.size())
       .append(", tl_fstrong, tl_fen, tl_fstep, ").append(lives.size()).append(", tl_lives, ")
       .append(layout != null ? layout : nslots + ", " + nslots + ", tl_slotnames_, NULL, NULL, NULL, NULL, tl_inv")
       .append(", ").append(sites.size()).append(", tl_sitenames, ").append(maxNames.size()).append(maxNames.isEmpty() ? ", tl_maxnames, NULL" : ", tl_maxnames, tl_max")
       .append(hasCanonPack ? ", tl_canon_pack" : ", NULL").append(cons ? ", tl_cons, tl_acons" : ", NULL, NULL").append(gOss != null ? ", &tl_gl" : ", NULL")
       .append(hasInvc ? ", tl_invc" : ", NULL").append(tool.getActions().length == 0 ? ", 1" : ", 0")
       .append(", ").append(actOps.size()).append(", tl_actopnames").append(viewSpec != null ? ", tl_view" : ", NULL").append("};\n");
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

  public static int runDaemon(String[] a, PrintStream out, PrintStream err,
      Consumer<PrintStream> setOut, BooleanSupplier cancel) {
    String specDir = a[0], mod = a[1], cfg = a[2], outPath = a[3];
    String stdDir = a[4], tlaLib = a[5], tlacMax = a[6], nofast = a[7];
    NOFAST = "1".equals(nofast);
    PrintStream psNull = new PrintStream(OutputStream.nullOutputStream(), true, StandardCharsets.UTF_8);
    setOut.accept(psNull);
    util.ToolIO.setMode(util.ToolIO.SYSTEM);
    util.ToolIO.out = psNull;
    util.ToolIO.err = err;
    if (cancel.getAsBoolean()) return 130;
    FastTool tool;
    try {
      String cfgAbs = new File(specDir, cfg).getAbsolutePath();
      tool = new FastTool(specDir, mod, cfgAbs, resolver(specDir, tlaLib, stdDir));
    } catch (Throwable t) {
      if (cancel.getAsBoolean()) return 130;
      setOut.accept(out);
      err.println("tlac: TLC front end failed: " + t);
      return 3;
    }
    setOut.accept(out);
    if (cancel.getAsBoolean()) return 130;
    Path tmp = null;
    try {
      instances(tool);
      Tlac t = new Tlac(tool);
      t.cancelled = cancel;
      String c = t.gen(mod, tlacMax);
      Set<Integer> dm = new HashSet<>();
      for (int i = 0; i < t.vars.length; i++)
        if (t.agg(i) && (t.boxCount[i] > 0 || (t.writes[i] == 0 && t.vlay[i].hasBox()))) dm.add(i);
      if (!dm.isEmpty()) {
        if (cancel.getAsBoolean()) return 130;
        t = new Tlac(tool);
        t.cancelled = cancel;
        t.demoted.addAll(dm);
        c = t.gen(mod, tlacMax);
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
      if (tmp != null) try { Files.deleteIfExists(tmp); } catch (IOException ignored) {}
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
    int rc = runDaemon(new String[] {a[0], a[1], a[2], a[3], "", lib, max, nf}, System.out, System.err, System::setOut, () -> false);
    if (rc != 0) System.exit(rc);
  }
}
