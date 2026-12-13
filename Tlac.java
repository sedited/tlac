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

  String gen(String specName) {
    return gen(specName, System.getProperty("tlac.max", System.getenv("TLAC_MAX")));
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

  static SimpleFilenameToStream resolver(String specDir) {
    String lib = System.getProperty(SimpleFilenameToStream.TLA_LIBRARY);
    if (lib == null || lib.isEmpty()) lib = System.getenv("TLA_LIBRARY");
    return resolver(specDir, lib, null);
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
    } catch (Throwable r) {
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
