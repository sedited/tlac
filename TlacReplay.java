import tla2sany.semantic.*;
import tlc2.module.*;
import tlc2.output.EC;
import tlc2.output.MP;
import tlc2.tool.*;
import tlc2.tool.impl.CallStackTool;
import tlc2.tool.impl.FastTool;
import tlc2.tool.liveness.*;
import tlc2.util.Context;
import tlc2.util.FP64;
import tlc2.value.impl.*;
import util.Assert;
import util.UniqueString;
import java.io.*;
import java.nio.charset.StandardCharsets;
import java.util.*;
import java.util.function.*;
import java.util.stream.Collectors;

public final class TlacReplay {
  static final int PH_NONE = 0, PH_CONST = 1, PH_INIT = 2, PH_NEXT = 3, PH_INV = 4, PH_ACT = 5,
      PH_LIVE = 6, PH_LIVEINIT = 7, PH_ACONS = 8, PH_INCOMP = 9, PH_CONS = 10, PH_VIEW = 11, PH_INITPROP = 12, PH_MAX = 13;

  static final class Stop extends RuntimeException { private static final long serialVersionUID = 1L; }

  static final class P {
    final String s; int i;
    P(String s) { this.s = s; }
    boolean at(String t) { if (!s.startsWith(t, i)) return false; i += t.length(); return true; }
    void need(String t) { if (!at(t)) throw new IllegalArgumentException(t + "@" + i); }
    String ident() {
      int j = i;
      while (i < s.length() && (Character.isLetterOrDigit(s.charAt(i)) || s.charAt(i) == '_')) i++;
      if (j == i) throw new IllegalArgumentException("bad@" + i);
      return s.substring(j, i);
    }
    String str() {
      need("\"");
      StringBuilder b = new StringBuilder();
      for (;;) {
        char c = s.charAt(i++);
        if (c == '"') return b.toString();
        if (c == '\\') { c = s.charAt(i++); b.append(c == 'n' ? '\n' : c == 't' ? '\t' : c == 'r' ? '\r' : c == 'f' ? '\f' : c); }
        else b.append(c);
      }
    }
    Value atom() {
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
        int p0 = i;
        try { Value d = val(); if (at(" -> ")) { Value r = val(); need("]"); return new SetOfFcnsValue(d, r); } }
        catch (RuntimeException ignored) {}
        i = p0;
        List<UniqueString> k = new ArrayList<>(); List<Value> v = new ArrayList<>();
        do { k.add(UniqueString.uniqueStringOf(i < s.length() && s.charAt(i) == '"' ? str() : ident())); need(" |-> "); v.add(val()); } while (at(", "));
        need("]");
        return new RecordValue(k.toArray(new UniqueString[0]), v.toArray(new Value[0]), false).normalize();
      }
      if (at("(")) {
        Value first = val();
        if (at(")")) return first;
        List<Value> k = new ArrayList<>(), v = new ArrayList<>();
        need(" :> ");
        k.add(first);
        v.add(val());
        while (at(" @@ ")) { k.add(val()); need(" :> "); v.add(val()); }
        need(")");
        return new FcnRcdValue(k.toArray(new Value[0]), v.toArray(new Value[0]), false).normalize();
      }
      if (i < s.length() && s.charAt(i) == '"') return new StringValue(str());
      if (i < s.length() && (s.charAt(i) == '-' || Character.isDigit(s.charAt(i)))) {
        int j = i++; while (i < s.length() && Character.isDigit(s.charAt(i))) i++;
        return IntValue.gen(Integer.parseInt(s.substring(j, i)));
      }
      if (at("SUBSET ")) return new SubsetValue(atom());
      if (at("Seq(")) { Value v = val(); need(")"); return Sequences.Seq(v); }
      String id = ident();
      return switch (id) {
        case "TRUE" -> BoolValue.ValTrue; case "FALSE" -> BoolValue.ValFalse;
        case "Nat" -> Naturals.Nat(); case "Int" -> Integers.Int();
        case "STRING" -> Strings.STRING(); case "ANY" -> AnySet.ANY();
        default -> ModelValue.make(id);
      };
    }
    Value val() {
      Value v = atom();
      for (;;) {
        if (at(" \\cup ")) v = new SetCupValue(v, atom());
        else if (at(" \\cap ")) v = new SetCapValue(v, atom());
        else if (at(" \\ ")) v = new SetDiffValue(v, atom());
        else return v;
      }
    }
  }

  static TLCState parseState(UniqueString[] names, String[] f) {
    TLCState s = TLCState.Empty.createEmpty();
    for (int i = 0; i < names.length; i++) s.bind(names[i], new P(f[i + 1]).val());
    s.deepNormalize();
    return s;
  }

  static String nl(String s) { return s.endsWith("\n") ? s : s + "\n"; }

  static String errMsg(Throwable t) {
    if (t instanceof StackOverflowError)
      return "This was a Java StackOverflowError. It was probably the result\n"
          + "of an incorrect recursive function definition that caused TLC to enter\n"
          + "an infinite loop when trying to compute the function or its application\n"
          + "to an element in its putative domain.";
    return t.getMessage() != null ? t.getMessage() : t.toString();
  }

  static String fmtDoNextErr(Throwable t) {
    if (t instanceof EvalException ee) return ee.hasParameters() ? MP.getError(ee.getErrorCode(), ee.getParameters()) : MP.getError(ee.getErrorCode());
    return MP.getError(EC.GENERAL, MP.ECGeneralMsg("", t));
  }

  static String fmtIncomp(ITool tool, Action a, TLCState s) {
    Set<OpDeclNode> un = s.getUnassigned();
    String verb = un.size() > 1 ? "s are" : " is";
    String vs = un.stream().map(v -> v.getName().toString()).collect(Collectors.joining(", "));
    return tool.getActions().length == 1
        ? MP.getError(EC.TLC_STATE_NOT_COMPLETELY_SPECIFIED_NEXT, new String[]{verb, vs})
        : MP.getError(EC.TLC_STATE_NOT_COMPLETELY_SPECIFIED_NEXT, new String[]{a.getName().toString(), verb, vs});
  }

  static int emit(PrintStream out, int ec, int oskip, String p1, String p3) {
    out.print("META " + oskip + "\n");
    if (p1 != null && !p1.isEmpty()) out.print(nl(p1));
    out.print("\u001e\n");
    if (p3 != null && !p3.isEmpty()) out.print(nl(p3));
    out.flush();
    return EC.ExitStatus.errorConstantToExitStatus(ec);
  }

  static int emitP2(PrintStream out, CallStackTool cst, Runnable r, String p1, int defEc) {
    String p3 = ""; int ec = defEc;
    try { r.run(); }
    catch (FingerprintException fe) { p3 = MP.getError(EC.TLC_FINGERPRINT_EXCEPTION, new String[]{fe.getTrace(), fe.getRootCause().getMessage()}); ec = EC.TLC_FINGERPRINT_EXCEPTION; }
    catch (Throwable t) { p3 = MP.getError(EC.TLC_NESTED_EXPRESSION, cst.toString()); ec = EC.TLC_NESTED_EXPRESSION; }
    return emit(out, ec, 0, p1, p3);
  }

  static void checkLiveInit(ITool tool, OrderOfSolution[] oss, TLCState s) {
    if (oss == null) return;
    for (OrderOfSolution os : oss) {
      if (!os.hasTableau()) continue;
      TBGraph tb = os.getTableau();
      for (int i = 0; i < tb.getInitCnt(); i++) tb.getNode(i).isConsistent(s, tool);
    }
  }

  static void checkLiveNext(ITool tool, OrderOfSolution[] oss, TLCState s0, List<TLCState> succs) {
    if (oss == null) return;
    for (OrderOfSolution os : oss) {
      for (TLCState nxt : succs) os.checkAction(tool, s0, nxt);
      os.checkAction(tool, s0, s0);
      os.checkState(tool, s0);
      if (os.hasTableau()) {
        TBGraph tb = os.getTableau();
        for (int i = 0; i < tb.size(); i++) tb.getNode(i).isConsistent(s0, tool);
        for (TLCState nxt : succs) for (int i = 0; i < tb.size(); i++) tb.getNode(i).isConsistent(nxt, tool);
      }
    }
  }

  static final class InitRun { TLCState errState; Throwable err; int violCode; String violMsg; }

  static InitRun runInit(ITool tool, OrderOfSolution[] oss, Set<Long> seen, boolean forceChecks) {
    InitRun r = new InitRun();
    Action[] invs = tool.getInvariants(), ips = tool.getImpliedInits();
    String[] invNames = tool.getInvNames(), ipNames = tool.getImpliedInitNames();
    try {
      tool.getInitStates(s -> {
        if (r.err != null || r.violCode != 0) return null;
        try {
          if (!tool.isGoodState(s)) {
            r.errState = s; r.violCode = EC.TLC_INITIAL_STATE;
            r.violMsg = MP.getError(EC.TLC_INITIAL_STATE, new String[]{"current state is not a legal state", s.toString()});
            throw new Stop();
          }
          boolean isSeen = false;
          if (tool.isInModel(s)) { isSeen = !seen.add(s.fingerPrint()); if (!isSeen) checkLiveInit(tool, oss, s); }
          if (!isSeen || forceChecks) {
            for (int k = 0; k < invs.length; k++) if (!tool.isValid(invs[k], s)) {
              r.violCode = EC.TLC_INVARIANT_VIOLATED_INITIAL;
              r.violMsg = MP.getError(EC.TLC_INVARIANT_VIOLATED_INITIAL, new String[]{invNames[k], s.toString()});
              throw new Stop();
            }
            for (int k = 0; k < ips.length; k++) if (!tool.isValid(ips[k], s)) {
              r.violCode = EC.TLC_PROPERTY_VIOLATED_INITIAL;
              r.violMsg = MP.getError(EC.TLC_PROPERTY_VIOLATED_INITIAL, new String[]{ipNames[k], s.toString()});
              throw new Stop();
            }
          }
        } catch (Stop st) { throw st; }
        catch (Throwable t) { r.errState = s; r.err = t; throw new Stop(); }
        return null;
      });
    } catch (Stop ignored) {}
    catch (Throwable t) { if (r.err == null) r.err = t; }
    return r;
  }

  static void evalInitState(ITool tool, TLCState s, boolean doView, boolean doInv, boolean doProp) {
    if (tool.isInModel(s) && doView) s.fingerPrint();
    if (doInv) for (Action a : tool.getInvariants()) if (!tool.isValid(a, s)) return;
    if (doProp) for (Action a : tool.getImpliedInits()) if (!tool.isValid(a, s)) return;
  }

  static int replayInit(PrintStream out, FastTool tool, OrderOfSolution[] oss, int phase, TLCState s0) {
    String sym = tool.getModelConfig().getSymmetry();
    if (phase == PH_CONST && sym != null && !sym.isEmpty()) {
      OpDefNode sd = Tlac.rootOp(tool, sym);
      if (sd != null && sd.getBody() != null) {
        try { tool.eval(sd.getBody(), Context.Empty, TLCState.Empty); }
        catch (Throwable t) {
          CallStackTool cst = new CallStackTool(tool);
          return emitP2(out, cst, () -> cst.eval(sd.getBody(), Context.Empty, TLCState.Empty), MP.getError(EC.GENERAL, errMsg(t)), EC.TLC_NESTED_EXPRESSION);
        }
      }
    }
    if (s0 != null && (phase == PH_INV || phase == PH_INITPROP || phase == PH_CONS || phase == PH_VIEW)) {
      boolean doView = phase == PH_VIEW || phase == PH_CONS, doInv = phase == PH_INV, doProp = phase == PH_INITPROP;
      Throwable err = null;
      try { evalInitState(tool, s0, doView, doInv, doProp); } catch (Throwable t) { err = t; }
      if (err == null) return 126;
      String p1 = err instanceof EvalException ? MP.getError(EC.GENERAL, errMsg(err))
          : MP.getError(EC.TLC_INITIAL_STATE, new String[]{errMsg(err), s0.toString()});
      CallStackTool cst = new CallStackTool(tool);
      return emitP2(out, cst, () -> evalInitState(cst, s0, doView, doInv, doProp), p1, EC.NO_ERROR);
    }
    Set<Long> seen = new HashSet<>();
    InitRun r1 = runInit(tool, oss, seen, false);
    if (r1.violCode == EC.TLC_INITIAL_STATE) return emit(out, EC.TLC_INITIAL_STATE, 0, r1.violMsg, "");
    if (r1.err == null) return 126;
    String p1 = r1.errState != null && !(r1.err instanceof EvalException)
        ? MP.getError(EC.TLC_INITIAL_STATE, new String[]{errMsg(r1.err), r1.errState.toString()})
        : MP.getError(EC.GENERAL, errMsg(r1.err));
    CallStackTool cst = new CallStackTool(tool);
    InitRun r2 = runInit(cst, oss, seen, true);
    String p3 = "";
    int ec = EC.NO_ERROR;
    if (r2.err instanceof FingerprintException fe) {
      p3 = MP.getError(EC.TLC_FINGERPRINT_EXCEPTION, new String[]{fe.getTrace(), fe.getRootCause().getMessage()});
      ec = EC.TLC_FINGERPRINT_EXCEPTION;
    } else if (r2.err != null) {
      p3 = MP.getError(EC.TLC_NESTED_EXPRESSION, cst.toString());
      ec = EC.TLC_NESTED_EXPRESSION;
    } else if (r2.violMsg != null) {
      p3 = r2.violMsg;
    }
    return emit(out, ec, phase == PH_LIVEINIT ? 1 : 0, p1, p3);
  }

  static int replaySearch(PrintStream out, FastTool tool, OrderOfSolution[] oss, int phase, int isStackOverflow, TLCState s0, TLCState s1) {
    if (s0 == null) return 126;
    Action[] invs = tool.getInvariants(), acts = tool.getImpliedActions();
    String[] invNames = tool.getInvNames(), actNames = tool.getImpliedActNames();
    int ec = EC.NO_ERROR, oskip = 0;
    String p1 = null;
    boolean pass2 = true, isInvPass = false;
    Set<Long> seen = new HashSet<>();
    try { seen.add(s0.fingerPrint()); } catch (Throwable ignored) {}
    if (s1 != null) try { seen.add(s1.fingerPrint()); } catch (Throwable ignored) {}

    if (phase == PH_LIVE) {
      List<TLCState> succs = new ArrayList<>();
      Throwable err = null;
      try {
        for (Action a : tool.getActions()) {
          StateVec sv = tool.getNextStates(a, s0);
          for (int i = 0; i < sv.size(); i++) {
            TLCState nxt = sv.elementAt(i);
            if (tool.isGoodState(nxt) && tool.isInModel(nxt) && tool.isInActions(s0, nxt)) {
              nxt.deepNormalize();
              succs.add(nxt);
            }
          }
        }
        checkLiveNext(tool, oss, s0, succs);
      } catch (Throwable t) { err = t; }
      if (err == null) return 126;
      p1 = MP.getError(EC.GENERAL, MP.ECGeneralMsg("", err));
      ec = EC.GENERAL;
      oskip = 1;
      pass2 = false;
    } else if (s1 != null && isStackOverflow == 0 && (phase == PH_INV || phase == PH_ACT || phase == PH_ACONS || phase == PH_CONS || phase == PH_VIEW)) {
      int failIdx = -1;
      Throwable err = null;
      if (phase == PH_INV || phase == PH_ACT) {
        Action[] as = phase == PH_INV ? invs : acts;
        for (int k = 0; k < as.length; k++) {
          try { if (!(phase == PH_INV ? tool.isValid(as[k], s1) : tool.isValid(as[k], s0, s1))) break; }
          catch (Throwable t) { failIdx = k; err = t; break; }
        }
        if (err == null) return 126;
        isInvPass = phase == PH_INV;
        if (err instanceof Exception) {
          ec = isInvPass ? EC.TLC_INVARIANT_EVALUATION_FAILED : EC.TLC_ACTION_PROPERTY_EVALUATION_FAILED;
          p1 = MP.getError(ec, new String[]{(isInvPass ? invNames : actNames)[failIdx], errMsg(err)});
        } else {
          p1 = MP.getError(EC.GENERAL, MP.ECGeneralMsg("", err));
          ec = EC.GENERAL;
        }
      } else {
        try {
          if (phase == PH_VIEW) s1.fingerPrint();
          else if (tool.isInModel(s1) && phase == PH_ACONS) tool.isInActions(s0, s1);
        } catch (Throwable t) { err = t; }
        if (err == null) return 126;
        p1 = MP.getError(EC.GENERAL, MP.ECGeneralMsg("", err instanceof Exception ? new RuntimeException(err) : err));
        ec = EC.GENERAL;
      }
    } else {
      TLCState[] badS1 = {null};
      Action[] badAct = {null};
      int[] failIdx = {-1, -1};
      Throwable[] errBox = {null};
      boolean[] wrapped = {false};
      Set<Long> p1Seen = new HashSet<>();
      try { p1Seen.add(s0.fingerPrint()); } catch (Throwable ignored) {}
      try {
        tool.getNextStates(new INextStateFunctor() {
          @Override public Object addElement(TLCState s) { return addElement(s0, null, s); }
          @Override public Object addElement(TLCState cur, Action a, TLCState nxt) {
            try {
              if (!tool.isGoodState(nxt)) { badS1[0] = nxt; badAct[0] = a; throw new Stop(); }
              boolean unseen = true;
              if (tool.isInModel(nxt) && tool.isInActions(cur, nxt)) {
                nxt.deepNormalize();
                unseen = p1Seen.add(nxt.fingerPrint());
              }
              if (unseen) for (int k = 0; k < invs.length; k++) {
                try { if (!tool.isValid(invs[k], nxt)) return null; }
                catch (Exception e) { failIdx[0] = k; badS1[0] = nxt; errBox[0] = e; throw new Stop(); }
              }
              for (int k = 0; k < acts.length; k++) {
                try { if (!tool.isValid(acts[k], cur, nxt)) return null; }
                catch (Exception e) { failIdx[1] = k; badS1[0] = nxt; errBox[0] = e; throw new Stop(); }
              }
            } catch (Stop st) { throw st; }
            catch (Exception e) { errBox[0] = new RuntimeException(e); wrapped[0] = true; throw new Stop(); }
            return null;
          }
        }, s0);
      } catch (Stop ignored) {}
      catch (Throwable t) { if (errBox[0] == null) errBox[0] = t; }
      if (phase == PH_NEXT && s1 == null && badS1[0] != null) return 126;
      if (badS1[0] != null && errBox[0] == null) {
        p1 = fmtIncomp(tool, badAct[0], badS1[0]);
        ec = EC.TLC_STATE_NOT_COMPLETELY_SPECIFIED_NEXT;
        pass2 = false;
      } else if (errBox[0] == null) {
        return 126;
      } else if (failIdx[0] >= 0) {
        isInvPass = true;
        seen.addAll(p1Seen);
        ec = EC.TLC_INVARIANT_EVALUATION_FAILED;
        p1 = MP.getError(ec, new String[]{invNames[failIdx[0]], errMsg(errBox[0])});
      } else if (failIdx[1] >= 0) {
        ec = EC.TLC_ACTION_PROPERTY_EVALUATION_FAILED;
        p1 = MP.getError(ec, new String[]{actNames[failIdx[1]], errMsg(errBox[0])});
      } else if (wrapped[0]) {
        p1 = MP.getError(EC.GENERAL, MP.ECGeneralMsg("", errBox[0]));
        ec = EC.GENERAL;
      } else if (errBox[0] instanceof EvalException || errBox[0] instanceof Assert.TLCRuntimeException) {
        p1 = fmtDoNextErr(errBox[0]);
        ec = errBox[0] instanceof EvalException ee ? ee.getErrorCode() : EC.GENERAL;
      } else {
        seen.addAll(p1Seen);
        p1 = MP.getError(EC.GENERAL, MP.ECGeneralMsg("", errBox[0]));
        ec = EC.GENERAL;
      }
    }

    String p3 = "";
    if (pass2) {
      CallStackTool cst = new CallStackTool(tool);
      try {
        String sym = tool.getModelConfig().getSymmetry();
        boolean hasSym = sym != null && !sym.isEmpty() && s1 != null && s1.allAssigned();
        boolean pastS1 = !isInvPass || s1 == null;
        long s1Fp = s1 != null ? s1.fingerPrint() : 0L;
        for (Action a : cst.getActions()) {
          StateVec sv = cst.getNextStates(a, s0);
          for (int i = 0; i < sv.size(); i++) {
            TLCState nxt = sv.elementAt(i);
            if (!cst.isGoodState(nxt)) return emit(out, ec, oskip, p1, p3);
            boolean unseen = true;
            if (cst.isInModel(nxt) && cst.isInActions(s0, nxt)) {
              nxt.deepNormalize();
              long fp = nxt.fingerPrint();
              if (!pastS1) {
                seen.add(fp);
                if (fp == s1Fp && (hasSym || nxt.equals(s1))) pastS1 = true;
                unseen = false;
              } else {
                unseen = seen.add(fp);
              }
            }
            if (unseen) {
              for (int k = 0; k < invs.length; k++)
                if (!cst.isValid(invs[k], nxt)) return emit(out, ec, oskip, p1, p3);
            }
            for (int k = 0; k < acts.length; k++)
              if (!cst.isValid(acts[k], s0, nxt)) return emit(out, ec, oskip, p1, p3);
          }
        }
      } catch (FingerprintException fe) {
        p3 = MP.getError(EC.TLC_FINGERPRINT_EXCEPTION, new String[]{fe.getTrace(), fe.getRootCause().getMessage()});
        ec = EC.TLC_FINGERPRINT_EXCEPTION;
      } catch (EvalException ee) {
        p3 = MP.getError(EC.TLC_NESTED_EXPRESSION, cst.toString());
        ec = ee.getErrorCode();
      } catch (Throwable t) {
        p3 = MP.getError(EC.TLC_NESTED_EXPRESSION, cst.toString());
        ec = EC.TLC_NESTED_EXPRESSION;
      }
    }
    return emit(out, ec, oskip, p1, p3);
  }

  static int replayMax(PrintStream out, FastTool tool, String[] maxNames, TLCState target) {
    if (maxNames == null || target == null) return 126;
    Throwable err = null;
    OpDefNode failMd = null;
    String badNonInt = null;
    for (String nm : maxNames) {
      OpDefNode md = Tlac.rootOp(tool, nm);
      if (md == null || md.getBody() == null) continue;
      try {
        Object v = tool.eval(md.getBody(), Context.Empty, target);
        if (!(v instanceof IntValue)) { badNonInt = nm; break; }
      } catch (Throwable t) { err = t; failMd = md; break; }
    }
    if (err != null) {
      String p1 = fmtDoNextErr(err);
      int ec = err instanceof EvalException ee ? ee.getErrorCode() : EC.GENERAL;
      CallStackTool cst = new CallStackTool(tool);
      String p3 = "";
      try { cst.eval(failMd.getBody(), Context.Empty, target); }
      catch (FingerprintException fe) { p3 = MP.getError(EC.TLC_FINGERPRINT_EXCEPTION, new String[]{fe.getTrace(), fe.getRootCause().getMessage()}); ec = EC.TLC_FINGERPRINT_EXCEPTION; }
      catch (EvalException ee) { p3 = MP.getError(EC.TLC_NESTED_EXPRESSION, cst.toString()); ec = ee.getErrorCode(); }
      catch (Throwable t) { p3 = MP.getError(EC.TLC_NESTED_EXPRESSION, cst.toString()); ec = EC.TLC_NESTED_EXPRESSION; }
      return emit(out, ec, 0, p1, p3);
    }
    if (badNonInt != null) {
      emit(out, EC.GENERAL, 0, "Error: TLAC_MAX " + badNonInt + " did not evaluate to an integer", "");
      return 75;
    }
    return 126;
  }

  public static int runDaemon(String[] a, PrintStream out, PrintStream err, Consumer<PrintStream> setOut, BooleanSupplier cancel) {
    return run(a, out, err, setOut, cancel, true);
  }

  public static int runDaemonUnpooled(String[] a, PrintStream out, PrintStream err, Consumer<PrintStream> setOut, BooleanSupplier cancel) {
    return run(a, out, err, setOut, cancel, false);
  }

  private static int run(String[] a, PrintStream out, PrintStream err, Consumer<PrintStream> setOut, BooleanSupplier cancel, boolean pooled) {
    PrintStream psNull = new PrintStream(OutputStream.nullOutputStream(), true, StandardCharsets.UTF_8);
    setOut.accept(psNull);
    try {
      if (cancel.getAsBoolean()) return 130;
      String cfgAbs = new File(a[0], a[2]).getAbsolutePath();
      if (pooled) Tlac.preparePooled(cfgAbs, Tlac.resolver(a[0], a[4], a[3]), psNull);
      util.ToolIO.setMode(util.ToolIO.SYSTEM);
      util.ToolIO.out = psNull;
      util.ToolIO.err = psNull;
      FP64.Init(0);
      FastTool tool = new FastTool(a[0], a[1], cfgAbs, Tlac.resolver(a[0], a[4], a[3]));
      UniqueString[] names = null;
      String[] maxNames = null;
      int phase = PH_NONE, inSearch = 0, isStackOverflow = 0;
      TLCState s0 = null, s1 = null;
      for (String line : a[5].split("\n")) {
        if (line.isEmpty()) continue;
        String[] f = line.split("\t", -1);
        switch (f[0]) {
          case "H" -> {
            names = new UniqueString[f.length - 1];
            for (int i = 1; i < f.length; i++) names[i - 1] = UniqueString.uniqueStringOf(f[i]);
          }
          case "P" -> {
            phase = Integer.parseInt(f[1]);
            inSearch = Integer.parseInt(f[2]);
            isStackOverflow = Integer.parseInt(f[3]);
          }
          case "M" -> maxNames = Arrays.copyOfRange(f, 1, f.length);
          case "0" -> s0 = parseState(names, f);
          case "1" -> s1 = parseState(names, f);
        }
      }
      ByteArrayOutputStream buf = pooled ? new ByteArrayOutputStream() : null;
      PrintStream dst = pooled ? new PrintStream(buf, true, StandardCharsets.UTF_8) : out;
      int rc;
      if (phase == PH_MAX) {
        rc = replayMax(dst, tool, maxNames, s1 != null ? s1 : s0);
      } else {
        OrderOfSolution[] oss = null;
        if (tool.getImpliedTemporals().length > 0 && (phase == PH_LIVE || phase == PH_LIVEINIT || inSearch == 0))
          try { oss = Liveness.processLiveness(tool); } catch (RuntimeException ignored) {}
        rc = inSearch != 0 ? replaySearch(dst, tool, oss, phase, isStackOverflow, s0, s1) : replayInit(dst, tool, oss, phase, s0);
      }
      if (pooled) {
        dst.flush();
        byte[] data = buf.toByteArray();
        String s = new String(data, StandardCharsets.UTF_8);
        // HotSpot C2 OmitStackTraceInFastThrow drops Helpful NPE messages in long-lived ReqLoaders,
        // causing MethodValue/MP to emit unexpanded "%2%" or bare "java.lang.NullPointerException".
        if (s.contains("but it produced the following error:\n%2%") || s.contains("\njava.lang.NullPointerException\n"))
          return -99;
        out.write(data);
        out.flush();
      }
      return rc;
    } catch (Throwable t) {
      err.println("tlac: replay failed: " + t);
      return 125;
    } finally {
      setOut.accept(out);
      if (pooled) {
        try {
          Tlac.cleanupPooled(psNull);
        } catch (Throwable t) {
          throw new RuntimeException("tlac: replay pool reset failed", t);
        }
      }
    }
  }

  public static void main(String[] a) throws Exception {
    if (a.length < 3) System.exit(125);
    String std = a.length >= 4 ? a[3] : "", lib = a.length >= 5 ? a[4] : "";
    if (!std.isEmpty()) TlacDaemon.extractStdMods(java.nio.file.Path.of(std), TlacReplay.class.getClassLoader());
    String body = new String(System.in.readAllBytes(), StandardCharsets.UTF_8);
    System.exit(run(new String[]{a[0], a[1], a[2], std, lib, body}, System.out, System.err, System::setOut, () -> false, false));
  }
}
