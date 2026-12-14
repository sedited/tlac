import tla2sany.semantic.OpDefNode;
import tlc2.tool.Action;
import tlc2.tool.INextStateFunctor;
import tlc2.tool.StateVec;
import tlc2.tool.TLCState;
import tlc2.tool.impl.FastTool;
import tlc2.util.Context;
import tlc2.util.FP64;
import tlc2.value.impl.*;
import util.SimpleFilenameToStream;
import util.UniqueString;

import java.io.*;
import java.util.*;
import java.util.regex.Pattern;

public final class Oracle {
  final FastTool tool;
  final PrintStream out;
  UniqueString[] names;
  String[] maxNames;
  OpDefNode[] maxOps;
  long[] maxBest;
  boolean[] maxHas;
  int maxChecked;
  final Map<Long, TLCState> inits = new HashMap<>();
  long states, succs;
  String line;

  Oracle(FastTool tool, PrintStream out) { this.tool = tool; this.out = out; }

  static SimpleFilenameToStream resolver(String specDir) {
    String lib = System.getProperty(SimpleFilenameToStream.TLA_LIBRARY);
    if (lib == null || lib.isEmpty()) lib = System.getenv("TLA_LIBRARY");
    List<String> paths = new ArrayList<>();
    paths.add(specDir);
    if (lib != null && !lib.isEmpty())
      for (String p : lib.split(Pattern.quote(File.pathSeparator)))
        if (!p.isEmpty()) paths.add(p);
    return new SimpleFilenameToStream(paths.toArray(new String[0]));
  }

  public static void main(String[] a) throws Exception {
    int off = a.length == 4 && a[0].equals("--oracle") ? 1 : 0;
    if (a.length - off != 3) {
      System.err.println("usage: Oracle SPECDIR MODULE CFG");
      System.exit(2);
    }
    PrintStream realOut = System.out;
    System.setOut(new PrintStream(OutputStream.nullOutputStream()));
    FastTool tool;
    try {
      tool = new FastTool(a[off], a[off + 1], new File(a[off], a[off + 2]).getAbsolutePath(), resolver(a[off]));
    } catch (Throwable t) {
      realOut.println("Error: oracle: TLC front end failed: " + t);
      realOut.flush();
      System.exit(8);
      return;
    }
    FP64.Init(0);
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

  public static final class P {
    public final String s;
    public int i;
    public P(String s) { this.s = s; }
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
    public Value val() {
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
      tool.getNextStates(new INextStateFunctor() {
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

  OpDefNode rootOp(String name) {
    for (OpDefNode d : tool.getSpecProcessor().getRootModule().getOpDefs())
      if (d.getName().toString().equals(name)) return d;
    return null;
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

  boolean maxErrors(TLCState s) {
    if (maxOps == null) return false;
    for (OpDefNode md : maxOps) {
      if (md == null || md.getBody() == null) continue;
      Object v = tool.eval(md.getBody(), Context.Empty, s);
      if (!(v instanceof IntValue)) return true;
    }
    return false;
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
          if (maxErrors(t)) return true;
        }
        return false;
      }
      if (maxErrors(s)) return true;
      Map<Long, TLCState> n = next(s);
      firstFalse(tool.getInvariants(), s, null);
      for (TLCState t : n.values()) {
        tool.isInModel(t);
        tool.isInActions(s, t);
        firstFalse(tool.getInvariants(), t, null);
        firstFalse(tool.getImpliedActions(), s, t);
        if (maxErrors(t)) return true;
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
        case "MH" -> {
          int k = f.length - 1;
          maxNames = new String[k];
          maxOps = new OpDefNode[k];
          maxBest = new long[k];
          maxHas = new boolean[k];
          for (int i = 0; i < k; i++) {
            maxNames[i] = f[i + 1];
            maxOps[i] = rootOp(maxNames[i]);
          }
        }
        case "MS" -> {
          TLCState s = state(f, 1);
          for (int k = 0; maxOps != null && k < maxOps.length; k++) {
            try {
              Object v = tool.eval(maxOps[k].getBody(), Context.Empty, s);
              if (!(v instanceof IntValue iv)) { rc = fail("TLAC_MAX " + maxNames[k] + " did not evaluate to integer in TLC", s, null); break; }
              if (!maxHas[k] || iv.val > maxBest[k]) { maxHas[k] = true; maxBest[k] = iv.val; }
            } catch (Throwable t) {
              rc = fail("TLC raises an error evaluating TLAC_MAX " + maxNames[k] + ", tlac does not", s, err(t));
              break;
            }
          }
        }
        case "MX" -> {
          int k = Integer.parseInt(f[1]);
          boolean chas = Integer.parseInt(f[2]) != 0;
          long cval = Long.parseLong(f[3]);
          if (chas != maxHas[k]) {
            rc = fail("TLAC_MAX " + maxNames[k] + " presence differs (TLC " + maxHas[k] + ", tlac " + chas + ")", null, null);
          } else if (chas) {
            TLCState ws = state(f, 4);
            if (cval != maxBest[k]) {
              rc = fail("maximum of " + maxNames[k] + " differs (TLC " + maxBest[k] + ", tlac " + cval + ")", ws, null);
            } else {
              try {
                Object v = tool.eval(maxOps[k].getBody(), Context.Empty, ws);
                if (!(v instanceof IntValue iv) || iv.val != cval)
                  rc = fail("TLAC_MAX " + maxNames[k] + " witness evaluates to " + v + " in TLC, tlac claims " + cval, ws, null);
              } catch (Throwable t) {
                rc = fail("TLC raises an error evaluating TLAC_MAX " + maxNames[k] + " on witness", ws, err(t));
              }
            }
          }
          if (rc == 0) maxChecked++;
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
    if (rc == 0) out.println("Oracle: " + states + " states and " + succs + " successors checked against TLC" + (inits.isEmpty() ? "" : ", " + inits.size() + " initial states") + (maxChecked > 0 ? ", " + maxChecked + " maxima" : "") + ", no mismatch.");
    return rc;
  }
}
