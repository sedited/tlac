#!/usr/bin/env python3
import argparse
import csv
import hashlib
import json
import os
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ProcessPoolExecutor, ThreadPoolExecutor, as_completed

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), '..'))
DEFAULT_WORK = os.path.join(tempfile.gettempdir(), 'tlac-trace-validator')

JAVA_LINES = [
    'import java.io.*;',
    'import java.util.ArrayList;',
    'import java.util.HashSet;',
    'import java.util.List;',
    'import java.util.Set;',
    'import tla2sany.semantic.*;',
    'import tlc2.module.*;',
    'import tlc2.tool.*;',
    'import tlc2.tool.impl.*;',
    'import tlc2.util.*;',
    'import tlc2.value.*;',
    'import tlc2.value.impl.*;',
    'import util.*;',
    '',
    'public final class TlcTraceCheck {',
    '  static final class ValParser {',
    '    final String s;',
    '    int i;',
    '    ValParser(String s) { this.s = s; }',
    '    void ws() { while (i < s.length() && Character.isWhitespace(s.charAt(i))) i++; }',
    '    boolean peek(String t) { ws(); return s.startsWith(t, i); }',
    '    boolean eat(String t) { ws(); if (s.startsWith(t, i)) { i += t.length(); return true; } return false; }',
    '    void need(String t) { if (!eat(t)) throw new IllegalArgumentException("expected " + t + " at " + i + " in " + s); }',
    '    boolean identStart(char c) { return Character.isLetter(c) || c == \'_\'; }',
    '    boolean identChar(char c) { return Character.isLetterOrDigit(c) || c == \'_\'; }',
    '    String ident() {',
    '      ws();',
    '      int st = i;',
    '      if (i < s.length() && identStart(s.charAt(i))) {',
    '        i++;',
    '        while (i < s.length() && identChar(s.charAt(i))) i++;',
    '        return s.substring(st, i);',
    '      }',
    '      throw new IllegalArgumentException("expected ident at " + i + " in " + s);',
    '    }',
    '    Value parse() {',
    '      Value v = parseSetOp();',
    '      ws();',
    '      if (i != s.length()) throw new IllegalArgumentException("trailing at " + i + " in " + s);',
    '      return v;',
    '    }',
    '    Value parseSetOp() {',
    '      Value v = parseUnary();',
    '      while (true) {',
    '        if (eat("\\\\cup")) v = new SetCupValue(v, parseUnary());',
    '        else if (eat("\\\\cap")) v = new SetCapValue(v, parseUnary());',
    '        else if (eat("\\\\")) v = new SetDiffValue(v, parseUnary());',
    '        else break;',
    '      }',
    '      return v;',
    '    }',
    '    Value parseUnary() {',
    '      if (peekWord("SUBSET")) { eat("SUBSET"); return new SubsetValue(parseUnary()); }',
    '      return parseAtom();',
    '    }',
    '    boolean peekWord(String w) {',
    '      ws();',
    '      if (!s.startsWith(w, i)) return false;',
    '      int e = i + w.length();',
    '      return e >= s.length() || !identChar(s.charAt(e));',
    '    }',
    '    Value parseAtom() {',
    '      ws();',
    '      if (i >= s.length()) throw new IllegalArgumentException("eof in " + s);',
    '      char c = s.charAt(i);',
    '      if (c == \'"\') return parseStr();',
    '      if (c == \'-\' || Character.isDigit(c)) return parseInt();',
    '      if (eat("<<")) return parseTuple();',
    '      if (eat("{")) return parseSet();',
    '      if (eat("[")) return parseBracket();',
    '      if (eat("(")) return parseParen();',
    '      String id = ident();',
    '      if (id.equals("TRUE")) return BoolValue.ValTrue;',
    '      if (id.equals("FALSE")) return BoolValue.ValFalse;',
    '      if (id.equals("Nat")) return Naturals.Nat();',
    '      if (id.equals("Int")) return Integers.Int();',
    '      if (id.equals("STRING")) return Strings.STRING();',
    '      if (id.equals("BOOLEAN")) {',
    '        Value[] bs = new Value[]{BoolValue.ValFalse, BoolValue.ValTrue};',
    '        return new SetEnumValue(bs, true);',
    '      }',
    '      if (id.equals("Seq") && eat("(")) {',
    '        Value a = parseSetOp();',
    '        need(")");',
    '        return Sequences.Seq(a);',
    '      }',
    '      return ModelValue.make(id);',
    '    }',
    '    Value parseStr() {',
    '      i++;',
    '      StringBuilder sb = new StringBuilder();',
    '      while (i < s.length()) {',
    '        char c = s.charAt(i++);',
    '        if (c == \'"\') return new StringValue(sb.toString());',
    '        if (c == \'\\\\\' && i < s.length()) {',
    '          char n = s.charAt(i);',
    '          if (n == \'"\' || n == \'\\\\\') { sb.append(n); i++; continue; }',
    '          if (n == \'n\') { sb.append(\'\\n\'); i++; continue; }',
    '          if (n == \'t\') { sb.append(\'\\t\'); i++; continue; }',
    '          if (n == \'r\') { sb.append(\'\\r\'); i++; continue; }',
    '        }',
    '        sb.append(c);',
    '      }',
    '      throw new IllegalArgumentException("unterminated string in " + s);',
    '    }',
    '    Value parseInt() {',
    '      int st = i;',
    '      if (s.charAt(i) == \'-\') i++;',
    '      while (i < s.length() && Character.isDigit(s.charAt(i))) i++;',
    '      int n = Integer.parseInt(s.substring(st, i));',
    '      return IntValue.gen(n);',
    '    }',
    '    Value parseTuple() {',
    '      List<Value> xs = new ArrayList<>();',
    '      if (!eat(">>")) {',
    '        do { xs.add(parseSetOp()); } while (eat(","));',
    '        need(">>");',
    '      }',
    '      return new TupleValue(xs.toArray(new Value[0]));',
    '    }',
    '    Value parseSet() {',
    '      List<Value> xs = new ArrayList<>();',
    '      if (!eat("}")) {',
    '        do { xs.add(parseSetOp()); } while (eat(","));',
    '        need("}");',
    '      }',
    '      SetEnumValue sv = new SetEnumValue(xs.toArray(new Value[0]), false);',
    '      sv.normalize();',
    '      return sv;',
    '    }',
    '    Value parseBracket() {',
    '      ws();',
    '      int save = i;',
    '      if (i < s.length() && identStart(s.charAt(i))) {',
    '        String f0 = ident();',
    '        if (eat("|->")) {',
    '          List<UniqueString> ks = new ArrayList<>();',
    '          List<Value> vs = new ArrayList<>();',
    '          ks.add(UniqueString.uniqueStringOf(f0));',
    '          vs.add(parseSetOp());',
    '          while (eat(",")) {',
    '            ks.add(UniqueString.uniqueStringOf(ident()));',
    '            need("|->");',
    '            vs.add(parseSetOp());',
    '          }',
    '          need("]");',
    '          RecordValue rv = new RecordValue(ks.toArray(new UniqueString[0]), vs.toArray(new Value[0]), false);',
    '          rv.normalize();',
    '          return rv;',
    '        }',
    '      }',
    '      i = save;',
    '      Value dom = parseSetOp();',
    '      need("->");',
    '      Value rng = parseSetOp();',
    '      need("]");',
    '      return new SetOfFcnsValue(dom, rng);',
    '    }',
    '    Value parseParen() {',
    '      Value first = parseSetOp();',
    '      if (eat(":>")) {',
    '        List<Value> ks = new ArrayList<>();',
    '        List<Value> vs = new ArrayList<>();',
    '        ks.add(first);',
    '        vs.add(parseSetOp());',
    '        while (eat("@@")) {',
    '          ks.add(parseSetOp());',
    '          need(":>");',
    '          vs.add(parseSetOp());',
    '        }',
    '        need(")");',
    '        FcnRcdValue fv = new FcnRcdValue(ks.toArray(new Value[0]), vs.toArray(new Value[0]), false);',
    '        fv.normalize();',
    '        return fv;',
    '      }',
    '      need(")");',
    '      return first;',
    '    }',
    '  }',
    '',
    '  static TLCState permuteState(TLCState s, IMVPerm p, OpDeclNode[] vars) {',
    '    TLCState out = TLCState.Empty.createEmpty();',
    '    for (OpDeclNode v : vars) {',
    '      UniqueString n = v.getName();',
    '      out.bind(n, s.lookup(n).permute(p));',
    '    }',
    '    out.deepNormalize();',
    '    return out;',
    '  }',
    '',
    '  static boolean statesEqual(TLCState a, TLCState b, OpDeclNode[] vars) {',
    '    for (OpDeclNode v : vars) {',
    '      UniqueString n = v.getName();',
    '      IValue va = a.lookup(n);',
    '      IValue vb = b.lookup(n);',
    '      if (va == null || vb == null) return false;',
    '      try {',
    '        if (!va.equals(vb)) return false;',
    '      } catch (RuntimeException e) {',
    '        return false;',
    '      }',
    '    }',
    '    return true;',
    '  }',
    '',
    '  static boolean sameModSym(TLCState a, TLCState b, IMVPerm[] perms, OpDeclNode[] vars) {',
    '    if (statesEqual(a, b, vars)) return true;',
    '    if (perms != null) {',
    '      for (IMVPerm p : perms) {',
    '        if (statesEqual(permuteState(a, p, vars), b, vars)) return true;',
    '      }',
    '    }',
    '    return false;',
    '  }',
    '',
    '  static boolean isInit(FastTool tool, TLCState s, IMVPerm[] perms, OpDeclNode[] vars) {',
    '    Vect<Action> inits = tool.getInitStateSpec();',
    '    if (inits.size() > 0) {',
    '      try {',
    '        boolean ok = true;',
    '        for (int k = 0; k < inits.size(); k++) {',
    '          if (!tool.isValid(inits.elementAt(k), s)) { ok = false; break; }',
    '        }',
    '        if (ok) return true;',
    '        if (perms != null) {',
    '          for (IMVPerm p : perms) {',
    '            TLCState ps = permuteState(s, p, vars);',
    '            boolean pok = true;',
    '            for (int k = 0; k < inits.size(); k++) {',
    '              if (!tool.isValid(inits.elementAt(k), ps)) { pok = false; break; }',
    '            }',
    '            if (pok) return true;',
    '          }',
    '        }',
    '        return false;',
    '      } catch (Throwable ignored) {',
    '      }',
    '    }',
    '    final boolean[] found = new boolean[]{false};',
    '    try {',
    '      tool.getInitStates(new IStateFunctor() {',
    '        public Object addElement(TLCState st) {',
    '          st.deepNormalize();',
    '          if (sameModSym(st, s, perms, vars)) found[0] = true;',
    '          return null;',
    '        }',
    '      });',
    '    } catch (Throwable ignored) {',
    '    }',
    '    return found[0];',
    '  }',
    '',
    '  static final class StepResult {',
    '    boolean matched;',
    '    boolean matchedExact;',
    '    TLCState matchedConcrete;',
    '    int totalValid;',
    '    TLCState firstValid;',
    '    boolean hitError;',
    '    boolean hitAssert;',
    '    String errMsg;',
    '    boolean invViolatedDuringError;',
    '  }',
    '',
    '  static boolean isAssertMsg(Throwable t) {',
    '    Throwable cur = t;',
    '    while (cur != null) {',
    '      String m = cur.getMessage();',
    '      if (m != null && (m.contains("first argument of Assert") || m.contains("Assert evaluated to FALSE"))) return true;',
    '      cur = cur.getCause();',
    '    }',
    '    return false;',
    '  }',
    '',
    '  static StepResult expandFrom(FastTool tool, TLCState from, TLCState target, Action checkInv, boolean reqAC, IMVPerm[] perms, OpDeclNode[] vars) {',
    '    StepResult res = new StepResult();',
    '    Action[] acts = tool.getActions();',
    '    for (Action act : acts) {',
    '      try {',
    '        tool.getNextStates(new INextStateFunctor() {',
    '          public Object addElement(TLCState st) { return addElement(from, act, st); }',
    '          public Object addElement(TLCState s0, Action a, TLCState s1) {',
    '            if (!s1.allAssigned()) return null;',
    '            s1.deepNormalize();',
    '            if (reqAC && !tool.isInActions(from, s1)) return null;',
    '            res.totalValid++;',
    '            if (res.firstValid == null) res.firstValid = s1.deepCopy();',
    '            if (target != null && !res.matchedExact) {',
    '              if (statesEqual(s1, target, vars)) {',
    '                res.matched = true;',
    '                res.matchedExact = true;',
    '                res.matchedConcrete = s1.deepCopy();',
    '              } else if (!res.matched && sameModSym(s1, target, perms, vars)) {',
    '                res.matched = true;',
    '                res.matchedConcrete = s1.deepCopy();',
    '              }',
    '            }',
    '            if (checkInv != null && !res.invViolatedDuringError) {',
    '              try {',
    '                if (!tool.isValid(checkInv, s1)) res.invViolatedDuringError = true;',
    '              } catch (Throwable t) {',
    '                if (isAssertMsg(t)) res.hitAssert = true;',
    '              }',
    '            }',
    '            return null;',
    '          }',
    '        }, from);',
    '      } catch (Throwable t) {',
    '        res.hitError = true;',
    '        if (res.errMsg == null) res.errMsg = t.toString();',
    '        if (isAssertMsg(t)) res.hitAssert = true;',
    '      }',
    '    }',
    '    return res;',
    '  }',
    '',
    '  static StepResult expandAllActions(FastTool tool, TLCState from, TLCState target, Action checkInv, boolean reqAC, IMVPerm[] perms, OpDeclNode[] vars) {',
    '    StepResult res = new StepResult();',
    '    Action[] acts = tool.getActions();',
    '    for (Action act : acts) {',
    '      try {',
    '        StateVec sv = tool.getNextStates(act, from);',
    '        for (int k = 0; k < sv.size(); k++) {',
    '          TLCState s1 = sv.elementAt(k);',
    '          if (!s1.allAssigned()) continue;',
    '          s1.deepNormalize();',
    '          if (reqAC && !tool.isInActions(from, s1)) continue;',
    '          res.totalValid++;',
    '          if (res.firstValid == null) res.firstValid = s1.deepCopy();',
    '          if (target != null && !res.matchedExact) {',
    '            if (statesEqual(s1, target, vars)) {',
    '              res.matched = true;',
    '              res.matchedExact = true;',
    '              res.matchedConcrete = s1.deepCopy();',
    '            } else if (!res.matched && sameModSym(s1, target, perms, vars)) {',
    '              res.matched = true;',
    '              res.matchedConcrete = s1.deepCopy();',
    '            }',
    '          }',
    '          if (checkInv != null && !res.invViolatedDuringError) {',
    '            try {',
    '              if (!tool.isValid(checkInv, s1)) res.invViolatedDuringError = true;',
    '            } catch (Throwable t) {',
    '              if (isAssertMsg(t)) res.hitAssert = true;',
    '            }',
    '          }',
    '        }',
    '      } catch (Throwable t) {',
    '        res.hitError = true;',
    '        if (res.errMsg == null) res.errMsg = t.toString();',
    '        if (isAssertMsg(t)) res.hitAssert = true;',
    '      }',
    '    }',
    '    if (res.hitError && !res.matched) {',
    '      StepResult r2 = expandFrom(tool, from, target, checkInv, reqAC, perms, vars);',
    '      if (r2.matched) { res.matched = true; res.matchedConcrete = r2.matchedConcrete; }',
    '      if (r2.totalValid > res.totalValid) { res.totalValid = r2.totalValid; res.firstValid = r2.firstValid; }',
    '      if (r2.invViolatedDuringError) res.invViolatedDuringError = true;',
    '      if (r2.hitAssert) res.hitAssert = true;',
    '    }',
    '    return res;',
    '  }',
    '',
    '  static String readLineExact(BufferedReader br) throws IOException {',
    '    String s = br.readLine();',
    '    if (s == null) throw new EOFException();',
    '    return s;',
    '  }',
    '',
    '  static String readChars(BufferedReader br, int len) throws IOException {',
    '    char[] buf = new char[len];',
    '    int off = 0;',
    '    while (off < len) {',
    '      int r = br.read(buf, off, len - off);',
    '      if (r < 0) throw new EOFException();',
    '      off += r;',
    '    }',
    '    int nl = br.read();',
    '    if (nl == \'\\r\') br.read();',
    '    return new String(buf);',
    '  }',
    '',
    '  public static void main(String[] args) throws Exception {',
    '    PrintStream realOut = System.out;',
    '    ByteArrayOutputStream tlcCap = new ByteArrayOutputStream();',
    '    System.setOut(new PrintStream(tlcCap));',
    '    String specDir = args[0];',
    '    String module = args[1];',
    '    String cfgPath = args[2];',
    '    String tracePath = args[3];',
    '    FastTool tool;',
    '    try {',
    '      FP64.Init(0);',
    '      String lib = System.getProperty("TLA-Library");',
    '      List<String> paths = new ArrayList<>();',
    '      paths.add(specDir);',
    '      if (lib != null) for (String p : lib.split(java.util.regex.Pattern.quote(File.pathSeparator))) if (!p.isEmpty()) paths.add(p);',
    '      tool = new FastTool(specDir, module, cfgPath, new SimpleFilenameToStream(paths.toArray(new String[0])));',
    '    } catch (Throwable t) {',
    '      realOut.println("FAIL frontend_error " + t.toString().replace(\'\\n\', \' \'));',
    '      realOut.flush();',
    '      System.exit(1);',
    '      return;',
    '    }',
    '    ModelConfig mc = tool.getModelConfig();',
    '    OpDeclNode[] vars = TLCState.Empty.getVars();',
    '    IMVPerm[] perms = tool.hasSymmetry() ? tool.getSymmetryPerms() : null;',
    '    StringBuilder vlist = new StringBuilder();',
    '    for (int i = 0; i < vars.length; i++) { if (i > 0) vlist.append(","); vlist.append(vars[i].getName().toString()); }',
    '    Vect propsVect = mc.getProperties();',
    '    StringBuilder plist = new StringBuilder();',
    '    for (int i = 0; i < propsVect.size(); i++) { if (i > 0) plist.append(","); plist.append(propsVect.elementAt(i).toString()); }',
    '    realOut.println("META has_spec=" + (mc.configDefinesSpecification() ? "1" : "0")',
    '      + " spec=" + (mc.getSpec() != null ? mc.getSpec() : "")',
    '      + " has_sym=" + (tool.hasSymmetry() ? "1" : "0")',
    '      + " vars=" + vlist.toString()',
    '      + " props=" + plist.toString());',
    '    String cls;',
    '    String target;',
    '    boolean initViol;',
    '    String lassoKind;',
    '    int lassoTarget;',
    '    int nStates;',
    '    List<TLCState> states = new ArrayList<>();',
    '    try (BufferedReader br = new BufferedReader(new FileReader(tracePath))) {',
    '      cls = readLineExact(br).trim();',
    '      target = readLineExact(br).trim();',
    '      initViol = readLineExact(br).trim().equals("1");',
    '      lassoKind = readLineExact(br).trim();',
    '      lassoTarget = Integer.parseInt(readLineExact(br).trim());',
    '      nStates = Integer.parseInt(readLineExact(br).trim());',
    '      Set<String> declared = new HashSet<>();',
    '      for (OpDeclNode v : vars) declared.add(v.getName().toString());',
    '      for (int si = 0; si < nStates; si++) {',
    '        int nv = Integer.parseInt(readLineExact(br).trim());',
    '        TLCState st = TLCState.Empty.createEmpty();',
    '        Set<String> seen = new HashSet<>();',
    '        for (int vi = 0; vi < nv; vi++) {',
    '          String hdr = readLineExact(br);',
    '          int tab = hdr.indexOf(\'\\t\');',
    '          String vn = hdr.substring(0, tab);',
    '          int vlen = Integer.parseInt(hdr.substring(tab + 1));',
    '          String vexpr = readChars(br, vlen);',
    '          if (!declared.contains(vn)) {',
    '            realOut.println("FAIL state_" + (si + 1) + "_unknown_var " + vn);',
    '            realOut.flush();',
    '            System.exit(1);',
    '            return;',
    '          }',
    '          Value val = new ValParser(vexpr).parse();',
    '          st.bind(UniqueString.uniqueStringOf(vn), val);',
    '          seen.add(vn);',
    '        }',
    '        if (seen.size() != declared.size()) {',
    '          realOut.println("FAIL state_" + (si + 1) + "_missing_vars expected=" + declared.size() + " got=" + seen.size());',
    '          realOut.flush();',
    '          System.exit(1);',
    '          return;',
    '        }',
    '        st.deepNormalize();',
    '        states.add(st);',
    '      }',
    '    } catch (Throwable t) {',
    '      realOut.println("FAIL parse_trace_value " + t.toString().replace(\'\\n\', \' \'));',
    '      realOut.flush();',
    '      System.exit(1);',
    '      return;',
    '    }',
    '    if (cls.equals("assert") && nStates == 0) {',
    '      final int capMark = tlcCap.size();',
    '      final boolean[] hitAssert = new boolean[]{false};',
    '      final int[] checked = new int[]{0};',
    '      try {',
    '        tool.getInitStates(new IStateFunctor() {',
    '          public Object addElement(TLCState s) {',
    '            if (hitAssert[0] || checked[0] >= 128) return null;',
    '            checked[0]++;',
    '            s.deepNormalize();',
    '            for (Action inv : tool.getInvariants()) {',
    '              try { tool.isValid(inv, s); } catch (Throwable t) { if (isAssertMsg(t)) hitAssert[0] = true; }',
    '            }',
    '            if (!hitAssert[0]) {',
    '              for (Action ip : tool.getImpliedInits()) {',
    '                try { tool.isValid(ip, s); } catch (Throwable t) { if (isAssertMsg(t)) hitAssert[0] = true; }',
    '              }',
    '            }',
    '            if (!hitAssert[0]) {',
    '              try { tool.isInModel(s); } catch (Throwable t) { if (isAssertMsg(t)) hitAssert[0] = true; }',
    '            }',
    '            return null;',
    '          }',
    '        });',
    '      } catch (Throwable t) {',
    '        if (isAssertMsg(t)) hitAssert[0] = true;',
    '      }',
    '      if (!hitAssert[0] && tlcCap.toString().substring(capMark).contains("first argument of Assert")) hitAssert[0] = true;',
    '      if (hitAssert[0]) { realOut.println("OK assert_init"); realOut.flush(); return; }',
    '      if (tool.getImpliedTemporals().length > 0) {',
    '        realOut.println("OK assert_need_tlc_check");',
    '        realOut.flush();',
    '        return;',
    '      }',
    '      realOut.println("FAIL assert_init_not_triggered");',
    '      realOut.flush();',
    '      System.exit(1);',
    '      return;',
    '    }',
    '    if (nStates == 0) {',
    '      realOut.println("FAIL empty_trace");',
    '      realOut.flush();',
    '      System.exit(1);',
    '      return;',
    '    }',
    '    if (!isInit(tool, states.get(0), perms, vars)) {',
    '      realOut.println("FAIL step0_init_invalid");',
    '      realOut.flush();',
    '      System.exit(1);',
    '      return;',
    '    }',
    '    boolean needConsFirst = (nStates > 1) || cls.equals("deadlock") || cls.equals("temporal");',
    '    if (needConsFirst && !tool.isInModel(states.get(0))) {',
    '      realOut.println("FAIL step0_constraint_violated");',
    '      realOut.flush();',
    '      System.exit(1);',
    '      return;',
    '    }',
    '    TLCState[] concreteNext = new TLCState[nStates];',
    '    for (int i = 0; i < nStates - 1; i++) {',
    '      if (!tool.isInModel(states.get(i))) {',
    '        realOut.println("FAIL state_" + (i + 1) + "_constraint_violated");',
    '        realOut.flush();',
    '        System.exit(1);',
    '        return;',
    '      }',
    '      boolean reqAC = !((i == nStates - 2) && (cls.equals("invariant") || cls.equals("property") || cls.equals("assert") || cls.equals("error")));',
    '      StepResult sr = expandAllActions(tool, states.get(i), states.get(i + 1), null, reqAC, perms, vars);',
    '      boolean stutterOk = cls.equals("temporal") && statesEqual(states.get(i), states.get(i + 1), vars);',
    '      if (!sr.matched && !stutterOk) {',
    '        realOut.println("FAIL invalid_transition_" + (i + 1) + "_to_" + (i + 2));',
    '        realOut.flush();',
    '        System.exit(1);',
    '        return;',
    '      }',
    '      concreteNext[i + 1] = sr.matchedConcrete != null ? sr.matchedConcrete : states.get(i + 1);',
    '    }',
    '    if (cls.equals("invariant")) {',
    '      Action[] invs = tool.getInvariants();',
    '      String[] names = tool.getInvNames();',
    '      int idx = -1;',
    '      for (int k = 0; k < names.length; k++) if (names[k].equals(target)) { idx = k; break; }',
    '      if (idx < 0) {',
    '        realOut.println("FAIL unknown_invariant " + target);',
    '        realOut.flush();',
    '        System.exit(1);',
    '        return;',
    '      }',
    '      Action inv = invs[idx];',
    '      for (int i = 0; i < nStates - 1; i++) {',
    '        boolean h = tool.isValid(inv, states.get(i));',
    '        if (!h) {',
    '          realOut.println("FAIL earlier_invariant_violation state=" + (i + 1) + " inv=" + target);',
    '          realOut.flush();',
    '          System.exit(1);',
    '          return;',
    '        }',
    '      }',
    '      boolean lastHolds = tool.isValid(inv, states.get(nStates - 1));',
    '      if (!lastHolds) {',
    '        realOut.println("OK invariant=" + target + " len=" + nStates);',
    '        realOut.flush();',
    '        return;',
    '      }',
    '      if (!initViol) {',
    '        StepResult sr = expandAllActions(tool, states.get(nStates - 1), null, inv, false, perms, vars);',
    '        if (sr.hitError && sr.invViolatedDuringError) {',
    '          realOut.println("OK invariant=" + target + " len=" + nStates + " error_cut=1");',
    '          realOut.flush();',
    '          return;',
    '        }',
    '      }',
    '      realOut.println("FAIL spurious_invariant_holds_on_last_state inv=" + target);',
    '      realOut.flush();',
    '      System.exit(1);',
    '      return;',
    '    }',
    '    if (cls.equals("init_property")) {',
    '      Action[] ips = tool.getImpliedInits();',
    '      String[] names = tool.getImpliedInitNames();',
    '      int idx = -1;',
    '      for (int k = 0; k < names.length; k++) if (names[k].equals(target)) { idx = k; break; }',
    '      if (idx < 0) {',
    '        realOut.println("FAIL unknown_init_property " + target);',
    '        realOut.flush();',
    '        System.exit(1);',
    '        return;',
    '      }',
    '      if (!tool.isValid(ips[idx], states.get(0))) {',
    '        realOut.println("OK init_property=" + target);',
    '        realOut.flush();',
    '        return;',
    '      }',
    '      realOut.println("FAIL spurious_init_property_holds prop=" + target);',
    '      realOut.flush();',
    '      System.exit(1);',
    '      return;',
    '    }',
    '    if (cls.equals("property")) {',
    '      if (nStates < 2) {',
    '        realOut.println("FAIL action_property_trace_too_short");',
    '        realOut.flush();',
    '        System.exit(1);',
    '        return;',
    '      }',
    '      Action[] aps = tool.getImpliedActions();',
    '      String[] names = tool.getImpliedActNames();',
    '      int idx = -1;',
    '      for (int k = 0; k < names.length; k++) if (names[k].equals(target)) { idx = k; break; }',
    '      if (idx < 0) {',
    '        realOut.println("FAIL unknown_action_property " + target);',
    '        realOut.flush();',
    '        System.exit(1);',
    '        return;',
    '      }',
    '      Action ap = aps[idx];',
    '      for (int i = 0; i < nStates - 2; i++) {',
    '        TLCState dst = concreteNext[i + 1] != null ? concreteNext[i + 1] : states.get(i + 1);',
    '        if (!tool.isValid(ap, states.get(i), dst)) {',
    '          realOut.println("FAIL earlier_action_property_violation step=" + (i + 1) + "_to_" + (i + 2) + " prop=" + target);',
    '          realOut.flush();',
    '          System.exit(1);',
    '          return;',
    '        }',
    '      }',
    '      TLCState lastDst = concreteNext[nStates - 1] != null ? concreteNext[nStates - 1] : states.get(nStates - 1);',
    '      if (!tool.isValid(ap, states.get(nStates - 2), lastDst)) {',
    '        realOut.println("OK action_property=" + target + " len=" + nStates);',
    '        realOut.flush();',
    '        return;',
    '      }',
    '      realOut.println("FAIL spurious_action_property_holds prop=" + target);',
    '      realOut.flush();',
    '      System.exit(1);',
    '      return;',
    '    }',
    '    if (cls.equals("deadlock")) {',
    '      if (!mc.getCheckDeadlock()) {',
    '        realOut.println("FAIL deadlock_reported_with_check_deadlock_false");',
    '        realOut.flush();',
    '        System.exit(1);',
    '        return;',
    '      }',
    '      TLCState last = states.get(nStates - 1);',
    '      if (!tool.isInModel(last)) {',
    '        realOut.println("FAIL deadlock_state_violates_constraint");',
    '        realOut.flush();',
    '        System.exit(1);',
    '        return;',
    '      }',
    '      StepResult sr = expandAllActions(tool, last, null, null, false, perms, vars);',
    '      if (sr.totalValid == 0) {',
    '        realOut.println("OK deadlock len=" + nStates);',
    '        realOut.flush();',
    '        return;',
    '      }',
    '      realOut.println("FAIL spurious_deadlock enabled_succs=" + sr.totalValid);',
    '      realOut.flush();',
    '      System.exit(1);',
    '      return;',
    '    }',
    '    if (cls.equals("error")) {',
    '      realOut.println("OK error_path len=" + nStates);',
    '      realOut.flush();',
    '      return;',
    '    }',
    '    if (cls.equals("assert")) {',
    '      TLCState last = states.get(nStates - 1);',
    '      final int capMark = tlcCap.size();',
    '      boolean hit = false;',
    '      for (Action inv : tool.getInvariants()) {',
    '        try { tool.isValid(inv, last); } catch (Throwable t) { if (isAssertMsg(t)) hit = true; }',
    '      }',
    '      if (!hit) {',
    '        try { tool.isInModel(last); } catch (Throwable t) { if (isAssertMsg(t)) hit = true; }',
    '      }',
    '      if (!hit) {',
    '        StepResult sr = expandAllActions(tool, last, null, null, false, perms, vars);',
    '        if (sr.hitAssert) hit = true;',
    '      }',
    '      if (!hit && nStates >= 2) {',
    '        TLCState prev = states.get(nStates - 2);',
    '        for (Action ap : tool.getImpliedActions()) {',
    '          try { tool.isValid(ap, prev, last); } catch (Throwable t) { if (isAssertMsg(t)) hit = true; }',
    '        }',
    '      }',
    '      if (!hit && tlcCap.toString().substring(capMark).contains("first argument of Assert")) hit = true;',
    '      if (hit) {',
    '        realOut.println("OK assert len=" + nStates);',
    '        realOut.flush();',
    '        return;',
    '      }',
    '      realOut.println("FAIL spurious_assert_not_triggered len=" + nStates);',
    '      realOut.flush();',
    '      System.exit(1);',
    '      return;',
    '    }',
    '    if (cls.equals("temporal")) {',
    '      TLCState last = states.get(nStates - 1);',
    '      if (!tool.isInModel(last)) {',
    '        realOut.println("FAIL temporal_last_state_violates_constraint");',
    '        realOut.flush();',
    '        System.exit(1);',
    '        return;',
    '      }',
    '      if (lassoKind.equals("back")) {',
    '        if (lassoTarget < 1 || lassoTarget > nStates) {',
    '          realOut.println("FAIL invalid_lasso_target " + lassoTarget);',
    '          realOut.flush();',
    '          System.exit(1);',
    '          return;',
    '        }',
    '        TLCState back = states.get(lassoTarget - 1);',
    '        StepResult sr = expandAllActions(tool, last, back, null, true, perms, vars);',
    '        boolean stutterOk = statesEqual(last, back, vars);',
    '        if (!sr.matched && !stutterOk) {',
    '          realOut.println("FAIL invalid_lasso_edge_" + nStates + "_to_" + lassoTarget);',
    '          realOut.flush();',
    '          System.exit(1);',
    '          return;',
    '        }',
    '      } else if (!lassoKind.equals("stutter")) {',
    '        realOut.println("FAIL temporal_missing_lasso_suffix");',
    '        realOut.flush();',
    '        System.exit(1);',
    '        return;',
    '      }',
    '      realOut.println("OK temporal_steps len=" + nStates + " lasso=" + lassoKind + ":" + lassoTarget);',
    '      realOut.flush();',
    '      return;',
    '    }',
    '    realOut.println("FAIL unsupported_verdict " + cls);',
    '    realOut.flush();',
    '    System.exit(1);',
    '  }',
    '}',
]
JAVA_SRC = '\n'.join(JAVA_LINES) + '\n'

CFG_KEYWORDS = {
    'SPECIFICATION', 'INIT', 'NEXT', 'INVARIANT', 'INVARIANTS',
    'PROPERTY', 'PROPERTIES', 'CONSTRAINT', 'CONSTRAINTS',
    'ACTION_CONSTRAINT', 'ACTION_CONSTRAINTS', 'CONSTANT', 'CONSTANTS',
    'SYMMETRY', 'VIEW', 'ALIAS', 'CHECK_DEADLOCK', 'POSTCONDITION',
    'TYPE', 'TYPE_CONSTRAINT', 'TERMINAL',
}

TLA_VALUE_KEYWORDS = {'TRUE', 'FALSE', 'Nat', 'Int', 'STRING', 'BOOLEAN', 'Seq', 'SUBSET'}


def find_jar():
    jar = os.environ.get('TLA2TOOLS')
    if jar and os.path.isfile(jar):
        return jar
    for cand in (os.path.join(ROOT, 'tla2tools.jar'), os.path.join(ROOT, '..', 'tla2tools.jar')):
        if os.path.isfile(cand):
            return os.path.abspath(cand)
    raise RuntimeError('tla2tools.jar not found; set TLA2TOOLS or run inside nix develop')


def run_cmd(cmd, cwd=None, env=None, cap=120):
    p = subprocess.Popen(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, start_new_session=True)
    try:
        out, _ = p.communicate(timeout=cap)
        return p.returncode, out.decode(errors='replace')
    except subprocess.TimeoutExpired:
        try:
            os.killpg(p.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        p.communicate()
        return -9, 'TIMEOUT'


def ensure_java_validator(work_dir, jar):
    h = hashlib.sha256((JAVA_SRC + '|' + jar).encode()).hexdigest()[:16]
    cls_dir = os.path.join(work_dir, 'cls-' + h)
    marker = os.path.join(cls_dir, 'TlcTraceCheck.class')
    if os.path.isfile(marker):
        return cls_dir
    os.makedirs(work_dir, exist_ok=True)
    tmp_dir = tempfile.mkdtemp(prefix='jbuild-', dir=work_dir)
    try:
        src_path = os.path.join(tmp_dir, 'TlcTraceCheck.java')
        with open(src_path, 'w') as f:
            f.write(JAVA_SRC)
        javac = shutil.which('javac')
        cmd = [javac] if javac else ['java', '-m', 'jdk.compiler/com.sun.tools.javac.Main']
        cmd += ['-nowarn', '-cp', jar, '-d', tmp_dir, src_path]
        rc, out = run_cmd(cmd, cap=60)
        if rc != 0:
            raise RuntimeError('javac failed: ' + out)
        try:
            os.rename(tmp_dir, cls_dir)
            tmp_dir = None
        except OSError:
            if not os.path.isfile(marker):
                raise
    finally:
        if tmp_dir and os.path.isdir(tmp_dir):
            shutil.rmtree(tmp_dir, ignore_errors=True)
    return cls_dir


def ensure_cds_archive(work_dir, jar):
    jsa = os.path.join(work_dir, 'tlc.jsa')
    if os.path.isfile(jsa):
        return jsa
    os.makedirs(work_dir, exist_ok=True)
    d = tempfile.mkdtemp(prefix='jsa-', dir=work_dir)
    try:
        tla = os.path.join(d, 'JsaDummy.tla')
        cfg = os.path.join(d, 'JsaDummy.cfg')
        with open(tla, 'w') as f:
            f.write('---- MODULE JsaDummy ----\nVARIABLE x\nInit == x = 0\nNext == x\' = x\n====\n')
        with open(cfg, 'w') as f:
            f.write('INIT Init\nNEXT Next\n')
        tmp_jsa = os.path.join(d, 'tlc.jsa')
        rc, _ = run_cmd([
            'java', '-Djava.io.tmpdir=' + d, '-XX:+UseSerialGC', '-Xmx512m',
            '-XX:TieredStopAtLevel=1', '-XX:ArchiveClassesAtExit=' + tmp_jsa,
            '-cp', jar, 'tlc2.TLC', '-workers', '1', '-nowarning',
            '-metadir', os.path.join(d, 'md'), '-config', cfg, tla
        ], cwd=d, cap=60)
        if os.path.isfile(tmp_jsa):
            try:
                os.replace(tmp_jsa, jsa)
            except OSError:
                pass
    finally:
        shutil.rmtree(d, ignore_errors=True)
    return jsa if os.path.isfile(jsa) else ''


def parse_tlac_output(text):
    cls = None
    target = ''
    init_violated = False
    for line in text.splitlines():
        m = re.match(r'^Error: Invariant ([A-Za-z0-9_]+) is violated by the initial state:', line)
        if m:
            cls, target, init_violated = 'invariant', m.group(1), True
            break
        m = re.match(r'^Error: Invariant ([A-Za-z0-9_]+) is violated', line)
        if m:
            cls, target, init_violated = 'invariant', m.group(1), False
            break
        m = re.match(r'^Error: Property ([A-Za-z0-9_]+) is violated by the initial state:', line)
        if m:
            cls, target, init_violated = 'init_property', m.group(1), True
            break
        m = re.match(r'^Error: Action property ([A-Za-z0-9_]+) is violated', line)
        if m:
            cls, target, init_violated = 'property', m.group(1), False
            break
        if line.startswith('Error: Temporal properties were violated'):
            cls = 'temporal'
            break
        if line.startswith('Error: Deadlock reached'):
            cls = 'deadlock'
            break
        if 'The first argument of Assert evaluated to FALSE' in line:
            cls = 'assert'
            break
    if cls is None and re.search(r'^Error: (?!The behavior up to this point is:)', text, re.M) and re.search(r'^Error: The behavior up to this point is:$', text, re.M):
        cls = 'error'
    states = []
    cur = None
    cur_var = None
    lasso_kind = 'none'
    lasso_target = 0
    in_trace = False
    lines = text.splitlines()
    for line in lines:
        if re.match(r'^Error: (The behavior up to this point is:|The following behavior constitutes a counter-example:)', line):
            in_trace = True
            cur = None
            cur_var = None
            continue
        if re.search(r'is violated by the initial state:$', line):
            in_trace = True
            cur = {}
            cur_var = None
            states.append(cur)
            continue
        m = re.match(r'^State (\d+):(.*)$', line)
        if m:
            in_trace = True
            rest = m.group(2).strip()
            if rest.startswith('Stuttering'):
                lasso_kind = 'stutter'
                lasso_target = len(states)
                cur = None
                cur_var = None
                continue
            cur = {}
            cur_var = None
            states.append(cur)
            continue
        m = re.match(r'^Back to state (\d+)\b', line)
        if m:
            lasso_kind = 'back'
            lasso_target = int(m.group(1))
            cur = None
            cur_var = None
            in_trace = False
            continue
        if cur is not None:
            if (line.strip() == '' or
                    re.match(r'^\d+ states generated', line) or
                    line.startswith('Finished ') or
                    line.startswith('Error:') or
                    line.startswith('The depth ') or
                    line.startswith('Progress(')):
                cur = None
                cur_var = None
                continue
            if line.startswith('/\\ '):
                body = line[3:]
                eq = body.find(' = ')
                if eq > 0:
                    vn = body[:eq].strip()
                    val = body[eq + 3:]
                    cur[vn] = val
                    cur_var = vn
                    continue
            if line[0] in ' \t' and cur_var is not None:
                cur[cur_var] = cur[cur_var] + ' ' + line.strip()
                continue
            m_assign = re.match(r'^([A-Za-z_][A-Za-z0-9_]*) = (.*)$', line)
            if m_assign:
                vn = m_assign.group(1)
                val = m_assign.group(2)
                cur[vn] = val
                cur_var = vn
                continue
            cur = None
            cur_var = None
    if cls == 'error' and states and 'null' in states[-1].values():
        states = states[:-1]
    return {
        'cls': cls,
        'target': target,
        'init_violated': init_violated,
        'states': states,
        'lasso_kind': lasso_kind,
        'lasso_target': lasso_target,
    }


class TlaValueRewriter:
    def __init__(self, s, mvs, flags):
        self.s = s
        self.i = 0
        self.mvs = mvs
        self.flags = flags

    def ws(self):
        while self.i < len(self.s) and self.s[self.i].isspace():
            self.i += 1

    def eat(self, tok):
        self.ws()
        if self.s.startswith(tok, self.i):
            self.i += len(tok)
            return True
        return False

    def peek_word(self, w):
        self.ws()
        if not self.s.startswith(w, self.i):
            return False
        e = self.i + len(w)
        return e >= len(self.s) or not (self.s[e].isalnum() or self.s[e] == '_')

    def ident(self):
        self.ws()
        st = self.i
        if self.i < len(self.s) and (self.s[self.i].isalpha() or self.s[self.i] == '_'):
            self.i += 1
            while self.i < len(self.s) and (self.s[self.i].isalnum() or self.s[self.i] == '_'):
                self.i += 1
            return self.s[st:self.i]
        raise ValueError('expected ident at %d in %r' % (self.i, self.s))

    def parse(self):
        out = self.parse_setop()
        self.ws()
        if self.i != len(self.s):
            raise ValueError('trailing %r in %r' % (self.s[self.i:], self.s))
        return out

    def parse_setop(self):
        v = self.parse_unary()
        while True:
            if self.eat('\\cup'):
                v = '(' + v + ' \\cup ' + self.parse_unary() + ')'
            elif self.eat('\\cap'):
                v = '(' + v + ' \\cap ' + self.parse_unary() + ')'
            elif self.eat('\\'):
                v = '(' + v + ' \\ ' + self.parse_unary() + ')'
            else:
                break
        return v

    def parse_unary(self):
        if self.peek_word('SUBSET'):
            self.eat('SUBSET')
            return '(SUBSET ' + self.parse_unary() + ')'
        return self.parse_atom()

    def parse_atom(self):
        self.ws()
        c = self.s[self.i]
        if c == '"':
            return self.parse_str()
        if c == '-' or c.isdigit():
            return self.parse_int()
        if self.eat('<<'):
            xs = []
            if not self.eat('>>'):
                while True:
                    xs.append(self.parse_setop())
                    if not self.eat(','):
                        break
                if not self.eat('>>'):
                    raise ValueError('expected >>')
            return '<<' + ', '.join(xs) + '>>'
        if self.eat('{'):
            xs = []
            if not self.eat('}'):
                while True:
                    xs.append(self.parse_setop())
                    if not self.eat(','):
                        break
                if not self.eat('}'):
                    raise ValueError('expected }')
            return '{' + ', '.join(xs) + '}'
        if self.eat('['):
            self.ws()
            save = self.i
            if self.i < len(self.s) and (self.s[self.i].isalpha() or self.s[self.i] == '_'):
                f0 = self.ident()
                if self.eat('|->'):
                    parts = [f0 + ' |-> ' + self.parse_setop()]
                    while self.eat(','):
                        fn = self.ident()
                        if not self.eat('|->'):
                            raise ValueError('expected |->')
                        parts.append(fn + ' |-> ' + self.parse_setop())
                    if not self.eat(']'):
                        raise ValueError('expected ]')
                    return '[' + ', '.join(parts) + ']'
            self.i = save
            dom = self.parse_setop()
            if not self.eat('->'):
                raise ValueError('expected ->')
            rng = self.parse_setop()
            if not self.eat(']'):
                raise ValueError('expected ]')
            return '[' + dom + ' -> ' + rng + ']'
        if self.eat('('):
            first = self.parse_setop()
            if self.eat(':>'):
                self.flags['tlc'] = True
                pairs = [first + ' :> ' + self.parse_setop()]
                while self.eat('@@'):
                    k = self.parse_setop()
                    if not self.eat(':>'):
                        raise ValueError('expected :>')
                    pairs.append(k + ' :> ' + self.parse_setop())
                if not self.eat(')'):
                    raise ValueError('expected )')
                return '(' + ' @@ '.join(pairs) + ')'
            if not self.eat(')'):
                raise ValueError('expected )')
            return '(' + first + ')'
        ident = self.ident()
        if ident in ('TRUE', 'FALSE', 'BOOLEAN'):
            return ident
        if ident in ('Nat', 'Int'):
            self.flags['int'] = True
            return ident
        if ident == 'STRING':
            return ident
        if ident == 'Seq' and self.eat('('):
            self.flags['seq'] = True
            inner = self.parse_setop()
            if not self.eat(')'):
                raise ValueError('expected )')
            return 'Seq(' + inner + ')'
        self.mvs.add(ident)
        return '__tv_mv_' + ident

    def parse_str(self):
        self.i += 1
        out = ['"']
        while self.i < len(self.s):
            c = self.s[self.i]
            self.i += 1
            if c == '"':
                out.append('"')
                return ''.join(out)
            if c == '\\' and self.i < len(self.s):
                n = self.s[self.i]
                if n in ('"', '\\', 'n', 't', 'r'):
                    out.append('\\' + n)
                    self.i += 1
                    continue
                out.append('\\\\')
                continue
            if c == '\n':
                out.append('\\n')
            elif c == '\t':
                out.append('\\t')
            elif c == '\r':
                out.append('\\r')
            else:
                out.append(c)
        raise ValueError('unterminated string')

    def parse_int(self):
        st = self.i
        if self.s[self.i] == '-':
            self.flags['int'] = True
            self.i += 1
        while self.i < len(self.s) and self.s[self.i].isdigit():
            self.i += 1
        tok = self.s[st:self.i]
        if tok == '-2147483648':
            return '(-2147483647 - 1)'
        return tok


def strip_cfg_comments(text):
    out = []
    i = 0
    n = len(text)
    depth = 0
    while i < n:
        if depth == 0 and text.startswith('\\*', i):
            while i < n and text[i] != '\n':
                i += 1
            continue
        if text.startswith('(*', i):
            depth += 1
            i += 2
            continue
        if depth > 0 and text.startswith('*)', i):
            depth -= 1
            i += 2
            continue
        if depth == 0:
            out.append(text[i])
        i += 1
    return ''.join(out)


def extract_cfg_constants(cfg_path):
    raw = strip_cfg_comments(open(cfg_path).read())
    tokens = re.split(r'(\s+)', raw)
    blocks = []
    in_const = False
    cur = []
    for tok in tokens:
        if not tok:
            continue
        if tok.strip() in CFG_KEYWORDS:
            if in_const and cur:
                blocks.append(''.join(cur).strip())
                cur = []
            in_const = tok.strip() in ('CONSTANT', 'CONSTANTS')
            if in_const:
                cur = [tok]
        elif in_const:
            cur.append(tok)
    if in_const and cur:
        blocks.append(''.join(cur).strip())
    return '\n'.join(b for b in blocks if b)


def write_trace_payload(path, parsed):
    with open(path, 'w') as f:
        f.write((parsed['cls'] or '') + '\n')
        f.write((parsed['target'] or '') + '\n')
        f.write(('1' if parsed['init_violated'] else '0') + '\n')
        f.write(parsed['lasso_kind'] + '\n')
        f.write(str(parsed['lasso_target']) + '\n')
        f.write(str(len(parsed['states'])) + '\n')
        for st in parsed['states']:
            f.write(str(len(st)) + '\n')
            for vn, vexpr in st.items():
                f.write('%s\t%d\n%s\n' % (vn, len(vexpr), vexpr))


def run_tlc_lasso_check(spec_dir, module, cfg_path, parsed, meta, work_dir, jar, jsa, lib=None):
    d = tempfile.mkdtemp(prefix='lasso-', dir=work_dir)
    try:
        for fn in os.listdir(spec_dir):
            if fn.endswith('.tla'):
                os.symlink(os.path.join(spec_dir, fn), os.path.join(d, fn))
        varnames = [v for v in meta.get('vars', '').split(',') if v]
        idx_var = '__tv_idx'
        while idx_var in varnames:
            idx_var += '_'
        mvs = set()
        flags = {'tlc': False, 'int': False, 'seq': False}
        state_defs = []
        prime_defs = []
        for idx, st in enumerate(parsed['states'], 1):
            unprimed = []
            primed = []
            for vn in varnames:
                rew = TlaValueRewriter(st[vn], mvs, flags).parse()
                unprimed.append('(%s = %s)' % (vn, rew))
                primed.append("(%s' = %s)" % (vn, rew))
            state_defs.append('__tv_s%d == %s' % (idx, ' /\\ '.join(unprimed)))
            prime_defs.append('__tv_p%d == %s' % (idx, ' /\\ '.join(primed)))
        exts = [module]
        if flags['int']:
            exts.append('Integers')
        if flags['seq']:
            exts.append('Sequences')
        if flags['tlc']:
            exts.append('TLC')
        tla_lines = [
            '---- MODULE MC_ValidateTrace ----',
            'EXTENDS ' + ', '.join(exts),
        ]
        if mvs:
            tla_lines.append('CONSTANTS ' + ', '.join('__tv_mv_' + mv for mv in sorted(mvs)))
        tla_lines.append('VARIABLE ' + idx_var)
        tla_lines.extend(state_defs)
        tla_lines.extend(prime_defs)
        tla_lines.append('__tv_init == %s = 1 /\\ __tv_s1' % idx_var)
        n = len(parsed['states'])
        edges = []
        for i in range(1, n):
            edges.append('(%s = %d /\\ %s\' = %d /\\ __tv_p%d)' % (idx_var, i, idx_var, i + 1, i + 1))
        if parsed['lasso_kind'] == 'back' and 1 <= parsed['lasso_target'] < n:
            k = parsed['lasso_target']
            edges.append('(%s = %d /\\ %s\' = %d /\\ __tv_p%d)' % (idx_var, n, idx_var, k, k))
        if edges:
            tla_lines.append('__tv_step == ' + ' \\/ '.join(edges))
        else:
            tla_lines.append('__tv_step == FALSE')
        all_vars = '<<' + ', '.join([idx_var] + varnames) + '>>'
        tla_lines.append('__tv_spec == __tv_init /\\ [][__tv_step]_%s /\\ WF_%s(__tv_step)' % (all_vars, all_vars))
        tla_lines.append('====')
        tla_path = os.path.join(d, 'MC_ValidateTrace.tla')
        with open(tla_path, 'w') as f:
            f.write('\n'.join(tla_lines) + '\n')

        base_consts = extract_cfg_constants(cfg_path)
        mv_consts = '\n'.join('CONSTANT __tv_mv_%s = %s' % (mv, mv) for mv in sorted(mvs))

        def make_jvm(tmp_sub):
            os.makedirs(tmp_sub, exist_ok=True)
            jb = ['java'] + (['-DTLA-Library=' + lib] if lib else []) + ['-Djava.io.tmpdir=' + tmp_sub, '-XX:+UseSerialGC', '-Xmx512m', '-XX:TieredStopAtLevel=1']
            if jsa:
                jb += ['-Xshare:auto', '-XX:SharedArchiveFile=' + jsa]
            return jb + ['-cp', jar, 'tlc2.TLC', '-workers', '1', '-nowarning']

        need_spec = meta.get('has_spec') == '1' and bool(meta.get('spec'))
        props = [p for p in meta.get('props', '').split(',') if p]
        spec_cmd = None
        prop_cmd = None
        if need_spec:
            spec_cfg = os.path.join(d, 'check_spec.cfg')
            with open(spec_cfg, 'w') as f:
                if base_consts:
                    f.write(base_consts + '\n')
                if mv_consts:
                    f.write(mv_consts + '\n')
                f.write('SPECIFICATION __tv_spec\n')
                f.write('PROPERTY %s\n' % meta['spec'])
                f.write('CHECK_DEADLOCK FALSE\n')
            spec_cmd = make_jvm(os.path.join(d, 't1')) + ['-metadir', os.path.join(d, 'm1'), '-config', spec_cfg, tla_path]
        if props:
            prop_cfg = os.path.join(d, 'check_prop.cfg')
            with open(prop_cfg, 'w') as f:
                if base_consts:
                    f.write(base_consts + '\n')
                if mv_consts:
                    f.write(mv_consts + '\n')
                f.write('SPECIFICATION __tv_spec\n')
                for p in props:
                    f.write('PROPERTY %s\n' % p)
                f.write('CHECK_DEADLOCK FALSE\n')
            prop_cmd = make_jvm(os.path.join(d, 't2')) + ['-metadir', os.path.join(d, 'm2'), '-config', prop_cfg, tla_path]

        if spec_cmd and prop_cmd:
            with ThreadPoolExecutor(max_workers=2) as ex:
                f1 = ex.submit(run_cmd, spec_cmd, cwd=d, cap=120)
                f2 = ex.submit(run_cmd, prop_cmd, cwd=d, cap=120)
                rc1, out1 = f1.result()
                rc2, out2 = f2.result()
        else:
            rc1, out1 = run_cmd(spec_cmd, cwd=d, cap=120) if spec_cmd else (0, '')
            rc2, out2 = run_cmd(prop_cmd, cwd=d, cap=120) if prop_cmd else (0, '')

        if need_spec:
            if rc1 != 0 or 'Model checking completed. No error has been found' not in out1:
                reason = 'lasso_violates_spec_or_fairness'
                if 'Parsing or semantic analysis failed' in out1 or 'not defined in the specification' in out1:
                    reason = 'lasso_tlc_spec_check_parse_error'
                elif 'TLC threw an unexpected exception' in out1:
                    reason = 'lasso_tlc_spec_check_exception'
                return False, reason, out1[-600:]
        if not props:
            return False, 'temporal_no_properties_in_cfg', ''
        if 'Model checking completed. No error has been found' in out2:
            return False, 'spurious_temporal_lasso_satisfies_property', out2[-400:]
        if ('Error: Temporal properties were violated' in out2 or
                'Error: Action property ' in out2 or
                'is violated by the initial state' in out2):
            return True, 'ok', ''
        return False, 'lasso_tlc_prop_check_error rc=%s' % rc2, out2[-600:]
    finally:
        shutil.rmtree(d, ignore_errors=True)


def validate_trace(spec_dir, module, config, tlac_text, work_dir=DEFAULT_WORK, jar=None, cls_dir=None, jsa=None, lib=None):
    lib = lib or os.environ.get('TLA_LIBRARY') or None
    jar = jar or find_jar()
    os.makedirs(work_dir, exist_ok=True)
    cls_dir = cls_dir or ensure_java_validator(work_dir, jar)
    if jsa is None:
        jsa = ensure_cds_archive(work_dir, jar)
    cfg_base = config[:-4] if config.endswith('.cfg') else config
    cfg_path = os.path.abspath(os.path.join(spec_dir, cfg_base + '.cfg'))
    cfg_noext = os.path.abspath(os.path.join(spec_dir, cfg_base))
    spec_dir = os.path.abspath(spec_dir)
    parsed = parse_tlac_output(tlac_text)
    if not parsed['cls']:
        return {'ok': False, 'cls': 'unknown', 'reason': 'no_counterexample_verdict_in_output', 'len': 0, 'detail': tlac_text[:400]}
    d = tempfile.mkdtemp(prefix='val-', dir=work_dir)
    try:
        tr_path = os.path.join(d, 'trace.dat')
        write_trace_payload(tr_path, parsed)
        cmd = ['java'] + (['-DTLA-Library=' + lib] if lib else []) + ['-Djava.io.tmpdir=' + d, '-XX:+UseSerialGC', '-Xmx512m', '-XX:TieredStopAtLevel=1']
        if jsa:
            cmd += ['-Xshare:auto', '-XX:SharedArchiveFile=' + jsa]
        cmd += ['-cp', jar + os.pathsep + cls_dir, 'TlcTraceCheck', spec_dir, module, cfg_noext, tr_path]
        rc, out = run_cmd(cmd, cwd=d, cap=120)
        meta = {}
        warns = []
        status_line = ''
        for line in out.splitlines():
            if line.startswith('META '):
                for tok in line[5:].split():
                    if '=' in tok:
                        k, v = tok.split('=', 1)
                        meta[k] = v
            elif line.startswith('WARN '):
                warns.append(line[5:])
            elif line.startswith('OK ') or line.startswith('FAIL '):
                status_line = line
        if rc != 0 or not status_line.startswith('OK '):
            return {
                'ok': False,
                'cls': parsed['cls'],
                'target': parsed['target'],
                'len': len(parsed['states']),
                'lasso': '%s:%d' % (parsed['lasso_kind'], parsed['lasso_target']),
                'reason': status_line or ('java_exit_%d' % rc),
                'warns': warns,
                'detail': out[-600:],
            }
        if status_line == 'OK assert_need_tlc_check':
            md = os.path.join(d, 'm_assert')
            tcmd = ['java'] + (['-DTLA-Library=' + lib] if lib else []) + ['-Djava.io.tmpdir=' + d, '-XX:+UseSerialGC', '-Xmx512m', '-XX:TieredStopAtLevel=1']
            if jsa:
                tcmd += ['-Xshare:auto', '-XX:SharedArchiveFile=' + jsa]
            tcmd += ['-cp', jar, 'tlc2.TLC', '-workers', '1', '-nowarning', '-metadir', md, '-config', cfg_path, os.path.join(spec_dir, module + '.tla')]
            rc_a, out_a = run_cmd(tcmd, cwd=spec_dir, cap=120)
            first_err = lambda t: next((l for l in t.splitlines() if l.startswith('Error: ')), None)
            if 'first argument of Assert evaluated to FALSE' not in out_a or first_err(out_a) != first_err(tlac_text):
                return {
                    'ok': False,
                    'cls': parsed['cls'],
                    'target': parsed['target'],
                    'len': len(parsed['states']),
                    'lasso': '%s:%d' % (parsed['lasso_kind'], parsed['lasso_target']),
                    'reason': 'spurious_assert_tlc_did_not_trigger rc=%s' % rc_a,
                    'warns': warns,
                    'detail': out_a[-600:],
                }
        if parsed['cls'] == 'temporal':
            ok_t, reason_t, det_t = run_tlc_lasso_check(spec_dir, module, cfg_path, parsed, meta, work_dir, jar, jsa, lib)
            if not ok_t:
                return {
                    'ok': False,
                    'cls': parsed['cls'],
                    'target': parsed['target'],
                    'len': len(parsed['states']),
                    'lasso': '%s:%d' % (parsed['lasso_kind'], parsed['lasso_target']),
                    'reason': reason_t,
                    'warns': warns,
                    'detail': det_t,
                }
        return {
            'ok': True,
            'cls': parsed['cls'],
            'target': parsed['target'],
            'len': len(parsed['states']),
            'lasso': '%s:%d' % (parsed['lasso_kind'], parsed['lasso_target']),
            'reason': status_line,
            'warns': warns,
        }
    finally:
        shutil.rmtree(d, ignore_errors=True)


def expect_verdict_class(v, trace=0):
    if 'Evaluating invariant' in v or 'Evaluating action property' in v:
        return 'error' if trace > 0 else None
    if re.search(r'Invariant [A-Za-z0-9_]+ is violated', v):
        return 'invariant'
    if re.search(r'Property [A-Za-z0-9_]+ is violated by the initial state', v):
        return 'init_property'
    if re.search(r'Action property [A-Za-z0-9_]+ is violated', v):
        return 'property'
    if 'Temporal properties were violated' in v:
        return 'temporal'
    if 'Deadlock reached' in v:
        return 'deadlock'
    if 'Assert' in v:
        return 'assert'
    if v.startswith('Error:') and trace > 0:
        return 'error'
    return None


def _run_and_validate_expect_item(item):
    cfg, mod, sd, mm, expected_cls, tlac_out_root, work_dir, jar, cls_dir, jsa, cap = item
    env = dict(os.environ, TLA_OUT=tlac_out_root, TLA2TOOLS=jar)
    env['TLAC_THREADS'] = '1' if cfg.endswith('_w1') else '2'
    env.setdefault('TLAC_CC_JOBS', '1')
    rc, summary = run_cmd([os.path.join(ROOT, 'tlac.sh'), sd, mm, cfg, str(cap)], env=env, cap=cap + 60)
    spec_name = os.path.basename(os.path.realpath(sd))
    if spec_name == 'specs':
        spec_name = os.path.basename(os.path.dirname(os.path.realpath(sd)))
    out_path = os.path.join(tlac_out_root, 'tlac', spec_name, cfg, cfg + '.out')
    if not os.path.isfile(out_path):
        return {'name': cfg, 'module': mod, 'ok': False, 'cls': expected_cls, 'reason': 'missing_tlac_output rc=%s %s' % (rc, summary.strip())}
    tlac_text = open(out_path).read()
    res = validate_trace(sd, mm, cfg, tlac_text, work_dir=work_dir, jar=jar, cls_dir=cls_dir, jsa=jsa)
    res['name'] = cfg
    res['module'] = mod
    res['expected_cls'] = expected_cls
    if res['ok'] and res['cls'] != expected_cls and not (expected_cls == 'error' and res['cls'] == 'assert'):
        res['ok'] = False
        res['reason'] = 'verdict_class_mismatch expected=%s got=%s' % (expected_cls, res['cls'])
    return res


def validate_expect_tsv(expect_path, jobs, work_dir, cap=120):
    jar = find_jar()
    os.makedirs(work_dir, exist_ok=True)
    cls_dir = ensure_java_validator(work_dir, jar)
    jsa = ensure_cds_archive(work_dir, jar)
    tlac_out_root = os.path.join(work_dir, 'tlac-out')
    os.makedirs(tlac_out_root, exist_ok=True)
    specs_root = os.path.join(os.path.dirname(os.path.abspath(expect_path)), 'specs')
    items = []
    with open(expect_path) as f:
        for row in csv.DictReader(f, delimiter='\t'):
            if row['tlac'] == 'refused':
                continue
            ec = expect_verdict_class(row['verdict'], int(row['trace'] or 0))
            if not ec:
                continue
            mod = row['module']
            cfg = row['config']
            if '/' in mod:
                sd = os.path.join(specs_root, os.path.dirname(mod))
                mm = os.path.basename(mod)
            else:
                sd = specs_root
                mm = mod
            items.append((cfg, mod, sd, mm, ec, tlac_out_root, work_dir, jar, cls_dir, jsa, cap))
    t0 = time.time()
    results = []
    with ProcessPoolExecutor(max_workers=jobs) as ex:
        futs = [ex.submit(_run_and_validate_expect_item, it) for it in items]
        for fut in as_completed(futs):
            results.append(fut.result())
    results.sort(key=lambda r: r['name'])
    return results, time.time() - t0


def _run_and_validate_fuzz_seed(item):
    seed, work_dir, jar, cls_dir, jsa, cap = item
    sys.path.insert(0, os.path.join(ROOT, 'tests', 'fuzz'))
    import gen
    d = tempfile.mkdtemp(prefix='fz-%d-' % seed, dir=work_dir)
    out_root = os.path.join(d, 'out')
    os.makedirs(out_root, exist_ok=True)
    try:
        sp = gen.generate(seed)
        tla_txt, cfg_txt = gen.render(sp)
        gen.write(sp, d)
        lib = os.path.join(d, 'lib') if os.path.isdir(os.path.join(d, 'lib')) else None
        env = dict(os.environ, TLA_OUT=out_root, TLA2TOOLS=jar, TLAC_THREADS='2', **({'TLA_LIBRARY': lib} if lib else {}))
        env.setdefault('TLAC_CC_JOBS', '1')
        rc, summary = run_cmd([os.path.join(ROOT, 'tlac.sh'), d, 'Fz', 'Fz', str(cap)], env=env, cap=cap + 30)
        if rc == 4:
            return {'seed': seed, 'status': 'refused'}
        if rc == 124:
            return {'seed': seed, 'status': 'capped'}
        out_path = os.path.join(out_root, 'tlac', os.path.basename(d), 'Fz', 'Fz.out')
        if not os.path.isfile(out_path):
            return {'seed': seed, 'status': 'compile_error', 'detail': summary.strip()[:300]}
        tlac_text = open(out_path).read()
        parsed = parse_tlac_output(tlac_text)
        if not parsed['cls']:
            if 'Model checking completed. No error has been found' in tlac_text:
                return {'seed': seed, 'status': 'pass'}
            if re.search(r'^Error: ', tlac_text, re.M):
                return {'seed': seed, 'status': 'error_no_trace'}
            return {'seed': seed, 'status': 'crash', 'detail': 'exit %s: %s' % (rc, tlac_text[-300:])}
        res = validate_trace(d, 'Fz', 'Fz', tlac_text, work_dir=work_dir, jar=jar, cls_dir=cls_dir, jsa=jsa, lib=lib)
        res['seed'] = seed
        res['name'] = 'fuzz_%d' % seed
        res['status'] = 'validated'
        if not res['ok']:
            fail_dir = os.path.join(work_dir, 'fuzz-failures', 'seed_%d' % seed)
            os.makedirs(fail_dir, exist_ok=True)
            gen.write(sp, fail_dir)
            with open(os.path.join(fail_dir, 'Fz.out'), 'w') as f:
                f.write(tlac_text)
            res['saved_dir'] = fail_dir
        return res
    finally:
        shutil.rmtree(d, ignore_errors=True)


def validate_fuzz_batch(count, seed_start, jobs, work_dir, cap=45):
    jar = find_jar()
    os.makedirs(work_dir, exist_ok=True)
    cls_dir = ensure_java_validator(work_dir, jar)
    jsa = ensure_cds_archive(work_dir, jar)
    items = [(s, work_dir, jar, cls_dir, jsa, cap) for s in range(seed_start, seed_start + count)]
    t0 = time.time()
    all_res = []
    with ProcessPoolExecutor(max_workers=jobs) as ex:
        futs = [ex.submit(_run_and_validate_fuzz_seed, it) for it in items]
        for fut in as_completed(futs):
            all_res.append(fut.result())
    all_res.sort(key=lambda r: r['seed'])
    return all_res, time.time() - t0


def self_test_cases():
    specs = os.path.join(ROOT, 'tests', 'specs')
    return [
        ('valid_inv', os.path.join(specs, 'sharp'), 'SCfg', 'cf_inv1_w1',
         'Error: Invariant Inv1 is violated.\nError: The behavior up to this point is:\n'
         'State 1: <Initial predicate>\n/\\ owner = p1\n/\\ x = 0\n\n'
         'State 2:\n/\\ owner = p1\n/\\ x = 1\n\n'
         'State 3:\n/\\ owner = p1\n/\\ x = 2\n\n'
         'State 4:\n/\\ owner = p1\n/\\ x = 3\n', True, 'OK '),
        ('bad_init_inv', os.path.join(specs, 'sharp'), 'SCfg', 'cf_inv1_w1',
         'Error: Invariant Inv1 is violated.\nError: The behavior up to this point is:\n'
         'State 1: <Initial predicate>\n/\\ owner = p1\n/\\ x = 2\n\n'
         'State 2:\n/\\ owner = p1\n/\\ x = 3\n', False, 'step0_init_invalid'),
        ('bad_transition_inv', os.path.join(specs, 'sharp'), 'SCfg', 'cf_inv1_w1',
         'Error: Invariant Inv1 is violated.\nError: The behavior up to this point is:\n'
         'State 1: <Initial predicate>\n/\\ owner = p1\n/\\ x = 0\n\n'
         'State 2:\n/\\ owner = p1\n/\\ x = 3\n', False, 'invalid_transition_1_to_2'),
        ('spurious_inv_holds', os.path.join(specs, 'sharp'), 'SCfg', 'cf_inv1_w1',
         'Error: Invariant Inv1 is violated.\nError: The behavior up to this point is:\n'
         'State 1: <Initial predicate>\n/\\ owner = p1\n/\\ x = 0\n\n'
         'State 2:\n/\\ owner = p1\n/\\ x = 1\n', False, 'spurious_invariant_holds'),
        ('valid_deadlock', os.path.join(specs, 'sharp'), 'SAct', 'ac_dead_w1',
         'Error: Deadlock reached.\nError: The behavior up to this point is:\n'
         'State 1: <Initial predicate>\n/\\ x = 0\n/\\ y = 0\n\n'
         'State 2:\n/\\ x = 1\n/\\ y = 0\n\n'
         'State 3:\n/\\ x = 2\n/\\ y = 0\n\n'
         'State 4:\n/\\ x = 2\n/\\ y = 1\n', True, 'OK '),
        ('spurious_deadlock', os.path.join(specs, 'sharp'), 'SAct', 'ac_dead_w1',
         'Error: Deadlock reached.\nError: The behavior up to this point is:\n'
         'State 1: <Initial predicate>\n/\\ x = 0\n/\\ y = 0\n\n'
         'State 2:\n/\\ x = 1\n/\\ y = 0\n', False, 'spurious_deadlock'),
        ('valid_action_prop', os.path.join(specs, 'sharp'), 'SAct', 'ac_propbad_w1',
         'Error: Action property ActBad is violated.\nError: The behavior up to this point is:\n'
         'State 1: <Initial predicate>\n/\\ x = 0\n/\\ y = 0\n\n'
         'State 2:\n/\\ x = 1\n/\\ y = 0\n', True, 'OK '),
        ('spurious_action_prop', os.path.join(specs, 'sharp'), 'SAct', 'ac_propbad_w1',
         'Error: Action property ActBad is violated.\nError: The behavior up to this point is:\n'
         'State 1: <Initial predicate>\n/\\ x = 0\n/\\ y = 0\n\n'
         'State 2:\n/\\ x = 0\n/\\ y = 1\n', False, 'spurious_action_property_holds'),
        ('valid_lasso', os.path.join(specs, 'sharp'), 'STemp', 'tp_sf_w1',
         'Error: Temporal properties were violated.\n\nError: The following behavior constitutes a counter-example:\n\n'
         'State 1: <Initial predicate>\n/\\ x = 0\n/\\ y = 0\n\n'
         'State 2:\n/\\ x = 1\n/\\ y = 0\n\n'
         'State 3:\n/\\ x = 2\n/\\ y = 0\n\n'
         'Back to state 1\n', True, 'OK '),
        ('unfair_stutter_lasso', os.path.join(specs, 'sharp'), 'STemp', 'tp_sf_w1',
         'Error: Temporal properties were violated.\n\nError: The following behavior constitutes a counter-example:\n\n'
         'State 1: <Initial predicate>\n/\\ x = 0\n/\\ y = 0\n\n'
         'State 2: Stuttering\n', False, 'lasso_violates_spec_or_fairness'),
        ('spurious_lasso_satisfies_prop', os.path.join(specs, 'sharp'), 'STemp', 'tp_sf_w1',
         'Error: Temporal properties were violated.\n\nError: The following behavior constitutes a counter-example:\n\n'
         'State 1: <Initial predicate>\n/\\ x = 0\n/\\ y = 0\n\n'
         'State 2:\n/\\ x = 0\n/\\ y = 1\n\n'
         'State 3:\n/\\ x = 1\n/\\ y = 1\n\n'
         'State 4:\n/\\ x = 2\n/\\ y = 1\n\n'
         'Back to state 2\n', False, 'spurious_temporal_lasso_satisfies_property'),
        ('valid_error_path', os.path.join(specs, 'sharp'), 'SCtx', 'cx_next_app_w1',
         'Error: TLC threw an unexpected exception.\nError: The behavior up to this point is:\n'
         'State 1: <Initial predicate>\nx = 0\n\n'
         'State 2: <Next_app line 25, col 14 to line 25, col 28 of module SCtx>\nx = 1\n', True, 'OK error_path'),
        ('bad_error_path', os.path.join(specs, 'sharp'), 'SCtx', 'cx_next_app_w1',
         'Error: TLC threw an unexpected exception.\nError: The behavior up to this point is:\n'
         'State 1: <Initial predicate>\nx = 0\n\n'
         'State 2: <Next_app line 25, col 14 to line 25, col 28 of module SCtx>\nx = 2\n', False, 'invalid_transition_1_to_2'),
        ('bad_lasso_back_edge', os.path.join(specs, 'sharp'), 'STemp', 'tp_sf_w1',
         'Error: Temporal properties were violated.\n\nError: The following behavior constitutes a counter-example:\n\n'
         'State 1: <Initial predicate>\n/\\ x = 0\n/\\ y = 0\n\n'
         'State 2:\n/\\ x = 1\n/\\ y = 0\n\n'
         'Back to state 1\n', False, 'invalid_lasso_edge_2_to_1'),
    ]


def _run_self_test_item(item):
    idx, name, sd, mm, cfg, txt, expect_ok, expect_reason, work_dir, jar, cls_dir, jsa = item
    res = validate_trace(sd, mm, cfg, txt, work_dir=work_dir, jar=jar, cls_dir=cls_dir, jsa=jsa)
    reason = res.get('reason', '')
    matched = (res['ok'] == expect_ok) and (expect_reason in reason)
    return idx, name, expect_ok, res['ok'], reason, matched


def run_self_test(work_dir, jobs=14):
    jar = find_jar()
    os.makedirs(work_dir, exist_ok=True)
    cls_dir = ensure_java_validator(work_dir, jar)
    jsa = ensure_cds_archive(work_dir, jar)
    cases = self_test_cases()
    items = [(i, *c, work_dir, jar, cls_dir, jsa) for i, c in enumerate(cases)]
    with ProcessPoolExecutor(max_workers=min(jobs, len(items))) as ex:
        rows = sorted((f.result() for f in as_completed([ex.submit(_run_self_test_item, it) for it in items])), key=lambda r: r[0])
    failed = 0
    for _, name, expect_ok, got_ok, reason, matched in rows:
        tag = 'ok  ' if matched else 'FAIL'
        print('%s self-test %-30s expect=%-5s got=%-5s reason=%s' % (tag, name, expect_ok, got_ok, reason))
        if not matched:
            failed += 1
    return failed == 0


def summarize_results(label, results, elapsed):
    by_cls = {}
    fails = []
    warns = []
    for r in results:
        c = r.get('cls', 'unknown')
        st = by_cls.setdefault(c, {'ok': 0, 'fail': 0})
        if r['ok']:
            st['ok'] += 1
        else:
            st['fail'] += 1
            fails.append(r)
        if r.get('warns'):
            warns.append(r)
    total = len(results)
    passed = total - len(fails)
    breakdown = ' '.join('%s=%d/%d' % (k, v['ok'], v['ok'] + v['fail']) for k, v in sorted(by_cls.items()))
    print('[%s] %d/%d validated in %.2fs (%s)' % (label, passed, total, elapsed, breakdown))
    for w in warns:
        print('  WARN %s (%s): %s' % (w.get('name'), w.get('cls'), '; '.join(w['warns'])))
    for f in fails:
        print('  FAIL %s (%s): %s' % (f.get('name'), f.get('cls'), f.get('reason')))
        if f.get('detail'):
            print('       detail: %s' % f['detail'].replace('\n', ' ')[:300])
    return len(fails) == 0


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--spec-dir')
    ap.add_argument('--module')
    ap.add_argument('--config')
    ap.add_argument('--trace-file')
    ap.add_argument('--expect-tsv')
    ap.add_argument('--fuzz', type=int, default=0)
    ap.add_argument('--seed', type=int, default=1)
    ap.add_argument('--jobs', type=int, default=min(os.cpu_count() or 4, 72))
    ap.add_argument('--work-dir', default=DEFAULT_WORK)
    ap.add_argument('--cap', type=int, default=120)
    ap.add_argument('--json-out')
    ap.add_argument('--self-test', action='store_true')
    a = ap.parse_args()

    os.makedirs(a.work_dir, exist_ok=True)
    ok = True
    summary_payload = {}

    if a.trace_file:
        if not (a.spec_dir and a.module and a.config):
            sys.exit('--trace-file requires --spec-dir, --module, --config')
        txt = sys.stdin.read() if a.trace_file == '-' else open(a.trace_file).read()
        res = validate_trace(a.spec_dir, a.module, a.config, txt, work_dir=a.work_dir)
        print(json.dumps(res, indent=2))
        if not res['ok']:
            ok = False
        summary_payload['single'] = res

    if a.self_test or a.expect_tsv or a.fuzz > 0:
        jar = find_jar()
        cls_dir = ensure_java_validator(a.work_dir, jar)
        jsa = ensure_cds_archive(a.work_dir, jar)
        st_items = [(i, *c, a.work_dir, jar, cls_dir, jsa) for i, c in enumerate(self_test_cases())] if a.self_test else []
        exp_items = []
        if a.expect_tsv:
            tlac_out_root = os.path.join(a.work_dir, 'tlac-out')
            os.makedirs(tlac_out_root, exist_ok=True)
            specs_root = os.path.join(os.path.dirname(os.path.abspath(a.expect_tsv)), 'specs')
            with open(a.expect_tsv) as f:
                for row in csv.DictReader(f, delimiter='\t'):
                    if row['tlac'] == 'refused':
                        continue
                    ec = expect_verdict_class(row['verdict'], int(row['trace'] or 0))
                    if not ec:
                        continue
                    mod = row['module']
                    cfg = row['config']
                    if '/' in mod:
                        sd = os.path.join(specs_root, os.path.dirname(mod))
                        mm = os.path.basename(mod)
                    else:
                        sd = specs_root
                        mm = mod
                    exp_items.append((cfg, mod, sd, mm, ec, tlac_out_root, a.work_dir, jar, cls_dir, jsa, a.cap))
        fz_items = [(s, a.work_dir, jar, cls_dir, jsa, min(a.cap, 45)) for s in range(a.seed, a.seed + a.fuzz)] if a.fuzz > 0 else []
        t0 = time.time()
        st_rows = []
        exp_res = []
        fz_res = []
        with ProcessPoolExecutor(max_workers=a.jobs) as ex:
            fmap = {}
            for it in st_items:
                fmap[ex.submit(_run_self_test_item, it)] = 'st'
            for it in exp_items:
                fmap[ex.submit(_run_and_validate_expect_item, it)] = 'exp'
            for it in fz_items:
                fmap[ex.submit(_run_and_validate_fuzz_seed, it)] = 'fz'
            for fut in as_completed(fmap):
                kind = fmap[fut]
                if kind == 'st':
                    st_rows.append(fut.result())
                elif kind == 'exp':
                    exp_res.append(fut.result())
                else:
                    fz_res.append(fut.result())
        dt = time.time() - t0
        if a.self_test:
            st_rows.sort(key=lambda r: r[0])
            st_failed = 0
            for _, name, expect_ok, got_ok, reason, matched in st_rows:
                tag = 'ok  ' if matched else 'FAIL'
                print('%s self-test %-30s expect=%-5s got=%-5s reason=%s' % (tag, name, expect_ok, got_ok, reason))
                if not matched:
                    st_failed += 1
            if st_failed:
                ok = False
        if a.expect_tsv:
            exp_res.sort(key=lambda r: r['name'])
            if not summarize_results('expect.tsv', exp_res, dt):
                ok = False
            summary_payload['expect'] = {'elapsed_s': round(dt, 2), 'results': exp_res}
        if a.fuzz > 0:
            fz_res.sort(key=lambda r: r['seed'])
            counts = {}
            validated = []
            for r in fz_res:
                st = r['status']
                counts[st] = counts.get(st, 0) + 1
                if st == 'validated':
                    validated.append(r)
            print('[fuzz] generated=%d seeds=%d..%d elapsed=%.2fs (%s)' % (
                a.fuzz, a.seed, a.seed + a.fuzz - 1, dt,
                ' '.join('%s=%d' % kv for kv in sorted(counts.items()))
            ))
            for r in fz_res:
                if r['status'] in ('compile_error', 'crash'):
                    ok = False
                    print('  FAIL fuzz_%d: %s %s' % (r['seed'], r['status'], r.get('detail', '').replace('\n', ' ')[:300]))
            if not summarize_results('fuzz-counterexamples', validated, dt):
                ok = False
            summary_payload['fuzz'] = {
                'count': a.fuzz,
                'seed_start': a.seed,
                'elapsed_s': round(dt, 2),
                'status_counts': counts,
                'validated': validated,
            }

    if a.json_out:
        with open(a.json_out, 'w') as f:
            json.dump(summary_payload, f, indent=2)

    sys.exit(0 if ok else 1)


if __name__ == '__main__':
    main()
