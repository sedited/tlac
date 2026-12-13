import java.util.*;
import tlc2.util.FP64;
import tlc2.value.impl.*;
import util.UniqueString;

public class OrderOracle {
  static final int K_BOOL = 0, K_INT = 1, K_STR = 2, K_MV = 3, K_SET = 4, K_TUP = 5, K_REC = 6, K_FCN = 7, K_SUB = 8;

  static class Node {
    int id, kind;
    boolean bval;
    int ival;
    int srank, mrank;
    int[] a, b;
    Value tlc, canonTlc;
    long fp;
    boolean isStrFcn, isSeqFcn;
  }

  static final String[] BASE_STRS = {
    "", "a", "b", "c", "d", "e", "z", "0", "9", "_", " ",
    "ab", "abc", "ba", "a0", "a1", "a10", "foo", "bar", "baz",
    "f1", "f2", "k", "v", "A", "Z", "a\nb", "a\tb", "a\\b", "a\"b"
  };

  static final String[] BASE_MVS = {"m0", "m1", "m2", "m3", "m4", "m5"};

  static final int[] BOUND_INTS = {
    -1000000000, -67108865, -67108864, -67108863,
    -1000, -2, -1, 0, 1, 2, 3, 1000,
    67108862, 67108863, 67108864, 1000000000,
    Integer.MIN_VALUE, Integer.MAX_VALUE
  };

  static Random rng;
  static String[] strNames;
  static UniqueString[] strU;
  static StringValue[] strVals;
  static Map<String, Integer> strRankMap = new HashMap<>();
  static String[] mvNames;
  static ModelValue[] mvVals;
  static List<Node> nodes = new ArrayList<>();

  static String toHex(String s) {
    if (s.isEmpty()) return "-";
    StringBuilder sb = new StringBuilder(s.length() * 2);
    for (int i = 0; i < s.length(); i++) {
      int c = s.charAt(i) & 0xff;
      sb.append(Character.forDigit(c >>> 4, 16));
      sb.append(Character.forDigit(c & 15, 16));
    }
    return sb.toString();
  }

  static Node addNode(Node n) {
    n.id = nodes.size();
    if (n.canonTlc == null) n.canonTlc = n.tlc;
    n.fp = n.tlc.fingerPrint(FP64.New());
    nodes.add(n);
    return n;
  }

  static Node mkBool(boolean v) {
    Node n = new Node();
    n.kind = K_BOOL;
    n.bval = v;
    n.tlc = v ? BoolValue.ValTrue : BoolValue.ValFalse;
    return addNode(n);
  }

  static Node mkInt(int v) {
    Node n = new Node();
    n.kind = K_INT;
    n.ival = v;
    n.tlc = IntValue.gen(v);
    return addNode(n);
  }

  static Node mkStr(int r) {
    Node n = new Node();
    n.kind = K_STR;
    n.srank = r;
    n.tlc = strVals[r];
    return addNode(n);
  }

  static Node mkMv(int r) {
    Node n = new Node();
    n.kind = K_MV;
    n.mrank = r;
    n.tlc = mvVals[r];
    return addNode(n);
  }

  static Node mkSet(int[] ids) {
    Node n = new Node();
    n.kind = K_SET;
    n.a = ids.clone();
    Value[] vs = new Value[ids.length];
    Value[] cvs = new Value[ids.length];
    boolean diff = false;
    for (int i = 0; i < ids.length; i++) {
      Node c = nodes.get(ids[i]);
      vs[i] = c.tlc;
      cvs[i] = c.canonTlc;
      if (c.canonTlc != c.tlc) diff = true;
    }
    SetEnumValue sv = new SetEnumValue(vs, false);
    sv.normalize();
    n.tlc = sv;
    if (diff) {
      SetEnumValue csv = new SetEnumValue(cvs, false);
      csv.normalize();
      n.canonTlc = csv;
    }
    return addNode(n);
  }

  static Node mkTup(int[] ids) {
    Node n = new Node();
    n.kind = K_TUP;
    n.a = ids.clone();
    Value[] vs = new Value[ids.length];
    Value[] cvs = new Value[ids.length];
    boolean diff = false;
    for (int i = 0; i < ids.length; i++) {
      Node c = nodes.get(ids[i]);
      vs[i] = c.tlc;
      cvs[i] = c.canonTlc;
      if (c.canonTlc != c.tlc) diff = true;
    }
    n.tlc = new TupleValue(vs);
    if (diff) n.canonTlc = new TupleValue(cvs);
    return addNode(n);
  }

  static Node mkRec(int[] sranks, int[] vids) {
    Node n = new Node();
    n.kind = K_REC;
    n.a = sranks.clone();
    n.b = vids.clone();
    UniqueString[] ks = new UniqueString[sranks.length];
    Value[] vs = new Value[vids.length];
    Value[] cvs = new Value[vids.length];
    boolean diff = false;
    for (int i = 0; i < sranks.length; i++) {
      ks[i] = strU[sranks[i]];
      Node c = nodes.get(vids[i]);
      vs[i] = c.tlc;
      cvs[i] = c.canonTlc;
      if (c.canonTlc != c.tlc) diff = true;
    }
    RecordValue rv = new RecordValue(ks, vs, false);
    rv.normalize();
    n.tlc = rv;
    if (diff) {
      RecordValue crv = new RecordValue(ks.clone(), cvs, false);
      crv.normalize();
      n.canonTlc = crv;
    }
    return addNode(n);
  }

  static Node mkFcn(int[] kids, int[] vids) {
    Node n = new Node();
    n.kind = K_FCN;
    n.a = kids.clone();
    n.b = vids.clone();
    Value[] ks = new Value[kids.length];
    Value[] vs = new Value[vids.length];
    Value[] cks = new Value[kids.length];
    Value[] cvs = new Value[vids.length];
    boolean allStr = kids.length > 0;
    boolean diff = false;
    for (int i = 0; i < kids.length; i++) {
      Node kn = nodes.get(kids[i]), vn = nodes.get(vids[i]);
      ks[i] = kn.tlc;
      vs[i] = vn.tlc;
      cks[i] = kn.canonTlc;
      cvs[i] = vn.canonTlc;
      if (kn.canonTlc != kn.tlc || vn.canonTlc != vn.tlc) diff = true;
      if (kn.kind != K_STR) allStr = false;
    }
    n.isStrFcn = allStr;
    FcnRcdValue fv = new FcnRcdValue(ks, vs, false);
    fv.normalize();
    n.tlc = fv;
    FcnRcdValue cfv = diff ? (FcnRcdValue) new FcnRcdValue(cks, cvs, false).normalize() : fv;
    if (allStr) {
      n.canonTlc = cfv.toRcd();
    } else if (kids.length == 0) {
      n.isSeqFcn = true;
      n.canonTlc = TupleValue.EmptyTuple;
    } else {
      boolean isSeq = true;
      for (int i = 0; i < cfv.domain.length; i++) {
        if (!(cfv.domain[i] instanceof IntValue iv) || iv.val != i + 1) { isSeq = false; break; }
      }
      if (isSeq) {
        n.isSeqFcn = true;
        n.canonTlc = new TupleValue(cfv.values);
      } else if (diff) {
        n.canonTlc = cfv;
      }
    }
    return addNode(n);
  }

  static Node mkSub(int baseId) {
    Node n = new Node();
    n.kind = K_SUB;
    n.a = new int[] {baseId};
    Node base = nodes.get(baseId);
    n.tlc = new SubsetValue(base.tlc);
    if (base.canonTlc != base.tlc) n.canonTlc = new SubsetValue(base.canonTlc);
    return addNode(n);
  }

  static boolean canCompare(Value a, Value b) {
    try {
      a.compareTo(b);
      b.compareTo(a);
      return true;
    } catch (RuntimeException e) {
      return false;
    }
  }

  static boolean canPutTogether(Node a, Node b) {
    if (!canCompare(a.tlc, b.tlc)) return false;
    if (a.isStrFcn != b.isStrFcn && (a.kind == K_FCN || a.kind == K_TUP) && (b.kind == K_FCN || b.kind == K_TUP)) {
      if (a.a.length > 0 && b.a.length > 0) return false;
    }
    return true;
  }

  static int[] shuffle(int[] arr) {
    int[] r = arr.clone();
    for (int i = r.length - 1; i > 0; i--) {
      int j = rng.nextInt(i + 1);
      int t = r[i];
      r[i] = r[j];
      r[j] = t;
    }
    return r;
  }

  static int[] withDups(int[] arr) {
    List<Integer> list = new ArrayList<>();
    for (int x : arr) {
      list.add(x);
      if (rng.nextInt(4) == 0) list.add(x);
    }
    Collections.shuffle(list, rng);
    int[] r = new int[list.size()];
    for (int i = 0; i < r.length; i++) r[i] = list.get(i);
    return r;
  }

  static int randIntVal() {
    int r = rng.nextInt(10);
    if (r < 4) return rng.nextInt(11) - 5;
    if (r < 7) return BOUND_INTS[rng.nextInt(BOUND_INTS.length)];
    return rng.nextInt();
  }

  static Node genVal(int depth, int forceKind) {
    int k = forceKind >= 0 ? forceKind : (depth <= 0 ? rng.nextInt(4) : rng.nextInt(8));
    switch (k) {
      case K_BOOL: return mkBool(rng.nextBoolean());
      case K_INT: return mkInt(randIntVal());
      case K_STR: return mkStr(rng.nextInt(strNames.length));
      case K_MV: return mkMv(rng.nextInt(mvNames.length));
      case K_SET: {
        int len = rng.nextInt(5);
        if (len == 0) return mkSet(new int[0]);
        int ek = depth <= 1 ? rng.nextInt(4) : rng.nextInt(8);
        boolean mixMv = rng.nextInt(5) == 0;
        List<Integer> el = new ArrayList<>();
        for (int i = 0; i < len; i++) {
          int ck = (mixMv && rng.nextInt(3) == 0) ? K_MV : ek;
          Node cand = genVal(depth - 1, ck);
          boolean ok = true;
          for (int eid : el) {
            if (!canPutTogether(cand, nodes.get(eid))) { ok = false; break; }
          }
          if (ok) el.add(cand.id);
        }
        int[] raw = new int[el.size()];
        for (int i = 0; i < raw.length; i++) raw[i] = el.get(i);
        return mkSet(withDups(raw));
      }
      case K_TUP: {
        int len = rng.nextInt(5);
        int[] el = new int[len];
        for (int i = 0; i < len; i++) el[i] = genVal(depth - 1, -1).id;
        return mkTup(el);
      }
      case K_REC: {
        int len = 1 + rng.nextInt(4);
        List<Integer> pool = new ArrayList<>();
        for (int i = 0; i < strNames.length; i++) pool.add(i);
        Collections.shuffle(pool, rng);
        int[] ks = new int[len];
        int[] vs = new int[len];
        for (int i = 0; i < len; i++) {
          ks[i] = pool.get(i);
          vs[i] = genVal(depth - 1, -1).id;
        }
        return mkRec(ks, vs);
      }
      default: {
        int len = rng.nextInt(5);
        if (len == 0) return mkFcn(new int[0], new int[0]);
        int dk = rng.nextInt(7);
        boolean mixMv = rng.nextInt(5) == 0;
        List<Integer> ks = new ArrayList<>();
        List<Integer> vs = new ArrayList<>();
        for (int attempt = 0; attempt < len * 4 && ks.size() < len; attempt++) {
          int ck = (mixMv && rng.nextInt(3) == 0) ? K_MV : dk;
          Node kn;
          if (dk == K_INT && rng.nextInt(3) == 0) {
            kn = mkInt(1 + ks.size());
          } else if (dk == K_TUP && rng.nextInt(2) == 0) {
            int[] p = {mkInt(rng.nextInt(5) - 2).id, mkInt(rng.nextInt(5) - 2).id};
            kn = mkTup(p);
          } else {
            kn = genVal(depth - 1, ck);
          }
          boolean ok = true;
          for (int kid : ks) {
            if (!canPutTogether(kn, nodes.get(kid))) { ok = false; break; }
            if (kn.tlc.compareTo(nodes.get(kid).tlc) == 0) { ok = false; break; }
          }
          if (ok) {
            ks.add(kn.id);
            vs.add(genVal(depth - 1, -1).id);
          }
        }
        int[] perm = new int[ks.size()];
        for (int i = 0; i < perm.length; i++) perm[i] = i;
        perm = shuffle(perm);
        int[] ka = new int[perm.length];
        int[] va = new int[perm.length];
        for (int i = 0; i < perm.length; i++) {
          ka[i] = ks.get(perm[i]);
          va[i] = vs.get(perm[i]);
        }
        return mkFcn(ka, va);
      }
    }
  }

  static boolean hasTlcIntvOvf(Value a, Value b) {
    return hasTlcIntvOvfRec(a, b, 0);
  }

  static boolean hasTlcIntvOvfRec(Value a, Value b, int d) {
    if (d > 6) return false;
    if (a instanceof TupleValue && b instanceof FcnRcdValue f && f.domain != null && ((TupleValue) a).size() == f.values.length) {
      for (int i = 0; i < f.domain.length; i++) {
        if (f.domain[i] instanceof IntValue iv) {
          long diff = (long) (i + 1) - (long) iv.val;
          if (diff > Integer.MAX_VALUE || diff < Integer.MIN_VALUE) return true;
        }
      }
    }
    if (b instanceof TupleValue && a instanceof FcnRcdValue f && f.domain != null && ((TupleValue) b).size() == f.values.length) {
      for (int i = 0; i < f.domain.length; i++) {
        if (f.domain[i] instanceof IntValue iv) {
          long diff = (long) iv.val - (long) (i + 1);
          if (diff > Integer.MAX_VALUE || diff < Integer.MIN_VALUE) return true;
        }
      }
    }
    if (a instanceof TupleValue ta && b instanceof TupleValue tb && ta.size() == tb.size()) {
      for (int i = 0; i < ta.size(); i++) if (hasTlcIntvOvfRec(ta.elems[i], tb.elems[i], d + 1)) return true;
    }
    if (a instanceof SetEnumValue sa && b instanceof SetEnumValue sb && sa.size() == sb.size()) {
      for (int i = 0; i < sa.size(); i++) if (hasTlcIntvOvfRec(sa.elems.elementAt(i), sb.elems.elementAt(i), d + 1)) return true;
    }
    if (a instanceof RecordValue ra && b instanceof RecordValue rb && ra.size() == rb.size()) {
      for (int i = 0; i < ra.size(); i++) if (hasTlcIntvOvfRec(ra.values[i], rb.values[i], d + 1)) return true;
    }
    if (a instanceof FcnRcdValue fa && b instanceof FcnRcdValue fb && fa.size() == fb.size()) {
      for (int i = 0; i < fa.size(); i++) {
        if (fa.domain != null && fb.domain != null && hasTlcIntvOvfRec(fa.domain[i], fb.domain[i], d + 1)) return true;
        if (hasTlcIntvOvfRec(fa.values[i], fb.values[i], d + 1)) return true;
      }
    }
    return false;
  }

  static int compareTlc(Value a, Value b) {
    try {
      int c = a.compareTo(b);
      return c < 0 ? -1 : c > 0 ? 1 : 0;
    } catch (RuntimeException e) {
      return 2;
    }
  }

  static int equalsTlc(Value a, Value b) {
    try {
      return a.equals(b) ? 1 : 0;
    } catch (RuntimeException e) {
      return 2;
    }
  }

  static boolean pred(long fp, long mask) {
    return (((fp ^ mask) >>> 3) & 3L) == 0L;
  }

  static long mixHash(long h, long x) {
    h ^= x + 0x9e3779b97f4a7c15L + (h << 6) + (h >>> 2);
    return h;
  }

  static String hex64(long x) {
    return String.format("%016x", x);
  }

  public static void main(String[] args) {
    long seed = args.length > 0 ? Long.parseLong(args[0]) : 1L;
    int count = args.length > 1 ? Integer.parseInt(args[1]) : 400;
    rng = new Random(seed);
    FP64.Init(0);

    LinkedHashSet<String> sset = new LinkedHashSet<>(Arrays.asList(BASE_STRS));
    for (String s : new ArrayList<>(sset)) {
      for (int i = 0; i < s.length(); i++) {
        char ch = s.charAt(i);
        if (ch < 128) sset.add(String.valueOf(ch));
      }
    }
    List<String> slist = new ArrayList<>(sset);
    Collections.shuffle(slist, rng);
    for (String s : slist) UniqueString.uniqueStringOf(s);
    slist.sort(Comparator.comparingInt(s -> UniqueString.uniqueStringOf(s).getTok()));
    strNames = slist.toArray(new String[0]);
    strU = new UniqueString[strNames.length];
    strVals = new StringValue[strNames.length];
    for (int i = 0; i < strNames.length; i++) {
      strU[i] = UniqueString.uniqueStringOf(strNames[i]);
      strVals[i] = new StringValue(strU[i]);
      strRankMap.put(strNames[i], i);
    }

    List<String> mlist = new ArrayList<>(Arrays.asList(BASE_MVS));
    Collections.shuffle(mlist, rng);
    Map<String, ModelValue> mmap = new HashMap<>();
    for (String m : mlist) mmap.put(m, (ModelValue) ModelValue.make(m));
    ModelValue.setValues();
    mlist.sort(Comparator.comparingInt(m -> mmap.get(m).val.getTok()));
    mvNames = mlist.toArray(new String[0]);
    mvVals = new ModelValue[mvNames.length];
    for (int i = 0; i < mvNames.length; i++) mvVals[i] = mmap.get(mvNames[i]);

    Node nFalse = mkBool(false);
    Node nTrue = mkBool(true);
    int[] biIds = new int[BOUND_INTS.length];
    for (int i = 0; i < BOUND_INTS.length; i++) biIds[i] = mkInt(BOUND_INTS[i]).id;
    int[] csIds = new int[Math.min(10, strNames.length)];
    for (int i = 0; i < csIds.length; i++) csIds[i] = mkStr(i).id;
    int[] mvIds = new int[mvNames.length];
    for (int i = 0; i < mvNames.length; i++) mvIds[i] = mkMv(i).id;

    mkSet(new int[0]);
    mkTup(new int[0]);
    mkFcn(new int[0], new int[0]);

    int rA = strRankMap.get("a"), rB = strRankMap.get("b"), rAB = strRankMap.get("ab");
    Node sA = mkStr(rA), sB = mkStr(rB);
    mkStr(rAB);
    Node tA = mkTup(new int[] {sA.id});
    Node tB = mkTup(new int[] {sB.id});
    mkTup(new int[] {sA.id, sB.id});
    mkTup(new int[] {sB.id, sA.id});
    mkTup(new int[] {tA.id, tB.id});
    mkTup(new int[] {mkTup(new int[0]).id});

    int i1 = mkInt(1).id, i2 = mkInt(2).id, i3 = mkInt(3).id, iM5 = mkInt(-5).id, i0 = mkInt(0).id;
    mkRec(new int[] {rB, rA}, new int[] {i2, i1});
    mkRec(new int[] {rA, rB}, new int[] {i1, i2});
    int[] bigRecK = new int[10], bigRecV = new int[10];
    for (int i = 0; i < 10; i++) { bigRecK[i] = i; bigRecV[i] = biIds[i]; }
    int[] perm10 = shuffle(new int[] {0, 1, 2, 3, 4, 5, 6, 7, 8, 9});
    int[] bigRecKp = new int[10], bigRecVp = new int[10];
    for (int i = 0; i < 10; i++) { bigRecKp[i] = bigRecK[perm10[i]]; bigRecVp[i] = bigRecV[perm10[i]]; }
    mkRec(bigRecKp, bigRecVp);

    mkFcn(new int[] {i2, i1}, new int[] {sB.id, sA.id});
    mkTup(new int[] {sA.id, sB.id});
    mkTup(new int[] {i1, i2});
    mkFcn(new int[] {i0, i2}, new int[] {i1, i2});
    mkFcn(new int[] {i1, i3}, new int[] {i1, i2});
    mkFcn(new int[] {mvIds[0], i2}, new int[] {i1, i2});
    mkFcn(new int[] {i2, iM5, i0}, new int[] {nTrue.id, nFalse.id, nTrue.id});
    mkFcn(new int[] {sB.id, sA.id}, new int[] {i2, i1});
    mkFcn(new int[] {mvIds[2], i0, mvIds[0], iM5}, new int[] {sA.id, sB.id, nTrue.id, nFalse.id});

    int[] bigIntK = new int[10], bigIntV = new int[10];
    for (int i = 0; i < 10; i++) { bigIntK[i] = biIds[perm10[i]]; bigIntV[i] = csIds[i]; }
    mkFcn(bigIntK, bigIntV);

    Node t12 = mkTup(new int[] {i1, i2});
    Node t11 = mkTup(new int[] {i1, i1});
    Node tM10 = mkTup(new int[] {mkInt(-1).id, i0});
    int[] bigTupK = new int[10], bigTupV = new int[10];
    for (int i = 0; i < 10; i++) {
      bigTupK[i] = mkTup(new int[] {mkInt((i / 3) - 1).id, mkInt((i % 3) - 1).id}).id;
      bigTupV[i] = mkInt(i * 7).id;
    }
    int[] bigTupKp = new int[10], bigTupVp = new int[10];
    for (int i = 0; i < 10; i++) { bigTupKp[i] = bigTupK[perm10[i]]; bigTupVp[i] = bigTupV[perm10[i]]; }
    mkFcn(bigTupKp, bigTupVp);
    mkFcn(new int[] {t12.id, tM10.id, t11.id}, new int[] {biIds[0], biIds[1], biIds[15]});

    mkSet(new int[] {mvIds[1], i1, iM5, mvIds[0], i1});
    mkSet(new int[] {mvIds[0], sB.id, sA.id, sB.id});
    mkSet(new int[] {nTrue.id, nFalse.id, nTrue.id});
    mkSet(new int[] {biIds[0], biIds[2], biIds[15], biIds[14], biIds[7], biIds[16], biIds[17]});

    List<Integer> subsetBases = new ArrayList<>();
    subsetBases.add(mkSet(new int[0]).id);
    subsetBases.add(mkSet(new int[] {nTrue.id}).id);
    subsetBases.add(mkSet(new int[] {nTrue.id, nFalse.id}).id);
    subsetBases.add(mkSet(new int[] {biIds[16], biIds[1], biIds[7], biIds[13], biIds[15], biIds[17]}).id);
    subsetBases.add(mkSet(new int[] {csIds[0], csIds[1], csIds[2], csIds[3], csIds[4], csIds[5]}).id);
    subsetBases.add(mkSet(new int[] {mvIds[5], mvIds[3], mvIds[0], mvIds[1], mvIds[4], mvIds[2]}).id);
    subsetBases.add(mkSet(new int[] {mvIds[1], i2, iM5, mvIds[0], i0, biIds[1]}).id);
    subsetBases.add(mkSet(new int[] {t12.id, t11.id, tM10.id, bigTupK[0], bigTupK[5], bigTupK[8]}).id);
    int[] recSub = new int[5];
    for (int i = 0; i < 5; i++) recSub[i] = mkRec(new int[] {rB, rA}, new int[] {mkInt(i).id, mkInt(i & 1).id}).id;
    subsetBases.add(mkSet(shuffle(recSub)).id);
    int[] setSub = new int[5];
    setSub[0] = mkSet(new int[0]).id;
    setSub[1] = mkSet(new int[] {i0}).id;
    setSub[2] = mkSet(new int[] {i1}).id;
    setSub[3] = mkSet(new int[] {i0, i1}).id;
    setSub[4] = mkSet(new int[] {iM5, i2}).id;
    subsetBases.add(mkSet(shuffle(setSub)).id);
    int[] fcnSub = new int[5];
    for (int i = 0; i < 5; i++) fcnSub[i] = mkFcn(new int[] {i0, i2}, new int[] {mkInt(i).id, mkInt(5 - i).id}).id;
    subsetBases.add(mkSet(shuffle(fcnSub)).id);

    int cornerCount = nodes.size();
    while (nodes.size() < count) {
      int depth = rng.nextInt(4);
      genVal(depth, -1);
    }

    int baseEnd = nodes.size();

    List<Integer> setIds = new ArrayList<>();
    for (int i = 0; i < baseEnd; i++) {
      if (nodes.get(i).kind == K_SET) setIds.add(i);
    }
    for (int sid : setIds) {
      SetEnumValue sv = (SetEnumValue) nodes.get(sid).tlc;
      if (sv.size() <= 6 && subsetBases.size() < 64 && !subsetBases.contains(sid)) {
        subsetBases.add(sid);
      }
    }
    for (int k = 1; k <= 6 && subsetBases.size() < 72; k++) {
      int ek = rng.nextInt(8);
      List<Integer> el = new ArrayList<>();
      for (int attempt = 0; attempt < k * 5 && el.size() < k; attempt++) {
        Node cand = genVal(2, ek);
        boolean ok = true;
        for (int eid : el) {
          if (!canPutTogether(cand, nodes.get(eid))) { ok = false; break; }
          if (cand.tlc.compareTo(nodes.get(eid).tlc) == 0) { ok = false; break; }
        }
        if (ok) el.add(cand.id);
      }
      int[] arr = new int[el.size()];
      for (int i = 0; i < arr.length; i++) arr[i] = el.get(i);
      subsetBases.add(mkSet(shuffle(arr)).id);
    }

    List<Integer> subNodeIds = new ArrayList<>();
    for (int i = 0; i < Math.min(24, subsetBases.size()); i++) {
      int b = subsetBases.get(i);
      if (((SetEnumValue) nodes.get(b).tlc).size() <= 4) {
        subNodeIds.add(mkSub(b).id);
      }
    }

    List<int[]> permPairs = new ArrayList<>();
    int permLimit = Math.min(baseEnd, 260);
    for (int i = 0; i < permLimit; i++) {
      Node n = nodes.get(i);
      if (n.kind == K_SET && n.a.length > 0) {
        Node p = mkSet(withDups(n.a));
        permPairs.add(new int[] {n.id, p.id});
      } else if (n.kind == K_REC && n.a.length > 0) {
        int[] idx = new int[n.a.length];
        for (int j = 0; j < idx.length; j++) idx[j] = j;
        idx = shuffle(idx);
        int[] ks = new int[idx.length];
        int[] vs = new int[idx.length];
        for (int j = 0; j < idx.length; j++) { ks[j] = n.a[idx[j]]; vs[j] = n.b[idx[j]]; }
        Node p = mkRec(ks, vs);
        permPairs.add(new int[] {n.id, p.id});
        int[] fks = new int[idx.length];
        for (int j = 0; j < idx.length; j++) fks[j] = mkStr(ks[j]).id;
        Node pf = mkFcn(fks, vs);
        permPairs.add(new int[] {n.id, pf.id});
      } else if (n.kind == K_FCN && n.a.length > 0) {
        int[] idx = new int[n.a.length];
        for (int j = 0; j < idx.length; j++) idx[j] = j;
        idx = shuffle(idx);
        int[] ks = new int[idx.length];
        int[] vs = new int[idx.length];
        for (int j = 0; j < idx.length; j++) { ks[j] = n.a[idx[j]]; vs[j] = n.b[idx[j]]; }
        Node p = mkFcn(ks, vs);
        permPairs.add(new int[] {n.id, p.id});
      } else if (n.kind == K_TUP) {
        int[] ks = new int[n.a.length];
        int[] vs = new int[n.a.length];
        int[] idx = new int[n.a.length];
        for (int j = 0; j < idx.length; j++) idx[j] = j;
        idx = shuffle(idx);
        for (int j = 0; j < idx.length; j++) {
          ks[j] = mkInt(idx[j] + 1).id;
          vs[j] = n.a[idx[j]];
        }
        Node pf = mkFcn(ks, vs);
        permPairs.add(new int[] {n.id, pf.id});
      }
    }
    for (int sid : subNodeIds) {
      Node sn = nodes.get(sid);
      SubsetValue sv = (SubsetValue) sn.tlc;
      ValueEnumeration ve = sv.elements();
      List<Integer> el = new ArrayList<>();
      Value elem;
      while ((elem = ve.nextElement()) != null) {
        SetEnumValue sev = (SetEnumValue) elem;
        int[] eids = new int[sev.size()];
        for (int j = 0; j < sev.size(); j++) {
          Value ev = sev.elems.elementAt(j);
          int found = -1;
          Node base = nodes.get(sn.a[0]);
          for (int bid : base.a) {
            if (nodes.get(bid).tlc.equals(ev)) { found = bid; break; }
          }
          eids[j] = found;
        }
        el.add(mkSet(shuffle(eids)).id);
      }
      int[] arr = new int[el.size()];
      for (int j = 0; j < arr.length; j++) arr[j] = el.get(j);
      Node mat = mkSet(shuffle(arr));
      permPairs.add(new int[] {sid, mat.id});
    }

    StringBuilder sb = new StringBuilder(1 << 20);
    sb.append("P ").append(hex64(FP64.getIrredPoly())).append('\n');

    sb.append("S ").append(strNames.length).append('\n');
    for (int i = 0; i < strNames.length; i++) {
      sb.append(strU[i].getTok()).append(' ').append(toHex(strNames[i])).append('\n');
    }

    sb.append("M ").append(mvNames.length).append('\n');
    for (int i = 0; i < mvNames.length; i++) {
      sb.append(mvVals[i].val.getTok()).append(' ').append(mvNames[i]).append('\n');
    }

    sb.append("V ").append(nodes.size()).append('\n');
    for (Node n : nodes) {
      switch (n.kind) {
        case K_BOOL -> sb.append("B ").append(n.bval ? 1 : 0);
        case K_INT -> sb.append("I ").append(n.ival);
        case K_STR -> sb.append("S ").append(n.srank);
        case K_MV -> sb.append("M ").append(n.mrank);
        case K_SET -> {
          sb.append("E ").append(n.a.length);
          for (int x : n.a) sb.append(' ').append(x);
        }
        case K_TUP -> {
          sb.append("T ").append(n.a.length);
          for (int x : n.a) sb.append(' ').append(x);
        }
        case K_REC -> {
          sb.append("R ").append(n.a.length);
          for (int i = 0; i < n.a.length; i++) sb.append(' ').append(n.a[i]).append(' ').append(n.b[i]);
        }
        case K_FCN -> {
          sb.append("F ").append(n.a.length);
          for (int i = 0; i < n.a.length; i++) sb.append(' ').append(n.a[i]).append(' ').append(n.b[i]);
        }
        case K_SUB -> sb.append("U ").append(n.a[0]);
      }
      sb.append(' ').append(hex64(n.fp)).append('\n');
    }

    List<int[]> pairs = new ArrayList<>();
    int grid = Math.min(baseEnd, 85);
    for (int i = 0; i < grid; i++) {
      for (int j = 0; j < grid; j++) pairs.add(new int[] {i, j});
    }
    Map<Integer, List<Integer>> byKind = new HashMap<>();
    for (int i = 0; i < baseEnd; i++) {
      byKind.computeIfAbsent(nodes.get(i).kind, k -> new ArrayList<>()).add(i);
    }
    int randPairs = Math.max(12000, count * 30);
    for (int t = 0; t < randPairs; t++) {
      int i, j;
      if (t % 5 != 0) {
        int k = rng.nextInt(8);
        List<Integer> g = byKind.get(k);
        if (g != null && !g.isEmpty()) {
          i = g.get(rng.nextInt(g.size()));
          j = g.get(rng.nextInt(g.size()));
        } else {
          i = rng.nextInt(baseEnd);
          j = rng.nextInt(baseEnd);
        }
      } else {
        i = rng.nextInt(baseEnd);
        j = rng.nextInt(baseEnd);
      }
      pairs.add(new int[] {i, j});
    }
    for (int si : subNodeIds) {
      for (int sj : subNodeIds) pairs.add(new int[] {si, sj});
      for (int t = 0; t < 4; t++) {
        int o = rng.nextInt(baseEnd);
        pairs.add(new int[] {si, o});
        pairs.add(new int[] {o, si});
      }
    }

    sb.append("CMP ").append(pairs.size()).append('\n');
    for (int[] p : pairs) {
      Node a = nodes.get(p[0]), b = nodes.get(p[1]);
      int c = compareTlc(a.tlc, b.tlc);
      int eq = equalsTlc(a.tlc, b.tlc);
      boolean cd = a.canonTlc != a.tlc || b.canonTlc != b.tlc;
      int cc = cd ? compareTlc(a.canonTlc, b.canonTlc) : c;
      int ceq = cd ? equalsTlc(a.canonTlc, b.canonTlc) : eq;
      int sf = ((a.canonTlc != a.tlc) ? 1 : 0) | ((b.canonTlc != b.tlc) ? 2 : 0)
             | ((cc != 2 && hasTlcIntvOvf(a.canonTlc, b.canonTlc)) ? 4 : 0);
      sb.append(p[0]).append(' ').append(p[1]).append(' ').append(c).append(' ').append(eq)
        .append(' ').append(cc).append(' ').append(ceq).append(' ').append(sf).append('\n');
    }

    List<Integer> setChecks = new ArrayList<>();
    for (int i = 0; i < nodes.size(); i++) {
      if (nodes.get(i).kind == K_SET) setChecks.add(i);
    }
    sb.append("SET ").append(setChecks.size()).append('\n');
    for (int sid : setChecks) {
      Node n = nodes.get(sid);
      SetEnumValue sv = (SetEnumValue) n.tlc;
      ValueEnumeration ve = sv.elements();
      List<Long> fps = new ArrayList<>();
      Value v;
      while ((v = ve.nextElement()) != null) fps.add(v.fingerPrint(FP64.New()));
      sb.append(sid).append(' ').append(fps.size());
      for (long fp : fps) sb.append(' ').append(hex64(fp));
      sb.append('\n');
    }

    sb.append("SUB ").append(subsetBases.size()).append('\n');
    for (int bid : subsetBases) {
      SubsetValue sv = new SubsetValue(nodes.get(bid).tlc);
      long svFp = sv.fingerPrint(FP64.New());
      ValueEnumeration ve = sv.elements();
      List<SetEnumValue> subs = new ArrayList<>();
      Value v;
      while ((v = ve.nextElement()) != null) subs.add((SetEnumValue) v);
      sb.append(bid).append(' ').append(hex64(svFp)).append(' ').append(subs.size()).append('\n');
      for (SetEnumValue sub : subs) {
        ValueEnumeration eve = sub.elements();
        List<Long> efps = new ArrayList<>();
        Value ev;
        while ((ev = eve.nextElement()) != null) efps.add(ev.fingerPrint(FP64.New()));
        sb.append(hex64(sub.fingerPrint(FP64.New()))).append(' ').append(efps.size());
        for (long efp : efps) sb.append(' ').append(hex64(efp));
        sb.append('\n');
      }
    }

    List<int[]> chooseCases = new ArrayList<>();
    for (int i = 0; i < baseEnd; i++) {
      Node n = nodes.get(i);
      if (n.kind == K_SET && ((SetEnumValue) n.tlc).size() > 0) {
        chooseCases.add(new int[] {i, 0});
      } else if ((n.kind == K_FCN || n.kind == K_REC || n.kind == K_TUP) && n.a.length > 0) {
        chooseCases.add(new int[] {i, 1});
      }
    }
    for (int sid : subNodeIds) chooseCases.add(new int[] {sid, 0});

    long[] masks = {
      0x0000000000000000L,
      0x5555555555555555L,
      0x123456789abcdef0L,
      0xfedcba9876543210L
    };
    sb.append("CHO ").append(chooseCases.size() * masks.length).append('\n');
    for (int[] cc : chooseCases) {
      int id = cc[0], isDom = cc[1];
      Value target = nodes.get(id).tlc;
      Enumerable en;
      if (isDom == 1) {
        Value dom;
        if (target instanceof RecordValue rv) dom = rv.getDomain();
        else if (target instanceof TupleValue tv) dom = tv.getDomain();
        else dom = ((FcnRcdValue) target).getDomain();
        en = (Enumerable) dom;
      } else {
        en = (Enumerable) target;
      }
      for (long mask : masks) {
        ValueEnumeration ve = en.elements();
        long firstFp = 0;
        boolean hasFirst = false;
        long hitFp = 0;
        boolean hasHit = false;
        long missFp = 0;
        boolean hasMiss = false;
        long vhash = 0xcbf29ce484222325L;
        ValueVec filt = new ValueVec();
        Value e;
        while ((e = ve.nextElement()) != null) {
          long efp = e.fingerPrint(FP64.New());
          if (!hasFirst) { firstFp = efp; hasFirst = true; }
          vhash = mixHash(vhash, efp);
          boolean p = pred(efp, mask);
          if (p) {
            if (!hasHit) { hitFp = efp; hasHit = true; }
            filt.addElement(e);
          } else {
            if (!hasMiss) { missFp = efp; hasMiss = true; }
          }
        }
        SetEnumValue fset = new SetEnumValue(filt, false);
        fset.normalize();
        long filtFp = fset.fingerPrint(FP64.New());
        sb.append(id).append(' ').append(isDom).append(' ').append(hex64(mask))
          .append(' ').append(hasFirst ? 1 : 0).append(' ').append(hex64(firstFp))
          .append(' ').append(hasHit ? 1 : 0).append(' ').append(hex64(hitFp))
          .append(' ').append(hasMiss ? 1 : 0).append(' ').append(hex64(missFp))
          .append(' ').append(hex64(filtFp))
          .append(' ').append(hex64(vhash)).append('\n');
      }
    }

    sb.append("PERM ").append(permPairs.size()).append('\n');
    for (int[] pp : permPairs) {
      sb.append(pp[0]).append(' ').append(pp[1]).append('\n');
    }

    System.out.print(sb.toString());
  }
}
