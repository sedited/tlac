import tla2sany.drivers.SANY;
import tla2sany.modanalyzer.SpecObj;
import tla2sany.parser.TLAplusParserTokenManager;
import tla2sany.semantic.SemanticNode;
import tlc2.TLCGlobals;
import tlc2.output.MP;
import tlc2.tool.BuiltInOPs;
import tlc2.tool.TLCState;
import tlc2.tool.TLCStateMut;
import tlc2.tool.impl.FastTool;
import tlc2.tool.impl.ModelConfig;
import tlc2.util.FP64;
import tlc2.util.IdThread;
import tlc2.value.RandomEnumerableValues;
import tlc2.value.impl.ModelValue;
import util.InternTable;
import util.SimpleFilenameToStream;
import util.ToolIO;
import util.UniqueString;

import java.io.*;
import java.lang.reflect.Field;
import java.lang.reflect.Method;
import java.net.StandardProtocolFamily;
import java.net.UnixDomainSocketAddress;
import java.nio.ByteBuffer;
import java.nio.channels.ServerSocketChannel;
import java.nio.channels.SocketChannel;
import java.nio.charset.StandardCharsets;
import java.nio.file.*;
import java.util.*;
import java.util.concurrent.atomic.AtomicInteger;
import java.util.concurrent.atomic.AtomicLong;

public final class TlacDaemon {
  private static final String[] STD_MODS = {
    "Bags.tla", "FiniteSets.tla", "Integers.tla", "Naturals.tla",
    "Randomization.tla", "RealTime.tla", "Reals.tla", "Sequences.tla",
    "TLC.tla", "Toolbox.tla"
  };

  private static Field fCount, fLength, fThresh, fTable, fTokenCnt;
  private static Method mInternPut;
  private static Field fTok, fLoc, fVarCount, fSemUid, fBracketCount, fOpCodeTable;
  private static Field fStateVars, fMutTool, fMutView, fMutPerms;
  private static Field fRandSeed, fRandTl, fIdState;

  private static UniqueString[] snapOrder;
  private static Map<String, UniqueString> pinnedMap;
  private static UniqueString[] opUs;
  private static int[] opCodes;
  private static String defaultTmpDir;
  private static String stdDir;
  private static String stdPrefix;

  static final class StdResolver extends SimpleFilenameToStream {
    StdResolver(String[] paths) { super(paths); }
    @Override
    public boolean isStandardModule(String moduleName) {
      File f = resolve(moduleName, true);
      if (f == null) return false;
      String p = f.getAbsolutePath();
      return p != null && (p.startsWith(stdPrefix) || super.isStandardModule(moduleName));
    }
  }

  private static void extractStdMods(Path dir) throws IOException {
    Files.createDirectories(dir);
    for (String name : STD_MODS) {
      Path dst = dir.resolve(name);
      if (Files.exists(dst)) continue;
      try (InputStream in = SimpleFilenameToStream.class.getResourceAsStream("/tla2sany/StandardModules/" + name)) {
        if (in == null) continue;
        Path tmp = dir.resolve(name + ".tmp." + ProcessHandle.current().pid());
        Files.copy(in, tmp, StandardCopyOption.REPLACE_EXISTING);
        try {
          Files.move(tmp, dst, StandardCopyOption.REPLACE_EXISTING, StandardCopyOption.ATOMIC_MOVE);
        } catch (AtomicMoveNotSupportedException e) {
          Files.move(tmp, dst, StandardCopyOption.REPLACE_EXISTING);
        }
      }
    }
  }

  private static void initReflection() throws Exception {
    fCount = InternTable.class.getDeclaredField("count"); fCount.setAccessible(true);
    fLength = InternTable.class.getDeclaredField("length"); fLength.setAccessible(true);
    fThresh = InternTable.class.getDeclaredField("thresh"); fThresh.setAccessible(true);
    fTable = InternTable.class.getDeclaredField("table"); fTable.setAccessible(true);
    fTokenCnt = InternTable.class.getDeclaredField("tokenCnt"); fTokenCnt.setAccessible(true);
    mInternPut = InternTable.class.getDeclaredMethod("put", UniqueString.class); mInternPut.setAccessible(true);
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
  }

  private static void preloadAndSnapshot() throws Exception {
    SpecObj so = new SpecObj("dummy", new SimpleFilenameToStream());
    SANY.frontEndInitialize(so, new PrintStream(OutputStream.nullOutputStream()));
    Class.forName("tla2sany.st.SyntaxTreeConstants");
    Class.forName("tla2sany.parser.SyntaxTreeNode");
    Class.forName("tla2sany.st.Location");
    Class.forName("tla2sany.semantic.ASTConstants");
    Class.forName("tla2sany.semantic.Generator");
    Class.forName("tlc2.tool.ToolGlobals");
    Class.forName("tlc2.tool.BuiltInOPs");
    Class.forName("tlc2.tool.Action");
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
  }

  private static void clearInternTable() throws Exception {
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
  }

  private static List<String> collectCfgStrings(String cfgAbs, SimpleFilenameToStream resolver, PrintStream sink) throws Exception {
    clearInternTable();
    ModelValue.init();
    ToolIO.reset();
    ToolIO.setMode(ToolIO.SYSTEM);
    ToolIO.setUserDir(null);
    ToolIO.setDefaultResolver(null);
    fBracketCount.setInt(null, 0);
    System.setOut(sink);
    System.setErr(sink);
    ToolIO.out = sink;
    ToolIO.err = sink;
    try {
      ModelConfig mc = new ModelConfig(cfgAbs + ".cfg", resolver);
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

  private static void resetState(List<String> cfgStrings) throws Exception {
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
    FP64.Init(0);
    fRandSeed.setLong(null, 0L);
    ((ThreadLocal<?>) fRandTl.get(null)).remove();
    ((ThreadLocal<?>) fIdState.get(null)).remove();
    Tlac.substs.clear();
    Tlac.badSubsts.clear();
    Tlac.aliasedVars.clear();
    Tlac.NOFAST = false;
    System.clearProperty(SimpleFilenameToStream.TLA_LIBRARY);
    System.clearProperty("tlac.max");
    System.setProperty("java.io.tmpdir", defaultTmpDir);
  }

  private static SimpleFilenameToStream makeResolver(String specDir, String tlaLib) {
    List<String> paths = new ArrayList<>();
    paths.add(specDir);
    if (tlaLib != null && !tlaLib.isEmpty()) {
      for (String p : tlaLib.split(java.util.regex.Pattern.quote(File.pathSeparator))) {
        if (!p.isEmpty()) paths.add(p);
      }
    }
    paths.add(stdDir);
    return new StdResolver(paths.toArray(new String[0]));
  }

  private static void warmupStdMods() {
    PrintStream prevOut = System.out;
    PrintStream prevErr = System.err;
    try {
      resetState(null);
      PrintStream sink = new PrintStream(OutputStream.nullOutputStream());
      System.setOut(sink);
      System.setErr(sink);
      ToolIO.out = sink;
      ToolIO.err = sink;
      Path wd = Path.of(stdDir);
      Path wf = wd.resolve("_TlacWarmup.tla");
      if (!Files.exists(wf)) {
        String body = "---- MODULE _TlacWarmup ----\nEXTENDS Naturals, Integers, Sequences, FiniteSets, TLC, Bags, Reals\nVARIABLE x\nInit == x = 0\nNext == x' = x\n====\n";
        Path tmp = wd.resolve("_TlacWarmup.tla.tmp." + ProcessHandle.current().pid());
        Files.writeString(tmp, body);
        try {
          Files.move(tmp, wf, StandardCopyOption.REPLACE_EXISTING, StandardCopyOption.ATOMIC_MOVE);
        } catch (AtomicMoveNotSupportedException e) {
          Files.move(tmp, wf, StandardCopyOption.REPLACE_EXISTING);
        }
      }
      SpecObj so = new SpecObj("_TlacWarmup", new StdResolver(new String[]{stdDir}));
      SANY.frontEndMain(so, "_TlacWarmup", sink);
    } catch (Throwable ignored) {
    } finally {
      try { resetState(null); } catch (Throwable ignored) {}
      System.setOut(prevOut);
      System.setErr(prevErr);
      ToolIO.out = prevOut;
      ToolIO.err = prevErr;
    }
  }

  private static byte[] readExact(SocketChannel ch, int n) throws IOException {
    byte[] buf = new byte[n];
    ByteBuffer bb = ByteBuffer.wrap(buf);
    while (bb.hasRemaining()) {
      int r = ch.read(bb);
      if (r < 0) throw new EOFException();
    }
    return buf;
  }

  private static void writeAll(SocketChannel ch, ByteBuffer bb) throws IOException {
    while (bb.hasRemaining()) ch.write(bb);
  }

  private static int runCompile(String[] f, ByteArrayOutputStream reqOut, ByteArrayOutputStream reqErr) {
    String specDir = f[0], mod = f[1], cfg = f[2], outPath = f[3];
    String tmpDir = f[4], tlaLib = f[5], tlacMax = f[6], nofast = f[7];
    PrintStream prevOut = System.out;
    PrintStream prevErr = System.err;
    PrintStream psOut = new PrintStream(reqOut, true, StandardCharsets.UTF_8);
    PrintStream psErr = new PrintStream(reqErr, true, StandardCharsets.UTF_8);
    PrintStream psNull = new PrintStream(new ByteArrayOutputStream(), true, StandardCharsets.UTF_8);
    try {
      String cfgAbs = new File(specDir, cfg).getAbsolutePath();
      List<String> cfgStrings = collectCfgStrings(cfgAbs, makeResolver(specDir, tlaLib), psNull);
      resetState(cfgStrings);
      if (!tmpDir.isEmpty()) System.setProperty("java.io.tmpdir", tmpDir);
      if (!tlaLib.isEmpty()) System.setProperty(SimpleFilenameToStream.TLA_LIBRARY, tlaLib);
      if (!tlacMax.isEmpty()) System.setProperty("tlac.max", tlacMax);
      Tlac.NOFAST = "1".equals(nofast);
      System.setOut(psNull);
      System.setErr(psErr);
      ToolIO.out = psNull;
      ToolIO.err = psErr;
      FastTool tool;
      try {
        tool = new FastTool(specDir, mod, cfgAbs, makeResolver(specDir, tlaLib));
      } catch (StackOverflowError e) {
        return 125;
      } catch (Throwable t) {
        System.setOut(psOut);
        psErr.println("tlac: TLC front end failed: " + t);
        return 3;
      }
      System.setOut(psOut);
      try {
        Tlac.instances(tool);
        Tlac t = new Tlac(tool);
        String c = t.gen(mod);
        Set<Integer> dm = new HashSet<>();
        for (int i = 0; i < t.vars.length; i++) {
          if (t.agg(i) && (t.boxCount[i] > 0 || (t.writes[i] == 0 && t.vlay[i].hasBox()))) dm.add(i);
        }
        if (!dm.isEmpty()) {
          t = new Tlac(tool);
          t.demoted.addAll(dm);
          c = t.gen(mod);
        }
        try (Writer w = new FileWriter(outPath)) { w.write(c); }
        return 0;
      } catch (StackOverflowError e) {
        return 125;
      } catch (Tlac.Refuse r) {
        psErr.println("tlac: refused: " + r.getMessage());
        return 4;
      } catch (RuntimeException r) {
        psErr.println("tlac: front end crash: " + r);
        r.printStackTrace(psErr);
        return 6;
      }
    } catch (Throwable t) {
      psErr.println("tlac: front end crash: " + t);
      t.printStackTrace(psErr);
      return 6;
    } finally {
      psOut.flush();
      psErr.flush();
      try { resetState(null); } catch (Throwable ignored) {}
      System.setOut(prevOut);
      System.setErr(prevErr);
      ToolIO.out = prevOut;
      ToolIO.err = prevErr;
    }
  }

  private static void handleClient(SocketChannel ch) throws IOException {
    int len = ByteBuffer.wrap(readExact(ch, 4)).getInt();
    if (len < 0 || len > 1 << 20) return;
    byte[] payload = readExact(ch, len);
    String[] fields = new String[8];
    int idx = 0, start = 0;
    for (int i = 0; i < payload.length && idx < fields.length; i++) {
      if (payload[i] == 0) {
        fields[idx++] = new String(payload, start, i - start, StandardCharsets.UTF_8);
        start = i + 1;
      }
    }
    if (idx != fields.length) return;
    ByteArrayOutputStream reqOut = new ByteArrayOutputStream();
    ByteArrayOutputStream reqErr = new ByteArrayOutputStream();
    int rc = runCompile(fields, reqOut, reqErr);
    byte[] ob = reqOut.toByteArray();
    byte[] eb = reqErr.toByteArray();
    ByteBuffer resp = ByteBuffer.allocate(12 + ob.length + eb.length);
    resp.putInt(rc);
    resp.putInt(ob.length);
    resp.put(ob);
    resp.putInt(eb.length);
    resp.put(eb);
    resp.flip();
    writeAll(ch, resp);
  }

  public static void main(String[] args) throws Exception {
    if (args.length < 3) System.exit(2);
    Path sockPath = Path.of(args[0]);
    stdDir = Path.of(args[1]).toAbsolutePath().toString();
    stdPrefix = stdDir.endsWith(File.separator) ? stdDir : stdDir + File.separator;
    long idleNanos = Math.max(1L, Long.parseLong(args[2])) * 1_000_000_000L;
    defaultTmpDir = System.getProperty("java.io.tmpdir");

    extractStdMods(Path.of(stdDir));
    initReflection();
    preloadAndSnapshot();

    Files.deleteIfExists(sockPath);
    ServerSocketChannel srv = ServerSocketChannel.open(StandardProtocolFamily.UNIX);
    srv.bind(UnixDomainSocketAddress.of(sockPath), 1024);
    Object sockKey = null;
    try { sockKey = Files.readAttributes(sockPath, java.nio.file.attribute.BasicFileAttributes.class).fileKey(); } catch (IOException ignored) {}
    final Object myKey = sockKey;

    Runtime.getRuntime().addShutdownHook(new Thread(() -> {
      try {
        if (Files.exists(sockPath)) {
          Object cur = null;
          try { cur = Files.readAttributes(sockPath, java.nio.file.attribute.BasicFileAttributes.class).fileKey(); } catch (IOException ignored) {}
          if (myKey == null || myKey.equals(cur)) Files.deleteIfExists(sockPath);
        }
      } catch (IOException ignored) {}
    }));

    AtomicLong lastActive = new AtomicLong(System.nanoTime());
    AtomicInteger inFlight = new AtomicInteger(0);
    Thread watchdog = new Thread(() -> {
      while (true) {
        try { Thread.sleep(1000); } catch (InterruptedException e) { return; }
        if (inFlight.get() == 0 && System.nanoTime() - lastActive.get() >= idleNanos) {
          try { srv.close(); } catch (IOException ignored) {}
          System.exit(0);
        }
      }
    }, "tlac-idle");
    watchdog.setDaemon(true);
    watchdog.start();

    boolean warmed = false;
    while (true) {
      SocketChannel ch;
      try {
        ch = srv.accept();
      } catch (IOException e) {
        break;
      }
      inFlight.incrementAndGet();
      lastActive.set(System.nanoTime());
      try (SocketChannel c = ch) {
        handleClient(c);
      } catch (IOException ignored) {
      } finally {
        lastActive.set(System.nanoTime());
        inFlight.decrementAndGet();
      }
      if (!warmed) {
        warmed = true;
        inFlight.incrementAndGet();
        try {
          warmupStdMods();
        } finally {
          lastActive.set(System.nanoTime());
          inFlight.decrementAndGet();
        }
      }
    }
  }
}
