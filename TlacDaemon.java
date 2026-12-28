import java.io.*;
import java.lang.reflect.InvocationTargetException;
import java.lang.reflect.Method;
import java.net.*;
import java.nio.ByteBuffer;
import java.nio.channels.*;
import java.nio.charset.StandardCharsets;
import java.nio.file.*;
import java.nio.file.attribute.*;
import java.util.*;
import java.util.concurrent.*;
import java.util.concurrent.atomic.*;
import java.util.function.*;

public final class TlacDaemon {
  private static final String[] STD_MODS = {
    "Bags.tla", "FiniteSets.tla", "Integers.tla", "Naturals.tla",
    "Randomization.tla", "RealTime.tla", "Reals.tla", "Sequences.tla",
    "TLC.tla", "Toolbox.tla"
  };

  static final class MuxOut extends OutputStream {
    final PrintStream fallback;
    final ThreadLocal<PrintStream> local = new ThreadLocal<>();
    MuxOut(PrintStream fallback) { this.fallback = fallback; }
    private PrintStream cur() {
      PrintStream p = local.get();
      return p != null ? p : fallback;
    }
    @Override public void write(int b) { cur().write(b); }
    @Override public void write(byte[] b, int off, int len) { cur().write(b, off, len); }
    @Override public void flush() { cur().flush(); }
  }

  static final class ReqLoader extends URLClassLoader {
    private static final byte[] MISSING = new byte[0];
    private static final ConcurrentHashMap<String, byte[]> CACHE = new ConcurrentHashMap<>();
    private final URLClassLoader res;

    ReqLoader(URLClassLoader res) {
      super(new URL[0], ClassLoader.getPlatformClassLoader());
      this.res = res;
    }

    private byte[] loadBytes(String name) {
      String path = name.replace('.', '/') + ".class";
      synchronized (res) {
        try (InputStream in = res.getResourceAsStream(path)) {
          return in == null ? MISSING : in.readAllBytes();
        } catch (IOException e) {
          return MISSING;
        }
      }
    }

    @Override
    protected Class<?> findClass(String name) throws ClassNotFoundException {
      byte[] b = CACHE.get(name);
      if (b == null) {
        b = loadBytes(name);
        if (b != MISSING || !name.startsWith("tlc2.module.")) {
          byte[] prev = CACHE.putIfAbsent(name, b);
          if (prev != null) b = prev;
        }
      }
      if (b == MISSING) throw new ClassNotFoundException(name);
      int dot = name.lastIndexOf('.');
      if (dot > 0) {
        String pkg = name.substring(0, dot);
        if (getDefinedPackage(pkg) == null) {
          try { definePackage(pkg, null, null, null, null, null, null, null); } catch (IllegalArgumentException ignored) {}
        }
      }
      return defineClass(name, b, 0, b.length);
    }

    @Override public URL findResource(String name) { return res.findResource(name); }
    @Override public Enumeration<URL> findResources(String name) throws IOException { return res.findResources(name); }
  }

  private static final int MAX_SLOT_USES = 256;
  private static final long SLOT_IDLE_EVICT_NANOS = 15_000_000_000L;

  static final class ReqSlot implements Closeable {
    final ReqLoader cl;
    Method tlacRun;
    Method replayRun;
    int uses;
    long lastUsedNanos;

    ReqSlot(URLClassLoader res) {
      this.cl = new ReqLoader(res);
      this.lastUsedNanos = System.nanoTime();
    }

    Method method(boolean isReplay) throws ReflectiveOperationException {
      if (isReplay) {
        if (replayRun == null) {
          Class<?> c = Class.forName("TlacReplay", true, cl);
          replayRun = c.getMethod("runDaemon",
              String[].class, PrintStream.class, PrintStream.class,
              Consumer.class, BooleanSupplier.class);
        }
        return replayRun;
      }
      if (tlacRun == null) {
        Class<?> c = Class.forName("Tlac", true, cl);
        tlacRun = c.getMethod("runDaemon",
            String[].class, PrintStream.class, PrintStream.class,
            Consumer.class, BooleanSupplier.class);
      }
      return tlacRun;
    }

    @Override
    public void close() {
      tlacRun = null;
      replayRun = null;
      try { cl.close(); } catch (IOException ignored) {}
    }
  }

  static void extractStdMods(Path dir, ClassLoader res) throws IOException {
    Files.createDirectories(dir);
    for (String name : STD_MODS) {
      Path dst = dir.resolve(name);
      if (Files.exists(dst)) continue;
      try (InputStream in = res.getResourceAsStream("tla2sany/StandardModules/" + name)) {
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

  static final class SlotPool {
    private final int maxIdle;
    private final PriorityQueue<ReqSlot> q = new PriorityQueue<>((a, b) -> Integer.compare(b.uses, a.uses));

    SlotPool(int maxIdle) { this.maxIdle = maxIdle; }

    synchronized ReqSlot poll() { return q.poll(); }

    boolean offer(ReqSlot s) {
      s.lastUsedNanos = System.nanoTime();
      synchronized (this) {
        if (q.size() >= maxIdle) return false;
        q.offer(s);
        return true;
      }
    }

    void evictIdle(long nowNanos, long maxAgeNanos) {
      List<ReqSlot> expired = null;
      synchronized (this) {
        Iterator<ReqSlot> it = q.iterator();
        while (it.hasNext()) {
          ReqSlot s = it.next();
          if (nowNanos - s.lastUsedNanos >= maxAgeNanos) {
            it.remove();
            if (expired == null) expired = new ArrayList<>();
            expired.add(s);
          }
        }
      }
      if (expired != null) for (ReqSlot s : expired) s.close();
    }
  }

  private static void handleClient(SocketChannel ch, URLClassLoader res, String stdDir,
      Semaphore sem, SlotPool pool, MuxOut muxOut, MuxOut muxErr) throws IOException {
    int len = ByteBuffer.wrap(readExact(ch, 4)).getInt();
    if (len < 0 || len > 64 << 20) return;
    byte[] payload = readExact(ch, len);
    List<String> fields = new ArrayList<>();
    int start = 0;
    for (int i = 0; i < payload.length; i++) {
      if (payload[i] == 0) {
        fields.add(new String(payload, start, i - start, StandardCharsets.UTF_8));
        start = i + 1;
      }
    }
    boolean isReplay = fields.size() == 6 && "REPLAY".equals(fields.get(0));
    if (!isReplay && fields.size() != 7 && fields.size() != 8) return;

    ch.configureBlocking(false);
    ByteBuffer probe = ByteBuffer.allocate(1);
    boolean acquired = false;
    while (!acquired) {
      try {
        if (ch.read(probe) < 0) return;
        probe.clear();
        acquired = sem.tryAcquire(50, TimeUnit.MILLISECONDS);
      } catch (InterruptedException e) {
        return;
      }
    }

    ReqSlot slot = null;
    boolean recycle = true;
    try (Selector sel = Selector.open()) {
      slot = pool.poll();
      if (slot == null) slot = new ReqSlot(res);
      final ReqSlot mySlot = slot;
      SelectionKey key = ch.register(sel, SelectionKey.OP_READ);
      AtomicBoolean cancelled = new AtomicBoolean(false);
      AtomicBoolean done = new AtomicBoolean(false);
      AtomicBoolean crashed = new AtomicBoolean(false);
      AtomicInteger rcBox = new AtomicInteger(6);
      ByteArrayOutputStream reqOut = new ByteArrayOutputStream();
      ByteArrayOutputStream reqErr = new ByteArrayOutputStream();
      String[] reqArgs;
      if (isReplay) {
        reqArgs = new String[] { fields.get(1), fields.get(2), fields.get(3), stdDir, fields.get(4), fields.get(5) };
      } else {
        String f6 = fields.get(6);
        String f7 = fields.size() > 7 ? fields.get(7) : "";
        if (f6.indexOf('\u001f') >= 0) {
          String[] wp = f6.split("\u001f", -1);
          String ns = wp.length > 4 && !wp[4].isEmpty() ? wp[4] : f7;
          reqArgs = new String[] {
            fields.get(0), fields.get(1), fields.get(2), fields.get(3), stdDir, fields.get(4), fields.get(5),
            wp[0], wp.length > 1 ? wp[1] : "", wp.length > 2 ? wp[2] : "", wp.length > 3 ? wp[3] : "", ns
          };
        } else if (!f7.isEmpty()) {
          reqArgs = new String[] { fields.get(0), fields.get(1), fields.get(2), fields.get(3), stdDir, fields.get(4), fields.get(5), f6, "", "", "", f7 };
        } else {
          reqArgs = new String[] { fields.get(0), fields.get(1), fields.get(2), fields.get(3), stdDir, fields.get(4), fields.get(5), f6 };
        }
      }

      Thread worker = new Thread(() -> {
        PrintStream psOut = new PrintStream(reqOut, true, StandardCharsets.UTF_8);
        PrintStream psErr = new PrintStream(reqErr, true, StandardCharsets.UTF_8);
        muxOut.local.set(psOut);
        muxErr.local.set(psErr);
        Consumer<PrintStream> setOut = muxOut.local::set;
        try {
          Thread.currentThread().setContextClassLoader(mySlot.cl);
          Method m = mySlot.method(isReplay);
          int rc = (int) m.invoke(null, reqArgs, psOut, psErr, setOut, (BooleanSupplier) cancelled::get);
          if (isReplay && rc == -99 && !cancelled.get()) {
            crashed.set(true);
            psOut.flush();
            psErr.flush();
            reqOut.reset();
            reqErr.reset();
            try (ReqLoader freshCl = new ReqLoader(res)) {
              Thread.currentThread().setContextClassLoader(freshCl);
              Class<?> c = Class.forName("TlacReplay", true, freshCl);
              Method fm = c.getMethod("runDaemonUnpooled",
                  String[].class, PrintStream.class, PrintStream.class,
                  Consumer.class, BooleanSupplier.class);
              rc = (int) fm.invoke(null, reqArgs, psOut, psErr, setOut, (BooleanSupplier) cancelled::get);
            }
          }
          rcBox.set(rc);
        } catch (Throwable t) {
          crashed.set(true);
          Throwable cause = t instanceof InvocationTargetException ite && ite.getCause() != null ? ite.getCause() : t;
          if (!cancelled.get()) {
            psErr.println("tlac: front end crash: " + cause);
            cause.printStackTrace(psErr);
            rcBox.set(6);
          }
        } finally {
          psOut.flush();
          psErr.flush();
          muxOut.local.remove();
          muxErr.local.remove();
          Thread.currentThread().setContextClassLoader(null);
          done.set(true);
          sel.wakeup();
        }
      }, "tlac-w");
      worker.start();

      try {
        while (!done.get()) {
          sel.select(250);
          if (done.get()) break;
          sel.selectedKeys().clear();
          int r = ch.read(probe);
          if (r < 0) {
            cancelled.set(true);
            worker.interrupt();
            break;
          }
          probe.clear();
        }
      } catch (IOException e) {
        cancelled.set(true);
        worker.interrupt();
      }
      while (worker.isAlive()) {
        try { worker.join(); } catch (InterruptedException ignored) {}
      }
      key.cancel();
      sel.selectNow();

      slot.uses++;
      int rc = rcBox.get();
      recycle = cancelled.get() || crashed.get() || rc == 3 || rc == 6 || (isReplay && rc == 125) || slot.uses >= MAX_SLOT_USES;

      if (!cancelled.get()) {
        ch.configureBlocking(true);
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
    } finally {
      if (slot != null) {
        if (recycle || !pool.offer(slot)) slot.close();
      }
      sem.release();
    }
  }

  public static void main(String[] args) throws Exception {
    if (args.length < 3) System.exit(2);
    Path sockPath = Path.of(args[0]);
    String stdDir = Path.of(args[1]).toAbsolutePath().toString();
    long idleNanos = Math.max(1L, Long.parseLong(args[2])) * 1_000_000_000L;

    MuxOut muxOut = new MuxOut(System.out);
    MuxOut muxErr = new MuxOut(System.err);
    System.setOut(new PrintStream(muxOut, true, StandardCharsets.UTF_8));
    System.setErr(new PrintStream(muxErr, true, StandardCharsets.UTF_8));

    String cp = System.getProperty("java.class.path", "");
    List<URL> urlList = new ArrayList<>();
    for (String p : cp.split(java.util.regex.Pattern.quote(File.pathSeparator))) {
      if (!p.isEmpty()) urlList.add(Path.of(p).toAbsolutePath().toUri().toURL());
    }
    URLClassLoader resLoader = new URLClassLoader(urlList.toArray(new URL[0]), ClassLoader.getPlatformClassLoader());
    extractStdMods(Path.of(stdDir), resLoader);

    Path sockDir = sockPath.getParent();
    if (sockDir != null) {
      Files.createDirectories(sockDir);
      Files.setPosixFilePermissions(sockDir, PosixFilePermissions.fromString("rwx------"));
    }
    Files.deleteIfExists(sockPath);
    ServerSocketChannel srv = ServerSocketChannel.open(StandardProtocolFamily.UNIX);
    srv.bind(UnixDomainSocketAddress.of(sockPath), 1024);
    Object sockKey = null;
    try { sockKey = Files.readAttributes(sockPath, BasicFileAttributes.class).fileKey(); } catch (IOException ignored) {}
    final Object myKey = sockKey;

    Runtime.getRuntime().addShutdownHook(new Thread(() -> {
      try {
        if (Files.exists(sockPath)) {
          Object cur = null;
          try { cur = Files.readAttributes(sockPath, BasicFileAttributes.class).fileKey(); } catch (IOException ignored) {}
          if (myKey == null || myKey.equals(cur)) Files.deleteIfExists(sockPath);
        }
      } catch (IOException ignored) {}
    }));

    AtomicLong lastActive = new AtomicLong(System.nanoTime());
    AtomicInteger inFlight = new AtomicInteger(0);
    long maxHeapMb = Math.max(512L, Runtime.getRuntime().maxMemory() / (1024L * 1024L));
    int memCap = (int) Math.max(2L, maxHeapMb / 256L);
    int poolSize = Math.max(2, Math.min(Math.min(Runtime.getRuntime().availableProcessors(), 32), memCap));
    int maxIdleSlots = Math.min(poolSize, 8);
    Semaphore sem = new Semaphore(poolSize);
    SlotPool pool = new SlotPool(maxIdleSlots);

    Thread watchdog = new Thread(() -> {
      while (true) {
        try { Thread.sleep(1000); } catch (InterruptedException e) { return; }
        long now = System.nanoTime();
        pool.evictIdle(now, SLOT_IDLE_EVICT_NANOS);
        if (inFlight.get() == 0 && now - lastActive.get() >= idleNanos) {
          try { srv.close(); } catch (IOException ignored) {}
          System.exit(0);
        }
      }
    }, "tlac-idle");
    watchdog.setDaemon(true);
    watchdog.start();

    while (true) {
      SocketChannel ch;
      try {
        ch = srv.accept();
      } catch (IOException e) {
        break;
      }
      inFlight.incrementAndGet();
      lastActive.set(System.nanoTime());
      final SocketChannel client = ch;
      Thread h = new Thread(() -> {
        try (SocketChannel c = client) {
          handleClient(c, resLoader, stdDir, sem, pool, muxOut, muxErr);
        } catch (IOException ignored) {
        } finally {
          lastActive.set(System.nanoTime());
          inFlight.decrementAndGet();
        }
      }, "tlac-h");
      h.start();
    }
  }
}
