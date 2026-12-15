#include <arpa/inet.h>
#include <errno.h>
#include <fcntl.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/file.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/un.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>
#ifdef __linux__
#include <sys/syscall.h>
#endif

static void ensure_dir0700(const char *path) {
  const char *slash = strrchr(path, '/');
  if (!slash || slash == path) return;
  size_t n = (size_t)(slash - path);
  char *dir = (char *)malloc(n + 1);
  if (!dir) return;
  memcpy(dir, path, n);
  dir[n] = 0;
  mkdir(dir, 0700);
  chmod(dir, 0700);
  free(dir);
}

static void sleep_ms(int ms) {
  struct timespec ts = { ms / 1000, (long)(ms % 1000) * 1000000L };
  nanosleep(&ts, NULL);
}

static int try_connect(const char *path) {
  struct sockaddr_un sa;
  memset(&sa, 0, sizeof(sa));
  sa.sun_family = AF_UNIX;
  if (strlen(path) >= sizeof(sa.sun_path)) return -1;
  strcpy(sa.sun_path, path);
  for (int tries = 0; tries < 200; tries++) {
    int fd = socket(AF_UNIX, SOCK_STREAM, 0);
    if (fd < 0) return -1;
    if (connect(fd, (struct sockaddr *)&sa, sizeof(sa)) == 0) return fd;
    int e = errno;
    close(fd);
    if (e == EINTR) continue;
    if (e == EAGAIN) { sleep_ms(5); continue; }
    return -1;
  }
  return -1;
}

static int write_all(int fd, const void *buf, size_t n) {
  const uint8_t *p = (const uint8_t *)buf;
  while (n > 0) {
    ssize_t w = write(fd, p, n);
    if (w < 0) { if (errno == EINTR) continue; return -1; }
    p += w; n -= (size_t)w;
  }
  return 0;
}

static int read_all(int fd, void *buf, size_t n) {
  uint8_t *p = (uint8_t *)buf;
  while (n > 0) {
    ssize_t r = read(fd, p, n);
    if (r < 0) { if (errno == EINTR) continue; return -1; }
    if (r == 0) return -1;
    p += r; n -= (size_t)r;
  }
  return 0;
}

static void close_extra_fds(void) {
#if defined(__linux__) && defined(SYS_close_range)
  if (syscall(SYS_close_range, 3u, ~0u, 0u) == 0) return;
#endif
  long mx = sysconf(_SC_OPEN_MAX);
  if (mx < 0 || mx > 65536) mx = 65536;
  for (int fd = 3; fd < (int)mx; fd++) close(fd);
}

static int spawn_daemon(const char *sock, const char *stddir, const char *idle, const char *cp) {
  pid_t p = fork();
  if (p < 0) return -1;
  if (p == 0) {
    if (setsid() < 0) _exit(127);
    pid_t p2 = fork();
    if (p2 < 0) _exit(127);
    if (p2 > 0) _exit(0);
    int devnull = open("/dev/null", O_RDWR);
    if (devnull >= 0) {
      dup2(devnull, 0);
      dup2(devnull, 1);
      dup2(devnull, 2);
      if (devnull > 2) close(devnull);
    }
    close_extra_fds();
    unsetenv("TLAC_NOFAST");
    unsetenv("TLAC_MAX");
    unsetenv("TLAC_WORK_CYCLE");
    unsetenv("TLAC_WORK_MACRO");
    unsetenv("TLAC_WORK_ACTION");
    unsetenv("TLAC_DEBUG");
    unsetenv("TLA_LIBRARY");
    execlp("java", "java", "-Xmx2g", "-XX:SoftRefLRUPolicyMSPerMB=0", "-Xss16m", "-cp", cp, "TlacDaemon", sock, stddir, idle, (char *)NULL);
    _exit(127);
  }
  int st = 0;
  while (waitpid(p, &st, 0) < 0 && errno == EINTR) {}
  return 0;
}

static int exec_replay_java(const char *cp, const char *spec, const char *mod, const char *cfg, const char *std, const char *lib) {
  execlp("java", "java", "-Xss16m", "-cp", cp, "TlacReplay", spec, mod, cfg, std, lib, (char *)NULL);
  return 125;
}

static char *read_stdin_all(void) {
  size_t cap = 4096, len = 0;
  char *buf = (char *)malloc(cap);
  if (!buf) return NULL;
  for (;;) {
    if (len + 4096 > cap) {
      if (cap >= (64u << 20)) { free(buf); return NULL; }
      char *nb = (char *)realloc(buf, cap *= 2);
      if (!nb) { free(buf); return NULL; }
      buf = nb;
    }
    ssize_t r = read(0, buf + len, cap - len - 1);
    if (r < 0) { if (errno == EINTR) continue; free(buf); return NULL; }
    if (r == 0) break;
    for (ssize_t i = 0; i < r; i++) if (buf[len + (size_t)i] == 0) buf[len + (size_t)i] = ' ';
    len += (size_t)r;
  }
  buf[len] = 0;
  return buf;
}

static int connect_or_spawn(const char *sock, const char *lock, const char *stddir, const char *idle, const char *cp) {
  ensure_dir0700(sock); ensure_dir0700(lock);
  int fd = try_connect(sock);
  if (fd >= 0) return fd;
  int lfd = open(lock, O_CREAT | O_RDWR | O_CLOEXEC, 0600);
  if (lfd < 0) return -1;
  while (flock(lfd, LOCK_EX) < 0) if (errno != EINTR) { close(lfd); return -1; }
  fd = try_connect(sock);
  if (fd < 0) {
    unlink(sock);
    if (spawn_daemon(sock, stddir, idle, cp) == 0)
      for (int i = 0; i < 1000 && (fd = try_connect(sock)) < 0; i++) sleep_ms(5);
  }
  flock(lfd, LOCK_UN); close(lfd);
  return fd;
}

static int copy_stream(int fd, int out_fd, uint32_t len) {
  if (len > (1u << 26)) return -1;
  if (!len) return 0;
  uint8_t *b = (uint8_t *)malloc(len);
  if (!b || read_all(fd, b, len) < 0) { free(b); return -1; }
  write_all(out_fd, b, len);
  free(b);
  return 0;
}

int main(int argc, char **argv) {
  signal(SIGPIPE, SIG_IGN);
  int replay = (argc == 11 && strcmp(argv[1], "--replay") == 0);
  if (!replay && argc != 13) return 125;
  int off = replay ? 1 : 0;
  const char *sock = argv[1 + off], *lock = argv[2 + off], *stddir = argv[3 + off], *idle = argv[4 + off], *cp = argv[5 + off];
  if (replay) {
    const char *ei = getenv("TLAC_DAEMON_IDLE"), *nd = getenv("TLAC_NO_DAEMON");
    if (ei && *ei) idle = ei;
    if ((nd && *nd) || strlen(sock) > 100) return exec_replay_java(cp, argv[7], argv[8], argv[9], stddir, argv[10]);
  }
  int fd = connect_or_spawn(sock, lock, stddir, idle, cp);
  if (fd < 0) return replay ? exec_replay_java(cp, argv[7], argv[8], argv[9], stddir, argv[10]) : 125;
  char *body = replay ? read_stdin_all() : NULL;
  if (replay && !body) { close(fd); return 125; }
  const char *flds[7];
  int nf = replay ? 6 : 7;
  if (replay) { flds[0] = "REPLAY"; flds[1] = argv[7]; flds[2] = argv[8]; flds[3] = argv[9]; flds[4] = argv[10]; flds[5] = body; }
  else for (int i = 0; i < 7; i++) flds[i] = argv[6 + i];
  size_t total = 0;
  for (int i = 0; i < nf; i++) total += strlen(flds[i]) + 1;
  uint8_t *req = (uint8_t *)malloc(4 + total);
  if (!req) { free(body); close(fd); return 125; }
  uint32_t net_len = htonl((uint32_t)total);
  memcpy(req, &net_len, 4);
  uint8_t *q = req + 4;
  for (int i = 0; i < nf; i++) { size_t l = strlen(flds[i]) + 1; memcpy(q, flds[i], l); q += l; }
  free(body);
  int ok = write_all(fd, req, 4 + total);
  free(req);
  uint32_t hdr[2], elen_n;
  if (ok < 0 || read_all(fd, hdr, 8) < 0 || copy_stream(fd, 1, ntohl(hdr[1])) < 0
      || read_all(fd, &elen_n, 4) < 0 || copy_stream(fd, 2, ntohl(elen_n)) < 0) { close(fd); return 125; }
  close(fd);
  return (int32_t)ntohl(hdr[0]);
}
