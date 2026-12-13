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
    unsetenv("TLAC_NOFAST");
    unsetenv("TLAC_MAX");
    unsetenv("TLAC_DEBUG");
    unsetenv("TLA_LIBRARY");
    execlp("java", "java", "-Xss16m", "-cp", cp, "TlacDaemon", sock, stddir, idle, (char *)NULL);
    _exit(127);
  }
  int st = 0;
  while (waitpid(p, &st, 0) < 0 && errno == EINTR) {}
  return 0;
}

int main(int argc, char **argv) {
  if (argc != 14) return 125;
  signal(SIGPIPE, SIG_IGN);
  const char *sock = argv[1];
  const char *lock = argv[2];
  const char *stddir = argv[3];
  const char *idle = argv[4];
  const char *cp = argv[5];

  ensure_dir0700(sock);
  ensure_dir0700(lock);
  int fd = try_connect(sock);
  if (fd < 0) {
    int lfd = open(lock, O_CREAT | O_RDWR, 0600);
    if (lfd < 0) return 125;
    while (flock(lfd, LOCK_EX) < 0) {
      if (errno != EINTR) { close(lfd); return 125; }
    }
    fd = try_connect(sock);
    if (fd < 0) {
      unlink(sock);
      if (spawn_daemon(sock, stddir, idle, cp) == 0) {
        for (int i = 0; i < 1000; i++) {
          fd = try_connect(sock);
          if (fd >= 0) break;
          sleep_ms(5);
        }
      }
    }
    flock(lfd, LOCK_UN);
    close(lfd);
  }
  if (fd < 0) return 125;

  size_t total = 0;
  for (int i = 6; i < 14; i++) total += strlen(argv[i]) + 1;
  uint8_t *req = (uint8_t *)malloc(4 + total);
  if (!req) { close(fd); return 125; }
  uint32_t net_len = htonl((uint32_t)total);
  memcpy(req, &net_len, 4);
  uint8_t *q = req + 4;
  for (int i = 6; i < 14; i++) {
    size_t l = strlen(argv[i]) + 1;
    memcpy(q, argv[i], l);
    q += l;
  }
  int ok = write_all(fd, req, 4 + total);
  free(req);
  if (ok < 0) { close(fd); return 125; }

  uint32_t hdr[2];
  if (read_all(fd, hdr, 8) < 0) { close(fd); return 125; }
  int32_t rc = (int32_t)ntohl(hdr[0]);
  uint32_t olen = ntohl(hdr[1]);
  if (olen > (1u << 26)) { close(fd); return 125; }
  if (olen > 0) {
    uint8_t *ob = (uint8_t *)malloc(olen);
    if (!ob || read_all(fd, ob, olen) < 0) { free(ob); close(fd); return 125; }
    write_all(1, ob, olen);
    free(ob);
  }
  uint32_t elen_n;
  if (read_all(fd, &elen_n, 4) < 0) { close(fd); return 125; }
  uint32_t elen = ntohl(elen_n);
  if (elen > (1u << 26)) { close(fd); return 125; }
  if (elen > 0) {
    uint8_t *eb = (uint8_t *)malloc(elen);
    if (!eb || read_all(fd, eb, elen) < 0) { free(eb); close(fd); return 125; }
    write_all(2, eb, elen);
    free(eb);
  }
  close(fd);
  return rc;
}
