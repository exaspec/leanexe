#define _DEFAULT_SOURCE
#include <errno.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/resource.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

static uint64_t now_ns(void) {
  struct timespec t;
  if (clock_gettime(CLOCK_MONOTONIC, &t)) { perror("clock_gettime"); exit(1); }
  return (uint64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}

// Linux includes the child's footprint before exec in ru_maxrss.  Fork from this small process.
int main(int argc, char **argv) {
  if (argc < 2) return 2;
  uint64_t start = now_ns();
  pid_t pid = fork();
  if (pid < 0) { perror("fork"); return 1; }
  if (!pid) {
    execv(argv[1], argv + 1);
    perror(argv[1]);
    _exit(1);
  }
  int status;
  struct rusage usage;
  while (wait4(pid, &status, 0, &usage) < 0) {
    if (errno != EINTR) { perror("wait4"); return 1; }
  }
  if (!WIFEXITED(status)) {
    fprintf(stderr, "%s died from signal %d\n", argv[1], WTERMSIG(status));
    return 1;
  }
  if (WEXITSTATUS(status)) return WEXITSTATUS(status);
  printf("process %" PRIu64 " %ld %ld %ld\n", now_ns() - start,
         usage.ru_maxrss, usage.ru_nivcsw, usage.ru_minflt);
  return 0;
}
