#ifndef LEANEXE_TEST_BENCH_H
#define LEANEXE_TEST_BENCH_H
#include <errno.h>
#include <stdbool.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static _Noreturn void fail(const char *message) {
  fprintf(stderr, "%s\n", message);
  exit(1);
}

static uint64_t clock_ns(void) {
  struct timespec t;
  if (clock_gettime(CLOCK_MONOTONIC, &t)) fail("clock_gettime failed");
  return 1000000000ull * t.tv_sec + t.tv_nsec;
}

static size_t number(const char *input) {
  char *end;
  errno = 0;
  unsigned long n = strtoul(input, &end, 10);
  if (errno || end == input || *end || !n || n > (1u << 20)) fail("invalid size");
  return n;
}

static uint8_t *read_bytes(const char *path, size_t *size) {
  FILE *f = fopen(path, "rb");
  if (!f || fseek(f, 0, SEEK_END)) fail(path);
  long len = ftell(f);
  if (len < 0 || len > 128 * 1024 * 1024 || fseek(f, 0, SEEK_SET)) fail(path);
  uint8_t *buf = malloc((size_t)len + 1);
  if (!buf || fread(buf, 1, len, f) != (size_t)len || fgetc(f) != EOF || ferror(f) || fclose(f))
    fail(path);
  *size = (size_t)len;
  return buf;
}

#endif
