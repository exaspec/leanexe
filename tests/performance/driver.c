#define _POSIX_C_SOURCE 200809L
#include "reference.h"
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static uint64_t now_ns(void) {
  struct timespec t;
  if (clock_gettime(CLOCK_MONOTONIC, &t)) { perror("clock_gettime"); exit(1); }
  return (uint64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}

static size_t count(const char *s, size_t limit) {
  char *end;
  size_t n = strtoul(s, &end, 10);
  if (*end || !n || n > limit) { fprintf(stderr, "invalid count %s\n", s); exit(1); }
  return n;
}

static uint64_t *read_words(const char *path, size_t n) {
  uint64_t *x = malloc(n * sizeof(*x));
  FILE *f = fopen(path, "rb");
  if (!x || !f || fread(x, sizeof(*x), n, f) != n || fgetc(f) != EOF || ferror(f) || fclose(f)) {
    fprintf(stderr, "cannot read %zu words from %s\n", n, path);
    exit(1);
  }
  return x;
}

int main(int argc, char **argv) {
  if (argc != 5 && argc != 7) return 2;
  const char *name = argv[1];
  int is_lcg = !strcmp(name, "lcg"), scalar = is_lcg || !strcmp(name, "xorshift");
  int sort = !strcmp(name, "sortInsert"), matrix = !strcmp(name, "linear32");
  if ((!scalar && !sort && !matrix && strcmp(name, "layerNorm32")) ||
      argc != (scalar || sort ? 5 : 7)) return 2;
  size_t n = count(argv[2], scalar ? 1048576 : sort ? 4096 : 768);
  size_t calls = count(argv[3], 1024);
  uint64_t seed = scalar ? count(argv[4], UINT64_MAX) : 0;
  uint64_t result = 0, total = 0;
  struct trial { uint64_t *x, *y, *b, *out; };
  struct trial *batch = calloc(calls + 1, sizeof(*batch));
  if (!batch) { perror("calloc"); return 1; }
  for (size_t i = 0; i <= calls; ++i) {
    struct trial *t = &batch[i];
    if (!scalar) t->x = read_words(argv[4], n);
    if (argc == 7) {
      t->y = read_words(argv[5], matrix ? n * n : n);
      t->b = read_words(argv[6], n);
    }
    uint64_t start = now_ns();
    if (scalar) {
      result = is_lcg ? lcg(n, seed) : xorshift(n, seed);
    } else {
      t->out = calloc(n, sizeof(*t->out));
      if (!t->out) { perror("calloc"); return 1; }
      if (sort) sort_insert(n, t->x, t->out);
      else if (matrix) linear(n, t->x, t->y, t->b, t->out);
      else layer_norm(n, t->x, t->y, t->b, t->out);
    }
    uint64_t elapsed = now_ns() - start;
    if (i) total += elapsed;
  }
  if (scalar) printf("%" PRIu64 "\n", result);
  else {
    printf("[");
    for (size_t j = 0; j < n; ++j) printf("%s%" PRIu64, j ? ", " : "", batch[calls].out[j]);
    printf("]\n");
  }
  printf("bench %zu %" PRIu64 "\n", calls, total);
  for (size_t i = 0; i <= calls; ++i) {
    free(batch[i].x);
    free(batch[i].y);
    free(batch[i].b);
    free(batch[i].out);
  }
  free(batch);
  return 0;
}
