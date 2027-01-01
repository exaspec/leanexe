#define _POSIX_C_SOURCE 200809L
#include "../bench.h"
#include "../reference.h"

static uint64_t *input(const char *path, size_t words) {
  size_t len;
  uint8_t *data = read_bytes(path, &len);
  if (len != 8*words) fail("incorrect array size");
  return (uint64_t *)data;
}

int main(int argc, char **argv) {
  if (argc != 9) fail("native fresh|resident|reuse NAME COUNT N X Y B ANSWER");
  bool fresh = !strcmp(argv[1], "fresh"), reuse = !strcmp(argv[1], "reuse");
  if (!fresh && !reuse && strcmp(argv[1], "resident")) fail("unknown placement");
  bool norm = !strcmp(argv[2], "layerNorm32");
  if (!norm && strcmp(argv[2], "linear32")) fail("unknown export");
  size_t count = number(argv[3]), n = number(argv[4]), m = norm ? n : n*n;
  uint64_t *x = input(argv[5], n), *y = input(argv[6], m), *b = input(argv[7], n);
  uint64_t *ref = input(argv[8], n);
  struct trial { uint64_t *x, *y, *b, *out; };
  struct trial *ts = calloc(count+1, sizeof(*ts));
  if (!ts) fail("batch");
  uint64_t elapsed = 0, placement = 0;
  for (size_t i = 0; i <= count; ++i) {
    struct trial *t = ts + i;
    if (fresh) {
      uint64_t before = clock_ns();
      t->x = malloc(8*n);
      t->y = malloc(8*m);
      t->b = malloc(8*n);
      if (!t->x || !t->y || !t->b) fail("inputs");
      memcpy(t->x, x, 8*n);
      memcpy(t->y, y, 8*m);
      memcpy(t->b, b, 8*n);
      if (i) placement += clock_ns() - before;
    } else {
      t->x = x;
      t->y = y;
      t->b = b;
    }
    if (reuse) {
      t->out = i ? ts->out : calloc(n, 8);
      if (!t->out) fail("destination");
    }
    uint64_t before = clock_ns();
    if (!reuse) {
      t->out = calloc(n, 8);
      if (!t->out) fail("output");
    }
    if (norm) layer_norm(n, t->x, t->y, t->b, t->out);
    else linear(n, t->x, t->y, t->b, t->out);
    uint64_t after = clock_ns();
    if (i) elapsed += after - before;
    if (memcmp(ref, t->out, 8*n)) fail("array differs from Lean");
  }
  printf("native %zu %" PRIu64 " %" PRIu64 "\n", count, placement, elapsed);
  for (size_t i = 0; i <= count; ++i) {
    if (fresh) {
      free(ts[i].x);
      free(ts[i].y);
      free(ts[i].b);
    }
    if (!reuse || !i) free(ts[i].out);
  }
  free(ts);
  free(ref);
  free(b);
  free(y);
  free(x);
  return 0;
}
