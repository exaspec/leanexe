#define _POSIX_C_SOURCE 200809L
#include "../bench.h"

typedef uint64_t loop(uint64_t, uint64_t, uint64_t, uint64_t);
extern loop register_loop, c_loop, rust_loop;

#ifdef __x86_64__
#include "native.h"
static lx_instance instance;
static const lx_function *fn;

static uint64_t compiled_loop(uint64_t x, uint64_t n, uint64_t a, uint64_t c) {
  uint64_t args[4] = {x, n, a, c};
  if (lx_call(&instance, fn, args, 4)) fail("compiled call failed");
  return args[0];
}

static void initialize(void) {
  if (lx_init(&instance, NULL, NULL)) fail("cannot initialize compiled module");
  fn = lx_find(&instance, "repeatAffine");
  if (!fn || fn->params != 4 || fn->results != 1) fail("missing compiled export");
  uint64_t args[4] = {17, 1, 3, 5};
  instance.stack_left = 207;
  if (lx_call(&instance, fn, args, 4) != LX_STACK || instance.stack_left != 207)
    fail("incorrect stack rejection");
  instance.stack_left = 208;
  if (compiled_loop(17, 1, 3, 5) != 56 || instance.stack_left != 208)
    fail("incorrect call at the proved stack bound");
}
#elif defined(__aarch64__)
extern loop compiled_loop;
extern const unsigned char compiled_text[];
_Alignas(4096) uint64_t loop_area[(4096 + 65536) / 8] = {65528};
#else
#error "requires x86-64 or AArch64"
#endif

static void matches(const char *path, const void *text, size_t length) {
  size_t size;
  uint8_t *data = read_bytes(path, &size);
  if (size != length || memcmp(text, data, size)) fail("linked loop differs from file");
  free(data);
}

static uint64_t word(const char *arg) {
  char *end;
  errno = 0;
  uint64_t value = strtoull(arg, &end, 10);
  if (errno || end == arg || *end || *arg == '-') fail("invalid word");
  return value;
}

int main(int argc, char **argv) {
  if (argc != 9) fail("expected implementation, count, seed, n, a, c, warm-up, result");
  loop *f;
  if (!strcmp(argv[1], "register")) f = register_loop;
  else if (!strcmp(argv[1], "compiled")) f = compiled_loop;
  else if (!strcmp(argv[1], "c")) f = c_loop;
  else if (!strcmp(argv[1], "rust")) f = rust_loop;
  else fail("unknown implementation");
  size_t calls = number(argv[2]);
  uint64_t x = word(argv[3]), n = word(argv[4]), a = word(argv[5]), c = word(argv[6]);
  uint64_t warm = word(argv[7]), expected = word(argv[8]);
  if (n > (UINT64_C(1) << 21) / calls) fail("unexpected iteration count");

#ifdef __x86_64__
  matches("build/registers/register.bin", register_loop, 22);
  if (f == compiled_loop) initialize();
#else
  matches("build/registers/register.bin", register_loop, 20);
  matches("build/registers/compiled.bin", compiled_text, 260);
  if ((uintptr_t)(loop_area + sizeof loop_area / 8) > (uintptr_t)&calls - 4096)
    fail("store placement");
#endif

  if (f(x, n, a, c) != warm) fail("incorrect warm-up result");
  uint64_t start = clock_ns();
  for (size_t i = 0; i < calls; ++i) x = f(x, n, a, c);
  uint64_t elapsed = clock_ns() - start;
  if (x != expected) fail("incorrect final result");
#ifdef __x86_64__
  if (f == compiled_loop) {
    if (instance.stack_left != 208) fail("incorrect stack refund");
    lx_destroy(&instance);
  }
#endif
  printf("%" PRIu64 "\nbench %zu %" PRIu64 "\n", x, calls, elapsed);
  return 0;
}
