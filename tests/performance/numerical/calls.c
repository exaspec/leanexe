#define _POSIX_C_SOURCE 200809L
#include "../wasm.h"

struct array { uint8_t *bytes; size_t len; };

static struct array array(const char *path) {
  struct array a;
  a.bytes = read_bytes(path, &a.len);
  if (a.len % 8) fail("misaligned array length");
  return a;
}

static wasmtime_val_t i64(uint64_t n) {
  return (wasmtime_val_t){.kind = WASMTIME_I64, .of.i64 = (int64_t)n};
}

static uint64_t counter(wasmtime_context_t *ctx, wasmtime_extern_t var) {
  wasmtime_val_t v;
  wasmtime_global_get(ctx, &var.of.global, &v);
  if (v.kind != WASMTIME_I64) fail("counter type");
  return (uint64_t)v.of.i64;
}

static uint8_t *region(wasmtime_context_t *ctx, wasmtime_extern_t mem,
                       wasmtime_val_t ptr, size_t len) {
  size_t size = wasmtime_memory_data_size(ctx, &mem.of.memory);
  if (ptr.kind != WASMTIME_I64 || ptr.of.i64 < 4096 || (uint64_t)ptr.of.i64 > size ||
      len + 8 > size - (size_t)ptr.of.i64) fail("array outside memory");
  return wasmtime_memory_data(ctx, &mem.of.memory) + ptr.of.i64;
}

static wasmtime_val_t place(wasmtime_context_t *ctx, wasmtime_extern_t mem,
                            wasmtime_extern_t alloc, struct array a) {
  wasmtime_val_t len = i64(a.len + 8), ptr;
  wasm_trap_t *trap = NULL;
  wasmtime_error_t *err = wasmtime_func_call(ctx, &alloc.of.func, &len, 1, &ptr, 1, &trap);
  checked(err, trap);
  uint8_t *p = region(ctx, mem, ptr, a.len);
  uint64_t words = a.len / 8;
  memcpy(p, &words, 8);
  if (a.bytes) memcpy(p + 8, a.bytes, a.len);
  else memset(p + 8, 0x5a, a.len);
  return ptr;
}

static void verify(wasmtime_context_t *ctx, wasmtime_extern_t mem, wasmtime_val_t ptr,
                   struct array a) {
  const uint8_t *p = region(ctx, mem, ptr, a.len);
  uint64_t words;
  memcpy(&words, p, 8);
  if (words != a.len / 8 || memcmp(p + 8, a.bytes, a.len)) fail("array differs from Lean");
}

int main(int argc, char **argv) {
  if (argc != 11)
    fail("calls WASM fresh|resident|reuse layerNorm32|linear32 COUNT K N_OR_F32 X Y B ANSWER");
  bool fresh = !strcmp(argv[2], "fresh"), reuse = !strcmp(argv[2], "reuse");
  if (!fresh && !reuse && strcmp(argv[2], "resident")) fail("unknown placement");
  bool norm = !strcmp(argv[3], "layerNorm32");
  if (!norm && strcmp(argv[3], "linear32")) fail("unknown export");
  size_t count = number(argv[4]);
  char *end;
  errno = 0;
  uint64_t k = strtoull(argv[5], &end, 10);
  if (errno || *end || end == argv[5] || k > (1u << 20)) fail("invalid width");
  uint64_t t = strtoull(argv[6], &end, 10);
  if (errno || *end || end == argv[6] || t > UINT32_MAX) fail("invalid final scalar");
  struct array inputs[] = {array(argv[7]), array(argv[8]), array(argv[9])};
  struct array ref = array(argv[10]);
  if (ref.len != (norm ? k : t)*8) fail("incorrect destination size");
  size_t ncode;
  uint8_t *code = read_bytes(argv[1], &ncode);
  uint64_t init = clock_ns();
  wasm_config_t *cfg = wasm_config_new();
  if (!cfg) fail("engine configuration");
  wasmtime_config_strategy_set(cfg, WASMTIME_STRATEGY_CRANELIFT);
  wasmtime_config_cranelift_nan_canonicalization_set(cfg, true);
  wasmtime_config_parallel_compilation_set(cfg, false);
  wasm_engine_t *engine = wasm_engine_new_with_config(cfg);
  if (!engine) fail("engine creation");
  wasmtime_module_t *module = NULL;
  checked(wasmtime_module_new(engine, code, ncode, &module), NULL);
  uint64_t compiled = clock_ns();
  wasmtime_store_t *store = wasmtime_store_new(engine, NULL, NULL);
  if (!store) fail("store creation");
  wasmtime_context_t *ctx = wasmtime_store_context(store);
  wasmtime_instance_t instance;
  wasm_trap_t *trap = NULL;
  wasmtime_error_t *err = wasmtime_instance_new(ctx, module, NULL, 0, &instance, &trap);
  checked(err, trap);
  wasmtime_extern_t mem = get(ctx, &instance, "memory", WASMTIME_EXTERN_MEMORY);
  wasmtime_extern_t alloc = get(ctx, &instance, "alloc", WASMTIME_EXTERN_FUNC);
  wasmtime_extern_t ac = get(ctx, &instance, "allocCount", WASMTIME_EXTERN_GLOBAL);
  wasmtime_extern_t fc = get(ctx, &instance, "freeCount", WASMTIME_EXTERN_GLOBAL);
  const char *name = reuse ? (norm ? "normInto32" : "linearInto32") : argv[3];
  wasmtime_extern_t fn = get(ctx, &instance, name, WASMTIME_EXTERN_FUNC);
  wasmtime_val_t args[6] = {0};
  args[3] = i64(k);
  if (norm) {
    uint32_t bits = (uint32_t)t;
    args[4].kind = WASMTIME_F32;
    memcpy(&args[4].of.f32, &bits, 4);
  } else args[4] = i64(t);
  uint64_t setup = clock_ns(), placement = 0, elapsed = 0, startup = 0;
  for (size_t i = 0; i <= count; ++i) {
    if (!i || fresh) {
      uint64_t before = clock_ns();
      for (size_t j = 0; j < 3; ++j) args[j] = place(ctx, mem, alloc, inputs[j]);
      if (reuse) args[5] = place(ctx, mem, alloc, (struct array){NULL, ref.len});
      if (!i) startup = clock_ns() - before;
      else placement += clock_ns() - before;
    }
    wasmtime_val_t result;
    uint64_t before = clock_ns();
    err = wasmtime_func_call(ctx, &fn.of.func, args, reuse ? 6 : 5, &result, 1, &trap);
    uint64_t after = clock_ns();
    checked(err, trap);
    if (i) elapsed += after - before;
    verify(ctx, mem, result, ref);
    if (reuse) args[5] = result;
  }
  for (size_t j = 0; j < 3; ++j) verify(ctx, mem, args[j], inputs[j]);
  uint64_t allocations = counter(ctx, ac), frees = counter(ctx, fc);
  if (allocations != (fresh ? (count + 1)*4 : reuse ? 4 : count + 4) || frees)
    fail("unexpected allocation counts");
  size_t bytes = wasmtime_memory_data_size(ctx, &mem.of.memory);
  printf("calls %zu %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64
         " %" PRIu64 " %" PRIu64 " %zu\n", count, compiled-init, setup-compiled, startup,
         placement, elapsed, allocations, frees, bytes);
  wasmtime_extern_delete(&fn);
  wasmtime_extern_delete(&fc);
  wasmtime_extern_delete(&ac);
  wasmtime_extern_delete(&alloc);
  wasmtime_extern_delete(&mem);
  wasmtime_store_delete(store);
  wasmtime_module_delete(module);
  wasm_engine_delete(engine);
  free(code);
  free(ref.bytes);
  for (size_t j = 0; j < 3; ++j) free(inputs[j].bytes);
  return 0;
}
