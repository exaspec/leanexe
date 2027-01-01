#define _POSIX_C_SOURCE 200809L
#include "../performance/wasm.h"

static void pack(uint8_t *restrict buffer, const uint8_t *restrict rows, size_t words) {
  for (size_t i = 0; i < words; ++i) {
    memcpy(buffer + 16*i, rows + 8*i, 8);
    memcpy(buffer + 16*i + 8, rows + 8*(words+i), 8);
  }
}

static void unpack(uint8_t *restrict rows, const uint8_t *restrict buffer, size_t words) {
  for (size_t i = 0; i < words; ++i) {
    memcpy(rows + 8*i, buffer + 16*i, 8);
    memcpy(rows + 8*(words+i), buffer + 16*i + 8, 8);
  }
}

int main(int argc, char **argv) {
  if (argc != 9) fail("simd MODULE N CALLS DATA EXPECTED PLAN PACKED fft|ifft|round");
  bool round_trip = strcmp(argv[8], "round") == 0;
  if (!round_trip && strcmp(argv[8], "fft") && strcmp(argv[8], "ifft"))
    fail("unknown direction");
  size_t n = number(argv[2]), count = number(argv[3]), len = 32*n;
  size_t ncode, ndata, nref, nplan, npacked;
  uint8_t *code = read_bytes(argv[1], &ncode);
  uint8_t *data = read_bytes(argv[4], &ndata);
  uint8_t *ref = read_bytes(argv[5], &nref);
  uint8_t *plan = read_bytes(argv[6], &nplan);
  uint8_t *fixture = read_bytes(argv[7], &npacked);
  size_t base = 64, tw = base + len, begin = tw + 16*(n/2), end = tw + nplan;
  if ((n & (n-1)) || npacked != len || ndata != len || nref != len || nplan % 8 || end < begin ||
      end - begin > 4*n || end >= INT32_MAX) fail("inconsistent pair or plan");
  uint8_t *result = malloc(len);
  if (!result) fail("result allocation");

  uint64_t init = clock_ns();
  wasm_config_t *cfg = wasm_config_new();
  if (!cfg) fail("engine configuration");
  wasmtime_config_strategy_set(cfg, WASMTIME_STRATEGY_CRANELIFT);
  wasmtime_config_cranelift_nan_canonicalization_set(cfg, true);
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
  wasmtime_extern_t fwd = get(ctx, &instance, "fft", WASMTIME_EXTERN_FUNC);
  wasmtime_extern_t inv = get(ctx, &instance, "ifft", WASMTIME_EXTERN_FUNC);
  wasmtime_func_t *fn = strcmp(argv[8], "ifft") == 0 ? &inv.of.func : &fwd.of.func;
  uint64_t pages = (end + 65535)/65536, old = wasmtime_memory_size(ctx, &mem.of.memory);
  if (pages > old) checked(wasmtime_memory_grow(ctx, &mem.of.memory, pages-old, &old), NULL);
  uint8_t *bytes = wasmtime_memory_data(ctx, &mem.of.memory);
  size_t size = wasmtime_memory_data_size(ctx, &mem.of.memory);
  if (size < end) fail("insufficient memory");
  size_t fields[] = {base, tw, len, begin, end};
  wasmtime_val_t args[5] = {0};
  for (unsigned i = 0; i < 5; ++i) {
    args[i].kind = WASMTIME_I32;
    args[i].of.i32 = (int32_t)fields[i];
  }
  memset(bytes, 0x5a, base);
  memset(bytes+end, 0xa5, size-end);
  uint64_t setup = clock_ns();
  memcpy(bytes+tw, plan, nplan);
  uint64_t table = clock_ns() - setup;

  uint64_t packed = 0, run = 0, unpacked = 0;
  for (size_t j = 0; j <= count; ++j) {
    uint64_t a = clock_ns();
    pack(bytes+base, data, 2*n);
    uint64_t b = clock_ns();
    if (!j && memcmp(bytes+base, fixture, len)) fail("packed input differs from Lean");
    err = wasmtime_func_call(ctx, fn, args, 5, NULL, 0, &trap);
    checked(err, trap);
    if (round_trip) {
      err = wasmtime_func_call(ctx, &inv.of.func, args, 5, NULL, 0, &trap);
      checked(err, trap);
    }
    uint64_t c = clock_ns();
    if (size != wasmtime_memory_data_size(ctx, &mem.of.memory) ||
        bytes != wasmtime_memory_data(ctx, &mem.of.memory)) fail("memory changed");
    uint64_t d = clock_ns();
    unpack(result, bytes+base, 2*n);
    uint64_t e = clock_ns();
    if (memcmp(result, ref, len) || memcmp(bytes+tw, plan, nplan)) fail("result or plan changed");
    if (j) {
      packed += b-a;
      run += c-b;
      unpacked += e-d;
    }
  }
  for (size_t i = 0; i < base; ++i) if (bytes[i] != 0x5a) fail("changed prefix");
  for (size_t i = end; i < size; ++i) if (bytes[i] != 0xa5) fail("changed suffix");
  printf("pair %zu %zu %zu %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 "\n",
         count, end, size, compiled-init, setup-compiled, table, packed, run, unpacked);
  wasmtime_extern_delete(&inv);
  wasmtime_extern_delete(&fwd);
  wasmtime_extern_delete(&mem);
  wasmtime_store_delete(store);
  wasmtime_module_delete(module);
  wasm_engine_delete(engine);
  free(result);
  free(fixture);
  free(plan);
  free(ref);
  free(data);
  free(code);
  return 0;
}
