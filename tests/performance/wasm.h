#ifndef LEANEXE_TEST_WASM_H
#define LEANEXE_TEST_WASM_H
#include "bench.h"
#include <wasmtime.h>

static void checked(wasmtime_error_t *err, wasm_trap_t *trap) {
  if (!err && !trap) return;
  wasm_name_t message;
  if (err) wasmtime_error_message(err, &message);
  else wasm_trap_message(trap, &message);
  fprintf(stderr, "%.*s\n", (int)message.size, message.data);
  wasm_byte_vec_delete(&message);
  if (err) wasmtime_error_delete(err);
  if (trap) wasm_trap_delete(trap);
  exit(1);
}

static wasmtime_extern_t get(wasmtime_context_t *ctx, const wasmtime_instance_t *instance,
                             const char *name, wasmtime_extern_kind_t kind) {
  wasmtime_extern_t item;
  if (!wasmtime_instance_export_get(ctx, instance, name, strlen(name), &item) || item.kind != kind)
    fail(name);
  return item;
}

#endif
