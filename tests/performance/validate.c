#define _POSIX_C_SOURCE 200809L
#include <fcntl.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <time.h>
#include <unistd.h>
#include <wasmtime.h>

static uint64_t now_ns(void) {
  struct timespec t;
  if (clock_gettime(CLOCK_MONOTONIC, &t)) { perror("clock_gettime"); exit(1); }
  return (uint64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}

int main(int argc, char **argv) {
  if (argc != 2) return 2;
  int fd = open(argv[1], O_RDONLY);
  struct stat st;
  if (fd < 0 || fstat(fd, &st)) { perror(argv[1]); return 1; }
  if (st.st_size <= 0) { fprintf(stderr, "empty file %s\n", argv[1]); return 1; }
  uint8_t *bytes = mmap(NULL, st.st_size, PROT_READ, MAP_PRIVATE, fd, 0);
  if (bytes == MAP_FAILED || close(fd)) { perror(argv[1]); return 1; }

  wasm_config_t *cfg = wasm_config_new();
  if (!cfg) { fprintf(stderr, "wasm_config_new failed\n"); return 1; }
  wasmtime_config_strategy_set(cfg, WASMTIME_STRATEGY_CRANELIFT);
  wasmtime_config_cranelift_nan_canonicalization_set(cfg, true);
  wasmtime_config_parallel_compilation_set(cfg, false);
  wasm_engine_t *engine = wasm_engine_new_with_config(cfg);
  if (!engine) { fprintf(stderr, "wasm_engine_new_with_config failed\n"); return 1; }

  const unsigned rounds = 16;
  uint64_t start = 0;
  for (unsigned i = 0; i <= rounds; i++) {
    if (i == 1) start = now_ns();
    wasmtime_error_t *error = wasmtime_module_validate(engine, bytes, st.st_size);
    if (error) {
      wasm_name_t message;
      wasmtime_error_message(error, &message);
      fprintf(stderr, "%s: %.*s\n", argv[1], (int)message.size, message.data);
      wasm_name_delete(&message);
      wasmtime_error_delete(error);
      return 1;
    }
  }
  uint64_t elapsed = now_ns() - start;
  wasm_engine_delete(engine);
  if (munmap(bytes, st.st_size)) { perror("munmap"); return 1; }
  printf("%u %" PRIu64 "\n", rounds, elapsed);
  return 0;
}
