#define _POSIX_C_SOURCE 200809L
#include <cuda.h>
#include "../performance/bench.h"

static void checked(CUresult status, const char *call) {
  if (status != CUDA_SUCCESS) {
    const char *error;
    if (cuGetErrorString(status, &error) != CUDA_SUCCESS) error = "unknown CUDA error";
    fprintf(stderr, "%s: %s (%d)\n", call, error, (int)status);
    exit(1);
  }
}
#define CUDA(call) checked((call), #call)

typedef struct {
  size_t n, bytes;
  unsigned m, blocks, block;
  CUstream stream;
  CUdeviceptr plan, table, saved, row[2];
  CUevent start, end;
  uint8_t *input, *packed, *observed, *expected;
  uint32_t *index;
} Test;

typedef struct {
  CUfunction radix, gather;
} Kernels;

static void pack(Test *t, Kernels k) {
  if (k.gather) {
    memcpy(t->packed, t->input, t->bytes);
  } else {
    for (size_t i = 0; i < t->n; ++i)
      memcpy(t->packed + 16*i, t->input + 16*t->index[i], 16);
  }
}

static void stage(Test *t, Kernels k, unsigned j) {
  bool first = k.gather && j == 0;
  CUfunction fn = first ? k.gather : k.radix;
  CUdeviceptr settings = first ? t->table : t->plan + 8*t->n + 16*j;
  void *args[] = {&t->row[j%2], &t->plan, &settings, &t->row[1-j%2]};
  CUDA(cuLaunchKernel(fn, t->blocks, 1, 1, t->block, 1, 1, 0, t->stream, args, NULL));
}

static void download(Test *t, unsigned j) {
  CUDA(cuMemcpyDtoHAsync(t->observed, t->row[j%2], t->bytes, t->stream));
  CUDA(cuStreamSynchronize(t->stream));
}

static void compare(Test *t, unsigned j, const uint8_t *expected) {
  if (memcmp(t->observed, expected, t->bytes)) {
    size_t i = 0;
    while (t->observed[i] == expected[i]) ++i;
    fprintf(stderr, "length %zu, stage %u, byte %zu: got %u, expected %u\n",
            t->n, j, i, t->observed[i], expected[i]);
    exit(1);
  }
}

static void verify(Test *t, Kernels k, const char *path) {
  FILE *file = fopen(path, "rb");
  if (!file) fail(path);
  pack(t, k);
  CUDA(cuMemcpyHtoDAsync(t->row[0], t->packed, t->bytes, t->stream));
  CUDA(cuMemsetD8Async(t->row[1], 0xa5, t->bytes, t->stream));
  for (unsigned j = 0; j <= t->m; ++j) {
    if (j) stage(t, k, j-1);
    download(t, j);
    if (fread(t->expected, 1, t->bytes, file) != t->bytes) fail(path);
    compare(t, j, k.gather && j == 0 ? t->input : t->expected);
  }
  if (fgetc(file) != EOF || ferror(file) || fclose(file)) fail(path);
}

static void measure(Test *t, Kernels k, unsigned calls, bool resident, int round, unsigned id) {
  uint64_t elapsed = 0, packing = 0;
  float device_ms = 0.0f;
  if (resident) {
    pack(t, k);
    CUDA(cuMemcpyHtoDAsync(t->saved, t->packed, t->bytes, t->stream));
    CUDA(cuStreamSynchronize(t->stream));
    uint64_t start = clock_ns();
    CUDA(cuEventRecord(t->start, t->stream));
    for (unsigned i = 0; i < calls; ++i) {
      CUDA(cuMemcpyDtoDAsync(t->row[0], t->saved, t->bytes, t->stream));
      for (unsigned j = 0; j < t->m; ++j) stage(t, k, j);
    }
    CUDA(cuEventRecord(t->end, t->stream));
    CUDA(cuEventSynchronize(t->end));
    elapsed = clock_ns() - start;
    CUDA(cuEventElapsedTime(&device_ms, t->start, t->end));
    download(t, t->m);
    compare(t, t->m, t->expected);
  } else {
    for (unsigned i = 0; i < calls; ++i) {
      uint64_t start = clock_ns();
      pack(t, k);
      packing += clock_ns() - start;
      CUDA(cuMemcpyHtoDAsync(t->row[0], t->packed, t->bytes, t->stream));
      for (unsigned j = 0; j < t->m; ++j) stage(t, k, j);
      download(t, t->m);
      elapsed += clock_ns() - start;
      compare(t, t->m, t->expected);
    }
  }
  if (round >= 0)
    printf("time %d %u %d %" PRIu64 " %" PRIu64 " %.0f\n",
           round, id, resident, elapsed, packing, device_ms * 1e6);
}

int main(int argc, char **argv) {
  if (argc != 13)
    fail("radix PTX CUBIN FIRST FIRST_CUBIN N BLOCKS BLOCK BATCH INPUT PLAN STAGES INDICES");
  Test t = {0};
  t.n = number(argv[5]);
  t.blocks = number(argv[6]);
  t.block = number(argv[7]);
  unsigned calls = number(argv[8]);
  if (t.n & (t.n-1)) fail("expected power of two");
  while ((1u << t.m) < t.n) ++t.m;
  if (t.block > 256 || t.blocks * (size_t)t.block != (t.m ? t.n/2 : 1))
    fail("invalid grid");
  t.bytes = 16*t.n;
  size_t input_len, plan_len;
  t.input = read_bytes(argv[9], &input_len);
  uint8_t *plan = read_bytes(argv[10], &plan_len);
  if (input_len != t.bytes || plan_len != 16*(t.n/2+t.m)) fail("wrong file size");
  t.expected = malloc(t.bytes);
  t.index = malloc(t.n * sizeof *t.index);
  if (!t.expected || !t.index) fail("allocation failed");
  uint64_t start = clock_ns();
  t.index[0] = 0;
  for (size_t i = 1; i < t.n; ++i)
    t.index[i] = (t.index[i/2] >> 1) + (i%2)*(t.n/2);
  uint64_t indices = clock_ns() - start;

  size_t table_len;
  uint8_t *table = read_bytes(argv[12], &table_len);
  if (table_len != 8*(t.n/2) || memcmp(table, t.index, table_len))
    fail("bit-reversed indices differ from Lean");
  free(table);

  CUdevice device;
  CUcontext context;
  start = clock_ns();
  CUDA(cuInit(0));
  CUDA(cuDeviceGet(&device, 0));
  CUDA(cuDevicePrimaryCtxRetain(&context, device));
  CUDA(cuCtxSetCurrent(context));
  CUDA(cuStreamCreate(&t.stream, CU_STREAM_NON_BLOCKING));
  CUDA(cuEventCreate(&t.start, CU_EVENT_DEFAULT));
  CUDA(cuEventCreate(&t.end, CU_EVENT_DEFAULT));
  uint64_t init = clock_ns() - start;
  start = clock_ns();
  CUDA(cuMemAllocHost((void **)&t.packed, t.bytes));
  CUDA(cuMemAllocHost((void **)&t.observed, t.bytes));
  CUDA(cuMemAlloc(&t.saved, t.bytes));
  CUDA(cuMemAlloc(&t.row[0], t.bytes));
  CUDA(cuMemAlloc(&t.row[1], t.bytes));
  if (plan_len) {
    CUDA(cuMemAlloc(&t.plan, plan_len));
    CUDA(cuMemcpyHtoD(t.plan, plan, plan_len));
  }
  CUDA(cuCtxSynchronize());
  uint64_t setup = clock_ns() - start;
  uint64_t extra = 0;
  if (table_len) {
    start = clock_ns();
    CUDA(cuMemAlloc(&t.table, table_len));
    CUDA(cuMemcpyHtoD(t.table, t.index, table_len));
    CUDA(cuCtxSynchronize());
    extra = clock_ns() - start;
  }
  printf("setup %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %zu %zu %zu\n",
         indices, init, setup, extra, 3*t.bytes + plan_len, 2*t.bytes, table_len);

  CUmodule image[4];
  CUfunction fn[4];
  for (int i = 0; i < 4; ++i) {
    start = clock_ns();
    CUDA(cuModuleLoad(&image[i], argv[1+i]));
    CUDA(cuModuleGetFunction(&fn[i], image[i], "main"));
    int regs, local;
    CUDA(cuFuncGetAttribute(&regs, CU_FUNC_ATTRIBUTE_NUM_REGS, fn[i]));
    CUDA(cuFuncGetAttribute(&local, CU_FUNC_ATTRIBUTE_LOCAL_SIZE_BYTES, fn[i]));
    printf("load %d %" PRIu64 " %d %d\n", i, clock_ns()-start, regs, local);
  }
  Kernels paths[] = {{fn[0], NULL}, {fn[1], NULL}, {fn[1], NULL},
                     {fn[0], fn[2]}, {fn[1], fn[3]}, {fn[1], fn[3]}};
  for (unsigned i = 0; i < 6; ++i) {
    if (i%3 == 2) continue;
    verify(&t, paths[i], argv[11]);
    if (calls > 1) {
      measure(&t, paths[i], 1, true, -1, i);
      measure(&t, paths[i], 1, false, -1, i);
    }
  }
  if (calls > 1) {
    const unsigned offsets[] = {0, 1, 11, 2, 10, 3, 9, 4, 8, 5, 7, 6};
    for (int r = 0; r < 24; ++r)
      for (int i = 0; i < 12; ++i) {
        unsigned slot = (r/2 + offsets[r%2 ? 11-i : i])%12;
        measure(&t, paths[slot/2], calls, slot%2, r, slot/2);
      }
  }
  for (int i = 0; i < 4; ++i) CUDA(cuModuleUnload(image[i]));
  if (table_len) CUDA(cuMemFree(t.table));
  if (plan_len) CUDA(cuMemFree(t.plan));
  CUDA(cuMemFree(t.row[1]));
  CUDA(cuMemFree(t.row[0]));
  CUDA(cuMemFree(t.saved));
  CUDA(cuMemFreeHost(t.observed));
  CUDA(cuMemFreeHost(t.packed));
  CUDA(cuEventDestroy(t.end));
  CUDA(cuEventDestroy(t.start));
  CUDA(cuStreamDestroy(t.stream));
  CUDA(cuDevicePrimaryCtxRelease(device));
  free(t.index);
  free(t.expected);
  free(t.input);
  free(plan);
  printf("checked %u\n", t.m);
  return 0;
}
