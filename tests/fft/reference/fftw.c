#define _POSIX_C_SOURCE 200809L
#include <errno.h>
#include <fftw3.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static _Noreturn void fail(const char *message) {
  fprintf(stderr, "%s\n", message);
  exit(1);
}

static uint64_t now(void) {
  struct timespec t;
  if (clock_gettime(CLOCK_MONOTONIC, &t)) fail("clock_gettime failed");
  return 1000000000ull * t.tv_sec + t.tv_nsec;
}

static int number(const char *s, long limit) {
  char *end;
  errno = 0;
  long n = strtol(s, &end, 10);
  if (errno || *end || n < 1 || n > limit) fail("invalid size or call count");
  return (int)n;
}

int main(int argc, char **argv) {
  int rows = argc == 7 && !strcmp(argv[6], "--single") ? 1 : 2;
  if (rows == 2 && argc != 6) fail("expected N CALLS DATA RESULT fft|ifft [--single]");
  int n = number(argv[1], 1048576), count = number(argv[2], 65536);
  int sign = strcmp(argv[5], "fft") == 0 ? FFTW_FORWARD : FFTW_BACKWARD;
  if (sign == FFTW_BACKWARD && strcmp(argv[5], "ifft")) fail("invalid direction");
  size_t size = rows * n * sizeof(fftw_complex);
  fftw_complex *values = fftw_alloc_complex(rows*n);
  fftw_complex *input = fftw_alloc_complex(rows*n);
  fftw_complex *first = fftw_alloc_complex(rows*n);
  if (!values || !input || !first) fail("allocation failed");
  FILE *f = fopen(argv[3], "rb");
  if (!f || fread(input, 1, size, f) != size || fgetc(f) != EOF || ferror(f) || fclose(f))
    fail(argv[3]);
  uint64_t start = now();
  fftw_plan plan = fftw_plan_many_dft(1, &n, rows, values, NULL, 1, n, values, NULL, 1, n,
                                      sign, FFTW_MEASURE);
  uint64_t prepare = now() - start;
  if (!plan) fail("fftw_plan_many_dft failed");
  uint64_t total = 0, reset = 0;
  for (int j = 0; j <= count; ++j) {
    uint64_t a = now();
    memcpy(values, input, size);
    uint64_t b = now();
    fftw_execute(plan);
    if (sign == FFTW_BACKWARD) {
      for (int k = 0; k < rows*n; ++k) {
        values[k][0] /= n;
        values[k][1] /= n;
      }
    }
    uint64_t c = now();
    if (!j) memcpy(first, values, size);
    else {
      reset += b-a;
      total += c-b;
      if (memcmp(values, first, size)) fail("result changed between calls");
    }
  }
  f = fopen(argv[4], "wbx");
  if (!f || fwrite(values, 1, size, f) != size || fclose(f)) fail(argv[4]);
  printf("fftw %d %" PRIu64 " 0 %" PRIu64 " %" PRIu64 "\n", count, prepare, reset, total);
  fftw_destroy_plan(plan);
  fftw_free(first);
  fftw_free(input);
  fftw_free(values);
  fftw_cleanup();
  return 0;
}
