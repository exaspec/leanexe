#include <stdint.h>

uint64_t c_loop(uint64_t x, uint64_t n, uint64_t a, uint64_t c) {
  for (uint64_t i = 0; i < n; ++i) x = a * x + c;
  return x;
}
