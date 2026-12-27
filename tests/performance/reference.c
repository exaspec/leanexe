#include "reference.h"
#include <math.h>
#include <string.h>

uint64_t lcg(size_t n, uint64_t x) {
  for (size_t i = 0; i < n; ++i)
    x = x * UINT64_C(6364136223846793005) + UINT64_C(1442695040888963407);
  return x;
}

uint64_t xorshift(size_t n, uint64_t x) {
  for (size_t i = 0; i < n; ++i) {
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
  }
  return x;
}

void sort_insert(size_t n, const uint64_t *x, uint64_t *out) {
  for (size_t i = 0; i < n; ++i) {
    size_t k = 0;
    for (size_t j = 0; j < i; ++j) k += out[j] < x[i];
    memmove(out + k + 1, out + k, (i - k) * sizeof(*out));
    out[k] = x[i];
  }
}

static float value(uint64_t word) {
  uint32_t bits = (uint32_t)word;
  float v;
  memcpy(&v, &bits, sizeof(v));
  return v;
}

static uint64_t word(float v) {
  uint32_t bits;
  memcpy(&bits, &v, sizeof(bits));
  return bits;
}

void linear(size_t n, const uint64_t *x, const uint64_t *w, const uint64_t *b, uint64_t *out) {
  for (size_t c = 0; c < n; ++c) {
    float sum = 0;
    for (size_t i = 0; i < n; ++i) sum += value(x[i]) * value(w[i * n + c]);
    out[c] = word(sum + value(b[c]));
  }
}

void layer_norm(size_t n, const uint64_t *x, const uint64_t *g, const uint64_t *b, uint64_t *out) {
  for (size_t c = 0; c < n; ++c) {
    float sum = 0, squares = 0;
    for (size_t i = 0; i < n; ++i) sum += value(x[i]);
    float mean = sum / (float)n;
    for (size_t i = 0; i < n; ++i) {
      float t = value(x[i]) - mean;
      squares += t * t;
    }
    float scale = 1.0f / sqrtf(squares / (float)n + 0.00001f);
    out[c] = word((value(x[c]) - mean) * scale * value(g[c]) + value(b[c]));
  }
}
