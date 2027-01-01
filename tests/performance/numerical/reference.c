#include "../reference.h"
#include <math.h>
#include <string.h>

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
  for (size_t c = 0; c < n; c += 2) {
    size_t r = c + 1 < n ? c + 1 : c;
    float a = 0, d = 0;
    for (size_t i = 0; i < n; ++i) {
      float t = value(x[i]);
      a += t * value(w[i * n + c]);
      d += t * value(w[i * n + r]);
    }
    out[c] = word(a + value(b[c]));
    if (r != c) out[r] = word(d + value(b[r]));
  }
}

void layer_norm(size_t n, const uint64_t *x, const uint64_t *g, const uint64_t *b, uint64_t *out) {
  float sum = 0, squares = 0;
  for (size_t i = 0; i < n; ++i) sum += value(x[i]);
  float mean = sum / (float)n;
  for (size_t i = 0; i < n; ++i) {
    float t = value(x[i]) - mean;
    squares += t * t;
  }
  float scale = 1.0f / sqrtf(squares / (float)n + 0.00001f);
  for (size_t c = 0; c < n; ++c)
    out[c] = word((value(x[c]) - mean) * scale * value(g[c]) + value(b[c]));
}
