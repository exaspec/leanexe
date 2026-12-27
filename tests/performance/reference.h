#include <stddef.h>
#include <stdint.h>

uint64_t lcg(size_t n, uint64_t seed);
uint64_t xorshift(size_t n, uint64_t seed);
void sort_insert(size_t n, const uint64_t *x, uint64_t *out);
void linear(size_t n, const uint64_t *x, const uint64_t *w, const uint64_t *b, uint64_t *out);
void layer_norm(size_t n, const uint64_t *x, const uint64_t *g, const uint64_t *b, uint64_t *out);
