/* Exercise both admission thresholds of the linked two-function example.
   The proof of the three paths is DetPlus.native_call. */
#include "native.h"
#include <inttypes.h>
#include <stdio.h>
#include <string.h>

static int check(lx_instance *s, const lx_function *fn, uint64_t budget) {
    uint64_t v[] = {UINT64_MAX, 2, 3, 4, 0xabad1dea};
    uint64_t expected[5];
    memcpy(expected, v, sizeof v);
    int status = LX_STACK;
    if (budget >= 176) {
        status = LX_OK;
        expected[0] = 1 + v[0] * v[3] - v[1] * v[2];
    }
    s->stack_left = budget;
    int actual = lx_call(s, fn, v, 5);
    if (actual == status && s->stack_left == budget && !memcmp(v, expected, sizeof v))
        return 0;
    fprintf(stderr, "detPlusOne budget %" PRIu64 ", status %d, remaining %" PRIu64
            ", result %" PRIu64 "\n", budget, actual, s->stack_left, v[0]);
    return 1;
}

int main(void) {
    lx_instance s;
    int status = lx_init(&s, NULL, NULL);
    if (status) return status;
    const lx_function *fn = lx_find(&s, "detPlusOne");
    if (!fn || fn->params != 4 || fn->results != 1) status = LX_ARGUMENT;
    for (unsigned i = 0; i <= 177 && !status; ++i) status = check(&s, fn, i);
    if (!status) status = check(&s, fn, UINT64_MAX);
    lx_destroy(&s);
    return status;
}
