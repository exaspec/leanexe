#include "native.h"
#include <inttypes.h>
#include <stdio.h>
#include <xmmintrin.h>

int main(int argc, char **argv) {
    lx_instance s;
    int status = lx_init(&s, NULL, NULL);
    if (status) return status;
    char name[32], op[128];
    int trap;
    uint64_t a, b, expected;
    size_t total = 0, bad = 0, seen = 0;
    const lx_function *prev = NULL;
    unsigned rounding = _mm_getcsr() | 0x6000; /* caller rounds toward zero */
    _mm_setcsr(rounding);
    for (;;) {
        int n = scanf("%31s %" SCNu64 " %" SCNu64 " %d %" SCNu64 " %127s",
                      name, &a, &b, &trap, &expected, op);
        if (n == EOF && !ferror(stdin)) break;
        if (n != 6) return 2;
        const lx_function *fn = lx_find(&s, name);
        if (!fn) return 3;
        if (fn != prev) { seen++; prev = fn; }
        uint64_t values[] = {a, b};
        uint64_t budget = s.stack_left;
        status = lx_call(&s, fn, values, 2);
        if (status != trap || (!status && expected != values[0]) ||
            budget != s.stack_left || _mm_getcsr() != rounding) {
            if (bad++ < 12)
                fprintf(stderr, "%s(%#" PRIx64 ", %#" PRIx64 "): got %d/%#" PRIx64
                        " expected %d/%#" PRIx64 "\n", op, a, b, status, values[0], trap, expected);
        }
        total++;
    }
    printf("%zu scalar cases over %zu operations, %zu mismatches with %s\n",
           total, seen, bad, argc > 1 ? argv[1] : "Talos");
    int failed = bad || !seen || seen != s.nexports;
    lx_destroy(&s);
    return failed;
}
