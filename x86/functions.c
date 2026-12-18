#include <inttypes.h>
#include <stdio.h>
#include <string.h>

extern uint64_t x86_poly(uint64_t, uint64_t, uint64_t);
extern uint64_t x86_sq(uint64_t);
extern uint64_t x86_sumSq(uint64_t, uint64_t);
extern uint64_t x86_clamp(uint64_t, uint64_t, uint64_t);

int main(void) {
    char name[16];
    uint64_t a, b, c, expected, actual;
    unsigned count = 0;
    for (;;) {
        int n = scanf("%15s %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64,
                      name, &a, &b, &c, &expected);
        if (n == EOF && !ferror(stdin)) break;
        if (n != 5) return 2;
        if (!strcmp(name, "poly")) actual = x86_poly(a, b, c);
        else if (!strcmp(name, "sq")) actual = x86_sq(a);
        else if (!strcmp(name, "sumSq")) actual = x86_sumSq(a, b);
        else if (!strcmp(name, "clamp")) actual = x86_clamp(a, b, c);
        else return 2;
        if (actual != expected) {
            fprintf(stderr, "%s(%" PRIu64 ", %" PRIu64 ", %" PRIu64 ") returned %" PRIu64
                    ", expected %" PRIu64 "\n", name, a, b, c, actual, expected);
            return 1;
        }
        ++count;
    }
    printf("x86-64 register arguments: %u calls passed\n", count);
    return count == 0;
}
