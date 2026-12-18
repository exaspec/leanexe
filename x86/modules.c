#include "native.h"
#include <inttypes.h>
#include <stdio.h>

int main(void) {
    lx_instance s;
    if (lx_init(&s, NULL, NULL)) return 1;
    size_t count = 0;
    char name[64];
    while (scanf("%63s", name) == 1) {
        const lx_function *fn = lx_find(&s, name);
        if (!fn || fn->params > 8 || fn->results > 8) {
            fprintf(stderr, "unexpected signature or missing export %s\n", name);
            return 2;
        }
        uint64_t words[8] = {0};
        for (size_t i = 0; i < fn->params; ++i)
            if (scanf("%" SCNu64, &words[i]) != 1) return 3;
        uint64_t stack = s.stack_left;
        int status = lx_call(&s, fn, words, 8);
        if (status || s.stack_left != stack) {
            fprintf(stderr, "case %zu %s returned status %d\n", count+1, name, status);
            return 4;
        }
        for (size_t i = 0; i < fn->results; ++i) {
            uint64_t expected;
            if (scanf("%" SCNu64, &expected) != 1) return 5;
            if (words[i] != expected) {
                fprintf(stderr, "case %zu %s result %zu got %" PRIu64 " expected %" PRIu64 "\n",
                        count+1, name, i, words[i], expected);
                return 6;
            }
        }
        ++count;
    }
    lx_destroy(&s);
    printf("%zu calls matched their Lean functions\n", count);
    return !count || ferror(stdin);
}
