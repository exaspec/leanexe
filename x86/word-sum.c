/* Read unsigned decimal lines. The generated step updates v[0]. */
#include "native.h"
#include <inttypes.h>
#include <signal.h>
#include <stdio.h>

static int stream(lx_instance *s, const lx_function *step) {
    if (!step || step->params != 2 || step->results != 1 ||
        step->types[0] != 0x7e || step->types[1] != 0x7e || step->types[2] != 0x7e)
        return LX_ARGUMENT;
    uint64_t v[2] = {0, 0};
    for (;;) {
        int ch = getchar();
        if (ch == EOF) return ferror(stdin) ? LX_RESOURCE : LX_OK;
        if (ch < '0' || ch > '9') return LX_ARGUMENT;
        uint64_t x = 0;
        do {
            unsigned digit = (unsigned)(ch - '0');
            if (x > (UINT64_MAX - digit) / 10) return LX_ARGUMENT;
            x = x * 10 + digit;
            ch = getchar();
        } while (ch >= '0' && ch <= '9');
        if (ch == EOF && ferror(stdin)) return LX_RESOURCE;
        if (ch != EOF && ch != '\n') return LX_ARGUMENT;
        v[1] = x;
        int status = lx_call(s, step, v, 2);
        if (status) return status;
        if (printf("%" PRIu64 "\n", v[0]) < 0 || fflush(stdout)) return LX_RESOURCE;
        if (ch == EOF) return LX_OK;
    }
}

int main(void) {
    if (signal(SIGPIPE, SIG_IGN) == SIG_ERR) return LX_RESOURCE;
    lx_instance s;
    int status = lx_init(&s, NULL, NULL);
    if (status) return status;
    status = stream(&s, lx_find(&s, "step"));
    lx_destroy(&s);
    return status;
}
