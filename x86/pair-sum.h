/* Two unsigned fields per row. Slot zero becomes the accumulator for
   the next row. Narrow state and a binary flag select the reset ABI. */
#include "native.h"
#include <inttypes.h>
#include <signal.h>
#include <stdio.h>

static int number(int *ch, uint64_t *out) {
    if (*ch < '0' || *ch > '9') return LX_ARGUMENT;
    uint64_t x = 0;
    do {
        unsigned digit = (unsigned)(*ch - '0');
        if (x > (UINT64_MAX - digit) / 10) return LX_ARGUMENT;
        x = x * 10 + digit;
        *ch = getchar();
    } while (*ch >= '0' && *ch <= '9');
    if (*ch == EOF && ferror(stdin)) return LX_RESOURCE;
    *out = x;
    return LX_OK;
}

static int stream(lx_instance *s, const lx_function *step, int reset) {
    if (!step || step->params != 3 || step->results != 1) return LX_ARGUMENT;
    for (unsigned i = 0; i < 4; ++i) {
        uint8_t type = reset && i != 1 ? 0x7f : 0x7e;
        if (step->types[i] != type) return LX_ARGUMENT;
    }
    uint64_t words[3] = {0};
    for (;;) {
        int ch = getchar();
        if (ch == EOF) return ferror(stdin) ? LX_RESOURCE : LX_OK;
        words[2] = words[0];
        int status = number(&ch, &words[0]);
        if (status) return status;
        if (reset && words[0] > 1) return LX_ARGUMENT;
        if (ch != ' ') return LX_ARGUMENT;
        ch = getchar();
        if (ch == EOF && ferror(stdin)) return LX_RESOURCE;
        status = number(&ch, &words[1]);
        if (status) return status;
        if (ch != EOF && ch != '\n') return LX_ARGUMENT;
        status = lx_call(s, step, words, 3);
        if (status) return status;
        if (printf("%" PRIu64 "\n", words[0]) < 0 || fflush(stdout)) return LX_RESOURCE;
        if (ch == EOF) return LX_OK;
    }
}

static int pair_main(const char *name, int reset) {
    if (signal(SIGPIPE, SIG_IGN) == SIG_ERR) return LX_RESOURCE;
    lx_instance s;
    int status = lx_init(&s, NULL, NULL);
    if (status) return status;
    status = stream(&s, lx_find(&s, name), reset);
    lx_destroy(&s);
    return status;
}
