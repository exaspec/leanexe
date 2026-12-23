#include "native.h"
#include <errno.h>
#include <inttypes.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

int main(int argc, char **argv) {
    if (signal(SIGPIPE, SIG_IGN) == SIG_ERR) return LX_RESOURCE;
    lx_instance s;
    int status = lx_init(&s, NULL, NULL);
    if (status) return status;
    const lx_function *fn = argc > 1 ? lx_find(&s, argv[1]) : NULL;
    if (!fn || fn->params != (size_t)(argc - 2)) {
        fprintf(stderr, "usage: %s EXPORT [WORD ...]\n", argv[0]);
        lx_destroy(&s);
        return LX_ARGUMENT;
    }
    size_t slots = fn->params > fn->results ? fn->params : fn->results;
    uint64_t *v = calloc(slots + 1, sizeof *v);
    if (!v) status = LX_RESOURCE;
    for (size_t i = 0; !status && i < fn->params; i++) {
        char *end, *arg = argv[i + 2];
        errno = 0;
        v[i] = strtoull(arg, &end, !strncmp(arg, "0x", 2) ? 16 : 10);
        if (errno || *end || end == arg || *arg < '0' || *arg > '9') status = LX_ARGUMENT;
    }
    if (!status) status = lx_call(&s, fn, v, slots);
    for (size_t i = 0; !status && i < fn->results; i++) {
        if (printf("%" PRIu64 "%c", v[i], i + 1 == fn->results ? '\n' : ' ') < 0)
            status = LX_RESOURCE;
    }
    if (!status && fflush(stdout)) status = LX_RESOURCE;
    if (status) fprintf(stderr, "LeanExe x86 status %d\n", status);
    free(v);
    lx_destroy(&s);
    return status;
}
