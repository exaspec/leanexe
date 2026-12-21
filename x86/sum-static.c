#include "native.h"
#include <asm/errno.h>
#include <asm/unistd.h>

enum {
    START_WORD = 124, PAGES = 16, LIMIT = 65535, PAGE_SIZE = 65536,
    EXIT_GUEST = 256
};
enum { FD_READ, FD_WRITE, PROC_EXIT };

extern const uint8_t lx_code[];
extern const uint64_t lx_info[];
static uint8_t memory[(size_t)LIMIT * PAGE_SIZE];
static uint64_t globals[4] = {4104};
static uint32_t exit_code = 126;

static int dispatch(lx_instance *s, uint64_t *v, uint64_t index) {
    if (index == PROC_EXIT) {
        uint32_t code = v[0];
        exit_code = code < 126 ? code : 1;
        return EXIT_GUEST;
    }
    uint32_t fd = v[0];
    if (index > FD_WRITE || (index == FD_READ ? fd != 0 : fd != 1 && fd != 2) ||
        (uint32_t)v[1] != 0 || (uint32_t)v[2] != 1 || (uint32_t)v[3] != 8)
        return LX_IMPORT;
    if (!s->pages)
        return LX_BOUNDS;
    uint32_t pos, len;
    __builtin_memcpy(&pos, memory, 4);
    __builtin_memcpy(&len, memory + 4, 4);
    if ((size_t)pos + len > s->pages * PAGE_SIZE || (index == FD_READ && len && pos < 16))
        return LX_BOUNDS;
    long count;
    do {
        count = index == FD_READ ? __NR_read : __NR_write;
        __asm__ volatile ("syscall" : "+a"(count) : "D"(fd), "S"(memory + pos), "d"(len)
                          : "rcx", "r11", "cc", "memory");
    } while (count == -EINTR);
    uint64_t error = 0;
    if (count < 0) {
        error = count == -ENOSPC ? 51 : 29;
        count = -1;
    }
    uint32_t n = count;
    __builtin_memcpy(memory + 8, &n, 4);
    v[0] = error;
    return LX_OK;
}

static lx_instance instance = {
    .mem = memory, .pages = PAGES, .cap = LIMIT, .globals = globals,
    .stack_left = 1048576, .dispatch = dispatch
};

__attribute__((force_align_arg_pointer, noreturn)) void _start(void) {
    memory[4096] = '0';
    memory[4097] = '\n';
    lx_entry start = (lx_entry)(lx_code + lx_info[START_WORD]);
    int rc = start(&instance, NULL);
    int status = rc == EXIT_GUEST ? exit_code : rc == LX_OK ? 0 : 126;
    __asm__ volatile ("syscall" : : "a"(__NR_exit), "D"(status)
                      : "rcx", "r11", "cc", "memory");
    __builtin_unreachable();
}
