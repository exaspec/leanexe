#include "native.h"
#include <assert.h>
#include <stdio.h>
#include <string.h>

static uint64_t call(lx_instance *s, const char *name, uint64_t a, uint64_t b, uint64_t *flag) {
    uint64_t args[2] = {a, b};
    const lx_function *fn = lx_find(s, name);
    uint64_t budget = s->stack_left;
    assert(fn && fn->params <= 2 && fn->results <= 2);
    assert(lx_call(s, fn, args, 2) == LX_OK && s->stack_left == budget);
    if (flag) {
        assert(fn->results == 2);
        *flag = args[1];
    }
    return args[0];
}

/* Use LeanExe's exported allocator and length-prefixed array representation. */
static uint64_t array(lx_instance *s, uint64_t n, uint64_t start) {
    uint64_t bytes = 8 * (1 + n);
    uint64_t p = call(s, "alloc", bytes, 0, NULL);
    assert(p <= s->pages * 65536 && bytes <= s->pages * 65536 - p);
    memcpy(s->mem + p, &n, 8);
    for (uint64_t i = 0; i < n; i++) {
        uint64_t v = start + i;
        memcpy(s->mem + p + 8 * (1 + i), &v, 8);
    }
    return p;
}

int main(void) {
    lx_instance s;
    assert(!lx_init(&s, NULL, NULL));
    uint64_t before = s.pages;
    for (unsigned round = 0; round < 3; round++) {
        uint64_t flag;
        uint64_t x = array(&s, 8193, 0), y = array(&s, 8193, 1), z = array(&s, 0, 0);
        uint64_t sum = 8192ull * 8193 / 2;
        uint64_t dot = 8192ull * 8193 * 8194 / 3;
        assert(call(&s, "sum", z, 0, NULL) == 0);
        assert(call(&s, "sum", x, 0, NULL) == sum);
        assert(call(&s, "dot", x, y, NULL) == dot);
        assert(call(&s, "at3", y, 8191, NULL) == 8192 + 8193);
        assert(call(&s, "larger", x, z, NULL) == sum + 8193);
        assert(call(&s, "sumBoth", x, y, NULL) == 2 * sum + 8193);
        assert(call(&s, "count", y, 8193, NULL) == 1);
        assert(call(&s, "firstAbove", x, 7000, &flag) == 7001 && flag == 1);
        assert(call(&s, "firstAbove", z, 42, &flag) == 0 && flag == 0);
        call(&s, "release", z, 0, NULL);
        call(&s, "release", y, 0, NULL);
        call(&s, "release", x, 0, NULL);
    }
    uint64_t large = array(&s, before * 8192, 1);
    assert(s.pages > before);
    assert(call(&s, "at3", large, before * 8192 - 2, NULL) == before * 16384 - 1);
    call(&s, "release", large, 0, NULL);
    lx_destroy(&s);
    puts("array allocation, growth, indexing, search, reduction and release passed");
}
