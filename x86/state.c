#include "native.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define CHECK(cond) do { if (!(cond)) { fprintf(stderr, "%s:%d: %s\n", __FILE__, __LINE__, #cond); exit(1); } } while (0)

static int host(lx_instance *s, uint64_t *v, uint64_t index) {
    CHECK(index < s->nimports && lx_equal(s->imports[index].module, "test"));
    if (lx_equal(s->imports[index].name, "fail")) return 33;
    CHECK(lx_equal(s->imports[index].name, "times2"));
    v[0] *= 2;
    return LX_OK;
}

static uint64_t run(lx_instance *s, const char *name, uint64_t a, uint64_t b, int expected) {
    uint64_t values[2] = {a,b};
    uint64_t budget = s->stack_left;
    int status = lx_call(s, lx_find(s, name), values, 2);
    if (status != expected) fprintf(stderr, "%s returned %d\n", name, status);
    CHECK(status == expected && s->stack_left == budget);
    if (!strcmp(name, "grow")) CHECK(values[1] == s->pages);
    return values[0];
}

int main(void) {
    lx_instance s, other;
    CHECK(!lx_init(&s, host, NULL));
    CHECK(!lx_init(&other, NULL, NULL));
    CHECK(!lx_find(&s, "unknown"));
    CHECK(run(&s, "read", 3, 0, 0) == 0x032a01);
    CHECK(run(&s, "touch", 3, 0, 0) == 12);
    CHECK(run(&s, "touch", 4, 0, 0) == 16);
    CHECK(run(&other, "touch", 0, 0, 0) == 9);
    CHECK(run(&s, "back", 1000, 0, 0) == 0);
    CHECK(run(&s, "choose", 7, 0, 0) == 99);
    CHECK(run(&s, "choose", 7, 1, 0) == 7);
    CHECK(run(&s, "recur", 500, 0, 0) == 510);
    s.stack_left = 128;
    run(&s, "recur", 500, 0, LX_STACK);
    s.stack_left = 1048576;
    CHECK(run(&s, "recur", 2, 0, 0) == 12);
    uint64_t v[] = {0,1,2,3,4,5,6,7};
    CHECK(lx_call(&s, lx_find(&s, "pair"), v, 7) == LX_ARGUMENT);
    CHECK(!lx_call(&s, lx_find(&s, "pair"), v, 8) && v[0] == 7 && v[1] == 0);
    CHECK(run(&s, "host", 23, 0, 0) == 47);
    run(&s, "fail", 0, 0, 33);
    run(&other, "host", 2, 0, LX_IMPORT);
    run(&s, "trap", 0, 0, LX_UNREACHABLE);
    CHECK(run(&s, "touch", 0, 0, 0) == 77);
    run(&s, "write", 65527, UINT64_MAX, 0);
    run(&s, "write", 65528, 0, LX_BOUNDS);
    CHECK(run(&s, "read", 65528, 0, 0) == UINT64_MAX);
    CHECK(run(&other, "read", 65528, 0, 0) == 0);
    run(&s, "read", 65529, 0, LX_BOUNDS);
    run(&s, "overflow", 1, 0, LX_BOUNDS);
    CHECK(run(&s, "word", 65532, 0xfedcba98, 0) == 0xfedcba98);
    run(&s, "word", 65533, 0, LX_BOUNDS);
    CHECK(run(&s, "byte", 65535, 511, 0) == 255);
    run(&s, "byte", 65536, 42, LX_BOUNDS);
    CHECK(run(&s, "grow", UINT32_MAX, 0, 0) == UINT32_MAX && s.pages == 1);
    CHECK(run(&s, "grow", 1, 0, 0) == 1 && s.pages == 2);
    CHECK(run(&s, "read", 65536, 0, 0) == 0);
    CHECK(run(&s, "grow", 0, 0, 0) == 2);
    CHECK(run(&s, "grow", 1, 0, 0) == UINT32_MAX && s.pages == 2);
    CHECK(other.pages == 1);
    lx_destroy(&s);
    lx_destroy(&other);
    puts("state, control flow, multi-results, traps, import callbacks and instance isolation passed");
}
