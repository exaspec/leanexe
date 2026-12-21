#include "native.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <xmmintrin.h>

#define CHECK(cond) do { if (!(cond)) { fprintf(stderr, "%s:%d: %s\n", __FILE__, __LINE__, #cond); exit(1); } } while (0)

static int host(lx_instance *s, uint64_t *v, uint64_t index) {
    CHECK(index < s->nimports && lx_equal(s->imports[index].module, "test"));
    if (lx_equal(s->imports[index].name, "fail")) return 33;
    if (lx_equal(s->imports[index].name, "bits")) {
        CHECK(v[0] == UINT32_MAX);
        v[0] = 0xaabbccdd00112233ull;
        v[1] = 0xdeadbeef3f800000ull;
        return LX_OK;
    }
    CHECK(lx_equal(s->imports[index].name, "times2"));
    if (!v[0]) _mm_setcsr(0x1f80 | _MM_ROUND_UP | _MM_FLUSH_ZERO_ON);
    if (v[0] == UINT64_MAX) {
        uint64_t nested[2], budget = s->stack_left;
        unsigned mode = 0x1f80 | _MM_ROUND_DOWN;
        _mm_setcsr(mode);
        CHECK(!lx_call(s, lx_find(s, "afterHost"), nested, 2));
        CHECK(nested[0] == 0x3f800000 && nested[1] == 2);
        CHECK(_mm_getcsr() == mode && s->stack_left == budget);
    }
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
    CHECK(!lx_find(&s, "counter") && !lx_find(&s, "memory"));
    const lx_export *mem = lx_lookup(&s, (lx_name){(const uint8_t *)"memory", 6});
    const char *table = "__indirect_function_table";
    const lx_export *tab = lx_lookup(&s, (lx_name){(const uint8_t *)table, strlen(table)});
    CHECK(mem && mem->kind == LX_MEMORY && mem->index == 0);
    CHECK(tab && tab->kind == LX_TABLE && tab->index == 0);
    uint64_t g;
    CHECK(!lx_get_global(&s, "limit", &g) && g == 7);
    CHECK(lx_set_global(&s, "limit", 0) == LX_ARGUMENT);
    CHECK(lx_set_global(&s, "memory", 0) == LX_ARGUMENT);
    CHECK(!lx_set_global(&s, "narrow", UINT64_MAX));
    CHECK(!lx_get_global(&s, "narrow", &g) && g == UINT32_MAX);
    CHECK(!lx_set_global(&s, "counter", 6));
    CHECK(run(&s, "touch", 3, 0, 0) == 9);
    CHECK(!lx_get_global(&s, "counter", &g) && g == 9);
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
    v[0] = 0;
    CHECK(!lx_call(&s, lx_find(&s, "prefix"), v, 4));
    CHECK(v[0] == 88 && v[1] == 111 && v[2] == 444 && v[3] == 0x8000000000000000ull);
    v[0] = 1;
    CHECK(!lx_call(&s, lx_find(&s, "prefix"), v, 4));
    CHECK(v[0] == 88 && v[1] == 222 && v[2] == 333 && v[3] == 0x7ff8123456789abcull);
    CHECK(run(&s, "host", 23, 0, 0) == 47);
    unsigned caller = _mm_getcsr();
    CHECK(run(&s, "host", UINT64_MAX, 0, 0) == UINT64_MAX && _mm_getcsr() == caller);
    CHECK(!lx_call(&s, lx_find(&s, "afterHost"), v, 2));
    CHECK(_mm_getcsr() == caller);
    CHECK(v[0] == 0x3f800000 && v[1] == 2);
    v[0] = UINT64_MAX;
    CHECK(!lx_call(&s, lx_find(&s, "bits"), v, 2));
    CHECK(v[0] == 0x00112233 && v[1] == 0x3f800000);
    CHECK(run(&s, "wrapBits", UINT64_MAX, 0, 0) == 0x00112233);
    run(&s, "fail", 0, 0, 33);
    run(&other, "host", 2, 0, LX_IMPORT);
    const lx_function *trap = lx_find(&s, "trap");
    const lx_function *touch = lx_find(&s, "touch");
    uint64_t original, balance = s.stack_left, delta = 0;
    CHECK(!lx_get_global(&s, "counter", &original) && original != 77);
    s.stack_left = 31;
    CHECK(lx_call(&s, trap, NULL, 0) == LX_STACK && s.stack_left == 31);
    CHECK(!lx_get_global(&s, "counter", &g) && g == original);
    s.stack_left = 32;
    CHECK(lx_call(&s, trap, NULL, 0) == LX_UNREACHABLE && s.stack_left == 32);
    CHECK(lx_call(&s, touch, &delta, 1) == LX_STACK && s.stack_left == 32);
    CHECK(!lx_get_global(&s, "counter", &g) && g == 77);
    CHECK(!lx_set_global(&s, "counter", original));
    s.stack_left = 48;
    CHECK(lx_call(&s, trap, NULL, 0) == LX_UNREACHABLE && s.stack_left == 48);
    CHECK(!lx_call(&s, touch, &delta, 1) && s.stack_left == 48 && delta == 77);
    s.stack_left = balance;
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
    CHECK(run(&s, "grow", 65535, 0, 0) == UINT32_MAX && s.pages == 2);
    CHECK(run(&s, "grow", 65534, 0, 0) == 2 && s.pages == 65536);
    CHECK(run(&s, "grow", 1, 0, 0) == UINT32_MAX && s.pages == 65536);
    CHECK(run(&s, "read", 0xfffffff8, 0, 0) == 0);
    run(&s, "write", 0xfffffff7, UINT64_MAX, 0);
    run(&s, "write", 0xfffffff8, 0, LX_BOUNDS);
    CHECK(run(&s, "read", 0xfffffff8, 0, 0) == UINT64_MAX);
    CHECK(run(&s, "byte", UINT32_MAX, 42, 0) == 42);
    CHECK(run(&s, "overflow", 0, 0, 0) == 42);
    run(&s, "overflow", 1, 0, LX_BOUNDS);
    CHECK(other.pages == 1);
    lx_destroy(&s);
    lx_destroy(&other);
    puts("state, control flow, multi-results, traps, import callbacks and instance isolation passed");
}
