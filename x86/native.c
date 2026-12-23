#define _GNU_SOURCE
#include "native.h"
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <xmmintrin.h>

extern const uint8_t lx_code[], lx_info[];

_Static_assert(offsetof(lx_instance, mem) == 0 && offsetof(lx_instance, pages) == 8 &&
               offsetof(lx_instance, cap) == 16 && offsetof(lx_instance, globals) == 24 &&
               offsetof(lx_instance, stack_left) == 32 && offsetof(lx_instance, dispatch) == 40,
               "instance layout disagrees with the x86 emitter");

static uint64_t word(const uint8_t **p) {
    uint64_t n;
    memcpy(&n, *p, sizeof n);
    *p += sizeof n;
    return n;
}

static lx_name blob(const uint8_t **p) {
    size_t n = word(p);
    lx_name result = {*p, n};
    *p += (n + 7) & ~(size_t)7;
    return result;
}

void lx_destroy(lx_instance *s) {
    if (s->mem) munmap(s->mem, s->cap * 65536);
    free(s->globals);
    free(s->functions);
    free(s->imports);
    free(s->exports);
    *s = (lx_instance){0};
}

/* An import can change rounding, exception masks or subnormal handling.
   Restore the guest state before returning to any generated instructions.
   Keep the snapshot local so reentrant calls have their own copy. */
static int dispatch_import(lx_instance *s, uint64_t *values, uint64_t index) {
    if (!s->host) return LX_IMPORT;
    unsigned guest = _mm_getcsr();
    int status = s->host(s, values, index);
    _mm_setcsr(guest);
    return status;
}

/* lx_info is produced alongside the executable instructions by Object.lean.
   Reserve zero pages lazily so memory.grow never moves the base pointer. */
int lx_init(lx_instance *s, lx_import host, void *user) {
    const uint8_t *p = lx_info;
    *s = (lx_instance){.dispatch = dispatch_import, .host = host, .user = user,
                       .stack_left = 1024 * 1024};
    uint64_t version = word(&p);
    if (version != 1 && version != 2) return LX_ARGUMENT;
    s->pages = word(&p);
    s->cap = word(&p);
    size_t ng = word(&p), segments = word(&p);
    s->nimports = word(&p);
    s->nfunctions = word(&p);
    s->nexports = word(&p);
    if (s->pages > s->cap || s->cap > 65536) return LX_ARGUMENT;
    if (s->cap) {
        void *mem = mmap(NULL, s->cap * 65536, PROT_READ | PROT_WRITE,
                         MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        if (mem == MAP_FAILED) return LX_RESOURCE;
        s->mem = mem;
    }
    s->globals = calloc(ng, sizeof *s->globals);
    s->functions = calloc(s->nfunctions, sizeof *s->functions);
    s->imports = calloc(s->nimports, sizeof *s->imports);
    s->exports = calloc(s->nexports, sizeof *s->exports);
    if ((ng && !s->globals) || (s->nfunctions && !s->functions) ||
        (s->nimports && !s->imports) || (s->nexports && !s->exports)) {
        lx_destroy(s);
        return LX_RESOURCE;
    }
    for (size_t i = 0; i < ng; i++) s->globals[i] = word(&p);
    for (size_t i = 0; i < segments; i++) {
        size_t off = word(&p);
        lx_name data = blob(&p);
        if (off > s->pages * 65536 || data.len > s->pages * 65536 - off) {
            lx_destroy(s);
            return LX_BOUNDS;
        }
        if (data.len) memcpy(s->mem + off, data.data, data.len);
    }
    for (size_t i = 0; i < s->nfunctions; i++) {
        lx_function *fn = s->functions + i;
        fn->entry = (lx_entry)(lx_code + word(&p));
        fn->params = word(&p);
        fn->results = word(&p);
        fn->types = p;
        p += (fn->params + fn->results + 7) & ~(size_t)7;
    }
    for (size_t i = 0; i < s->nimports; i++) {
        s->imports[i].module = blob(&p);
        s->imports[i].name = blob(&p);
    }
    for (size_t i = 0; i < s->nexports; i++) {
        s->exports[i].index = word(&p);
        if (version == 2) {
            s->exports[i].kind = word(&p);
            s->exports[i].type = word(&p);
            s->exports[i].writable = word(&p);
        }
        s->exports[i].name = blob(&p);
    }
    return LX_OK;
}

int lx_equal(lx_name name, const char *text) {
    return name.len == strlen(text) && !memcmp(name.data, text, name.len);
}

const lx_export *lx_lookup(const lx_instance *s, lx_name name) {
    for (size_t i = 0; i < s->nexports; i++) {
        lx_name key = s->exports[i].name;
        if (key.len == name.len && (!key.len || !memcmp(key.data, name.data, key.len)))
            return &s->exports[i];
    }
    return NULL;
}

static const lx_export *named(const lx_instance *s, const char *name) {
    return lx_lookup(s, (lx_name){(const uint8_t *)name, strlen(name)});
}

const lx_function *lx_find(const lx_instance *s, const char *name) {
    const lx_export *e = named(s, name);
    return e && e->kind == LX_FUNCTION ? &s->functions[e->index] : NULL;
}

int lx_get_global(const lx_instance *s, const char *name, uint64_t *out) {
    const lx_export *e = named(s, name);
    if (!e || e->kind != LX_GLOBAL || !out) return LX_ARGUMENT;
    *out = s->globals[e->index];
    return LX_OK;
}

int lx_set_global(lx_instance *s, const char *name, uint64_t value) {
    const lx_export *e = named(s, name);
    if (!e || e->kind != LX_GLOBAL || !e->writable) return LX_ARGUMENT;
    if (e->type == 0x7f || e->type == 0x7d) value &= UINT32_MAX;
    s->globals[e->index] = value;
    return LX_OK;
}

int lx_call(lx_instance *s, const lx_function *f, uint64_t *values, size_t space) {
    if (!f || space < f->params || space < f->results ||
        (!values && (f->params || f->results))) return LX_ARGUMENT;
    for (size_t i = 0; i < f->params; i++)
        if (f->types[i] == 0x7f || f->types[i] == 0x7d) values[i] &= UINT32_MAX;
    unsigned saved = _mm_getcsr();
    _mm_setcsr(0x1f80);
    int status = f->entry(s, values);
    _mm_setcsr(saved);
    if (!status) {
        /* An exported import can return directly from the host callback. */
        for (size_t i = 0; i < f->results; ++i) {
            unsigned type = f->types[f->params + i];
            if (type == 0x7f || type == 0x7d) values[i] &= UINT32_MAX;
        }
    }
    return status;
}
