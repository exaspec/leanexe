#ifndef LEANEXE_X86_NATIVE_H
#define LEANEXE_X86_NATIVE_H

#include <stddef.h>
#include <stdint.h>

/* A module object contains code and a read-only descriptor. Each instance
   has separate globals, linear memory, stack budget and host bindings. */
typedef struct lx_instance lx_instance;
typedef int (*lx_entry)(lx_instance *, uint64_t *);
typedef int (*lx_import)(lx_instance *, uint64_t *, uint64_t);
typedef struct { const uint8_t *data; size_t len; } lx_name;
typedef struct { lx_name module, name; } lx_import_name;
enum { LX_FUNCTION, LX_TABLE, LX_MEMORY, LX_GLOBAL };
typedef struct {
    lx_name name;
    size_t index;
    unsigned kind, type, writable;
} lx_export;
typedef struct {
    lx_entry entry;
    size_t params, results;
    const uint8_t *types;
} lx_function;

struct lx_instance {
    uint8_t *mem;
    uint64_t pages, cap;
    uint64_t *globals;
    uint64_t stack_left;
    lx_import dispatch; /* fixed ABI slot used by generated import stubs */
    void *user;
    size_t nimports, nfunctions, nexports;
    lx_import_name *imports;
    lx_function *functions;
    lx_export *exports;
    lx_import host;
};

enum {
    LX_OK = 0, LX_UNREACHABLE = 1, LX_BOUNDS = 2, LX_DIV_ZERO = 3,
    LX_STACK = 4, LX_IMPORT = 5, LX_ARGUMENT = 6, LX_RESOURCE = 7
};

int lx_init(lx_instance *s, lx_import host, void *user);
void lx_destroy(lx_instance *s);
int lx_equal(lx_name name, const char *text);
const lx_export *lx_lookup(const lx_instance *s, lx_name name);
int lx_get_global(const lx_instance *s, const char *name, uint64_t *out);
int lx_set_global(lx_instance *s, const char *name, uint64_t value);
const lx_function *lx_find(const lx_instance *s, const char *name);
/* Use a buffer of max(params, results) words in source order. Floats
   use their raw IEEE bits. Results overwrite the arguments on success. */
int lx_call(lx_instance *s, const lx_function *f, uint64_t *values, size_t space);

#endif
