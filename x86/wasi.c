#define _GNU_SOURCE
#include "native.h"
#include <errno.h>
#include <fcntl.h>
#include <linux/openat2.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/random.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <sys/uio.h>
#include <time.h>
#include <unistd.h>

/* The Preview 1 calls used by the Linux command backend. All guest addresses
   are offsets. Only the three streams and explicitly granted files exist. */
enum { EXIT_GUEST = 256, LIMIT = 64, READ = 2, WRITE = 64, STAT = 1 << 21 };
typedef struct { int fd; unsigned rights; } handle;
typedef struct {
    char **args, **env;
    handle files[LIMIT];
    int exit_code;
} context;

static int wasi_errno(int e) {
    switch (e) {
    case EACCES: return 2;
    case EAGAIN: return 6;
    case EBADF: return 8;
    case EEXIST: return 20;
    case EFAULT: return 21;
    case EFBIG: return 22;
    case EINTR: return 27;
    case EINVAL: return 28;
    case EISDIR: return 31;
    case ELOOP: return 32;
    case EMFILE: return 33;
    case ENAMETOOLONG: return 37;
    case ENOENT: return 44;
    case ENOMEM: return 48;
    case ENOSPC: return 51;
    case ENOSYS: return 52;
    case ENOTDIR: return 54;
    case ENOTSUP: return 58;
    case EOVERFLOW: return 61;
    case EPERM: return 63;
    case EPIPE: return 64;
    case EROFS: return 69;
    case EXDEV: return 76;
    default: return 29;
    }
}

static int region(const lx_instance *s, uint64_t p, uint64_t len) {
    uint64_t size = s->pages * 65536;
    return p <= size && len <= size - p;
}

static void put32(lx_instance *s, size_t p, uint32_t x) { memcpy(s->mem+p, &x, 4); }
static void put64(lx_instance *s, size_t p, uint64_t x) { memcpy(s->mem+p, &x, 8); }

static int strings(lx_instance *s, uint64_t *v, char **list, int sizes) {
    size_t n = 0, bytes = 0, a = v[0], b = v[1];
    for (; list[n]; ++n) bytes += strlen(list[n])+1;
    if (bytes > UINT32_MAX || n > UINT32_MAX) return 61;
    if (!region(s, a, sizes ? 4 : 4*n) || !region(s, b, sizes ? 4 : bytes)) return 21;
    if (sizes) {
        put32(s, a, n);
        put32(s, b, bytes);
    } else {
        for (size_t i = 0; i < n; ++i) {
            size_t len = strlen(list[i])+1;
            put32(s, a+4*i, b);
            memcpy(s->mem+b, list[i], len);
            b += len;
        }
    }
    return 0;
}

static int transfer(lx_instance *s, uint64_t *v, int writing) {
    context *c = s->user;
    size_t fd = v[0], p = v[1], count = v[2];
    if (fd >= LIMIT || c->files[fd].fd < 0) return 8;
    if (!(c->files[fd].rights & (writing ? WRITE : READ))) return 8;
    if (!region(s, p, 8*count) || !region(s, v[3], 4)) return 21;
    if (count > 1024) return 28;
    struct iovec vec[1024];
    for (size_t i = 0; i < count; ++i) {
        uint32_t off, len;
        memcpy(&off, s->mem+p+8*i, 4);
        memcpy(&len, s->mem+p+8*i+4, 4);
        if (!region(s, off, len)) return 21;
        vec[i] = (struct iovec){s->mem+off, len};
    }
    int host = c->files[fd].fd;
    ssize_t n;
    do {
        n = writing ? writev(host, vec, count) : readv(host, vec, count);
    } while (n < 0 && errno == EINTR);
    if (n < 0) return wasi_errno(errno);
    put32(s, v[3], n);
    return 0;
}

static int fill(lx_instance *s, size_t p, size_t len) {
    if (!region(s, p, len)) return 21;
    while (len) {
        ssize_t r = getrandom(s->mem+p, len, 0);
        if (r < 0 && errno == EINTR) continue;
        if (r <= 0) return r ? wasi_errno(errno) : 29;
        p += r;
        len -= r;
    }
    return 0;
}

static int nanos(int64_t sec, uint64_t nsec, uint64_t *out) {
    if (sec < 0 || nsec >= 1000000000 || (uint64_t)sec > (UINT64_MAX - nsec) / 1000000000)
        return 61;
    *out = (uint64_t)sec * 1000000000 + nsec;
    return 0;
}

static int read_time(lx_instance *s, uint64_t id, size_t p) {
    if (!region(s, p, 8)) return 21;
    if (id >= 2) return id < 4 ? 8 : 28;
    struct timespec t;
    if (clock_gettime(id ? CLOCK_MONOTONIC : CLOCK_REALTIME, &t)) return wasi_errno(errno);
    uint64_t ns;
    if (nanos(t.tv_sec, t.tv_nsec, &ns)) return 61;
    put64(s, p, ns);
    return 0;
}

static int preopen(lx_instance *s, uint64_t *v, int name) {
    context *c = s->user;
    if (v[0] >= LIMIT || c->files[v[0]].fd < 0) return 8;
    if (v[0] != 3) return name ? 54 : 8;
    if (!region(s, v[1], name ? v[2] : 8)) return 21;
    if (!name) put64(s, v[1], 1ull << 32);
    else if (!v[2]) return 37;
    else s->mem[v[1]] = '.';
    return 0;
}

/* Preview 1 paths are UTF-8 even when the host locale is C. Limit the
   second byte to exclude overlong forms, surrogates and values above U+10FFFF. */
static int valid_utf8(const uint8_t *p, size_t len) {
    for (size_t i = 0; i < len;) {
        unsigned c = p[i++];
        if (c < 0x80) continue;
        if (c < 0xc2 || c > 0xf4) return 0;
        unsigned n = c < 0xe0 ? 1 : c < 0xf0 ? 2 : 3;
        if (n > len - i) return 0;
        if ((c == 0xe0 && p[i] < 0xa0) || (c == 0xed && p[i] >= 0xa0) ||
            (c == 0xf0 && p[i] < 0x90) || (c == 0xf4 && p[i] >= 0x90)) return 0;
        while (n--) if ((p[i++] & 0xc0) != 0x80) return 0;
    }
    return 1;
}

/* Use openat2 relative to the explicit directory grant. Never fall back
   to unrestricted open when the kernel cannot enforce the resolution. */
static int open_file(lx_instance *s, uint64_t *v) {
    context *c = s->user;
    size_t p = v[2], len = v[3], slot = 4;
    if (!region(s, p, len) || !region(s, v[8], 4)) return 21;
    if (len && !valid_utf8(s->mem+p, len)) return 25;
    if (v[0] != 3 || c->files[3].fd < 0) return 8;
    if (v[7] & 0x1a) return 58;
    if ((v[4] & 2) && (v[4] & 13)) return 28;
    if (!len) return 44;
    char path[4096];
    if (memchr(s->mem+p, 0, len)) return 28;
    if (len >= sizeof path) return 37;
    memcpy(path, s->mem+p, len);
    path[len] = 0;
    if (v[1] > 1 || v[4] > 15 || v[7] > 31) return 28;
    if ((v[5] & ~(uint64_t)(READ|WRITE|STAT)) || v[6]) return 76;
    if ((v[4] & 8) && !(v[5] & WRITE)) return 76;
    while (slot < LIMIT && c->files[slot].fd >= 0) ++slot;
    if (slot == LIMIT) return 33;
    unsigned flags = (v[5] & WRITE) ? ((v[5] & READ) ? O_RDWR : O_WRONLY) : O_RDONLY;
    if (v[4] & 1) flags |= O_CREAT;
    if (v[4] & 2) flags |= O_DIRECTORY;
    if (v[4] & 4) flags |= O_EXCL;
    if (v[4] & 8) flags |= O_TRUNC;
    if (v[7] & 1) flags |= O_APPEND;
    if (v[7] & 4) flags |= O_NONBLOCK;
    struct open_how how = {
        .flags = flags | O_CLOEXEC,
        .mode = flags & O_CREAT ? 0600 : 0,
        .resolve = RESOLVE_BENEATH | RESOLVE_NO_SYMLINKS | RESOLVE_NO_XDEV
    };
    int fd;
    for (int attempt = 0; ; ++attempt) {
        fd = syscall(SYS_openat2, c->files[3].fd, path, &how, sizeof how);
        if (fd >= 0 || errno != EAGAIN || attempt == 3) break;
    }
    if (fd < 0) return wasi_errno(errno);
    c->files[slot] = (handle){fd, v[5]};
    put32(s, v[8], slot);
    return 0;
}

static int filestat(lx_instance *s, size_t fd, size_t p) {
    context *c = s->user;
    if (fd >= LIMIT || c->files[fd].fd < 0) return 8;
    if (!(c->files[fd].rights & STAT)) return 76;
    if (!region(s, p, 64)) return 21;
    struct statx st;
    if (statx(c->files[fd].fd, "", AT_EMPTY_PATH, STATX_BASIC_STATS | STATX_BTIME, &st))
        return wasi_errno(errno);
    /* Match Verified.Shim.filestatBytes. Validate every timestamp before
       writing anything, including creation time when available. */
    uint64_t atime, mtime, birth = 0;
    if (nanos(st.stx_atime.tv_sec, st.stx_atime.tv_nsec, &atime) ||
        nanos(st.stx_mtime.tv_sec, st.stx_mtime.tv_nsec, &mtime) ||
        ((st.stx_mask & STATX_BTIME) && nanos(st.stx_btime.tv_sec, st.stx_btime.tv_nsec, &birth)))
        return 61;
    put64(s, p, 1);
    put64(s, p+8, st.stx_ino);
    put64(s, p+16, S_ISREG(st.stx_mode) ? 4 : S_ISDIR(st.stx_mode) ? 3 :
          S_ISCHR(st.stx_mode) ? 2 : S_ISBLK(st.stx_mode) ? 1 : S_ISLNK(st.stx_mode) ? 7 : 0);
    put64(s, p+24, st.stx_nlink);
    put64(s, p+32, st.stx_size);
    put64(s, p+40, atime);
    put64(s, p+48, mtime);
    put64(s, p+56, birth);
    return 0;
}

typedef enum {
    FD_READ, FD_WRITE, PROC_EXIT, ARGS_SIZES, ARGS_GET, ENV_SIZES, ENV_GET,
    CLOCK_TIME, RANDOM_GET, PRESTAT, DIR_NAME, PATH_OPEN, FD_CLOSE, FILE_STAT
} operation;

static const struct { const char *name, *args; operation op; } calls[] = {
    {"fd_read", "iiii", FD_READ}, {"fd_write", "iiii", FD_WRITE},
    {"proc_exit", "i", PROC_EXIT}, {"args_sizes_get", "ii", ARGS_SIZES},
    {"args_get", "ii", ARGS_GET}, {"environ_sizes_get", "ii", ENV_SIZES},
    {"environ_get", "ii", ENV_GET}, {"clock_time_get", "iIi", CLOCK_TIME},
    {"random_get", "ii", RANDOM_GET}, {"fd_prestat_get", "ii", PRESTAT},
    {"fd_prestat_dir_name", "iii", DIR_NAME}, {"path_open", "iiiiiIIii", PATH_OPEN},
    {"fd_close", "i", FD_CLOSE}, {"fd_filestat_get", "ii", FILE_STAT}
};

static int resolve(lx_instance *s, size_t i, operation *op) {
    if (i >= s->nimports) return LX_IMPORT;
    lx_import_name key = s->imports[i];
    if (!lx_equal(key.module, "wasi_snapshot_preview1")) return LX_IMPORT;
    const lx_function *fn = &s->functions[i];
    for (size_t j = 0; j < sizeof calls / sizeof *calls; j++) {
        if (!lx_equal(key.name, calls[j].name)) continue;
        *op = calls[j].op;
        if (fn->params != strlen(calls[j].args) || fn->results != (*op != PROC_EXIT))
            return LX_IMPORT;
        for (size_t k = 0; k < fn->params; ++k)
            if (fn->types[k] != (calls[j].args[k] == 'i' ? 0x7f : 0x7e)) return LX_IMPORT;
        if (fn->results && fn->types[fn->params] != 0x7f) return LX_IMPORT;
        return LX_OK;
    }
    return LX_IMPORT;
}

static int dispatch(lx_instance *s, uint64_t *v, uint64_t index) {
    context *c = s->user;
    operation op;
    if (resolve(s, index, &op)) return LX_IMPORT;
    int result;
    switch (op) {
    case PROC_EXIT:
        c->exit_code = v[0] < 126 ? (int)v[0] : 1;
        return EXIT_GUEST;
    case FD_READ: case FD_WRITE: result = transfer(s, v, op == FD_WRITE); break;
    case ARGS_GET: case ARGS_SIZES: result = strings(s, v, c->args, op == ARGS_SIZES); break;
    case ENV_GET: case ENV_SIZES: result = strings(s, v, c->env, op == ENV_SIZES); break;
    case CLOCK_TIME: result = read_time(s, v[0], v[2]); break;
    case RANDOM_GET: result = fill(s, v[0], v[1]); break;
    case PRESTAT: case DIR_NAME: result = preopen(s, v, op == DIR_NAME); break;
    case PATH_OPEN: result = open_file(s, v); break;
    case FILE_STAT: result = filestat(s, v[0], v[1]); break;
    case FD_CLOSE:
        if (v[0] < 3 || v[0] >= LIMIT || c->files[v[0]].fd < 0) result = 8;
        else {
            result = close(c->files[v[0]].fd) ? wasi_errno(errno) : 0;
            c->files[v[0]].fd = -1;
        }
        break;
    default: return LX_IMPORT;
    }
    v[0] = result;
    return LX_OK;
}

static int run(lx_instance *s) {
    operation op;
    for (size_t i = 0; i < s->nimports; ++i)
        if (resolve(s, i, &op)) return LX_IMPORT;
    const lx_function *start = lx_find(s, "_start");
    if (!start || start->params || start->results) return LX_ARGUMENT;
    return lx_call(s, start, NULL, 0);
}

int main(int argc, char **argv) {
    context c = {0};
    for (int i = 0; i < LIMIT; ++i) c.files[i].fd = -1;
    for (int i = 0; i < 3; ++i)
        if (fcntl(i, F_GETFD) >= 0) c.files[i] = (handle){i, STAT | (i ? WRITE : READ)};
    c.env = calloc(argc + 1, sizeof *c.env);
    if (!c.env) return 126;
    int envc = 0, k = 1;
    for (; k < argc; k++) {
        if (!strcmp(argv[k], "--")) { ++k; break; }
        if (!strcmp(argv[k], "--dir") && k+1 < argc && c.files[3].fd < 0) {
            int fd = open(argv[++k], O_DIRECTORY | O_RDONLY | O_CLOEXEC);
            if (fd < 0) { perror("preopen"); return 126; }
            c.files[3] = (handle){fd, STAT};
        } else if (!strcmp(argv[k], "--env") && k+1 < argc && strchr(argv[k+1], '=')) {
            c.env[envc++] = argv[++k];
        } else {
            fprintf(stderr, "usage: %s [--dir DIRECTORY] [--env KEY=VALUE]... [-- ARGS...]\n", argv[0]);
            return 126;
        }
    }
    if (!argc) c.args = argv;
    else {
        c.args = argv + k - 1;
        c.args[0] = argv[0];
    }
    signal(SIGPIPE, SIG_IGN);
    lx_instance s;
    int rc = lx_init(&s, dispatch, &c);
    if (!rc) rc = run(&s);
    lx_destroy(&s);
    free(c.env);
    for (int i = 3; i < LIMIT; ++i)
        if (c.files[i].fd >= 0) close(c.files[i].fd);
    if (rc == EXIT_GUEST) return c.exit_code;
    if (rc) fprintf(stderr, "x86 WASI command failed (status %d)\n", rc);
    return rc ? 126 : 0;
}
