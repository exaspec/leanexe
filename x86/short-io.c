/* Test-only linker wrappers. Interrupt the first transfer and every fifth
   transfer after that. Complete short reads and writes on the real pipes. */
#include <errno.h>
#include <sys/uio.h>
#include <unistd.h>

static int interrupt(unsigned *calls) {
    if ((*calls)++ % 5) return 0;
    errno = EINTR;
    return 1;
}

ssize_t __wrap_readv(int fd, const struct iovec *v, int count) {
    static unsigned calls;
    if (interrupt(&calls)) return -1;
    while (count && !v->iov_len) { ++v; --count; }
    if (!count) return 0;
    return read(fd, v->iov_base, v->iov_len > 37 ? 37 : v->iov_len);
}

ssize_t __wrap_writev(int fd, const struct iovec *v, int count) {
    static unsigned calls;
    if (interrupt(&calls)) return -1;
    while (count && !v->iov_len) { ++v; --count; }
    if (!count) return 0;
    return write(fd, v->iov_base, v->iov_len > 3 ? 3 : v->iov_len);
}
