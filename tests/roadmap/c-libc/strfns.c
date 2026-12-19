/* libc <string.h> without memcpy: strlen, memcmp, memset, strcmp, strchr. Straight-line. */
#include <string.h>

unsigned entry(unsigned a, unsigned b) {
    char buf[16];
    memset(buf, 'a' + (int)(b % 26u), sizeof buf);
    buf[a % 16u] = 0;
    unsigned r = (unsigned)strlen(buf);
    const char *src = "hello world";
    r += (unsigned)strlen(src) * 100u;
    r += (unsigned)(strcmp(buf, src) < 0) * 10000u;
    r += (unsigned)(memcmp(src, buf, a % 4u) == 0) * 100000u;
    const char *o = strchr(src, 'w');
    r += o ? (unsigned)(o - src) * 1000000u : 7u;
    return r;
}
