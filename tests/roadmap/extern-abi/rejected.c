/* X01: extern calls whose values the C-ABI conversion does not cover (test_cli.py). */
#include <string.h>
#include <wchar.h>

/* wcschr: `[*:0]const wchar_t`, a sentinel of a 4-byte item, which the export does not record
 * as a value (`sentinel_byte` is for 8-bit items). */
int has_wide(const wchar_t *s, wchar_t c) { return wcschr(s, c) != 0; }

/* strcmp through a function pointer: the call passes the values unconverted. */
int via_pointer(const char *a, const char *b) {
    int (*f)(const char *, const char *) = strcmp;
    return f(a, b);
}
