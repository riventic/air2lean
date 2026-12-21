/* Prints the cases of opt_error_native.zig, one line `name: value` (hex) each, on stderr like
   native.zig. */
#include <stdio.h>

unsigned caseCode(void);
unsigned caseSameOptAndErr(void);
unsigned caseUnionRoundTrip(void);

int main(void) {
    fprintf(stderr, "optErrorCode: 0x%x\n", caseCode());
    fprintf(stderr, "sameOptAndErr: 0x%x\n", caseSameOptAndErr());
    fprintf(stderr, "unionRoundTrip: 0x%x\n", caseUnionRoundTrip());
    return 0;
}
