/* Pointer arithmetic with signed counts: an index before the pointer, a moving pointer, a pointer
 * difference and a comparison (X01). `swap_prev` is specified and proved in CPtrArith/Proofs.lean. */

/* Exchange *p with the item before it. */
void swap_prev(unsigned *p) {
    unsigned t = p[-1];
    p[-1] = p[0];
    p[0] = t;
}

/* The item d after (before, if negative) p. */
unsigned item_at(const unsigned *p, long d) {
    return p[d];
}

/* The items from p to q. */
long span(const unsigned *p, const unsigned *q) {
    return q - p;
}

/* Insertion sort of n items: the pointer moves down with swap_prev. */
static void sort(unsigned *v, int n) {
    for (int i = 1; i < n; i++)
        for (unsigned *p = v + i; p > v && p[-1] > *p; p--) swap_prev(p);
}

unsigned entry(unsigned a, unsigned b) {
    unsigned v[6];
    for (int i = 0; i < 6; i++) v[i] = (a * (unsigned)(i + 1) + b) % 101u;
    sort(v, 6);
    unsigned *end = v + 6;
    unsigned r = (unsigned)span(end, v) * 7u + (unsigned)span(v, end);
    for (long d = -6; d < 0; d++) r = r * 103u + item_at(end, d);
    return r;
}
