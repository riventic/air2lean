/* X01: libc functions that call the program back. translate-c declares the comparator as
 * `?*const fn (?*const anyopaque, ?*const anyopaque) callconv(.c) c_int`, and Zig's libc calls it
 * through `*const fn (*const anyopaque, *const anyopaque) callconv(.c) c_int`: the C-ABI
 * conversion covers the pointer and each call through it (docs/c-frontend.md §libc boundary).
 * The comparators do not subtract two comparisons (gate G8, docs/c-frontend.md §Gaps). */
#define _GNU_SOURCE
#include <stdlib.h>

static int up(const void *a, const void *b) {
    int x = *(const int *)a, y = *(const int *)b;
    return x < y ? -1 : x > y;
}

static int down(const void *a, const void *b) { return up(b, a); }

/* The items as base-10 digits, first item first. */
static long digits(const int *v, size_t n) {
    long r = 0;
    for (size_t i = 0; i < n; i++) r = r * 10 + v[i];
    return r;
}

/* qsort of the first n items, by one of two comparators of one type. */
long sort_case(int k, unsigned n) {
    int v[6] = {3, 1, 2, 3, 1, 2};
    if (n > 6) return -1;
    qsort(v, n, sizeof v[0], k == 0 ? up : k == 1 ? down : 0);  /* k > 1: illegal, null */
    return digits(v, 6);
}

/* A comparator with a third argument (qsort_r): the comparisons are counted through it. */
static int counted(const void *a, const void *b, void *count) {
    ++*(int *)count;
    return up(a, b);
}

long count_case(unsigned n) {
    int v[4] = {4, 4, 4, 4}, count = 0;
    if (n > 4) return -1;
    qsort_r(v, n, sizeof v[0], counted, &count);
    return count;
}

/* bsearch: the index of key, or -1. */
long find_case(int key, unsigned n) {
    int v[5] = {1, 3, 5, 7, 9};
    const int *p;
    if (n > 5) return -2;
    p = bsearch(&key, v, n, sizeof v[0], up);
    return p ? (long)(p - v) : -1;
}
