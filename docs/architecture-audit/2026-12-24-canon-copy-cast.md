# Canon forwarded a copy read through a stricter cast

Class: SOUNDNESS of a trusted Canon rewrite (V02), found while proving the relation of
`forwardReadOnlyCopies`. Status: fixed (the rewrite fires less). Severity: latent; no tracked AIR
file reaches it (see "Reach").

## Finding

`Raw.forwardReadOnlyCopies` drops `a = alloc; store(a, x); b = bitcast(a)` and gives each `load(b)`
the value `x`. It asked that `b` is a const, non-`volatile` pointer with the pointee of `a`. It did not
ask for the alignment of `b`, nor whether `b` is a bit-pointer.

```
%0 = arg                       // x: u8
%1 = alloc                     // *u8
%2 = store(%1, %0)
%3 = bitcast(%1)               // *align(2) const u8
%4 = load(%3)
ret(%4)
```

* Stricter alignment. With `%1` at an odd address the function is `.illegal` at `%3`
  (`Zig.checkAlign`). The rewrite's output returns `x`, so the illegal behaviour was gone.
  Kernel-checked for every program and oracle in
  [`CanonCopyCast.lean`](../../tests/roadmap/air-semantics/CanonCopyCast.lean) (`cast_before`,
  `cast_after`, `cast_not_refined`: no refinement in `⊑`).
* Bit-pointer. With `%3` a pointer to some bits of a host integer, the `load` reads those bits, not
  `x`. `Sem` leaves such a cast stuck, so there is no theorem in either direction, and nothing else
  guarded the rewrite.

## Reach

The rewrite before and after the fix, each on its own input in the pipeline, over every tracked JSON
file read as the translator reads it (one directory is one program). Of 14,292 functions that parse,
699 are rejected by an earlier pass. The rewrite fires on 4,448 of the rest with either rule, and its
output is the same on **every one: 0 functions stop firing, and no golden changes**. This is a count of
the corpus, not a proof that no Zig source gives such a cast.

## Fix

The `alloc` and each cast must be plain pointer types, by the rule of `Func.plainPtr` (single or many
item, no `volatile`, no `allowzero`, no bit-pointer), and the cast's alignment at most the `alloc`'s.
Every other cast, and a type without a recorded layout, keeps the `alloc`. `CanonRewrites.lean` has a
row for each condition and `mutations.py` a mutant that removes it (`copy-stricter-align-forwarded`,
`copy-bit-pointer-forwarded`, `copy-allowzero-forwarded`, `copy-c-pointer-forwarded`,
`copy-volatile-forwarded`).
