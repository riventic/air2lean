# Lean 4.34 `omega`: time doubles with each equality without a coefficient `±1`, and the elimination checks no heartbeat limit

> **DRAFT. Not filed upstream.** Filing requires the maintainer's decision. A row for issue #131's
> table is at the end. Found on 2026-12-28 while the invariant generator did not end on one question.
> Workaround: ledger `omega-hard-equality-lookup` (`ZigLean/Sep/Fsym/Omega.lean`).

## Summary

Two faults of the `omega` tactic in Lean 4.34.0, both in `Lean/Elab/Tactic/Omega/Core.lean`:

1. An equality without a coefficient `±1` is solved by a new variable. The cost of that doubles with
   each such equality of the problem.
2. The elimination of a variable (Fourier-Motzkin) does not check the heartbeat limit, so a problem
   whose products multiply uses memory without bound whatever `maxHeartbeats` says.

## Cause

1. `Problem.dealWithHardEquality` makes the atom `bmod_div_term m c (← atomsCoeffs)`, which contains the
   list of all atoms so far, and calls `lookup` on it. `lookup` canonicalizes it (`Meta.canon`). In
   `Canonicalizer.mkKey` (`Lean/Meta/Canonicalizer.lean`) the branch for an application ends in
   `return k`, which leaves the function before `cache.insert`. So no application is cached, and the
   atom, which is a small graph, is hashed as a tree. The atom after `n` others of its kind contains each
   of them, so the tree has more than `2 ^ n` nodes.
2. `Problem.solveEqualities` and the elimination contain no `checkSystem`.

## Reproducer 1

`n` equalities `3 * a + 5 * b = 7 * c` over names of their own, and a contradiction. For `n = 4`:

```lean
example (a0 b0 c0 a1 b1 c1 a2 b2 c2 a3 b3 c3 : Nat)
    (h0 : 3 * a0 + 5 * b0 = 7 * c0) (h1 : 3 * a1 + 5 * b1 = 7 * c1)
    (h2 : 3 * a2 + 5 * b2 = 7 * c2) (h3 : 3 * a3 + 5 * b3 = 7 * c3)
    (h : 2 * a0 = 2 * a1 + 1) : False := by omega
```

CPU time of `lean` on the file (x86_64-linux, default `maxHeartbeats`):

| `n` | 14 | 16 | 18 | 19 | 20 to 24 |
| --- | --- | --- | --- | --- | --- |
| seconds | 0.34 | 0.65 | 2.1 | 4.3 | timeout at 200000 heartbeats after 7 to 9 s |

## Reproducer 2

84 inequalities over nine integers. With `maxHeartbeats 5000` the process passed 9 GB of memory without
the timeout (stopped there by our memory guard).

```lean
set_option maxHeartbeats 5000 in
example (x0 x1 x2 x3 x4 x5 x6 x7 x8 : Int)
    (h0 : 5 * x0 ≤ 2 * x2 + 3 * x1 + 7)
    (h1 : 3 * x3 + 3 * x1 ≤ 6 * x0 + 5)
    (h2 : 6 * x0 ≤ 4 * x3 + 4 * x2 + 7)
    (h3 : 4 * x3 + 5 * x2 ≤ 3 * x1 + 5)
    (h4 : 3 * x0 ≤ 4 * x4 + 3 * x1 + 7)
    (h5 : 2 * x4 + 4 * x2 ≤ 3 * x0 + 5)
    (h6 : 4 * x1 ≤ 2 * x4 + 5 * x2 + 7)
    (h7 : 3 * x0 ≤ 3 * x4 + 5 * x3 + 7)
    (h8 : 3 * x4 + 6 * x3 ≤ 4 * x1 + 5)
    (h9 : 5 * x2 ≤ 3 * x4 + 2 * x3 + 7)
    (h10 : 2 * x5 + 3 * x1 ≤ 4 * x0 + 5)
    (h11 : 4 * x0 ≤ 3 * x5 + 4 * x2 + 7)
    (h12 : 3 * x5 + 5 * x2 ≤ 5 * x1 + 5)
    (h13 : 4 * x5 + 5 * x3 ≤ 4 * x0 + 5)
    (h14 : 5 * x1 ≤ 4 * x5 + 6 * x3 + 7)
    (h15 : 4 * x5 + 2 * x3 ≤ 6 * x2 + 5)
    (h16 : 4 * x0 ≤ 2 * x5 + 6 * x4 + 7)
    (h17 : 2 * x5 + 2 * x4 ≤ 5 * x1 + 5)
    (h18 : 6 * x2 ≤ 2 * x5 + 3 * x4 + 7)
    (h19 : 2 * x5 + 4 * x4 ≤ 3 * x3 + 5)
    (h20 : 5 * x0 ≤ 3 * x6 + 3 * x1 + 7)
    (h21 : 4 * x6 + 4 * x2 ≤ 5 * x0 + 5)
    (h22 : 6 * x1 ≤ 4 * x6 + 5 * x2 + 7)
    (h23 : 5 * x0 ≤ 2 * x6 + 5 * x3 + 7)
    (h24 : 2 * x6 + 6 * x3 ≤ 6 * x1 + 5)
    (h25 : 3 * x2 ≤ 2 * x6 + 2 * x3 + 7)
    (h26 : 3 * x6 + 6 * x4 ≤ 5 * x0 + 5)
    (h27 : 6 * x1 ≤ 3 * x6 + 2 * x4 + 7)
    (h28 : 3 * x6 + 3 * x4 ≤ 3 * x2 + 5)
    (h29 : 4 * x3 ≤ 3 * x6 + 4 * x4 + 7)
    (h30 : 5 * x0 ≤ 4 * x6 + 2 * x5 + 7)
    (h31 : 4 * x6 + 3 * x5 ≤ 6 * x1 + 5)
    (h32 : 3 * x2 ≤ 4 * x6 + 4 * x5 + 7)
    (h33 : 4 * x6 + 5 * x5 ≤ 4 * x3 + 5)
    (h34 : 5 * x4 ≤ 4 * x6 + 6 * x5 + 7)
    (h35 : 4 * x7 + 3 * x1 ≤ 6 * x0 + 5)
    (h36 : 6 * x0 ≤ 2 * x7 + 4 * x2 + 7)
    (h37 : 2 * x7 + 5 * x2 ≤ 3 * x1 + 5)
    (h38 : 3 * x7 + 5 * x3 ≤ 6 * x0 + 5)
    (h39 : 3 * x1 ≤ 3 * x7 + 6 * x3 + 7)
    (h40 : 3 * x7 + 2 * x3 ≤ 4 * x2 + 5)
    (h41 : 6 * x0 ≤ 4 * x7 + 6 * x4 + 7)
    (h42 : 4 * x7 + 2 * x4 ≤ 3 * x1 + 5)
    (h43 : 4 * x2 ≤ 4 * x7 + 3 * x4 + 7)
    (h44 : 4 * x7 + 4 * x4 ≤ 5 * x3 + 5)
    (h45 : 2 * x7 + 2 * x5 ≤ 6 * x0 + 5)
    (h46 : 3 * x1 ≤ 2 * x7 + 3 * x5 + 7)
    (h47 : 2 * x7 + 4 * x5 ≤ 4 * x2 + 5)
    (h48 : 5 * x3 ≤ 2 * x7 + 5 * x5 + 7)
    (h49 : 2 * x7 + 6 * x5 ≤ 6 * x4 + 5)
    (h50 : 6 * x0 ≤ 3 * x7 + 3 * x6 + 7)
    (h51 : 3 * x7 + 4 * x6 ≤ 3 * x1 + 5)
    (h52 : 4 * x2 ≤ 3 * x7 + 5 * x6 + 7)
    (h53 : 3 * x7 + 6 * x6 ≤ 5 * x3 + 5)
    (h54 : 6 * x4 ≤ 3 * x7 + 2 * x6 + 7)
    (h55 : 3 * x7 + 3 * x6 ≤ 3 * x5 + 5)
    (h56 : 3 * x0 ≤ 2 * x8 + 3 * x1 + 7)
    (h57 : 3 * x8 + 4 * x2 ≤ 3 * x0 + 5)
    (h58 : 4 * x1 ≤ 3 * x8 + 5 * x2 + 7)
    (h59 : 3 * x0 ≤ 4 * x8 + 5 * x3 + 7)
    (h60 : 4 * x8 + 6 * x3 ≤ 4 * x1 + 5)
    (h61 : 5 * x2 ≤ 4 * x8 + 2 * x3 + 7)
    (h62 : 2 * x8 + 6 * x4 ≤ 3 * x0 + 5)
    (h63 : 4 * x1 ≤ 2 * x8 + 2 * x4 + 7)
    (h64 : 2 * x8 + 3 * x4 ≤ 5 * x2 + 5)
    (h65 : 6 * x3 ≤ 2 * x8 + 4 * x4 + 7)
    (h66 : 3 * x0 ≤ 3 * x8 + 2 * x5 + 7)
    (h67 : 3 * x8 + 3 * x5 ≤ 4 * x1 + 5)
    (h68 : 5 * x2 ≤ 3 * x8 + 4 * x5 + 7)
    (h69 : 3 * x8 + 5 * x5 ≤ 6 * x3 + 5)
    (h70 : 3 * x4 ≤ 3 * x8 + 6 * x5 + 7)
    (h71 : 4 * x8 + 3 * x6 ≤ 3 * x0 + 5)
    (h72 : 4 * x1 ≤ 4 * x8 + 4 * x6 + 7)
    (h73 : 4 * x8 + 5 * x6 ≤ 5 * x2 + 5)
    (h74 : 6 * x3 ≤ 4 * x8 + 6 * x6 + 7)
    (h75 : 4 * x8 + 2 * x6 ≤ 3 * x4 + 5)
    (h76 : 4 * x5 ≤ 4 * x8 + 3 * x6 + 7)
    (h77 : 3 * x0 ≤ 2 * x8 + 4 * x7 + 7)
    (h78 : 2 * x8 + 5 * x7 ≤ 4 * x1 + 5)
    (h79 : 5 * x2 ≤ 2 * x8 + 6 * x7 + 7)
    (h80 : 2 * x8 + 2 * x7 ≤ 6 * x3 + 5)
    (h81 : 3 * x4 ≤ 2 * x8 + 3 * x7 + 7)
    (h82 : 2 * x8 + 4 * x7 ≤ 4 * x5 + 5)
    (h83 : 5 * x6 ≤ 2 * x8 + 5 * x7 + 7) : False := by omega
```

## Suggested fix

- Cache the key of an application in `mkKey` (`pure k` in place of `return k`), or number the new atom of
  `dealWithHardEquality` without the lookup: it is new by construction, and the code already throws an
  error when it is not.
- Call `checkSystem "omega"` for each equality in `solveEqualities` and for each lower bound in the
  elimination.

## Our workaround

`boundedOmega` repeats the driver of `omega` with the second form of the first fix and with the second fix.
The regressions `hard_equalities` and `elimination_ends` (`tests/roadmap/sep-auto/SepAuto/Arith.lean`) fail
with Lean's own `omega` in its place. The ledger row says when the file is deleted.

## Row for issue #131

| 26 | Lean 4.34 `omega`: time doubles with each equality without a coefficient `±1` (`Canonicalizer.mkKey` caches no application); the elimination checks no heartbeat limit — draft `docs/upstream/lean-omega-hard-equality.md` | **yes** (Lean, not Zig) |
