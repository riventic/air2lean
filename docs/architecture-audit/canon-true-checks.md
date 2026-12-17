# Canon's `dropTrueChecks` against `Sem`: three boundaries

Class: SOUNDNESS of the certificate chain (V02), found while proving the preservation theorem of
the Canon rewrite that drops a safety check whose condition is always true
(`Air2Lean/SemCheck.lean`). Status: finding 1 is a limit of the statement, proved up to `⊑`;
finding 2 is fixed for an `x` that compares unsigned at the `add`'s type (an equality after the
`add`, `DupCheck.execBody_addHead`, bound) and open for a signed `x` (no relation of `Sem` covers
the drop, and the binding rejects it); finding 3 is fixed fail-closed in the rewrite (a pointer duplicate is
dropped only where both comparisons read one memory), and a duplicate with only still
instructions between, or with an operand that is no pointer past any instruction, is proved an
equality (`DupCheck.execFunc_dup`, `DupCheck.execFunc_dupTyped`). Severity: latent (see
"Reachability").

All three are kernel-checked in `tests/roadmap/air-semantics/CanonCheck.lean`, for every program,
on one memory. They are statements about the formal AIR semantics `Sem` (`Air2Lean/Sem.lean`).
None is a native miscompilation: the translator's output for the canonical function is what the
compiler's code does.

The rewrite drops a safety check and its comparison in three cases: `0 <= x` with a constant of
an unsigned type, `x <= x + y` after an `add` of an unsigned type, and a comparison with the tag
and operands of an earlier check in the same body.

## 1. `0 <= x`: no equality (the function before is stuck)

```
%4 = cmp_lte(@u8(0), %0)
%5 = block { cond_br(%4) { br(%5) } else { unreach } }
ret(%0)
```

The rewrite reads the type of the constant, not of `%0`. With `%0` a `bool`, the function before
is stuck at `%4` (`Sem`'s comparison takes an integer of the first operand's width) and the
function after returns (`CanonCheck.zero_before`, `zero_after`, `zero_not_eq`).

State: proved up to `⊑`. `TrueCheck.execFunc_zeroLe` says, for every function, every set of
instructions whose drop keeps the register classification of the function's `alloc`s, every
argument list, memory and oracle, that the function after has every behaviour of the function
before (`CanonCheck.zero_le` is the instance). The comparison is stuck or `true`
(`TrueCheck.evalMem_zeroLe`), and a check of a true condition goes
(`TrueCheck.execBody_dropCheck`, the step that all three cases share).

## 2. `x <= x + y`: none of the three relations

```
%2 = add(%0, %1)                      // u8
%4 = cmp_lte(%0, %2)
%5 = block { cond_br(%4) { br(%5) } else { unreach } }
ret(%2)
```

The rewrite reads the type of the `add`. `Sem`'s `add` takes the integers of its operands at the
width of its type, whatever their signedness, and `Sem`'s comparison took its signedness from
the value of its first operand (since 2026-12-17, PR #1173, from its static type, `Sem.cmpTy?`:
the counterexample stands, `x : i8` compares signed by its type). With `%0 = 127` and `%1 = 1` of the type `i8`: the sum at `u8` is
128, the signed comparison `127 <= -128` is false, the function before fails the check and the
function after returns (`CanonCheck.add_before`, `add_after`, `add_not_ub`). The function before
is neither stuck nor `.illegal`, so not even `≼` holds.

Options:

* `Sem` gets a value typing: every bound value is a value of its instruction's type, kept by
  every instruction (for an `arg` it is `argsOk`). With it `%0` is unsigned where the `add` is,
  the comparison is unsigned, and the drop is an equality after the `add`. This is a theorem
  about `Sem`, not a change of the rewrite; `Sem.lean` belongs to lane v01-values.
* The rewrite also asks that `x` is bound by an instruction of the `add`'s type. This does not
  help alone: without the value typing, the type of the binding instruction says nothing about
  the value.

State: fixed for an unsigned `x` without either option (decision 2026-12-17, candidate B, PR
#1173: the comparison takes its signedness and width from `x`'s static type, which the
environment records). Where every binding has its static type (`Drop.EnvT`, carried by
`Walk.execFunc_walk_inv`), `x <= x + y` after an `add` that returned at an unsigned type, with
`x`'s static type comparing unsigned at the same width (`DupCheck.addLe`), is `true` on every
memory (`DupCheck.evalMem_addLe`), so the drop is an equality (`DupCheck.execBody_addHead`, in
`execFunc_dupTyped`), bound by `CanonCertificate.dupBound` (0.15.2 `slices.copyWithin` leaves
its `trusted-Canon` line). The counterexample's function (`x : i8`) is still dropped by the
rewrite, which reads only the `add`'s type, and the binding rejects it (a control in
`CanonCheck.lean`), so it stays trusted.

## 3. A duplicate pointer comparison after a call: not `≼` for every oracle

```
%4 = cmp_lt(%0, %1)                   // two pointers
%5 = block { cond_br(%4) { br(%5) } else { unreach } }
%2 = call g()
%10 = cmp_lt(%0, %1)
%11 = block { cond_br(%10) { br(%11) } else { unreach } }
ret(%0)
```

`Raw.dropTrueChecks` keeps the comparisons of the checks of a body (`known`) to the end of that
body, whatever comes between. A comparison of two integers has the same value wherever it runs:
its operands are instruction IDs and constants. A comparison of two pointers compares their
addresses, which `Sem` reads from the memory at that point (`Zig.ptrAddr`), and an oracle is any
memory step. With the oracle `CanonCheck.swap`, whose call leaves the first block above the
second: `%4` is true, `%10` is false, the function before fails the second check and the
function after returns (`CanonCheck.dup_before`, `dup_after`, `dup_not_ub`).

Options:

* The rewrite drops a duplicate only where the theorem can hold for every oracle: the operands
  are integers, or only instructions that leave the memory alone lie between the two checks.
  This changes the rewrite, so it needs the comparison of every committed AIR directory's
  translation before and after (`scripts/gen-integrity.py check` alone is not enough: it also
  passes with `sinkPastChecks` disabled).
* The theorem restricts the oracle to steps that keep every block's address (what a Zig function
  does). This is a new contract on oracles, like `Oracle.CellFree`: a maintainer decision.

State: fixed by the first option. The second is not taken: it would be a new contract.

*The first attempt was wrong.* It dropped a comparison from the known ones at each instruction
that is not `Raw.sinkPassable`, but a comparison became known at its CHECK. In

```
%4 = cmp_lt(%0, %1)                   // two pointers
%2 = call g()
%5 = block { cond_br(%4) { br(%5) } else { unreach } }
%10 = cmp_lt(%0, %1)
%11 = block { cond_br(%10) { br(%11) } else { unreach } }
ret(%0)
```

nothing is known at the call, `%5` then makes `%4` known, and `%10` was dropped although `%4`
compared before the call and `%10` after it. With the oracle `swap`, the function before fails
`%11` and the function after returns (`CanonCheck.order_not_ub`, kernel-checked). It changed no
committed translation, so the comparison of the 519 translations did not find it.

*The rule now.* For each body the rewrite counts the instructions that are not `sinkPassable`
before each instruction, and a known comparison keeps the count at its COMPARISON. A later
comparison with the same tag and operands repeats it if the operands are integers, or if both
comparisons are in this body with the same count: no instruction that is not `sinkPassable` lies
between the two comparisons, wherever the checks are.

*Why two such pointer comparisons agree in `Sem`, for every oracle.* A pointer `cmp_*` reads one
component of the state: the memory, for the addresses of its operands' blocks (`Zig.ptrAddr`
reads `blocks[b].addr`; `ptrEqAddr`, `ptrLt` and `ptrLe` compare those). Its operands are
instruction IDs and constants, bound once in the environment, and a pointer value carries its
block and offset (its provenance) itself. The call oracle is not asked by a comparison: `Sem`
asks it only at a call. Each `sinkPassable` instruction leaves the memory unchanged where the run
goes on: a debug instruction has no effect; a safety check's `then` body only leaves the block,
and its `else` body ends the run; an operation of `Raw.sinkPassTags` decodes to `Sem.quiet`
(`CanonSink.lean` checks the list against the decoder), and `Sem.evalMem_still` says that every
quiet operation is stuck, an error, or a value with the memory unchanged. So the two comparisons
compare on one memory and have one value.

*Attempts to break it* (`CanonCheck.lean`, through the rewrite's actual output and `Sem`):
- dropped, and before and after agree for the oracle `swap` where the check holds and where it
  fails (`pass_holds`, `pass_fails`): a pointer duplicate with debug information, integer
  arithmetic (`add`, `sub_wrap`, `mul`, `div_trunc`), `bit_and`, `xor`, `min`, `not`,
  `bool_and`, `intcast`, `trunc`, another pointer comparison, `ptr_add`, `ptr_sub`,
  `ptr_elem_ptr`, a check of another condition and `dbg_var_val` between the comparisons. The
  optional, error-union and struct-field tags of `sinkPassTags` need types this file does not
  have; they are covered by the general argument above. An integer duplicate past a call:
  dropped, and before and after agree (`int_agree`);
- kept: a pointer duplicate past a call, a load, a store, an `alloc`, a pointer `bitcast`, an
  empty block, an inline block holding a call, or a `slice_len`, each between the two checks and
  between the first comparison and its check; a duplicate in a nested block or a loop body after
  the first in the enclosing body (the known comparisons are per body); in a loop, the second
  check of an iteration past a call after the first, and the first check of the next iteration
  after that call (one pass over the body never wraps around).

No committed translation changes: the translations of all 519 committed AIR directories are the
same before and after (`scripts/gen-integrity.py check` alone does not show this: it also
passes with `sinkPastChecks` disabled).

*A theorem for the duplicates with only still instructions between* (`Air2Lean/CanonDupCheck.lean`,
`DupCheck.execFunc_dup`, an equality, bound by `CanonCertificate.dupBound`). Between the two
comparisons it admits debug information, a safety check, and every operation that leaves the
frame and the memory alone (`DupCheck.stillOp`: `Sem.quiet`, `slice_len`, `slice_ptr`,
`array_elem_val`, `struct_field_val`, shifts, casts, float operations, ...), for integer and
pointer operands alike; the first comparison's check must come before the repetition. The walk
carries that the first comparison is bound to its value and that the comparison has that value on
the unchanged memory; the passed check makes it `true`. This binds the integer duplicates of
0.15.2's `s[a..b]` (a `slice_len` lies between), those of 0.15.2's `slices.sentinelArr` and the
pointer duplicates that the rewrite drops. For `sentinelArr` the free-variable test of
`Air2Lean/SemFree.lean` was too coarse: an item of a constant array after the dropped check
counted as naming every instruction (`Sem.clearOf`, the register classification's conservative
test). `SemFree` now tests `Sem.freeVal` (only an instruction reference names one; `Sem.operand`
evaluates every constant without the environment); `clearOf` and the register classification are
unchanged, and every theorem over `freeBody` keeps its statement.

*A duplicate with an integer constant, past any instruction* (same theorem, lane v02-dups4). A
comparison with an integer constant operand reads no memory in any environment
(`DupCheck.evalMem_cmp_lifted`): `Sem`'s pointer arm reads both operands with `ptrOperand`,
which is stuck on an integer constant (`Drop.ptrOperand_int`; this covers a packed struct
constant too), so that arm is stuck before it reads memory. Its value then holds on every memory, and the walk passes any
instruction that binds neither the comparison nor an operand (`Sem.execInst_congr`). This
binds `layout.writeTable` (`i < 3` twice, a store between) in every version and
`slices.sentinelArr` (`i <= 3` twice, a load between) at 0.16 and 0.17; a control whose
instruction between binds the operand or the comparison again stays unbound.

*A duplicate of two instructions' values that are no pointers, past any instruction*
(`DupCheck.execFunc_dupTyped`, PR1142, the theorem that `dupBound` binds first; where its type
table's check fails, `dupBound` falls back to `DupCheck.execFunc_dup`). The walk
carries an invariant of the environment (`Walk.execFunc_walk_inv`; `Walk.execFunc_walk` is its
instance for the trivial invariant): here `Drop.EnvT T`, each ID bound at its type in a table
`T`, which every binding keeps where every instruction of the function has its type in `T` (the
theorem's obligation, checked by `dupBound` on `CanonCertificate.typeTable`). `Sem.ptrOperand`
reads the type that the environment records, so an operand whose static type is no plain
pointer is no pointer operand (`DupCheck.ptrOperand_noPtr`), the comparison reads no memory, and
the walk passes any instruction that binds neither the comparison nor an operand. No `Sem` value
typing is needed: `Sem` binds every instruction at its own type (`env.set i.id i.ty v`).

Not covered, and still rejected by the binding: a duplicate whose operands are both pointers, or
constants other than integers (an enum tag, a float), past a call, a store or a load (a load
records its access in the memory, so even a load-only gap is no still step), a function that
binds an ID at two types (the type table's check fails), finding 2 with `x` signed, and an
`x <= x + y` whose comparison is in another body than its `add` or whose `x` is a constant
(`DupCheck.addTail` looks only in the `add`'s own list, at an instruction `x`). A pointer
duplicate past a call is not `≼` (`dup_not_ub`). Finding 2 needed a value typing of `Sem` (the
comparison took its sign from the value, and the walk's invariant is kept by a binding of any
value, so it can carry a typing of the recorded types but not of the values). Since 2026-12-17
(PR #1173, decision: candidate B of the V02 register) the comparison takes sign and width from
its first operand's static type (`Sem.cmpTy?`), so finding 2 needs only the recorded types
(`Drop.EnvT`) and the `add` that returned: `DupCheck.evalMem_addLe`, `execBody_addHead`, bound by
`dupBound` (PR #1180).

## Reachability

1: Sema types the operands of a comparison alike, so in AIR that the compiler emits `x` is an
integer of the constant's type and the comparison is `true`.

2: for the same reason `x`, `y` and the `add` have one unsigned type, the comparison is unsigned,
and it is true whenever the `add` did not overflow (an overflowing `add` is illegal behaviour
before the comparison runs).

3: no Zig function moves an allocated block, so the oracle of the counterexample is not one a
program's `run` produces; and 0.15.2 emits the duplicate for a slice's bounds (`a <= b` twice,
on integers), directly after the first check. The finding is that the rewrite's condition, the
same tag and operands anywhere later in the body, is weaker than what holds for every oracle.
