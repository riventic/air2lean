# Canon's `dropTrueChecks` against `Sem`: three boundaries

Class: SOUNDNESS of the certificate chain (V02), found while proving the preservation theorem of
the Canon rewrite that drops a safety check whose condition is always true
(`Air2Lean/SemCheck.lean`). Status: finding 1 is a limit of the statement, proved up to `⊑`;
findings 2 and 3 are open (the rewrite makes drops that no relation of `Sem` covers today, and
the binding rejects them). Severity: latent (see "Reachability").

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
width of its type, whatever their signedness, and `Sem`'s comparison takes its signedness from
the value of its first operand. With `%0 = 127` and `%1 = 1` of the type `i8`: the sum at `u8` is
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

State: neither is taken. The theorem does not cover this case, and the native binding
`CanonCertificate.zeroLeBound` rejects it (a control in `CanonCheck.lean`, on the rewrite's
actual output). The first option is the one that removes the cause. It adds no premise and
changes no statement, but it is work in `Sem.lean`, so it is that lane's to schedule. With it
the case still needs the walk of finding 3: the comparison is true only after the `add` ran
without overflow.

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

State: neither is taken in this change. The duplicate case has no theorem yet, and the binding
rejects every duplicate drop (a control in `CanonCheck.lean`, on the rewrite's actual output).
The first option is the fail-closed one and is the next step, taken only if no committed
translation changes (otherwise the affected functions are listed and reported). The theorem for what the rewrite then still drops is one
mechanism for this finding and for finding 2: a walk with an environment invariant, since the
fact "this comparison is true" is established by a value and has to be carried past every
instruction between where it is established and the dropped check.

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
