# Observing the address or the nullness of an `undefined` pointer

Status: fixed. Scope: `--allocator-model translated`, the only mode that admits an `undefined`
pointer operand (`Zig.undefPtr`). Ledger: `undef-ptr-null-test`, `undef-ptr-cmpxchg`.

`std.heap.page_allocator` is `.{ .ptr = undefined, .vtable = … }`, so a program passes, copies and
stores a pointer that has no value. Each use of it may see another address. The native program does
not stop when it looks at one: it goes on with some result.

## What was wrong

**1. A definite answer.** Three operations gave an `undefined` pointer a definite result:

| Operation | Model before | Native |
|---|---|---|
| null test of a `?*T` that holds it (`optional_payload`, `is_non_null`, `orelse`, `== null`) | "not null" (`Option.isSome`) | `false` in Debug, `true` in ReleaseSafe (`undefIsSet`: 0.14.1 on x86_64-linux, 0.16.0 and 0.17.1 on aarch64-macos) |
| compare-exchange with it as the expected value | equal to itself, so success | success in Debug, failure in ReleaseSafe (`undefExchange`: 0.14.1–0.16.0 on x86_64-linux, 0.16.0 and 0.17.1 on aarch64-macos) |
| futex wake on it | wakes nobody | the kernel wakes whoever waits at that address |

**2. An error that a proof may drop.** The first version of #1385 made an observed address
(`ptrAddr`: `==`, `<`, `@intFromPtr`, the null test of a `[*c]T`) `.illegal`, and called that
conservative. It is not. `.illegal` says that the native program stops (`Error.nativeStops`), and a
partial-correctness proof of a concurrent program (`Proto.strict = false`) may drop a run that stops
(`Proto.ErrOk`, `WP.liftMem_native`). The native program does not stop here, so a proof could claim
anything about what follows. Kernel-checked against that version (axioms `propext`, `Quot.sound`):

```lean
/-- `p == p` for `p : *u32 = undefined`; the result is returned, never branched on. -/
def cmp : MemM Bool := do let p ← undefPtr; ptrEqAddr p p

theorem partial_false {Tgt γ : Type} (P : Proto Tgt γ) (hs : P.strict = false) (t : ThreadId)
    (G : ThreadId → γ) (m : Mem) (n : Nat) :
    P.WP t (ConcM.liftMem cmp : ConcM Tgt Bool) (fun _ _ _ _ => False) G m n
```

The wrong assumption was that `.illegal` is always the stronger refusal. It is for the sequential
judgments (`FTriple`, `FTotalTriple`), which allow no error but a stack overflow. For a partial
concurrent proof `.unspecified` is the stronger one: no proof may drop it.

## Rule

`Zig.Ptr.isUndef` (`ZigLean/Mem/Basic.lean`) is the one predicate that says that a pointer is
`undefined`. What an operation does with such a pointer depends on what native code does:

| Class | Operations | Result |
|---|---|---|
| carry | copy, store, cast, field, item and slice pointer, `?*T` from `*T` and back, C-ABI conversion | the `undefined` pointer, no error |
| observe | an operation whose result depends on the address or on null | `.unspecified`: native code goes on with some value |
| access | load, store, `free`, `munmap`, a call through it | `.illegal`: native code may touch any memory |

An offset of the pointer is the pointer itself (`ptrProject`), so no step gives it an address, and
an address without a block has no nonzero offset, so no step takes one away
(`ptrProject_isUndef`). The predicate stands for a negative offset without a block; it stays an
encoding, not a constructor of its own, because `Ptr` would then change in every statement about
pointers and `ptrProject_isUndef` would still be the property that matters.

A system call that writes through the pointer or unmaps it is an access. The kernel may answer
`EFAULT`, or overwrite or unmap memory of the program: nothing after it can be claimed, and Zig has
no defined result for it.

The reference semantics of AIR (`Air2Lean/Sem.lean`) uses the same operations, so both sides of the
translation agree.

## Proofs

A rule for an observation asks that the pointer is not `undefined`. The side goal follows from the
pointer's block or its nonnegative offset (`Auto.isUndef_eq_false`), which `fsym` takes from the
points-to atoms and allocator contracts of the state. A null test is split at `isSome` first, so
the side goal is about the pointer of the `some` case only; a folded list whose cursor is
tested gives it in a side proof by the cases of the list (`caseFact?`). `AllocSpec`, `FAllocSpec` and the judgments
did not change.
