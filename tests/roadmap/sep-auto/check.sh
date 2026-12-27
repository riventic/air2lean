#!/usr/bin/env bash
# The general symbolic executor `fsym` (ZigLean/Sep/Fsym/Auto.lean, docs/proof-automation.md) on
# small library-only examples: the arithmetic solver, walks/returns, the concurrent backend,
# variable pointers (Facts), a large generated body (Large), and the scenarios of the retired
# step/frame tactics and total-correctness checks (Steps, Frame, Total), range laws (Plan),
# the checked integer divisions, remainders, negations and shifts (IntSteps),
# sum laws (Sums: credits and receipts counted at steps and calls), the
# region library (Region) and providers over the whole precondition (Providers: tagged shares,
# pointer `==` across live blocks, `Within`) and the planning order with terms equal up to
# arithmetic (Unify: a grant whose bytes changed, hypotheses up to arithmetic, a rule's binder
# unified only by well-typed assignments) and the caller's
# updates at returns (Updates: `fsym [u]` with `u : EUpd P Q`) and the fields of a stored struct
# (Fields: `EncField`, whole and field access) and of a stored tuple (Tuples: a tuple dictionary's
# fields at several arities and both byte orders, overlapping fields rejected) and plain accesses
# of atomic words that keep their tag (AtomicPlain) and accesses of a struct whose fields several
# parts own (Parts) and thread steps by the sequential rules with the locality of their command
# (Threads; EnvHostThread: host requests with the claim of their buffer, and the closes of the host's files; EnvIovec: `writev` and `readv` on one file) and views of atoms at stuck steps (Views: atomic words as bytes, a value's encoding, two fees) and structs
# as their fields (Structs: a derived layout's `LawfulEnc`, split and join, padding, fail-closed
# cases) and a struct's fields as a specification names them (StructAtoms: `ptsFields` at two layouts
# of one struct, lists over such nodes, alignments, grants to fields and back, with and
# without padding, for structs in structs and fields without bytes; another layout, another field type and a missing
# part rejected) and a stored value at another element type (ByteViews: sub-words of integers, array items,
# floats, both byte orders, the payload of an error union or optional as a cell of its own;
# oversized, misaligned, padded, `bool` and pointer accesses rejected) and a packed value's bits
# read back (Packed: derived `LawfulPacked` of packed structs of bool, integer, enum, float and
# packed fields, a stored `fromInt`, a packed union fails closed) and a
# thread's run in a protocol (WP: `MemM` segments with inferred posts, `main`'s start at its
# spawn from the start facts and the facts of the steps' runs; WPMutex: the generated
# `Io.Mutex` lock, unlock and lock loop against the lock rules, for every protocol with the
# lock; WPHold: the lock holder's steps by `FLock.Fits.wp_hold` with the holder's next place, the
# protocol's lemmas backwards and forwards; WPCharged: stops that each pay a turn, a stop too many
# rejected; WPCond: the same condition signal contract outside
# or holding the mutex, preserving both complete resource components; ReadRest: a reader's rest-read race premise can
# hold while an unrelated live thread has not acquired the publication; WPRaw: raw steps over a
# memory that the invariant describes, by the caller's equations, `∃` lemmas and run lemmas, with
# cases that must stay open; WPOsFutex: the OS futex
# rows of std's Thread.Futex at a lock's word, by the rows' rules and the lock's OS wait and wake
# rules; LockQueue: a lock step queues only its own thread, `LockWord.Step.newQ`; TlsPtr: a contract
# that reads and writes a `threadlocal`, and none without the running thread's fragment) and total stack
# pushes of a thread with a stack budget
# (Stack: the token rules, a thread, the start, rejected pushes without room; Room: the stack
# room of a contract in both stack modes and both logics, rejected needs above it) and step ticks
# (Ticks: memory/concurrent loops, straight-line ticks, thread locality, WP segments, one credit)
# and loops by their registered invariants (LoopInv: `@[fsym_inv]`, a wrong invariant rejected;
# LoopCredits: the second invariant of a body for a walk that pays its steps with credits, a
# wrong count rejected, never the plain-mode invariant)
# and list walks from theirs (ListWalk: a ghost measure, the ghost list split at the cursor's
# test, the constructor fold at a repetition, a wrong invariant rejected)
# and per-item preconditions at the read items (ItemFacts: each quantified form, a loop over the
# items; a precondition about another array, a part of it or another bound is not used)
# and error outcomes (Errors: `FErrTriple` claims of a bounds check, a store into a `const`
# global and a failing index check; a function that returns, a wrong error and a store into owned
# bytes rejected)
# and pure lemmas (PureLemmas: `@[fsym]` on a theorem that concludes a proposition, premises from
# hypotheses, arithmetic and other lemmas; a false premise, too deep a nesting and an equation
# rejected)
# and items through a pointer that moved or has a signed index (ItemPtr; a pointer outside the array
# or between two items, and an item of another index, rejected; a field of an item in place, and
# rejected past the end, at padding, at a stricter alignment and with another field's value).
# and registered ghost updates (RegisteredUpd: `@[fsym_upd]` over a small family, its unknowns read
# off the return; a wrong index, a region too small, and theorems that are no update rejected).
# and returns that an update closes only in some cases (PostSplit: split on an undecided `if` or `match` of the
# postcondition, also nested, and on an update's hypotheses; the goal left names the open fact where no split helps).
# and the grant that an allocator over nodes returns (GrantReturn: from the head node and from a new one, by the
# registered updates; an unaligned grant, one that overlaps another and one past the index rejected).
# and flagged float operations (FastFloat: a dot product under every permitted transformation, its
# error bound, a comparison the envelopes decide; the strict value of a flagged result, equal uses and
# an operand that may be NaN rejected)
# and joins of paths (Joins: the rest after a conditional walked once in every backend, the values that
# differ, what only one path knows; paths with other ownership apart; wrong programs rejected).
# and stored values whose encoding is lawful for some values only (StoredUnion: error unions of a
# struct or a tagged union that hold an error of a declared set, every error width, optionals; an
# error outside the set, another arm's read and another value rejected).
# and slices offered in parts (Offer: the whole array of an `offered` slice before a cut of it, an unknown
# family next to a frame, an entry state that only a relation names; another object and a relation
# that no lemma proves rejected).
# and an `if` of the state at a return (StateIf: the branch unfolded under its existentials, a pointer's
# claim on either side, a branch that stays open as its own goal; another range, pointer, world or
# branch rejected).
# and the thread's `errno` cell (Errno: a store and a load in sequential code, a thread, a concurrent
# function and a protocol step, a read after `mmap`; a kept value, another thread's cell, an access
# without the thread's token and a store of `undefined` rejected).
# and assertions by cases (MatchSplit: a `match` on a component of a returned pair, of a structure or of
# nested ones, in the state, the postcondition, a fact or before a load; the branch of a state's `if`
# with a definition under its existential; a case whose bound, word or part is another one rejected;
# a cached proof is not reused where an unknown of it is gone).
# and a client's struct before its protocol starts (StructStart: its block from the extent the
# thread owns; an extent too small, of another block or kind, or of no part of the thread rejected).
# and the step budget (StepBudget: programs with more commands and branches than the budget has steps, in
# three backends; a walk that goes on without either stops with the reason `fuel_exhausted`)
# and pointers told apart by their terms (PtrApart: loads next to other owned objects; one cell by the
# facts of its block and offset; an unknown block and another literal offset rejected).
# and the read of a slice's items from a region, and a pointer against an integer address (RegionRead: a
# slice of another length and other items rejected).
# The smallest goal of an open engine-ledger row goes into SepAuto/LedgerOpen.lean as an expected
# failure or as the theorem that no rule can hold (none now).
# Its large user is
# the FixedBufferAllocator
# (tests/roadmap/alloc-fba/AllocFba/Full.lean). Every example is a module of the fixture's library
# SepAuto (tests/roadmap/lakefile.toml, SepAuto/*.lean), built by Lake with what it imports
# (scripts/fixtures.py; run it under scripts/build-guard.py); runs no compiler.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
python3 -B scripts/fixtures.py build SepAuto
# The build elaborated each `fail_if_success` mutant: every one was rejected (Q02 kill evidence).
python3 -B scripts/mutation_kill_log.py --check tests/roadmap/sep-auto/check.sh tests/roadmap/sep-auto/SepAuto/Steps.lean \
  array-update-wrong-neighbor store-keeps-old-value frame-atom-dropped
# Axioms of every theorem of every module, from the built environment: only the standard ones.
python3 -B scripts/fixtures.py audit --library SepAuto
echo "sep-auto: ok"
