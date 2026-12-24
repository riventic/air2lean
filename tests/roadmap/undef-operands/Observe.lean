import ZigLean.Sep.Fsym.AutoWP

/-! # An observed `undefined` pointer in a proof

Audit `docs/architecture-audit/2026-12-24-undefined-pointer-observation.md`: native code goes on
after it looks at the address of an `undefined` pointer, so no proof may drop that run. A partial
concurrent proof drops a run that ends in an error at which the native program stops
(`Error.nativeStops`); these runs end in `.unspecified`, which is none, so no protocol proves any
postcondition of them. While the address was `.illegal`, `cmp` satisfied the postcondition `False`. -/

open Zig Zig.Conc

namespace UndefObserve

variable {Tgt γ : Type}

/-- A step that throws `.unspecified` has no `WP`, whatever the protocol and the postcondition. -/
theorem not_dropped {α : Type} {x : MemM α} {m : Mem} (P : Proto Tgt γ) (t : ThreadId)
    (Q : α → (ThreadId → γ) → Mem → Nat → Prop) (G : ThreadId → γ) (n : Nat)
    (hx : (x.run m).run = some (.error .unspecified)) :
    ¬ P.WP t (ConcM.liftMem x : ConcM Tgt α) Q G m n := by
  intro h
  unfold Proto.WP at h
  have e : (ConcM.liftMem x : ConcM Tgt α) n m = .leaf (some (.error .unspecified)) :=
    congrArg CoN.leaf hx
  rw [e] at h
  rcases h with ⟨-, h⟩ | h <;> cases h

/-- `p == p` for `p : *u32 = undefined`; the result is returned, never branched on. -/
def cmp : MemM Bool := do let p ← undefPtr; ptrEqAddr p p

/-- `o != null` for a `?*u32` that holds the `undefined` pointer. -/
def nullTest : MemM Bool := do let p ← undefPtr; StateT.lift (optPtrIsSome (some p))

/-- The comparison of a pointer compare-exchange whose expected value is the stored `undefined`
pointer. -/
def exchange : MemM Bool := do let p ← undefPtr; StateT.lift (ptrValEq (← get) p p)

/-- `undefPtr` gives an `undefined` pointer, whatever the oracle. -/
theorem undefPtr_isUndef {m m' : Mem} {p : Ptr} (h : undefPtr.run m = pure (p, m')) :
    p.isUndef = true := by
  cases h; simp [Ptr.isUndef]; omega

theorem cmp_run (m : Mem) : (cmp.run m).run = some (.error .unspecified) := by
  have h0 : ¬ (0 : Int) ≤ -1 - ((m.arbitrary.getD m.arbitraryNext 0).toNat : Int) := by omega
  simp [cmp, undefPtr, ptrEqAddr, ptrAddr, h0, StateT.run_bind, StateT.run]; rfl

theorem nullTest_run (m : Mem) : (nullTest.run m).run = some (.error .unspecified) := by
  have h0 : (-1 - ((m.arbitrary.getD m.arbitraryNext 0).toNat : Int)) < 0 := by omega
  simp [nullTest, undefPtr, optPtrIsSome, ptrObserve, Ptr.isUndef, h0, StateT.run_bind, StateT.run]; rfl

theorem exchange_run (m : Mem) : (exchange.run m).run = some (.error .unspecified) := by
  have h0 : (-1 - ((m.arbitrary.getD m.arbitraryNext 0).toNat : Int)) < 0 := by omega
  simp [exchange, undefPtr, ptrValEq, AtomicPtrVal.isUndef, Ptr.isUndef, h0, StateT.run_bind, StateT.run]; rfl

theorem cmp_not_dropped (P : Proto Tgt γ) (t : ThreadId) (G : ThreadId → γ) (m : Mem) (n : Nat) :
    ¬ P.WP t (ConcM.liftMem cmp : ConcM Tgt Bool) (fun _ _ _ _ => False) G m n :=
  not_dropped P t _ G n (cmp_run m)

theorem nullTest_not_dropped (P : Proto Tgt γ) (t : ThreadId) (G : ThreadId → γ) (m : Mem) (n : Nat) :
    ¬ P.WP t (ConcM.liftMem nullTest : ConcM Tgt Bool) (fun _ _ _ _ => False) G m n :=
  not_dropped P t _ G n (nullTest_run m)

theorem exchange_not_dropped (P : Proto Tgt γ) (t : ThreadId) (G : ThreadId → γ) (m : Mem) (n : Nat) :
    ¬ P.WP t (ConcM.liftMem exchange : ConcM Tgt Bool) (fun _ _ _ _ => False) G m n :=
  not_dropped P t _ G n (exchange_run m)

/-- The control: a pointer into a block that exists compares equal to itself, and the null test and the
compare-exchange say so. -/
example (m : Mem) (b : BlockId) (o : Int) :
    optPtrIsSome (some ⟨some b, o⟩) = pure true ∧ ptrValEq m (⟨some b, o⟩ : Ptr) ⟨some b, o⟩ = pure true :=
  ⟨rfl, ptrValEq_self m rfl⟩

/-- A carried pointer is no error: every cast and offset of it returns it. -/
example (m : Mem) (p : Ptr) (hu : p.isUndef = true) (f : Ptr → Ptr) :
    (ptrProject p f).run m = pure (p, m) ∧ (ptrToOptional p).run m = pure (some p, m) ∧
      (ptrRequireNonNull p).run m = pure (p, m) :=
  ⟨ptrProject_undef f hu, by simp only [ptrToOptional, hu]; rfl, by simp only [ptrRequireNonNull, hu]; rfl⟩

end UndefObserve
