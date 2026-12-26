import Proofs.Lists.Container
import Proofs.Lists.ContainerCases

/-!
Two clients of the sequence interface `Lists.Container.SeqImpl`. Each is a program over an
arbitrary `S : SeqImpl Tgt`, for every target `Tgt`, and is proved once, from `S.add_spec` and the
generic `CTriple` rules only: no proof here unfolds `S.Rep`, `LList`, `alist` or a generated
body. The same client theorems are then instantiated, unchanged, to the generated linked list
(`linkedSeq`, `push`) and the generated `std.ArrayListUnmanaged(u32).append` (`arraySeq`), two
different memory representations of the same abstract sequence, of the public translation
(`Proofs/Lists/Container.lean`) and of each Open interface case
(`Proofs/Lists/ContainerCases.lean`: Zig 0.14.1, 0.15.2, 0.16.0 and 0.17.1 on Linux), with the same text
in each instance's namespace. Every theorem holds for every allocator whose environment entries
meet the allocator contract `CAllocSpec` (`Proofs/Lists/Alloc.lean`), with the room each add needs
of it (`SeqImpl.Room`). Each add takes one fee `I.fee φ` of the allocator (`docs/sep-full-state.md`
§The fee of a grant): a client brings one per item it may add (`fees I φ n`) and gets back the
fees of the adds that did not happen.

* `addAll` adds every item: on success the container holds `xs ++ vs`, after `OutOfMemory`
  it holds `xs` followed by a prefix of `vs` (`addAll_spec`). Its functional property, the item
  total, is a statement about abstract lists only (`addAll_total`).
* `addEvens` (a Lean client modelled on the loop of `evens` in `examples/lists/lists.zig`, not
  the generated `evens` body) adds the even items: every
  outcome keeps `xs` as a prefix, and success gives exactly `xs ++ evens` (`addEvens_spec`).

Each client is proved in both stack modes at once (`addAll_room`, `addEvens_room`: `room κ k` for
`k` at least the declared need `S.addRoom` of each add, `docs/sep-full-state.md` §Stack room); the
plain mode's statements follow, and `linked_addAll_budget` runs the linked list under a budget.

These are sequential partial-correctness contracts (`CTriple`, one thread) on existing
generated model bodies; no new exporter/source correspondence qualification is claimed.
-/

open Zig Zig.FAssn
open Lists.Alloc (fees fees_succ)

namespace ContainerClients

open Lists.Container (Added SeqImpl)

variable {Tgt : Type} (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv) (e : AllocEnv Tgt) (φ : Frac)

/-! ## Client 1: add all items -/

/-- Add every item of `vs`; the last handle and whether every add succeeded. -/
def addAll (S : SeqImpl Tgt) (a : S.A) :
    S.H → List (BitVec 32) → ConcM Tgt (S.H × Except ErrName Unit)
  | h, [] => pure (h, .ok ())
  | h, v :: vs => do
    match ← S.add a h v with
    | .ok h' => addAll S a h' vs
    | .error e => pure (h, .error e)

/-- After adding `vs` to `xs`: all of `vs` on success, a prefix `ys` of `vs` after
`OutOfMemory`, and the fees of the items not added. -/
def Filled (S : SeqImpl Tgt) (I : FAllocInv) (φ : Frac) (xs vs : List (BitVec 32))
    (r : S.H × Except ErrName Unit) : FAssn :=
  FAssn.ex fun ys => ⟪ys <+: vs ∧ (match r.2 with | .ok _ => ys = vs | .error e => e = "OutOfMemory")⟫ ⋆
    (fees I φ (vs.length - ys.length) ⋆ S.Rep I φ r.1 (xs ++ ys))

/-- A room that covers finitely many declared needs. -/
theorem exists_need (need : Nat → Nat) : ∀ N, ∃ k, ∀ n, n < N → need n ≤ k
  | 0 => ⟨0, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | N + 1 => by
    obtain ⟨k, hk⟩ := exists_need need N
    refine ⟨k + need N, fun n hn => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hn with h | rfl
    · exact Nat.le_trans (hk n h) (Nat.le_add_right ..)
    · exact Nat.le_add_left ..

/-- **Client 1, in both stack modes**, with room for the declared need of every add it may run:
each add gives its room back, so the needs do not add up. -/
theorem addAll_room (S : SeqImpl Tgt) (κ : StackPos) (k : Nat) (h : S.H)
    (xs vs : List (BitVec 32)) (hk : ∀ n, n < vs.length → S.addRoom (xs ++ vs.take n) ≤ k)
    (hroom : ∀ n, n < vs.length → S.Room I (xs ++ vs.take n))
    (hI : CAllocSpec (CVTable.env (S.env e) fns) ctx I) :
    CTriple ((I.own ⋆ (fees I φ vs.length ⋆ (S.Rep I φ h xs ⋆ vtR vtp fns.toList))) ⋆
        (room κ k ⋆ unmetered)) (addAll S (S.alloc ctx vtp) h vs)
      (fun r => (I.own ⋆ (Filled S I φ xs vs r ⋆ vtR vtp fns.toList)) ⋆
        (room κ k ⋆ unmetered)) := by
  induction vs generalizing h xs with
  | nil =>
    refine CTriple.ret' _ fun _ hp => sep_mono_left (fun _ hp => sep_mono_right (fun _ hp =>
      sep_mono_left (fun _ hp => ?_) (Zig.sep_assoc' hp)) hp) hp
    refine ⟨[], sep_lift.mpr ⟨⟨List.prefix_refl _, rfl⟩, ?_⟩⟩
    rw [List.append_nil]
    exact hp
  | cons v vs ih =>
    refine CTriple.bind ((CTriple.frame (R := fees I φ vs.length)
      (S.add_spec κ k ctx vtp fns I e φ h xs v (by simpa using hk 0 (by simp))
        (by simpa using hroom 0 (by simp)) hI)).pre
      fun _ hp => ac_cast hp (by simp only [List.length_cons, fees_succ]; ac_rfl)) fun r => ?_
    cases r with
    | ok h' =>
      refine ((ih h' (xs ++ [v]) (fun n hn => ?_) fun n hn => ?_).pre fun _ hp => ac_cast hp
        (by simp only [Added]; ac_rfl)).post fun r _ hp => sep_mono_left (fun _ hp =>
          sep_mono_right (fun _ hp => sep_mono_left (fun _ hp => ?_) hp) hp) hp
      · simpa using hk (n + 1) (by simp; omega)
      · simpa using hroom (n + 1) (by simp; omega)
      · obtain ⟨ys, hp⟩ := hp
        obtain ⟨⟨hpre, hres⟩, hrep⟩ := sep_lift.mp hp
        refine ⟨v :: ys, sep_lift.mpr ⟨⟨List.cons_prefix_cons.mpr ⟨rfl, hpre⟩, ?_⟩, by simpa using hrep⟩⟩
        obtain ⟨h'', res⟩ := r
        cases res with
        | ok u => exact congrArg (v :: ·) hres
        | error e => exact hres
    | error e =>
      refine CTriple.ret' _ fun _ hp => ?_
      obtain ⟨he, hp⟩ := sep_lift.mp (ac_cast hp (Q := ⟪e = "OutOfMemory"⟫ ⋆
        ((I.own ⋆ ((fees I φ (vs.length + 1) ⋆ S.Rep I φ h xs) ⋆ vtR vtp fns.toList)) ⋆
          (room κ k ⋆ unmetered)))
        (by simp only [Added, fees_succ]; ac_rfl))
      refine sep_mono_left (fun _ hp => sep_mono_right (fun _ hp => sep_mono_left (fun _ hp =>
        ⟨[], sep_lift.mpr ⟨⟨List.nil_prefix, he⟩, ?_⟩⟩) hp) hp) hp
      rw [List.append_nil]
      exact hp

/-- **Client 1 in the plain mode**, whatever the declared needs: `addAll_room` without a budget. -/
theorem addAll_spec (S : SeqImpl Tgt) (h : S.H) (xs vs : List (BitVec 32))
    (hroom : ∀ n, n < vs.length → S.Room I (xs ++ vs.take n))
    (hI : CAllocSpec (CVTable.env (S.env e) fns) ctx I) :
    CTriple ((I.own ⋆ (fees I φ vs.length ⋆ (S.Rep I φ h xs ⋆ vtR vtp fns.toList))) ⋆ plain)
      (addAll S (S.alloc ctx vtp) h vs)
      (fun r => (I.own ⋆ (Filled S I φ xs vs r ⋆ vtR vtp fns.toList)) ⋆ plain) :=
  let ⟨k, hk⟩ := exists_need (fun n => S.addRoom (xs ++ vs.take n)) vs.length
  (addAll_room ctx vtp fns I e φ S .noBudget k h xs vs hk hroom hI).of_room_unmetered

/-- The total of the items, as natural numbers. -/
def total (xs : List (BitVec 32)) : Nat := (xs.map BitVec.toNat).sum

/-- Client 1's functional property, about abstract sequences only: a successful `addAll`
holds a sequence whose total is that of `xs` plus that of `vs`; the fees of the items not added
come back. -/
theorem addAll_total (S : SeqImpl Tgt) (h : S.H) (xs vs : List (BitVec 32))
    (hroom : ∀ n, n < vs.length → S.Room I (xs ++ vs.take n))
    (hI : CAllocSpec (CVTable.env (S.env e) fns) ctx I) :
    CTriple ((I.own ⋆ (fees I φ vs.length ⋆ (S.Rep I φ h xs ⋆ vtR vtp fns.toList))) ⋆ plain)
      (addAll S (S.alloc ctx vtp) h vs)
      (fun r => (I.own ⋆ ((FAssn.ex fun zs => ⟪r.2 = .ok () → total zs = total xs + total vs⟫ ⋆
        (fees I φ (xs.length + vs.length - zs.length) ⋆ S.Rep I φ r.1 zs)) ⋆ vtR vtp fns.toList)) ⋆
        plain) := by
  refine (addAll_spec ctx vtp fns I e φ S h xs vs hroom hI).post fun r _ hp => sep_mono_left
    (fun _ hp => sep_mono_right (fun _ hp => sep_mono_left (fun _ hp => ?_) hp) hp) hp
  obtain ⟨ys, hp⟩ := hp
  obtain ⟨⟨-, hres⟩, hrep⟩ := sep_lift.mp hp
  have e : xs.length + vs.length - (xs ++ ys).length = vs.length - ys.length := by
    rw [List.length_append]; omega
  refine ⟨xs ++ ys, sep_lift.mpr ⟨fun hok => ?_, by rwa [e]⟩⟩
  obtain ⟨h', res⟩ := r
  cases hok
  cases hres
  simp [total]

/-! ## Client 2: add the even items, keeping the prefix -/

/-- The even items of `vs`. -/
def evens (vs : List (BitVec 32)) : List (BitVec 32) := vs.filter (fun v => v % 2 == 0)

/-- Add the even items of `vs` (modelled on the loop of `evens` in `lists.zig`). -/
def addEvens (S : SeqImpl Tgt) (a : S.A) :
    S.H → List (BitVec 32) → ConcM Tgt (S.H × Except ErrName Unit)
  | h, [] => pure (h, .ok ())
  | h, v :: vs =>
    if v % 2 == 0 then do
      match ← S.add a h v with
      | .ok h' => addEvens S a h' vs
      | .error e => pure (h, .error e)
    else addEvens S a h vs

/-- After `addEvens`: `xs` is kept as a prefix, the rest is a prefix of the even items of `vs`,
and all of them on success; the fees of the even items not added come back. -/
def Kept (S : SeqImpl Tgt) (I : FAllocInv) (φ : Frac) (xs vs : List (BitVec 32))
    (r : S.H × Except ErrName Unit) : FAssn :=
  FAssn.ex fun zs => ⟪xs <+: zs ∧ zs <+: xs ++ evens vs ∧
    (match r.2 with | .ok _ => zs = xs ++ evens vs | .error e => e = "OutOfMemory")⟫ ⋆
    (fees I φ (xs.length + (evens vs).length - zs.length) ⋆ S.Rep I φ r.1 zs)

/-- **Client 2, in both stack modes**, with room for the declared need of every add it may run. -/
theorem addEvens_room (S : SeqImpl Tgt) (κ : StackPos) (k : Nat) (h : S.H)
    (xs vs : List (BitVec 32))
    (hk : ∀ n, n < (evens vs).length → S.addRoom (xs ++ (evens vs).take n) ≤ k)
    (hroom : ∀ n, n < (evens vs).length → S.Room I (xs ++ (evens vs).take n))
    (hI : CAllocSpec (CVTable.env (S.env e) fns) ctx I) :
    CTriple ((I.own ⋆ (fees I φ (evens vs).length ⋆ (S.Rep I φ h xs ⋆ vtR vtp fns.toList))) ⋆
        (room κ k ⋆ unmetered)) (addEvens S (S.alloc ctx vtp) h vs)
      (fun r => (I.own ⋆ (Kept S I φ xs vs r ⋆ vtR vtp fns.toList)) ⋆
        (room κ k ⋆ unmetered)) := by
  induction vs generalizing h xs with
  | nil =>
    refine CTriple.ret' _ fun _ hp => sep_mono_left (fun _ hp => sep_mono_right (fun _ hp =>
      sep_mono_left (fun _ hp => ?_) (Zig.sep_assoc' hp)) hp) hp
    refine ⟨xs, sep_lift.mpr ⟨⟨List.prefix_refl _, by simp [evens], by simp [evens]⟩, ?_⟩⟩
    simpa [evens] using hp
  | cons v vs ih =>
    by_cases hv : (v % 2 == 0) = true
    · have he : evens (v :: vs) = v :: evens vs := by
        simp only [evens, List.filter_cons, hv, ↓reduceIte]
      rw [he] at hk hroom
      show CTriple _ (if v % 2 == 0 then _ else _) _
      simp only [hv, ↓reduceIte]
      refine CTriple.bind ((CTriple.frame (R := fees I φ (evens vs).length)
        (S.add_spec κ k ctx vtp fns I e φ h xs v (by simpa using hk 0 (by simp))
          (by simpa using hroom 0 (by simp)) hI)).pre
        fun _ hp => ac_cast hp (by simp only [he, List.length_cons, fees_succ]; ac_rfl)) fun r => ?_
      cases r with
      | ok h' =>
        refine ((ih h' (xs ++ [v]) (fun n hn => ?_) fun n hn => ?_).pre fun _ hp => ac_cast hp
          (by simp only [Added]; ac_rfl)).post fun r _ hp => sep_mono_left (fun _ hp =>
            sep_mono_right (fun _ hp => sep_mono_left (fun _ hp => ?_) hp) hp) hp
        · simpa using hk (n + 1) (by simp; omega)
        · simpa using hroom (n + 1) (by simp; omega)
        · obtain ⟨zs, hp⟩ := hp
          obtain ⟨⟨hxs, hzs, hres⟩, hrep⟩ := sep_lift.mp hp
          have e : xs.length + (evens (v :: vs)).length - zs.length =
              (xs ++ [v]).length + (evens vs).length - zs.length := by
            simp only [he, List.length_cons, List.length_append, List.length_nil]; omega
          refine ⟨zs, sep_lift.mpr ⟨⟨(List.prefix_append xs [v]).trans hxs, ?_, ?_⟩, by rwa [e]⟩⟩
          · simpa [he] using hzs
          · obtain ⟨h'', res⟩ := r
            cases res with
            | ok u => simpa [he] using hres
            | error e => exact hres
      | error e' =>
        refine CTriple.ret' _ fun _ hp => ?_
        obtain ⟨he', hp⟩ := sep_lift.mp (ac_cast hp (Q := ⟪e' = "OutOfMemory"⟫ ⋆
          ((I.own ⋆ ((fees I φ ((evens vs).length + 1) ⋆ S.Rep I φ h xs) ⋆ vtR vtp fns.toList)) ⋆
            (room κ k ⋆ unmetered)))
          (by simp only [Added, fees_succ]; ac_rfl))
        refine sep_mono_left (fun _ hp => sep_mono_right (fun _ hp => sep_mono_left (fun _ hp =>
          ⟨xs, sep_lift.mpr ⟨⟨List.prefix_refl _, List.prefix_append _ _, he'⟩, ?_⟩⟩) hp) hp) hp
        have e : xs.length + (evens (v :: vs)).length - xs.length = (evens vs).length + 1 := by
          simp only [he, List.length_cons]; omega
        rwa [e]
    · have he : evens (v :: vs) = evens vs := by
        simp only [evens, List.filter_cons, hv, Bool.false_eq_true, ↓reduceIte]
      rw [he] at hk hroom
      show CTriple _ (if v % 2 == 0 then _ else _) _
      simp only [hv, Bool.false_eq_true, ↓reduceIte]
      refine ((ih h xs hk hroom).pre fun _ hp => by rwa [he] at hp).post fun r _ hp => ?_
      simpa only [Kept, he] using hp

/-- **Client 2 in the plain mode**, whatever the declared needs: `addEvens_room` without a
budget. -/
theorem addEvens_spec (S : SeqImpl Tgt) (h : S.H) (xs vs : List (BitVec 32))
    (hroom : ∀ n, n < (evens vs).length → S.Room I (xs ++ (evens vs).take n))
    (hI : CAllocSpec (CVTable.env (S.env e) fns) ctx I) :
    CTriple ((I.own ⋆ (fees I φ (evens vs).length ⋆ (S.Rep I φ h xs ⋆ vtR vtp fns.toList))) ⋆ plain)
      (addEvens S (S.alloc ctx vtp) h vs)
      (fun r => (I.own ⋆ (Kept S I φ xs vs r ⋆ vtR vtp fns.toList)) ⋆ plain) :=
  let ⟨k, hk⟩ := exists_need (fun n => S.addRoom (xs ++ (evens vs).take n)) (evens vs).length
  (addEvens_room ctx vtp fns I e φ S .noBudget k h xs vs hk hroom hI).of_room_unmetered

/-- A client that has less room than an add declares cannot call it: the contract gives the add
only for `S.addRoom xs ≤ k`. -/
example : True := by
  fail_if_success
    have : ∀ (Tgt : Type) (S : SeqImpl Tgt) (κ : StackPos) (k : Nat) ctx vtp fns I e φ h xs v
        (_ : S.addRoom xs ≤ k + 1) (hroom : S.Room I xs)
        (hI : CAllocSpec (CVTable.env (S.env e) fns) ctx I),
        CTriple ((I.own ⋆ (I.fee φ ⋆ (S.Rep I φ h xs ⋆ vtR vtp fns.toList))) ⋆
            (room κ k ⋆ unmetered)) (S.add (S.alloc ctx vtp) h v)
          (fun r => (I.own ⋆ (Added (I.fee φ) (S.Rep I φ) h xs v r ⋆ vtR vtp fns.toList)) ⋆
            (room κ k ⋆ unmetered)) :=
      fun _ S κ k ctx vtp fns I e φ h xs v hk hroom hI =>
        S.add_spec κ k ctx vtp fns I e φ h xs v (by omega) hroom hI
  trivial

/-- The interface gives no more than it states: after `OutOfMemory` a client cannot claim
every item was added. -/
example : True := by
  fail_if_success
    have : ∀ (Tgt : Type) (S : SeqImpl Tgt) (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv)
        (e : AllocEnv Tgt) (φ : Frac) (h : S.H) (xs vs : List (BitVec 32))
        (hroom : ∀ n, n < vs.length → S.Room I (xs ++ vs.take n))
        (hI : CAllocSpec (CVTable.env (S.env e) fns) ctx I),
        CTriple ((I.own ⋆ (fees I φ vs.length ⋆ (S.Rep I φ h xs ⋆ vtR vtp fns.toList))) ⋆ plain)
          (addAll S (S.alloc ctx vtp) h vs)
          (fun r => (I.own ⋆ (S.Rep I φ r.1 (xs ++ vs) ⋆ vtR vtp fns.toList)) ⋆ plain) :=
      fun _ S ctx vtp fns I e φ h xs vs hroom hI => addAll_spec ctx vtp fns I e φ S h xs vs hroom hI
  trivial

end ContainerClients

/-! ## Both clients against both generated containers, for every allocator

The same text in the namespace of each instance: the public translation's
(`Lists.Container`) and each Open case's (`Lists.OpenContracts.V…/H_6c696e7578.Container`), where
`Alloc.env`, `Append.growTo`, `linkedSeq`, `arraySeq`, `LList` and `AList` are that translation's. -/

namespace Lists.Container

open ContainerClients Lists.Open
open Lists.Alloc (pushRoom)

variable [Ext] (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv) (e : AllocEnv Tgt) (φ : Frac)

/-- `push` items onto a generated linked list. -/
theorem linked_addAll (hd : Option Ptr) (xs vs : List (BitVec 32))
    (hfit : I.fits (Enc.size Node) (Enc.log2Align Node))
    (hI : CAllocSpec (CVTable.env (Alloc.env e) fns) ctx I) :
    CTriple ((I.own ⋆ (fees I φ vs.length ⋆ (LList I φ hd xs ⋆ vtR vtp fns.toList))) ⋆ plain)
      (addAll linkedSeq (linkedSeq.alloc ctx vtp) hd vs)
      (fun r => (I.own ⋆ (Filled linkedSeq I φ xs vs r ⋆ vtR vtp fns.toList)) ⋆ plain) :=
  addAll_spec ctx vtp fns I e φ linkedSeq hd xs vs (fun _ _ => hfit) hI

/-- `append` items to a generated `ArrayListUnmanaged(u32)`. -/
theorem array_addAll (p : Ptr) (xs vs : List (BitVec 32))
    (hfit : ∀ n, n < vs.length → I.fits (4 * Append.growTo ((xs ++ vs.take n).length + 1)) 2)
    (hI : CAllocSpec (CVTable.env (Alloc.env e) fns) ctx I) :
    CTriple ((I.own ⋆ (fees I φ vs.length ⋆ (AList I φ p xs ⋆ vtR vtp fns.toList))) ⋆ plain)
      (addAll arraySeq (arraySeq.alloc ctx vtp) p vs)
      (fun r => (I.own ⋆ (Filled arraySeq I φ xs vs r ⋆ vtR vtp fns.toList)) ⋆ plain) :=
  addAll_spec ctx vtp fns I e φ arraySeq p xs vs hfit hI

theorem linked_addAll_total (hd : Option Ptr) (xs vs : List (BitVec 32))
    (hfit : I.fits (Enc.size Node) (Enc.log2Align Node))
    (hI : CAllocSpec (CVTable.env (Alloc.env e) fns) ctx I) :
    CTriple ((I.own ⋆ (fees I φ vs.length ⋆ (LList I φ hd xs ⋆ vtR vtp fns.toList))) ⋆ plain)
      (addAll linkedSeq (linkedSeq.alloc ctx vtp) hd vs)
      (fun r => (I.own ⋆ ((FAssn.ex fun zs => ⟪r.2 = .ok () → total zs = total xs + total vs⟫ ⋆
        (fees I φ (xs.length + vs.length - zs.length) ⋆ LList I φ r.1 zs)) ⋆ vtR vtp fns.toList)) ⋆
        plain) :=
  addAll_total ctx vtp fns I e φ linkedSeq hd xs vs (fun _ _ => hfit) hI

theorem array_addAll_total (p : Ptr) (xs vs : List (BitVec 32))
    (hfit : ∀ n, n < vs.length → I.fits (4 * Append.growTo ((xs ++ vs.take n).length + 1)) 2)
    (hI : CAllocSpec (CVTable.env (Alloc.env e) fns) ctx I) :
    CTriple ((I.own ⋆ (fees I φ vs.length ⋆ (AList I φ p xs ⋆ vtR vtp fns.toList))) ⋆ plain)
      (addAll arraySeq (arraySeq.alloc ctx vtp) p vs)
      (fun r => (I.own ⋆ ((FAssn.ex fun zs => ⟪r.2 = .ok () → total zs = total xs + total vs⟫ ⋆
        (fees I φ (xs.length + vs.length - zs.length) ⋆ AList I φ r.1 zs)) ⋆ vtR vtp fns.toList)) ⋆
        plain) :=
  addAll_total ctx vtp fns I e φ arraySeq p xs vs hfit hI

theorem linked_addEvens (hd : Option Ptr) (xs vs : List (BitVec 32))
    (hfit : I.fits (Enc.size Node) (Enc.log2Align Node))
    (hI : CAllocSpec (CVTable.env (Alloc.env e) fns) ctx I) :
    CTriple ((I.own ⋆ (fees I φ (evens vs).length ⋆ (LList I φ hd xs ⋆ vtR vtp fns.toList))) ⋆ plain)
      (addEvens linkedSeq (linkedSeq.alloc ctx vtp) hd vs)
      (fun r => (I.own ⋆ (Kept linkedSeq I φ xs vs r ⋆ vtR vtp fns.toList)) ⋆ plain) :=
  addEvens_spec ctx vtp fns I e φ linkedSeq hd xs vs (fun _ _ => hfit) hI

theorem array_addEvens (p : Ptr) (xs vs : List (BitVec 32))
    (hfit : ∀ n, n < (evens vs).length →
      I.fits (4 * Append.growTo ((xs ++ (evens vs).take n).length + 1)) 2)
    (hI : CAllocSpec (CVTable.env (Alloc.env e) fns) ctx I) :
    CTriple ((I.own ⋆ (fees I φ (evens vs).length ⋆ (AList I φ p xs ⋆ vtR vtp fns.toList))) ⋆ plain)
      (addEvens arraySeq (arraySeq.alloc ctx vtp) p vs)
      (fun r => (I.own ⋆ (Kept arraySeq I φ xs vs r ⋆ vtR vtp fns.toList)) ⋆ plain) :=
  addEvens_spec ctx vtp fns I e φ arraySeq p xs vs hfit hI

/-- From no list, pushing `vs` builds a linked list that holds `vs` (last item first). -/
theorem linked_build (vs : List (BitVec 32)) (hfit : I.fits (Enc.size Node) (Enc.log2Align Node))
    (hI : CAllocSpec (CVTable.env (Alloc.env e) fns) ctx I) :
    CTriple ((I.own ⋆ (fees I φ vs.length ⋆ vtR vtp fns.toList)) ⋆ plain)
      (addAll linkedSeq (linkedSeq.alloc ctx vtp) none vs)
      (fun r => (I.own ⋆ (Filled linkedSeq I φ [] vs r ⋆ vtR vtp fns.toList)) ⋆ plain) :=
  (linked_addAll ctx vtp fns I e φ none [] vs hfit hI).pre fun _ hp =>
    sep_mono_left (fun _ hp => sep_mono_right (fun _ hp => sep_mono_right (fun _ hp =>
      (sep_lift.mpr ⟨rfl, hp⟩ : (⟪(none : Option Ptr) = none⟫ ⋆ _) _)) hp) hp) hp

/-- **`push` items onto a generated linked list under a stack budget**: `pushRoom` bytes left on the
thread's stack are enough for any number of items, for each `push` gives its room back. The same
client theorem (`addAll_room`) as the plain mode's. -/
theorem linked_addAll_budget (hd : Option Ptr) (xs vs : List (BitVec 32)) (t : ThreadId)
    (B D : Nat) (hB : D + pushRoom ≤ B) (hfit : I.fits (Enc.size Node) (Enc.log2Align Node))
    (hI : CAllocSpec (CVTable.env (Alloc.env e) fns) ctx I) :
    CTriple (((I.own ⋆ (fees I φ vs.length ⋆ (LList I φ hd xs ⋆ vtR vtp fns.toList))) ⋆ unmetered) ⋆
        (cur t ⋆ sp t B D)) (addAll linkedSeq (linkedSeq.alloc ctx vtp) hd vs)
      (fun r => ((I.own ⋆ (Filled linkedSeq I φ xs vs r ⋆ vtR vtp fns.toList)) ⋆ unmetered) ⋆
        (cur t ⋆ sp t B D)) :=
  CTriple.of_room (κ := .budget t B D) (k := pushRoom) hB
    ((addAll_room ctx vtp fns I e φ linkedSeq (.budget t B D) pushRoom hd xs vs
        (fun _ _ => Nat.le_refl _) (fun _ _ => hfit) hI).conseq
      (fun _ h => ac_cast h (by ac_rfl)) fun _ _ h => ac_cast h (by ac_rfl))

/-- **`append` items under any stack budget**: the array list declares no stack need, so the
statement names no stack resource and holds in both modes. -/
theorem array_addAll_free (p : Ptr) (xs vs : List (BitVec 32))
    (hfit : ∀ n, n < vs.length → I.fits (4 * Append.growTo ((xs ++ vs.take n).length + 1)) 2)
    (hI : CAllocSpec (CVTable.env (Alloc.env e) fns) ctx I) :
    CTriple ((I.own ⋆ (fees I φ vs.length ⋆ (AList I φ p xs ⋆ vtR vtp fns.toList))) ⋆ unmetered)
      (addAll arraySeq (arraySeq.alloc ctx vtp) p vs)
      (fun r => (I.own ⋆ (Filled arraySeq I φ xs vs r ⋆ vtR vtp fns.toList)) ⋆ unmetered) := by
  have h := addAll_room ctx vtp fns I e φ arraySeq .noBudget 0 p xs vs
    (fun _ _ => Nat.le_refl 0) hfit hI
  simp only [room_zero, Zig.emp_sep_eq] at h
  exact h

end Lists.Container

namespace Lists.OpenContracts.V0_14_1.H_6c696e7578.Container

open ContainerClients Lists.Open.V0_14_1.H_6c696e7578

variable [Ext] (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv) (e : AllocEnv Tgt) (φ : Frac)

/-- `push` items onto a generated linked list. -/
theorem linked_addAll (hd : Option Ptr) (xs vs : List (BitVec 32))
    (hfit : I.fits (Enc.size Node) (Enc.log2Align Node))
    (hI : CAllocSpec (CVTable.env (Alloc.env e) fns) ctx I) :
    CTriple ((I.own ⋆ (fees I φ vs.length ⋆ (LList I φ hd xs ⋆ vtR vtp fns.toList))) ⋆ plain)
      (addAll linkedSeq (linkedSeq.alloc ctx vtp) hd vs)
      (fun r => (I.own ⋆ (Filled linkedSeq I φ xs vs r ⋆ vtR vtp fns.toList)) ⋆ plain) :=
  addAll_spec ctx vtp fns I e φ linkedSeq hd xs vs (fun _ _ => hfit) hI

/-- `append` items to a generated `ArrayListUnmanaged(u32)`. -/
theorem array_addAll (p : Ptr) (xs vs : List (BitVec 32))
    (hfit : ∀ n, n < vs.length → I.fits (4 * Append.growTo ((xs ++ vs.take n).length + 1)) 2)
    (hI : CAllocSpec (CVTable.env (Alloc.env e) fns) ctx I) :
    CTriple ((I.own ⋆ (fees I φ vs.length ⋆ (AList I φ p xs ⋆ vtR vtp fns.toList))) ⋆ plain)
      (addAll arraySeq (arraySeq.alloc ctx vtp) p vs)
      (fun r => (I.own ⋆ (Filled arraySeq I φ xs vs r ⋆ vtR vtp fns.toList)) ⋆ plain) :=
  addAll_spec ctx vtp fns I e φ arraySeq p xs vs hfit hI

theorem linked_addAll_total (hd : Option Ptr) (xs vs : List (BitVec 32))
    (hfit : I.fits (Enc.size Node) (Enc.log2Align Node))
    (hI : CAllocSpec (CVTable.env (Alloc.env e) fns) ctx I) :
    CTriple ((I.own ⋆ (fees I φ vs.length ⋆ (LList I φ hd xs ⋆ vtR vtp fns.toList))) ⋆ plain)
      (addAll linkedSeq (linkedSeq.alloc ctx vtp) hd vs)
      (fun r => (I.own ⋆ ((FAssn.ex fun zs => ⟪r.2 = .ok () → total zs = total xs + total vs⟫ ⋆
        (fees I φ (xs.length + vs.length - zs.length) ⋆ LList I φ r.1 zs)) ⋆ vtR vtp fns.toList)) ⋆
        plain) :=
  addAll_total ctx vtp fns I e φ linkedSeq hd xs vs (fun _ _ => hfit) hI

theorem array_addAll_total (p : Ptr) (xs vs : List (BitVec 32))
    (hfit : ∀ n, n < vs.length → I.fits (4 * Append.growTo ((xs ++ vs.take n).length + 1)) 2)
    (hI : CAllocSpec (CVTable.env (Alloc.env e) fns) ctx I) :
    CTriple ((I.own ⋆ (fees I φ vs.length ⋆ (AList I φ p xs ⋆ vtR vtp fns.toList))) ⋆ plain)
      (addAll arraySeq (arraySeq.alloc ctx vtp) p vs)
      (fun r => (I.own ⋆ ((FAssn.ex fun zs => ⟪r.2 = .ok () → total zs = total xs + total vs⟫ ⋆
        (fees I φ (xs.length + vs.length - zs.length) ⋆ AList I φ r.1 zs)) ⋆ vtR vtp fns.toList)) ⋆
        plain) :=
  addAll_total ctx vtp fns I e φ arraySeq p xs vs hfit hI

theorem linked_addEvens (hd : Option Ptr) (xs vs : List (BitVec 32))
    (hfit : I.fits (Enc.size Node) (Enc.log2Align Node))
    (hI : CAllocSpec (CVTable.env (Alloc.env e) fns) ctx I) :
    CTriple ((I.own ⋆ (fees I φ (evens vs).length ⋆ (LList I φ hd xs ⋆ vtR vtp fns.toList))) ⋆ plain)
      (addEvens linkedSeq (linkedSeq.alloc ctx vtp) hd vs)
      (fun r => (I.own ⋆ (Kept linkedSeq I φ xs vs r ⋆ vtR vtp fns.toList)) ⋆ plain) :=
  addEvens_spec ctx vtp fns I e φ linkedSeq hd xs vs (fun _ _ => hfit) hI

theorem array_addEvens (p : Ptr) (xs vs : List (BitVec 32))
    (hfit : ∀ n, n < (evens vs).length →
      I.fits (4 * Append.growTo ((xs ++ (evens vs).take n).length + 1)) 2)
    (hI : CAllocSpec (CVTable.env (Alloc.env e) fns) ctx I) :
    CTriple ((I.own ⋆ (fees I φ (evens vs).length ⋆ (AList I φ p xs ⋆ vtR vtp fns.toList))) ⋆ plain)
      (addEvens arraySeq (arraySeq.alloc ctx vtp) p vs)
      (fun r => (I.own ⋆ (Kept arraySeq I φ xs vs r ⋆ vtR vtp fns.toList)) ⋆ plain) :=
  addEvens_spec ctx vtp fns I e φ arraySeq p xs vs hfit hI

/-- From no list, pushing `vs` builds a linked list that holds `vs` (last item first). -/
theorem linked_build (vs : List (BitVec 32)) (hfit : I.fits (Enc.size Node) (Enc.log2Align Node))
    (hI : CAllocSpec (CVTable.env (Alloc.env e) fns) ctx I) :
    CTriple ((I.own ⋆ (fees I φ vs.length ⋆ vtR vtp fns.toList)) ⋆ plain)
      (addAll linkedSeq (linkedSeq.alloc ctx vtp) none vs)
      (fun r => (I.own ⋆ (Filled linkedSeq I φ [] vs r ⋆ vtR vtp fns.toList)) ⋆ plain) :=
  (linked_addAll ctx vtp fns I e φ none [] vs hfit hI).pre fun _ hp =>
    sep_mono_left (fun _ hp => sep_mono_right (fun _ hp => sep_mono_right (fun _ hp =>
      (sep_lift.mpr ⟨rfl, hp⟩ : (⟪(none : Option Ptr) = none⟫ ⋆ _) _)) hp) hp) hp

end Lists.OpenContracts.V0_14_1.H_6c696e7578.Container

namespace Lists.OpenContracts.V0_15_2.H_6c696e7578.Container

open ContainerClients Lists.Open.V0_15_2.H_6c696e7578

variable [Ext] (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv) (e : AllocEnv Tgt) (φ : Frac)

/-- `push` items onto a generated linked list. -/
theorem linked_addAll (hd : Option Ptr) (xs vs : List (BitVec 32))
    (hfit : I.fits (Enc.size Node) (Enc.log2Align Node))
    (hI : CAllocSpec (CVTable.env (Alloc.env e) fns) ctx I) :
    CTriple ((I.own ⋆ (fees I φ vs.length ⋆ (LList I φ hd xs ⋆ vtR vtp fns.toList))) ⋆ plain)
      (addAll linkedSeq (linkedSeq.alloc ctx vtp) hd vs)
      (fun r => (I.own ⋆ (Filled linkedSeq I φ xs vs r ⋆ vtR vtp fns.toList)) ⋆ plain) :=
  addAll_spec ctx vtp fns I e φ linkedSeq hd xs vs (fun _ _ => hfit) hI

/-- `append` items to a generated `ArrayListUnmanaged(u32)`. -/
theorem array_addAll (p : Ptr) (xs vs : List (BitVec 32))
    (hfit : ∀ n, n < vs.length → I.fits (4 * Append.growTo ((xs ++ vs.take n).length + 1)) 2)
    (hI : CAllocSpec (CVTable.env (Alloc.env e) fns) ctx I) :
    CTriple ((I.own ⋆ (fees I φ vs.length ⋆ (AList I φ p xs ⋆ vtR vtp fns.toList))) ⋆ plain)
      (addAll arraySeq (arraySeq.alloc ctx vtp) p vs)
      (fun r => (I.own ⋆ (Filled arraySeq I φ xs vs r ⋆ vtR vtp fns.toList)) ⋆ plain) :=
  addAll_spec ctx vtp fns I e φ arraySeq p xs vs hfit hI

theorem linked_addAll_total (hd : Option Ptr) (xs vs : List (BitVec 32))
    (hfit : I.fits (Enc.size Node) (Enc.log2Align Node))
    (hI : CAllocSpec (CVTable.env (Alloc.env e) fns) ctx I) :
    CTriple ((I.own ⋆ (fees I φ vs.length ⋆ (LList I φ hd xs ⋆ vtR vtp fns.toList))) ⋆ plain)
      (addAll linkedSeq (linkedSeq.alloc ctx vtp) hd vs)
      (fun r => (I.own ⋆ ((FAssn.ex fun zs => ⟪r.2 = .ok () → total zs = total xs + total vs⟫ ⋆
        (fees I φ (xs.length + vs.length - zs.length) ⋆ LList I φ r.1 zs)) ⋆ vtR vtp fns.toList)) ⋆
        plain) :=
  addAll_total ctx vtp fns I e φ linkedSeq hd xs vs (fun _ _ => hfit) hI

theorem array_addAll_total (p : Ptr) (xs vs : List (BitVec 32))
    (hfit : ∀ n, n < vs.length → I.fits (4 * Append.growTo ((xs ++ vs.take n).length + 1)) 2)
    (hI : CAllocSpec (CVTable.env (Alloc.env e) fns) ctx I) :
    CTriple ((I.own ⋆ (fees I φ vs.length ⋆ (AList I φ p xs ⋆ vtR vtp fns.toList))) ⋆ plain)
      (addAll arraySeq (arraySeq.alloc ctx vtp) p vs)
      (fun r => (I.own ⋆ ((FAssn.ex fun zs => ⟪r.2 = .ok () → total zs = total xs + total vs⟫ ⋆
        (fees I φ (xs.length + vs.length - zs.length) ⋆ AList I φ r.1 zs)) ⋆ vtR vtp fns.toList)) ⋆
        plain) :=
  addAll_total ctx vtp fns I e φ arraySeq p xs vs hfit hI

theorem linked_addEvens (hd : Option Ptr) (xs vs : List (BitVec 32))
    (hfit : I.fits (Enc.size Node) (Enc.log2Align Node))
    (hI : CAllocSpec (CVTable.env (Alloc.env e) fns) ctx I) :
    CTriple ((I.own ⋆ (fees I φ (evens vs).length ⋆ (LList I φ hd xs ⋆ vtR vtp fns.toList))) ⋆ plain)
      (addEvens linkedSeq (linkedSeq.alloc ctx vtp) hd vs)
      (fun r => (I.own ⋆ (Kept linkedSeq I φ xs vs r ⋆ vtR vtp fns.toList)) ⋆ plain) :=
  addEvens_spec ctx vtp fns I e φ linkedSeq hd xs vs (fun _ _ => hfit) hI

theorem array_addEvens (p : Ptr) (xs vs : List (BitVec 32))
    (hfit : ∀ n, n < (evens vs).length →
      I.fits (4 * Append.growTo ((xs ++ (evens vs).take n).length + 1)) 2)
    (hI : CAllocSpec (CVTable.env (Alloc.env e) fns) ctx I) :
    CTriple ((I.own ⋆ (fees I φ (evens vs).length ⋆ (AList I φ p xs ⋆ vtR vtp fns.toList))) ⋆ plain)
      (addEvens arraySeq (arraySeq.alloc ctx vtp) p vs)
      (fun r => (I.own ⋆ (Kept arraySeq I φ xs vs r ⋆ vtR vtp fns.toList)) ⋆ plain) :=
  addEvens_spec ctx vtp fns I e φ arraySeq p xs vs hfit hI

/-- From no list, pushing `vs` builds a linked list that holds `vs` (last item first). -/
theorem linked_build (vs : List (BitVec 32)) (hfit : I.fits (Enc.size Node) (Enc.log2Align Node))
    (hI : CAllocSpec (CVTable.env (Alloc.env e) fns) ctx I) :
    CTriple ((I.own ⋆ (fees I φ vs.length ⋆ vtR vtp fns.toList)) ⋆ plain)
      (addAll linkedSeq (linkedSeq.alloc ctx vtp) none vs)
      (fun r => (I.own ⋆ (Filled linkedSeq I φ [] vs r ⋆ vtR vtp fns.toList)) ⋆ plain) :=
  (linked_addAll ctx vtp fns I e φ none [] vs hfit hI).pre fun _ hp =>
    sep_mono_left (fun _ hp => sep_mono_right (fun _ hp => sep_mono_right (fun _ hp =>
      (sep_lift.mpr ⟨rfl, hp⟩ : (⟪(none : Option Ptr) = none⟫ ⋆ _) _)) hp) hp) hp

end Lists.OpenContracts.V0_15_2.H_6c696e7578.Container

namespace Lists.OpenContracts.V0_16_0.H_6c696e7578.Container

open ContainerClients Lists.Open.V0_16_0.H_6c696e7578

variable [Ext] (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv) (e : AllocEnv Tgt) (φ : Frac)

/-- `push` items onto a generated linked list. -/
theorem linked_addAll (hd : Option Ptr) (xs vs : List (BitVec 32))
    (hfit : I.fits (Enc.size Node) (Enc.log2Align Node))
    (hI : CAllocSpec (CVTable.env (Alloc.env e) fns) ctx I) :
    CTriple ((I.own ⋆ (fees I φ vs.length ⋆ (LList I φ hd xs ⋆ vtR vtp fns.toList))) ⋆ plain)
      (addAll linkedSeq (linkedSeq.alloc ctx vtp) hd vs)
      (fun r => (I.own ⋆ (Filled linkedSeq I φ xs vs r ⋆ vtR vtp fns.toList)) ⋆ plain) :=
  addAll_spec ctx vtp fns I e φ linkedSeq hd xs vs (fun _ _ => hfit) hI

/-- `append` items to a generated `ArrayListUnmanaged(u32)`. -/
theorem array_addAll (p : Ptr) (xs vs : List (BitVec 32))
    (hfit : ∀ n, n < vs.length → I.fits (4 * Append.growTo ((xs ++ vs.take n).length + 1)) 2)
    (hI : CAllocSpec (CVTable.env (Alloc.env e) fns) ctx I) :
    CTriple ((I.own ⋆ (fees I φ vs.length ⋆ (AList I φ p xs ⋆ vtR vtp fns.toList))) ⋆ plain)
      (addAll arraySeq (arraySeq.alloc ctx vtp) p vs)
      (fun r => (I.own ⋆ (Filled arraySeq I φ xs vs r ⋆ vtR vtp fns.toList)) ⋆ plain) :=
  addAll_spec ctx vtp fns I e φ arraySeq p xs vs hfit hI

theorem linked_addAll_total (hd : Option Ptr) (xs vs : List (BitVec 32))
    (hfit : I.fits (Enc.size Node) (Enc.log2Align Node))
    (hI : CAllocSpec (CVTable.env (Alloc.env e) fns) ctx I) :
    CTriple ((I.own ⋆ (fees I φ vs.length ⋆ (LList I φ hd xs ⋆ vtR vtp fns.toList))) ⋆ plain)
      (addAll linkedSeq (linkedSeq.alloc ctx vtp) hd vs)
      (fun r => (I.own ⋆ ((FAssn.ex fun zs => ⟪r.2 = .ok () → total zs = total xs + total vs⟫ ⋆
        (fees I φ (xs.length + vs.length - zs.length) ⋆ LList I φ r.1 zs)) ⋆ vtR vtp fns.toList)) ⋆
        plain) :=
  addAll_total ctx vtp fns I e φ linkedSeq hd xs vs (fun _ _ => hfit) hI

theorem array_addAll_total (p : Ptr) (xs vs : List (BitVec 32))
    (hfit : ∀ n, n < vs.length → I.fits (4 * Append.growTo ((xs ++ vs.take n).length + 1)) 2)
    (hI : CAllocSpec (CVTable.env (Alloc.env e) fns) ctx I) :
    CTriple ((I.own ⋆ (fees I φ vs.length ⋆ (AList I φ p xs ⋆ vtR vtp fns.toList))) ⋆ plain)
      (addAll arraySeq (arraySeq.alloc ctx vtp) p vs)
      (fun r => (I.own ⋆ ((FAssn.ex fun zs => ⟪r.2 = .ok () → total zs = total xs + total vs⟫ ⋆
        (fees I φ (xs.length + vs.length - zs.length) ⋆ AList I φ r.1 zs)) ⋆ vtR vtp fns.toList)) ⋆
        plain) :=
  addAll_total ctx vtp fns I e φ arraySeq p xs vs hfit hI

theorem linked_addEvens (hd : Option Ptr) (xs vs : List (BitVec 32))
    (hfit : I.fits (Enc.size Node) (Enc.log2Align Node))
    (hI : CAllocSpec (CVTable.env (Alloc.env e) fns) ctx I) :
    CTriple ((I.own ⋆ (fees I φ (evens vs).length ⋆ (LList I φ hd xs ⋆ vtR vtp fns.toList))) ⋆ plain)
      (addEvens linkedSeq (linkedSeq.alloc ctx vtp) hd vs)
      (fun r => (I.own ⋆ (Kept linkedSeq I φ xs vs r ⋆ vtR vtp fns.toList)) ⋆ plain) :=
  addEvens_spec ctx vtp fns I e φ linkedSeq hd xs vs (fun _ _ => hfit) hI

theorem array_addEvens (p : Ptr) (xs vs : List (BitVec 32))
    (hfit : ∀ n, n < (evens vs).length →
      I.fits (4 * Append.growTo ((xs ++ (evens vs).take n).length + 1)) 2)
    (hI : CAllocSpec (CVTable.env (Alloc.env e) fns) ctx I) :
    CTriple ((I.own ⋆ (fees I φ (evens vs).length ⋆ (AList I φ p xs ⋆ vtR vtp fns.toList))) ⋆ plain)
      (addEvens arraySeq (arraySeq.alloc ctx vtp) p vs)
      (fun r => (I.own ⋆ (Kept arraySeq I φ xs vs r ⋆ vtR vtp fns.toList)) ⋆ plain) :=
  addEvens_spec ctx vtp fns I e φ arraySeq p xs vs hfit hI

/-- From no list, pushing `vs` builds a linked list that holds `vs` (last item first). -/
theorem linked_build (vs : List (BitVec 32)) (hfit : I.fits (Enc.size Node) (Enc.log2Align Node))
    (hI : CAllocSpec (CVTable.env (Alloc.env e) fns) ctx I) :
    CTriple ((I.own ⋆ (fees I φ vs.length ⋆ vtR vtp fns.toList)) ⋆ plain)
      (addAll linkedSeq (linkedSeq.alloc ctx vtp) none vs)
      (fun r => (I.own ⋆ (Filled linkedSeq I φ [] vs r ⋆ vtR vtp fns.toList)) ⋆ plain) :=
  (linked_addAll ctx vtp fns I e φ none [] vs hfit hI).pre fun _ hp =>
    sep_mono_left (fun _ hp => sep_mono_right (fun _ hp => sep_mono_right (fun _ hp =>
      (sep_lift.mpr ⟨rfl, hp⟩ : (⟪(none : Option Ptr) = none⟫ ⋆ _) _)) hp) hp) hp

end Lists.OpenContracts.V0_16_0.H_6c696e7578.Container

namespace Lists.OpenContracts.V0_17_1.H_6c696e7578.Container

open ContainerClients Lists.Open.V0_17_1.H_6c696e7578

variable [Ext] (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv) (e : AllocEnv Tgt) (φ : Frac)

/-- `push` items onto a generated linked list. -/
theorem linked_addAll (hd : Option Ptr) (xs vs : List (BitVec 32))
    (hfit : I.fits (Enc.size Node) (Enc.log2Align Node))
    (hI : CAllocSpec (CVTable.env (Alloc.env e) fns) ctx I) :
    CTriple ((I.own ⋆ (fees I φ vs.length ⋆ (LList I φ hd xs ⋆ vtR vtp fns.toList))) ⋆ plain)
      (addAll linkedSeq (linkedSeq.alloc ctx vtp) hd vs)
      (fun r => (I.own ⋆ (Filled linkedSeq I φ xs vs r ⋆ vtR vtp fns.toList)) ⋆ plain) :=
  addAll_spec ctx vtp fns I e φ linkedSeq hd xs vs (fun _ _ => hfit) hI

/-- `append` items to a generated `ArrayListUnmanaged(u32)`. -/
theorem array_addAll (p : Ptr) (xs vs : List (BitVec 32))
    (hfit : ∀ n, n < vs.length → I.fits (4 * Append.growTo ((xs ++ vs.take n).length + 1)) 2)
    (hI : CAllocSpec (CVTable.env (Alloc.env e) fns) ctx I) :
    CTriple ((I.own ⋆ (fees I φ vs.length ⋆ (AList I φ p xs ⋆ vtR vtp fns.toList))) ⋆ plain)
      (addAll arraySeq (arraySeq.alloc ctx vtp) p vs)
      (fun r => (I.own ⋆ (Filled arraySeq I φ xs vs r ⋆ vtR vtp fns.toList)) ⋆ plain) :=
  addAll_spec ctx vtp fns I e φ arraySeq p xs vs hfit hI

theorem linked_addAll_total (hd : Option Ptr) (xs vs : List (BitVec 32))
    (hfit : I.fits (Enc.size Node) (Enc.log2Align Node))
    (hI : CAllocSpec (CVTable.env (Alloc.env e) fns) ctx I) :
    CTriple ((I.own ⋆ (fees I φ vs.length ⋆ (LList I φ hd xs ⋆ vtR vtp fns.toList))) ⋆ plain)
      (addAll linkedSeq (linkedSeq.alloc ctx vtp) hd vs)
      (fun r => (I.own ⋆ ((FAssn.ex fun zs => ⟪r.2 = .ok () → total zs = total xs + total vs⟫ ⋆
        (fees I φ (xs.length + vs.length - zs.length) ⋆ LList I φ r.1 zs)) ⋆ vtR vtp fns.toList)) ⋆
        plain) :=
  addAll_total ctx vtp fns I e φ linkedSeq hd xs vs (fun _ _ => hfit) hI

theorem array_addAll_total (p : Ptr) (xs vs : List (BitVec 32))
    (hfit : ∀ n, n < vs.length → I.fits (4 * Append.growTo ((xs ++ vs.take n).length + 1)) 2)
    (hI : CAllocSpec (CVTable.env (Alloc.env e) fns) ctx I) :
    CTriple ((I.own ⋆ (fees I φ vs.length ⋆ (AList I φ p xs ⋆ vtR vtp fns.toList))) ⋆ plain)
      (addAll arraySeq (arraySeq.alloc ctx vtp) p vs)
      (fun r => (I.own ⋆ ((FAssn.ex fun zs => ⟪r.2 = .ok () → total zs = total xs + total vs⟫ ⋆
        (fees I φ (xs.length + vs.length - zs.length) ⋆ AList I φ r.1 zs)) ⋆ vtR vtp fns.toList)) ⋆
        plain) :=
  addAll_total ctx vtp fns I e φ arraySeq p xs vs hfit hI

theorem linked_addEvens (hd : Option Ptr) (xs vs : List (BitVec 32))
    (hfit : I.fits (Enc.size Node) (Enc.log2Align Node))
    (hI : CAllocSpec (CVTable.env (Alloc.env e) fns) ctx I) :
    CTriple ((I.own ⋆ (fees I φ (evens vs).length ⋆ (LList I φ hd xs ⋆ vtR vtp fns.toList))) ⋆ plain)
      (addEvens linkedSeq (linkedSeq.alloc ctx vtp) hd vs)
      (fun r => (I.own ⋆ (Kept linkedSeq I φ xs vs r ⋆ vtR vtp fns.toList)) ⋆ plain) :=
  addEvens_spec ctx vtp fns I e φ linkedSeq hd xs vs (fun _ _ => hfit) hI

theorem array_addEvens (p : Ptr) (xs vs : List (BitVec 32))
    (hfit : ∀ n, n < (evens vs).length →
      I.fits (4 * Append.growTo ((xs ++ (evens vs).take n).length + 1)) 2)
    (hI : CAllocSpec (CVTable.env (Alloc.env e) fns) ctx I) :
    CTriple ((I.own ⋆ (fees I φ (evens vs).length ⋆ (AList I φ p xs ⋆ vtR vtp fns.toList))) ⋆ plain)
      (addEvens arraySeq (arraySeq.alloc ctx vtp) p vs)
      (fun r => (I.own ⋆ (Kept arraySeq I φ xs vs r ⋆ vtR vtp fns.toList)) ⋆ plain) :=
  addEvens_spec ctx vtp fns I e φ arraySeq p xs vs hfit hI

/-- From no list, pushing `vs` builds a linked list that holds `vs` (last item first). -/
theorem linked_build (vs : List (BitVec 32)) (hfit : I.fits (Enc.size Node) (Enc.log2Align Node))
    (hI : CAllocSpec (CVTable.env (Alloc.env e) fns) ctx I) :
    CTriple ((I.own ⋆ (fees I φ vs.length ⋆ vtR vtp fns.toList)) ⋆ plain)
      (addAll linkedSeq (linkedSeq.alloc ctx vtp) none vs)
      (fun r => (I.own ⋆ (Filled linkedSeq I φ [] vs r ⋆ vtR vtp fns.toList)) ⋆ plain) :=
  (linked_addAll ctx vtp fns I e φ none [] vs hfit hI).pre fun _ hp =>
    sep_mono_left (fun _ hp => sep_mono_right (fun _ hp => sep_mono_right (fun _ hp =>
      (sep_lift.mpr ⟨rfl, hp⟩ : (⟪(none : Option Ptr) = none⟫ ⋆ _) _)) hp) hp) hp

end Lists.OpenContracts.V0_17_1.H_6c696e7578.Container
