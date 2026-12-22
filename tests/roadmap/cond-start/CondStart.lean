import ZigLean.Sep.Full.RwProdStart

/-!
# A condition's and a reader/writer lock's start after a join, beside a thread at another futex

(ledger #cond-start-anywhere) `FCond.Inv.start` and `FRw.Base.start` run on a memory that the
model's own operations make (`setup`, `mem_ran`): `main` spawns a helper (thread 1) and joins it,
stores a fresh 40-byte lock (block 1), and spawns thread 2, which goes to sleep at the futex word of
block 0. The ghost value says so (`G`): `main` is out of every code, the helper has ended, thread 2
is `away` from both mutexes.

1. `rwlock_starts`: both mutexes' invariants and the reader/writer lock's base, with the condition's
   invariant in it (`cond_starts`), hold there, for every protected resource `R` that holds of
   nothing. `queue_not_empty` and `not_every_thread`: the two premises the starts took before (an
   empty futex queue, the condition's words `Ok` at every thread) are both false there.
2. `start_own_key_refused`: the premise on the queue is needed. If a thread waits at the condition's
   own epoch while every thread is out of its code, no condition invariant holds, for any condition.
3. `sleeper_clock`, `sleeper_first_refused`: what a lock's invariant (`LockWord.Queue`) still asks,
   and so a condition next to it: a waiter at another key is `away`, so live, and the lock's
   creating stores happened before it. With thread 2 asleep before the stores (`setup true`)
   no lock word at the outer mutex's place has an invariant.

Kernel-checked; the expected axioms are `propext`, `Classical.choice`, `Quot.sound` (check.sh).
-/

open Zig Zig.Conc Zig.Conc.Proto Zig.Full Zig.Full.FAssn

namespace Zig.Full.CondStartAnywhere

/-! ## The memory -/

/-- `x` as thread `t`. -/
def as (t : ThreadId) (x : MemM Unit) : MemM Unit := do
  modify fun m => { m with current := t }
  x

/-- Module doc; `first`: thread 2 sleeps before `main` stores the lock. -/
def setup (first : Bool) : MemM Unit := do
  let q ← allocStack 4 4
  store 4 q (0 : BitVec 32)
  let p ← allocStack 40 8
  let h ← Thread.fork
  Thread.join h
  let sleeper := do
    let s ← Thread.fork
    as s (do let b ← Thread.futexWait q 0 false; unless b do throw .illegal)
    modify fun m => { m with current := 0 }
  if first then sleeper
  storeBytes p 8 (Array.replicate 40 (.int 0))
  unless first do sleeper

/-- The memory after `setup`. -/
def mem (first : Bool) : Mem :=
  match ((setup first).run {}).run with
  | some (.ok (_, m)) => m
  | _ => {}

/-- `setup` runs to its end, so `mem` is its memory. -/
theorem mem_ran (first : Bool) : ((setup first).run {}).run = some (.ok ((), mem first)) := by
  have h : (match ((setup first).run {}).run with
    | some (.ok _) => true
    | _ => false) = true := by cases first <;> decide +kernel
  unfold mem
  split at h
  · next r e => obtain ⟨⟨⟩, m⟩ := r; rw [e]
  · cases h

/-- Thread 2 sleeps at block 0's word, the helper was joined, and thread 2 was not. -/
theorem mem_threads (first : Bool) : (mem first).waiters.map (·.1) = #[2] ∧
    (mem first).threads.map (·.joined) = #[true, true, false] := by
  cases first <;> decide +kernel

theorem queue_not_empty (first : Bool) : (mem first).waiters ≠ #[] := fun h => by
  have := (mem_threads first).1
  rw [h] at this; simp at this

/-! ## The starts -/

section
variable {Xc : Type} {R : (ThreadId → Xc) → FAssn}
  {R_plain : ∀ xs r, R xs r → r.know = Know.none ∧ r.gh = Ghost.unit}
  {R_fixed : ∀ xs, (R xs).FixedDom}

/-- The threads' places (module doc). -/
def G (x : Xc) : ThreadId → RwProd.Gh Xc
  | 0 => ({ phA := .out, phB := .out }, { x })
  | 2 => ({ phA := .away, phB := .away }, { x })
  | _ => ({}, { x })

theorem G_live {x : Xc} {u : ThreadId} (h : (G x u).1.phA ≠ .gone ∨ (G x u).1.phB ≠ .gone) :
    u = 0 ∨ u = 2 := by
  unfold G at h
  split at h <;> simp_all

/-- Every access to a word of the lock is `main`'s store, below the clocks of `main` and thread 2. -/
theorem lock_fp : ∀ e ∈ (mem false).footprint, e.block = 1 →
    VClock.le e.clock ((mem false).clocks[0]!) = true ∧
      VClock.le e.clock ((mem false).clocks[2]!) = true := by decide +kernel

theorem live_le {x : Xc} {A : ThreadId → Prop}
    (hA : ∀ u, A u → (G x u).1.phA ≠ .gone ∨ (G x u).1.phB ≠ .gone) {e : FootprintEntry}
    (he : e ∈ (mem false).footprint) (hb : e.block = 1) : AllLeOn A (mem false) e.clock :=
  fun u _ hu => by
    rcases G_live (hA u hu) with rfl | rfl
    · exact (lock_fp e he hb).1
    · exact (lock_fp e he hb).2

theorem mem_blk : ∃ blk, (mem false).blocks[1]? = some blk ∧ blk.live = true ∧
    blk.bytes.size = 40 ∧ blk.addr % 8 = 0 ∧ blk.kind = .stack := by
  have h : (match (mem false).blocks[1]? with
    | some blk => blk.live && blk.bytes.size == 40 && blk.addr % 8 == 0 && blk.kind == .stack
    | none => false) = true := by decide +kernel
  split at h
  · next blk e =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨blk, e, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  · cases h

/-- The lock's four-byte words' keys are none of the queue's. -/
theorem mem_keys : ∀ w ∈ (mem false).waiters, w.1 = 2 ∧ w.2 ≠ (mem false).wordKey 1 16 ∧
    w.2 ≠ (mem false).wordKey 1 24 ∧ w.2 ≠ (mem false).wordKey 1 32 := by decide +kernel

theorem mem_atomics : (mem false).atomics = #[] := by
  have h : (mem false).atomics.size = 0 := by decide +kernel
  exact Array.eq_empty_of_size_eq_zero h

/-- A word of the lock at the start (`Word.Ok.init`), at a live set of `G`. -/
theorem word_starts {x : Xc} {A : ThreadId → Prop}
    (hA : ∀ u, A u → (G x u).1.phA ≠ .gone ∨ (G x u).1.phB ≠ .gone) {n nb o : Nat}
    {hok : (n = 32 ∧ nb = 4) ∨ (n = 64 ∧ nb = 8)} (ho : o + nb ≤ 40) (hal : o % nb = 0)
    (h8 : 8 % nb = 0) (hv : (⟨1, o, hok⟩ : Word n nb).Holds (mem false) 0) :
    (⟨1, o, hok⟩ : Word n nb).Ok (mem false) A ∧
      ((⟨1, o, hok⟩ : Word n nb).hist (mem false)).size = 1 ∧
      ((⟨1, o, hok⟩ : Word n nb).hist (mem false))[0]!.Val (0 : BitVec n) ∧
      ∀ c, VClock.le ((⟨1, o, hok⟩ : Word n nb).hist (mem false))[0]!.clock c = true := by
  obtain ⟨blk, hb, hl, hs, ha, hk⟩ := mem_blk
  refine Word.Ok.init ⟨blk, hb, hl, by show o + nb ≤ _; omega, ?_, by rw [hk]; decide,
    by rw [hk]; exact Nat.zero_le _⟩ (fun l h => by rw [mem_atomics] at h; simp at h) hv
    fun e he hh => live_le hA he hh.1
  show (blk.addr + o) % nb = 0
  rcases hok with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> omega

theorem zero_at {n o : Nat}
    (h : (n = 64 ∧ o = 0) ∨ (n = 32 ∧ (o = 16 ∨ o = 20 ∨ o = 24 ∨ o = 32))) :
    (intOfBytes n (curBytes (mem false) 1 o (n / 8))).run = some (.ok 0) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl | rfl | rfl⟩ <;> decide +kernel

/-- Both mutexes' words at the start (`LockWord.WInv.make`, the word part of `FLock.Pair.start`). -/
theorem lock_starts {L : LockWord} (hb : L.b = 1) (ho : L.o = 16 ∨ L.o = 32) {P : ThreadId → LPh}
    (h0 : P 0 = .out) (h2 : P 2 = .away) (hg : ∀ u, u ≠ 0 → u ≠ 2 → P u = .gone) :
    L.WInv P (mem false) := by
  obtain ⟨blk, hbk, hl, hs, ha, hk⟩ := mem_blk
  have hth : (mem false).clocks.size = (mem false).threads.size ∧ 2 < (mem false).threads.size ∧
      joinedB (mem false) 2 = false := by decide +kernel
  refine .make hth.1 (fun u => ?_) ?_
    (by unfold LockWord.U32; rw [hb]; exact zero_at (.inr ⟨rfl, by omega⟩))
    (fun l h => by rw [mem_atomics] at h; simp at h) (fun w hw => ?_) fun e he hh u _ hu => ?_
  · by_cases e0 : u = 0
    · subst e0; exact .inl ⟨.inl h0, Nat.lt_trans (by decide) hth.2.1, rfl⟩
    · by_cases e2 : u = 2
      · subst e2; exact .inl ⟨.inr h2, hth.2⟩
      · exact .inr (hg u e0 e2)
  · exact ⟨blk, by rw [hb]; exact hbk, hl, by omega, by omega, by rw [hk]; decide,
      by rw [hk]; exact Nat.zero_le _⟩
  · obtain ⟨hw2, h16, -, h32⟩ := mem_keys w hw
    refine ⟨?_, by rw [hw2]; exact h2⟩
    unfold LockWord.key; rw [hb]
    rcases ho with ho | ho <;> rw [ho] <;> assumption
  · by_cases e0 : u = 0
    · subst e0; exact (lock_fp e he (hh.1.trans hb)).1
    · by_cases e2 : u = 2
      · subst e2; exact (lock_fp e he (hh.1.trans hb)).2
      · exact absurd (hg u e0 e2) hu

/-- **The condition's start after a join, beside a sleeper at another futex** (module doc). -/
theorem cond_starts (x : Xc) :
    (RwProd.C 1 0).Inv (RwProd.L 1 0 R) (G x) (mem false) :=
  have hS := word_starts (x := x) (A := fun _ => False) (n := 32) (nb := 4) (o := 20)
    (hok := .inl ⟨rfl, rfl⟩) (fun _ => False.elim) (by decide) rfl rfl
    (zero_at (.inr ⟨rfl, by decide⟩))
  have hE := word_starts (x := x) (A := fun _ => False) (n := 32) (nb := 4) (o := 24)
    (hok := .inl ⟨rfl, rfl⟩) (fun _ => False.elim) (by decide) rfl rfl
    (zero_at (.inr ⟨rfl, by decide⟩))
  FCond.Inv.start (C := RwProd.C 1 0) hS.2.1 hS.2.2.1 hE.2.1 hE.2.2.1
    (fun u => by unfold G; split <;> rfl) fun w hw => (mem_keys w hw).2.2.1

/-- **The reader/writer lock's start there** (module doc). -/
theorem rwlock_starts (x : Xc) (hR : R (fun _ => x) rnil) :
    (RwProd.M (Xc := Xc) 1 0).WInv ((RwProd.M 1 0).pl (G x)) (mem false) ∧
      (RwProd.L 1 0 R).WInv ((RwProd.L 1 0 R).pl (G x)) (mem false) ∧
      ∃ rX, (RwProd.W 1 0 R R_plain R_fixed).Base (FClient.none Xc) 40 .stack (G x) rX
        (mem false) := by
  have hgone : ∀ u, u ≠ 0 → u ≠ 2 → (G x u).1.phA = .gone ∧ (G x u).1.phB = .gone :=
    fun u h0 h2 => by unfold G; split <;> first | contradiction | exact ⟨rfl, rfl⟩
  refine ⟨lock_starts rfl (.inr rfl) rfl rfl fun u h0 h2 => (hgone u h0 h2).1,
    lock_starts rfl (.inl rfl) rfl rfl fun u h0 h2 => (hgone u h0 h2).2, ?_⟩
  have hst := word_starts (x := x) (A := fun u => (G x u).1.phA ≠ .gone) (n := 64) (nb := 8)
    (o := 0) (hok := .inr ⟨rfl, rfl⟩) (fun _ => .inl) (by decide) rfl rfl (zero_at (.inl ⟨rfl, rfl⟩))
  have hS := word_starts (x := x) (A := fun u => (G x u).1.phB ≠ .gone) (n := 32) (nb := 4)
    (o := 20) (hok := .inl ⟨rfl, rfl⟩) (fun _ => .inr) (by decide) rfl rfl
    (zero_at (.inr ⟨rfl, by decide⟩))
  have hE := word_starts (x := x) (A := fun u => (G x u).1.phB ≠ .gone) (n := 32) (nb := 4)
    (o := 24) (hok := .inl ⟨rfl, rfl⟩) (fun _ => .inr) (by decide) rfl rfl
    (zero_at (.inr ⟨rfl, by decide⟩))
  let W := RwProd.W 1 0 R R_plain R_fixed
  let C := RwProd.C (Xc := Xc) 1 0
  let rP : Res := ⟨FHeap.empty, Know.none, Ghost.atExt 1 (ECell.auth1 40 .stack Frac.one)⟩
  have hN : ∀ l, rnil.owned l = none := congrFun (Res.owned_eq_empty rfl)
  have hP : ∀ l, rP.owned l = none := congrFun (Res.owned_eq_empty rfl)
  have hx : ∀ u, (G x u).2.x = x := fun u => by unfold G; split <;> rfl
  have ho : ∀ u, (G x u).2.w = .out ∧ (G x u).2.c = .out ∧ (G x u).2.sp = .out := fun u => by
    unfold G; split <;> exact ⟨rfl, rfl, rfl⟩
  have hSE : ∀ l, C.S.In l → ¬ C.Ep.In l := fun l h h' => by
    have h1 : l.2 < 20 + 4 := h.2.2
    have h2 : 24 ≤ l.2 := h'.2.1
    omega
  have hwc : ∀ l, W.st.In l → ¬ C.S.In l ∧ ¬ C.Ep.In l := fun l h => by
    have h1 : l.2 < 0 + 8 := h.2.2
    exact ⟨fun h' => by have h2 : 20 ≤ l.2 := h'.2.1; omega,
      fun h' => by have h2 : 24 ≤ l.2 := h'.2.1; omega⟩
  refine ⟨_, FRw.Base.start (W := W) (E := FClient.none Xc) (Sz := 40) (K := .stack) (rF := rnil)
    (rO := rsum (C.S.cellsR (mem false)) (rsum (C.Ep.cellsR (mem false)) rP)) (e0 := 0)
    (fun u => (ho u).1) (fun u => (ho u).2.1) (fun u => (ho u).2.2)
    (fun u => by unfold G; split <;> simp [RwProd.L, FLock.prodB])
    hst.1 hst.2.1 hst.2.2.1 hS.1 hS.2.1 hS.2.2.1 hE.1 hE.2.1 hE.2.2.1 (fun u _ => hE.2.2.2 _)
    (fun w hw => (mem_keys w hw).2.2.1) (by rw [show W.xs (G x) = fun _ => x from funext hx]; exact hR)
    (FRw.Owns.of_allLe fun e he h => ?_)
    (fun l h => ⟨rfl, by
      simp only [FHeap.union_apply, cellsAt_none (hwc l h).1, cellsAt_none (hwc l h).2]; rfl⟩)
    (FHeap.disjoint_empty _).symm (fun V hV => ?_)
    (.right (.right (.of_bauth (R := emp) (q := Frac.one) (sep_emp.mpr ⟨rfl, rfl, rfl⟩))))
    trivial (fun _ _ h => h.elim) ⟨rnil, fun _ => rfl, fun _ _ h => nomatch h⟩
    (fun l h => absurd (hN l) h) fun l h => ?_⟩
  · -- no access touches the empty resource, and none is to a later block
    have hb : ∀ e ∈ (mem false).footprint, e.block < (mem false).blocks.size := by decide +kernel
    rcases h with ⟨x, -, -, h⟩ | ⟨x, -, -, h⟩ | h
    · exact absurd (by unfold Res.excl; split <;> first | exact hN _ | rfl) h
    · exact absurd (by unfold Res.shared; split <;> first | exact hN _ | rfl) h
    · exact absurd (hb e he) (Nat.not_lt.mpr h)
  · rcases hV with rfl | rfl
    · exact ⟨_, rfl, fun l h => by simp only [FHeap.union_apply, cellsAt_none (hSE l h)]; rfl⟩
    · refine ⟨rsum (C.S.cellsR (mem false)) rP, rsum_left_comm fun l => ?_, fun l h => ?_⟩
      · by_cases hl : C.S.In l
        · exact .inr (cellsAt_none (hSE l hl))
        · exact .inl (cellsAt_none hl)
      · simp only [FHeap.union_apply, cellsAt_none fun h' => hSE l h' h]; rfl
  · rcases (Res.owned_sep rfl rfl).mp h with h | h
    · exact Classical.byContradiction fun hn =>
        h (cellsAt_owned_none fun hin => hn (hS.1.cellIn hin))
    · rcases (Res.owned_sep rfl rfl).mp h with h | h
      · exact Classical.byContradiction fun hn =>
          h (cellsAt_owned_none fun hin => hn (hE.1.cellIn hin))
      · exact absurd (hP l) h

/-- The condition's state is not `Ok` at every thread there: the helper that was joined does not
know `main`'s store. -/
theorem not_every_thread : ¬ (RwProd.C (Xc := Xc) 1 0).S.Ok (mem false) := fun h => by
  have hf : ((mem false).footprint.any fun e => e.block == 1 && e.off == 0 && e.len == 40 &&
      !e.kind.isAtomic && !VClock.le e.clock ((mem false).clocks[1]!)) = true := by decide +kernel
  obtain ⟨i, hi, he⟩ := Array.any_eq_true.mp hf
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at he
  obtain ⟨⟨⟨⟨hb, ho⟩, hl⟩, ha⟩, hc⟩ := he
  rcases h.wfp _ (Array.getElem_mem hi) ⟨hb, 20, by omega, by omega, Nat.le_refl _,
    Nat.lt_add_of_pos_right (by decide)⟩ with ⟨h', -⟩ | h'
  · rw [ha] at h'; cases h'
  · have := h' 1 (by decide +kernel) trivial
    rw [hc] at this; cases this

end

/-! ## What the starts refuse -/

/-- **A thread at the condition's own epoch** (module doc): with every thread out of the code no
condition invariant holds, so `FCond.Inv.start` is refused. -/
theorem start_own_key_refused {γ : Type} {C : FCond γ} {L : FLock γ} {G : ThreadId → γ} {m : Mem}
    (hout : ∀ u, C.ph (G u) = .out) {w : ThreadId × FutexKey} (hw : w ∈ m.waiters)
    (hk : w.2 = C.Ep.key m) : ¬ C.Inv L G m := fun h => by
  obtain ⟨i, jr, e, h', -⟩ := h.q w hw hk
  rw [hout w.1] at h'; cases h'

/-- **What a lock's invariant asks of a sleeper at another futex**: each plain access to the lock's
word, its creating stores included, happened before it (`LockWord.Queue` puts it at `away` or, in
the lock's nest, `holdsAway`; both are live). -/
theorem sleeper_clock {L : LockWord} {P : ThreadId → LPh} {m : Mem} (hi : L.WInv P m)
    {w : ThreadId × FutexKey} (hw : w ∈ m.waiters) (hk : w.2 ≠ L.key m) {e : FootprintEntry}
    (he : e ∈ m.footprint) (hh : L.Hits e) (ha : e.kind.isAtomic = false) :
    VClock.le e.clock (m.clocks[w.1]!) = true := by
  have hg : P w.1 ≠ .gone := by
    rcases hi.fq w hw with ⟨h, -⟩ | ⟨-, h⟩ | ⟨-, h, -⟩
    · exact absurd h hk
    · rw [h]; decide
    · rw [h]; decide
  rcases hi.wfp e he hh with ⟨h, -⟩ | h
  · rw [ha] at h; cases h
  · exact h w.1 (hi.live w.1 hg).1 hg

/-- **A sleeper from before the lock's stores is refused** (module doc): the lock's own limit, not
the condition's. -/
theorem sleeper_first_refused {L : LockWord} (hb : L.b = 1) (ho : L.o = 32)
    {P : ThreadId → LPh} : ¬ L.WInv P (mem true) := fun hi => by
  have hq : ((mem true).waiters.any fun w => w.1 == 2 && w.2 != (mem true).wordKey 1 32) = true := by
    decide +kernel
  have hf : ((mem true).footprint.any fun e => e.block == 1 && e.off == 0 && e.len == 40 &&
      !e.kind.isAtomic && !VClock.le e.clock ((mem true).clocks[2]!)) = true := by decide +kernel
  obtain ⟨j, hj, hw⟩ := Array.any_eq_true.mp hq
  obtain ⟨i, hi', he⟩ := Array.any_eq_true.mp hf
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', bne_iff_ne] at he hw
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, ha⟩, hc⟩ := he
  have := sleeper_clock hi (Array.getElem_mem hj)
    (by unfold LockWord.key; rw [hb, ho]; exact hw.2) (Array.getElem_mem hi')
    ⟨h1.trans hb.symm, 32, by omega, by omega, by omega, by omega⟩ ha
  rw [hw.1, hc] at this; cases this

end Zig.Full.CondStartAnywhere

#print axioms Zig.Full.CondStartAnywhere.mem_ran
#print axioms Zig.Full.CondStartAnywhere.queue_not_empty
#print axioms Zig.Full.CondStartAnywhere.cond_starts
#print axioms Zig.Full.CondStartAnywhere.rwlock_starts
#print axioms Zig.Full.CondStartAnywhere.not_every_thread
#print axioms Zig.Full.CondStartAnywhere.start_own_key_refused
#print axioms Zig.Full.CondStartAnywhere.sleeper_first_refused
