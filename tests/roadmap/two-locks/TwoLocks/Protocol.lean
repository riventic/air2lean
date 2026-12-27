import ZigLean.Sep.Sync.TwoLockThreads
import ZigLean.Sep.Sync.StructRest
import ZigLean.Sep.Thread.ThreadFacts

/-!
# The protocol of `twoLocks`

`twoLocks` (two_locks.zig): `main` spawns one thread; each of the two threads adds 1 to `x` and 1
to `y` with `b` nested in `a` (`both`), then 1 to `y` under `b` alone (`inner`); `main` joins the
child and reads both counters under both locks: 24. The `Pair` (block `StructSite.b`, 32 bytes):
`io` at 0, `a` at 16, `x` at 20, `b` at 24, `y` at 28.

The proof uses the library's program with two locks (`TwoLock`) and states only what is this
program's: where a thread is (`Ph`, with its increments of `x` and of `y`), that `a` protects `x`
(`RA`) and `b` protects `y` (`RB`), and the threads (`Thr`). The program's facts hold the mutex's
environment (`StructSite.env`), so the protocol gives it (`gives`).
-/

namespace Zig
namespace TwoLocksClient

open Conc Conc.Proto Zig Zig.FAssn Zig.TwoLock

/-- Where a thread is in the program. -/
inductive Ph where
  | none
  /-- `main` before its spawn. -/
  | pre
  /-- A thread in `work`, which added `i` to `x` and `j` to `y`. -/
  | work (i j : Nat)
  /-- `main` in its join, which consumed the child's handle. -/
  | joins
  /-- `main` after its join. -/
  | done
  /-- The child has ended. -/
  | fin

/-- What a thread added to `x`. -/
def Ph.cx : Ph → Nat
  | .work i _ => i
  | .joins | .done | .fin => 1
  | _ => 0

/-- What a thread added to `y`. -/
def Ph.cy : Ph → Nat
  | .work _ j => j
  | .joins | .done | .fin => 2
  | _ => 0

/-- `x` and `y`: what both threads added. -/
def sx (Y : ThreadId → Ph) : Nat := (Y 0).cx + (Y 1).cx
def sy (Y : ThreadId → Ph) : Nat := (Y 0).cy + (Y 1).cy

variable [StructSite]

/-- `a` protects `x`; `b` protects `y`. -/
def RA (Y : ThreadId → Ph) : FAssn := up (pts (sPtr.add 20) 4 (BitVec.ofNat 32 (sx Y)))
def RB (Y : ThreadId → Ph) : FAssn := up (pts (sPtr.add 28) 4 (BitVec.ofNat 32 (sy Y)))

/-- The `Pair` as a struct on the stack whose protocol's rest is `io` and the extent. -/
def S : StructLo where
  size := 32
  align := 8
  io := 16
  b := StructSite.b
  W _ := False
  dec _ := instDecidableFalse
  w_in _ h := h.elim

/-- A thread in `work`. -/
def Work (p : Ph) : Prop := ∃ i j, p = .work i j ∧ i ≤ 1 ∧ j ≤ 2

/-- The child's record while its handle is open or `main` waits for it. -/
def Kid (p : Ph) (ts : Array ThreadRec) : Prop :=
  (ts[1]? = some { spawner := 0, joined := false } ∧ Work p) ∨
    (ts[1]? = some { spawner := 0, joined := false, joiner := some 0 } ∧ p = .joins)

/-- The threads: `main` alone before its spawn; then `main` and the child; after `main`'s join
the child has ended. -/
def Thr (Y : ThreadId → Ph) (ts : Array ThreadRec) : Prop :=
  ts[0]? = some { spawner := 0, joined := true } ∧
  ((ts.size = 1 ∧ Y 0 = .pre ∧ ∀ u, 1 ≤ u → Y u = .none) ∨
   (ts.size = 2 ∧ (∀ u, 2 ≤ u → Y u = .none) ∧
     ((Kid (Y 0) ts ∧ (Work (Y 1) ∨ Y 1 = .fin)) ∨
      (ts[1]? = some { spawner := 0, joined := true, joiner := some 0 } ∧ Y 0 = .done ∧
        Y 1 = .fin))))

/-- The program's two locks: `a` outer, `b` inner, for a mutex with the contended value `c`; its
facts are the threads, `io` and the mutex's environment. -/
def T (c : Nat) (hc : c = 1 ∨ c = 2 ∨ c = 3) : TwoLock Ph where
  bA := StructSite.b
  oA := 16
  bB := StructSite.b
  oB := 24
  apart := .inr (.inl (by decide))
  RA := RA
  RA_share _ _ _ h := by rw [h.2.2]; rfl
  RB := RB
  RB_share _ _ _ h := by rw [h.2.2]; rfl
  c := c
  c_ok := hc
  E := FClient.pre Thr StructSite.b 16 S.IoRest (fun _ h _ hx => h.rest_io hx) StructSite.env
  b := StructSite.b
  Sz := 32
  K := .stack

abbrev Gh := FLG2 × Ph

/-- A thread out of both locks, with the part `rp`, at `x`. -/
abbrev gO (rp : Res) (x : Ph) : Gh := gv .out rnil .out rnil rp x

variable {Tgt : Type} {c : Nat} {hc : c = 1 ∨ c = 2 ∨ c = 3} {wOf : Tgt → Option Ptr}

/-- The protocol, in strict mode; `wOf` reads the child's argument from a spawn target. -/
def proto (c : Nat) (hc : c = 1 ∨ c = 2 ∨ c = 3) (wOf : Tgt → Option Ptr) : Proto Tgt Gh where
  inv := (T c hc).Inv
  init tgt g := wOf tgt = some sPtr ∧ ∃ rp, plain rp ∧ g = gO rp (.work 0 0)
  fin g := g.1.phA = .gone ∧ g.1.phB = .gone ∧ g.2 = .fin ∧ ∀ l, g.1.part.shared l = none
  strict := true
  joins g := g.1.phA = .out ∧ g.1.phB = .out ∧ g.2 = .joins

/-- The protocol is the library's program with two locks. -/
theorem isP : (T c hc).Of (proto c hc wOf) :=
  ⟨fun _ _ => Iff.rfl, fun _ h => h.1, fun _ h => h.2.1, fun _ h => h.1, fun _ h => h.2.1, rfl⟩

instance : (proto c hc wOf).ErrnoStable := isP.fits.1.errnoStable

/-- **The protocol gives the mutex's environment** (`TwoLock.Of.gives`). -/
theorem gives : (proto c hc wOf).Gives StructSite.env := isP.gives

/-! ## The threads' fact -/

section
omit [StructSite]
variable {Y : ThreadId → Ph} {ts : Array ThreadRec} {t : ThreadId} {i j i' j' : Nat}

/-- A thread in `work` is `main` or the child, before the end of the join. -/
theorem Thr.of_work (h : Thr Y ts) (ht : Y t = .work i j) :
    (t = 0 ∨ t = 1) ∧ ts.size = 2 ∧ (∀ u, 2 ≤ u → Y u = .none) ∧
      Kid (Y 0) ts ∧ (Work (Y 1) ∨ Y 1 = .fin) := by
  obtain ⟨-, ⟨-, h0, hn⟩ | ⟨hs, hn, ⟨a, b⟩ | ⟨-, h0, h1⟩⟩⟩ := h
  · rcases t with _ | t
    · rw [h0] at ht; cases ht
    · rw [hn _ (Nat.le_add_left 1 t)] at ht; cases ht
  · refine ⟨?_, hs, hn, a, b⟩
    rcases t with _ | _ | t
    · exact .inl rfl
    · exact .inr rfl
    · rw [hn _ (Nat.le_add_left 2 t)] at ht; cases ht
  · rcases t with _ | _ | t
    · rw [h0] at ht; cases ht
    · rw [h1] at ht; cases ht
    · rw [hn _ (Nat.le_add_left 2 t)] at ht; cases ht

/-- The child's handle is open while `main` is in `work`. -/
theorem Kid.open {p : Ph} (h : Kid p ts) (hp : p = .work i j) :
    ts[1]? = some { spawner := 0, joined := false } ∧ i ≤ 1 ∧ j ≤ 2 := by
  rcases h with ⟨h, _, _, e, hw⟩ | ⟨-, e⟩ <;> rw [hp] at e <;> cases e
  exact ⟨h, hw⟩

/-- A thread in `work` added at most 1 to `x` and 2 to `y`. -/
theorem Thr.work_le (h : Thr Y ts) (ht : Y t = .work i j) : i ≤ 1 ∧ j ≤ 2 := by
  obtain ⟨rfl | rfl, -, -, a, b⟩ := h.of_work ht
  · exact (a.open ht).2
  · rcases b with ⟨_, _, e, h⟩ | e <;> rw [ht] at e <;> cases e; exact h

/-- A thread in `work` goes to `work i' j'`, or the child to its end. -/
theorem Thr.move (h : Thr (upd Y t (.work i j)) ts) (p : Ph)
    (hp : Work p ∨ (t = 1 ∧ p = .fin)) : Thr (upd Y t p) ts := by
  obtain ⟨ht, hs, hn, a, b⟩ := h.of_work (upd_self _ _ _)
  refine ⟨h.1, .inr ⟨hs, fun u hu => ?_, .inl ⟨?_, ?_⟩⟩⟩
  · have hut : u ≠ t := by unfold ThreadId at *; omega
    have := hn u hu
    rwa [upd_ne _ _ hut] at this ⊢
  · rcases ht with rfl | rfl
    · rw [upd_self] at a ⊢
      rcases hp with h | ⟨h, -⟩
      · exact .inl ⟨(a.open rfl).1, h⟩
      · cases h
    · rwa [upd_ne _ _ (by decide : (0 : ThreadId) ≠ 1)] at a ⊢
  · rcases ht with rfl | rfl
    · rwa [upd_ne _ _ (by decide : (1 : ThreadId) ≠ 0)] at b ⊢
    · rw [upd_self]; exact hp.imp_right And.right

/-- `x` and `y` after thread `t`'s move: its old count goes, its new one comes. -/
theorem sx_move (h : Thr (upd Y t (.work i j)) ts) (p : Ph) :
    sx (upd Y t p) + i = sx (upd Y t (.work i j)) + p.cx := by
  rcases (h.of_work (upd_self _ _ _)).1 with rfl | rfl <;> simp [sx, upd, Ph.cx] <;> omega

theorem sy_move (h : Thr (upd Y t (.work i j)) ts) (p : Ph) :
    sy (upd Y t p) + j = sy (upd Y t (.work i j)) + p.cy := by
  rcases (h.of_work (upd_self _ _ _)).1 with rfl | rfl <;> simp [sy, upd, Ph.cy] <;> omega

theorem Work.le {p : Ph} (h : Work p) : p.cx ≤ 1 ∧ p.cy ≤ 2 := by
  obtain ⟨i, j, rfl, h⟩ := h; exact h

/-- The counters' bounds. -/
theorem Thr.le (h : Thr Y ts) : sx Y ≤ 2 ∧ sy Y ≤ 4 := by
  obtain ⟨-, ⟨-, h0, hn⟩ | ⟨-, -, ⟨a, b⟩ | ⟨-, h0, h1⟩⟩⟩ := h
  · rw [sx, sy, h0, hn 1 (Nat.le_refl _)]; decide
  · have ha : (Y 0).cx ≤ 1 ∧ (Y 0).cy ≤ 2 := by
      rcases a with ⟨-, a⟩ | ⟨-, a⟩
      · exact a.le
      · rw [a]; decide
    have hb : (Y 1).cx ≤ 1 ∧ (Y 1).cy ≤ 2 := by
      rcases b with b | b
      · exact b.le
      · rw [b]; decide
    unfold sx sy; omega
  · rw [sx, sy, h0, h1]; decide

/-- **`main`'s spawn**: both threads start `work`, and the counters stay. -/
theorem Thr.spawn (h : Thr Y ts) (h0 : Y 0 = .pre) :
    ts.size = 1 ∧ Thr (upd (upd Y 1 (.work 0 0)) 0 (.work 0 0))
        (ts.push { spawner := 0, joined := false }) ∧
      sx (upd (upd Y 1 (.work 0 0)) 0 (.work 0 0)) = sx Y ∧
      sy (upd (upd Y 1 (.work 0 0)) 0 (.work 0 0)) = sy Y := by
  obtain ⟨ht, ⟨hs, -, hn⟩ | ⟨-, -, ⟨⟨-, _, _, a, -⟩ | ⟨-, a⟩, -⟩ | ⟨-, a, -⟩⟩⟩ := h
  · have h1 : Y 1 = .none := hn 1 (Nat.le_refl _)
    refine ⟨hs, ⟨?_, .inr ⟨by simp [hs], fun u hu => ?_, .inl ⟨.inl ⟨?_, ?_⟩, ?_⟩⟩⟩, ?_, ?_⟩
    · rw [Array.getElem?_push, hs, ite_eq_right (by decide)]; exact ht
    · have e0 : u ≠ 0 := by unfold ThreadId at *; omega
      have e1 : u ≠ 1 := by unfold ThreadId at *; omega
      rw [upd_ne _ _ e0, upd_ne _ _ e1]; exact hn u (by unfold ThreadId at *; omega)
    · rw [Array.getElem?_push, hs, ite_eq_left rfl]
    · exact ⟨0, 0, upd_self _ _ _, by decide, by decide⟩
    · exact .inl ⟨0, 0, rfl, by decide, by decide⟩
    · simp [sx, upd, h0, h1, Ph.cx]
    · simp [sy, upd, h0, h1, Ph.cy]
  all_goals rw [a] at h0; cases h0

/-- **`main`'s join call**: it consumes the child's handle. -/
theorem Thr.call (h : Thr Y ts) (h0 : Y 0 = .work i j) :
    Thr (upd Y 0 .joins) (ts.set! 1 { spawner := 0, joined := false, joiner := some 0 }) := by
  obtain ⟨-, hs, hn, -, b⟩ := h.of_work h0
  refine ⟨by simp [Array.set!_eq_setIfInBounds, h.1], .inr ⟨by simp [hs], fun u hu => ?_,
    .inl ⟨.inr ⟨by simp [Array.set!_eq_setIfInBounds, hs], upd_self _ _ _⟩, ?_⟩⟩⟩
  · rw [upd_ne _ _ (by unfold ThreadId at *; omega)]; exact hn u hu
  · rwa [upd_ne _ _ (by decide : (1 : ThreadId) ≠ 0)]

/-- `main` in its join: the child's record is there, with `main` as its joiner. -/
theorem Thr.joins_rec (h : Thr Y ts) (h0 : Y 0 = .joins) :
    ts[0]? = some { spawner := 0, joined := true } ∧ ts.size = 2 ∧
      (∀ u, 2 ≤ u → Y u = .none) ∧
      ts[1]? = some { spawner := 0, joined := false, joiner := some 0 } := by
  obtain ⟨ht, ⟨-, a, -⟩ | ⟨hs, hn, ⟨⟨-, _, _, a, -⟩ | ⟨h1, -⟩, -⟩ | ⟨-, a, -⟩⟩⟩ := h
  · rw [a] at h0; cases h0
  · rw [a] at h0; cases h0
  · exact ⟨ht, hs, hn, h1⟩
  · rw [a] at h0; cases h0

/-- **`main`'s join** of the ended child. -/
theorem Thr.join (h : Thr Y ts) (h0 : Y 0 = .joins) (h1 : Y 1 = .fin) :
    Thr (upd Y 0 .done) (ts.set! 1 { spawner := 0, joined := true, joiner := some 0 }) := by
  obtain ⟨ht, hs, hn, -⟩ := h.joins_rec h0
  refine ⟨by simp [Array.set!_eq_setIfInBounds, ht], .inr ⟨by simp [hs], fun u hu => ?_,
    .inr ⟨by simp [Array.set!_eq_setIfInBounds, hs], upd_self _ _ _, ?_⟩⟩⟩
  · rw [upd_ne _ _ (by unfold ThreadId at *; omega)]; exact hn u hu
  · rw [upd_ne _ _ (by decide : (1 : ThreadId) ≠ 0)]; exact h1

/-- After the join `main` and the child are the threads, and the child is joined. -/
theorem Thr.joined (h : Thr Y ts) (h0 : Y 0 = .done) :
    ts[0]? = some { spawner := 0, joined := true } ∧ ts.size = 2 ∧
      ts[1]? = some { spawner := 0, joined := true, joiner := some 0 } := by
  obtain ⟨ht, ⟨-, a, -⟩ | ⟨hs, -, ⟨⟨-, _, _, a, -⟩ | ⟨-, a⟩, -⟩ | ⟨h1, -, -⟩⟩⟩ := h
  · rw [a] at h0; cases h0
  · rw [a] at h0; cases h0
  · rw [a] at h0; cases h0
  · exact ⟨ht, hs, h1⟩

/-- After the join both threads are through. -/
theorem Thr.done (h : Thr Y ts) (h0 : Y 0 = .done) : sx Y = 2 ∧ sy Y = 4 := by
  obtain ⟨-, ⟨-, a, -⟩ | ⟨-, -, ⟨⟨-, _, _, a, -⟩ | ⟨-, a⟩, -⟩ | ⟨-, -, h1⟩⟩⟩ := h
  · rw [a] at h0; cases h0
  · rw [a] at h0; cases h0
  · rw [a] at h0; cases h0
  · rw [sx, sy, h0, h1]; exact ⟨rfl, rfl⟩

end

end TwoLocksClient
end Zig
