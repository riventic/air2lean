import ZigLean.Sep.Sync.Sem
import ZigLean.Sep.Sync.StructRest
import Proofs.Shared.Counted.Site

/-!
# The protocol of `semaphoreCounter`

`semaphoreCounter` (examples/sync, Zig 0.16.0; the 0.17.1 translation of this program is the same
code): `main` spawns one thread; each of the two threads adds 1 two times to a counter `n`,
between `wait` and `post` of an `Io.Semaphore` with one permit; `main` joins the kid and reads 4.
The `SemCounter` (at `sPtr`, `so + 32` bytes, align 8; `Counted.Site`): `io` before the semaphore
(`so = 16` bytes, or none), the semaphore at `so` (its count at `so`, its mutex at `so + 8`, its
condition's state and epoch at `so + 12` and `so + 16`), `n` at `so + 24`. This file is the
protocol of that program for every implementation of the semaphore (`SemImpl`): the proof uses
only the contract, with the semaphore component `FSem` (`ZigLean/Sep/Sync/Sem.lean`).

- **Ghost values** (`Gh = FLG × X`): the mutex's part (`FLG`), and `X`: the thread's place in the
  program (`Ph`: its increments, if it has the permit, and with the permit the value of `n` it
  took), its place in the condition's code (`CPh`) and in the semaphore's (`SPh`).
- **The mutex** (`L`, `FLock.prod`) owns the count and the pool (`R`, `FSem.R_eq`): the count is
  1 while no thread has the permit, else 0 (`pv`), and the free permit owns `n`, with the
  increments of both threads (`Pool`). The thread that took the permit gets `n` with it
  (`SemImpl.wait_wp`'s `T`) and keeps it in its part until its post (`semWork`'s walk).
- **The rest `U`**: the threads (`Shape`), the read shares of `io`, the cells of the condition's
  words, the invariants of the condition and the semaphore, at most one holder of the permit
  (`one`), whose recorded value is the increments of both threads (`tot`); only a thread without
  the permit and with increments left waits (`wtx`, the waiting role `wx`); and the window
  (`FCond.Win`): every epoch write happened before the mutex's holder (`ehb`), a waiter at its
  load saves the newest one (`f0`), and while a waiter is registered at most one post and so at
  most one epoch write happens (`f2`, `f3`, `f4`, `incS`, `rc`).
-/

namespace Zig
namespace SemCounter

open Conc Conc.Proto Zig Zig.FAssn Counted

/-- Where a thread is in the program (module doc). -/
inductive Ph where
  | none
  /-- `main` before its spawn. -/
  | pre
  /-- A thread in `semWork`: it did `k` increments; `hold`: it has the permit, with `s` the
  value of `n` it took. -/
  | work (k : Nat) (hold : Bool) (s : Nat)
  /-- `main` at its join. -/
  | joins
  /-- The kid has ended. -/
  | fin
  deriving DecidableEq

/-- The increments of a thread. -/
def Ph.count : Ph → Nat
  | .work k _ _ => k
  | .joins | .fin => 2
  | _ => 0

/-- The kid's joiner while `main` is there: `main` from its join call on. -/
def Ph.joiner : Ph → Option ThreadId
  | .joins => some 0
  | _ => Option.none

/-- The thread has the permit. -/
def Ph.holds : Ph → Bool
  | .work _ b _ => b
  | _ => false

/-- A thread's places (module doc). -/
structure X where
  ph : Ph := .none
  c : CPh := .out
  sp : SPh := .out

abbrev Gh := FLG × X

/-- The increments of both threads. -/
def sum (Y : ThreadId → Ph) : Nat := (Y 0).count + (Y 1).count

/-- A thread has the permit. -/
def held (Y : ThreadId → Ph) : Bool := (Y 0).holds || (Y 1).holds

/-- The count: 1 while no thread has the permit. -/
def pv (Y : ThreadId → Ph) : BitVec 64 := if held Y then 0 else 1

variable [Site]

/-- `n` (the `SemCounter` is at `sPtr`). -/
def nPtr : Ptr := sPtr.add ((Site.so + 24 : Nat) : Int)

/-- The free permit owns `n`, with the increments of both threads. -/
def Pool (Y : ThreadId → Ph) : FAssn :=
  if held Y then emp else up (pts nPtr 4 (BitVec.ofNat 32 (sum Y)))

/-- The mutex's resource: the count and the pool. -/
def R (Y : ThreadId → X) : FAssn :=
  up (pts (sPtr.add (Site.so : Int)) 8 (pv fun u => (Y u).ph)) ⋆ Pool fun u => (Y u).ph

/-- The semaphore's mutex. -/
abbrev L : FLock Gh := FLock.prod StructSite.b (Site.so + 8) R Site.c Site.c_ok

/-- The mutex's resource holds no read share, so no acquire gathers one (`FLock.Gathers.of_R`). -/
theorem R_unshared (Y : ThreadId → X) : (R Y).Unshared :=
  .sep (.up _) (by
    unfold Pool; split
    · exact .emp
    · exact .up _)

/-- The condition's state and epoch. -/
def WS : Word 32 4 := { b := StructSite.b, o := Site.so + 12 }
def WE : Word 32 4 := { b := StructSite.b, o := Site.so + 16 }

/-- The epoch's word and the mutex's word have different futex keys (one block, offsets `so + 16`
and `so + 8`, `Mem.wordKey_ne_off`). -/
theorem weKey_ne (m : Mem) : WE.key m ≠ L.key m := by
  rw [L.key_eq]
  exact Mem.wordKey_ne_off (o := Site.so + 16) (o' := Site.so + 8) (by have := Site.so_mod; omega)
    (by have := Site.so_mod; omega) (by omega) false false

/-- The bytes of the condition's two words: `so + 12 .. so + 20`. -/
def BoxW (l : Zig.Loc) : Prop := l.1 = StructSite.b ∧ Site.so + 12 ≤ l.2 ∧ l.2 < Site.so + 20

instance (l : Zig.Loc) : Decidable (BoxW l) := by unfold BoxW; infer_instance

/-- The condition: its place is `X.c`; the threads at `pst` signal (`FSem.sx_iff`). -/
def C : FCond Gh where
  S := WS
  Ep := WE
  ep_b := rfl
  ep_o := rfl
  ph g := g.2.c
  set g p := (g.1, { g.2 with c := p })
  ph_set _ _ := rfl
  set_set _ _ _ := rfl
  set_self _ := rfl
  sx g := g.2.sp.isPst = true
  sx_set _ _ := Iff.rfl

omit [Site] in
/-- The waiting role: a thread without the permit with increments left. -/
def Wx (p : Ph) : Prop := ∃ k s, k < 2 ∧ p = .work k false s

/-- The semaphore: its place is `X.sp`, its client part `X.ph`. -/
def S : FSem Gh Ph L C where
  ph g := g.2.sp
  set g s := (g.1, { g.2 with sp := s })
  ph_set _ _ := rfl
  set_set _ _ _ := rfl
  set_self _ := rfl
  p := sPtr.add (Site.so : Int)
  ptr_l := by simp [L, FLock.prod, Ptr.add]; rfl
  ptr_c := by simp [C, WS, Word.ptr, Ptr.add]
  off := by show 8 ≤ Site.so + 8; omega
  x g := g.2.ph
  pv := pv
  Pool := Pool
  R_eq _ := rfl
  x_l _ _ _ := rfl
  x_part _ _ := rfl
  x_c _ _ := rfl
  x_s _ _ := rfl
  wx g := Wx g.2.ph
  wx_l _ _ _ := Iff.rfl
  wx_part _ _ := Iff.rfl
  wx_c _ _ := Iff.rfl
  wx_s _ _ := Iff.rfl
  cph_set _ _ := rfl
  ph_cset _ _ := rfl
  set_cset _ _ _ := rfl
  sx_iff _ := Iff.rfl

omit [Site] in
/-- The threads that run the lock's code: out of the condition's busy code and out of `pst`. -/
def ok (g : Gh) : Prop := (g.2.c).busy = false ∧ (g.2.sp = .out ∨ g.2.sp = .wt)

/-- The `SemCounter`'s layout (`StructLo`): `so + 32` bytes, align 8, `io` before
the semaphore (`so` bytes), the
condition's two words in the protocol's rest. Its rest (`st.Rest`: the words' cells and `io`'s
part, `st.IoRest`), the accesses to `io` (`st.IoR`) and the block (`st.BlkOk`) are the
library's. -/
def st : StructLo where
  size := Site.so + 32
  align := 8
  io := Site.so
  b := StructSite.b
  env := StructSite.env
  W := BoxW
  w_in _ h := ⟨h.1, by have := h.2.2; omega⟩

omit [Site] in
/-- The threads: `main` alone before its spawn; then `main` and the kid, which `main` spawned and
did not join yet. -/
def Shape (Y : ThreadId → Ph) (m : Mem) : Prop :=
  m.threads[0]? = some { spawner := 0, joined := true } ∧
  ((m.threads.size = 1 ∧ Y 0 = .pre ∧ ∀ u, 1 ≤ u → Y u = .none) ∨
   (m.threads.size = 2 ∧ m.threads[1]? = some { spawner := 0, joined := false, joiner := (Y 0).joiner } ∧
    (Y 0 = .joins ∨ ∃ k ≤ 2, ∃ b s, Y 0 = .work k b s) ∧
    (Y 1 = .fin ∨ ∃ k ≤ 2, ∃ b s, Y 1 = .work k b s) ∧
    ∀ u, 2 ≤ u → Y u = .none))

omit [Site] in
/-- The client parts of the ghost values. -/
abbrev xs (G : ThreadId → Gh) : ThreadId → Ph := fun u => (G u).2.ph

/-- The memory's part of the rest of the invariant: the threads, `io`, the rest's cells, the
block, the condition's words and the futex queue. -/
structure UM (G : ThreadId → Gh) (rX : Res) (m : Mem) : Prop where
  shape : Shape (xs G) m
  io : ReadShared st.IoR m
  rest : st.Rest rX m
  blk : st.BlkOk m
  ws : WS.Ok m
  we : WE.Ok m
  /-- A thread waits only at the mutex or at the epoch. -/
  q : ∀ w ∈ m.waiters, w.2 = L.key m ∨ w.2 = WE.key m

/-- The client's part of the rest of the invariant: the permit and the window (module doc). -/
structure Lg (G : ThreadId → Gh) (m : Mem) : Prop where
  /-- At most one thread has the permit. -/
  one : (G 0).2.ph.holds = false ∨ (G 1).2.ph.holds = false
  /-- The permit's holder recorded the increments of both threads. -/
  tot : ∀ u k s, (G u).2.ph = .work k true s → s = sum (xs G)
  /-- Only the waiting role waits for a permit. -/
  wtx : ∀ u, (G u).2.sp = .wt → Wx (G u).2.ph
  /-- Every epoch write happened before the mutex's holder (`FCond.ld_newest`). -/
  ehb : L.WordHB WE G m
  /-- A waiter at its load saved the newest epoch write. -/
  f0 : ∀ u i e, (G u).2.c = .ld i e → (WE.hist m).size = i + 1
  /-- No thread is in the condition's critical code while one is registered. -/
  rc : ∀ u v, ((G u).2.c).isReg = true → ((G v).2.c).crit = true → False
  /-- While a waiter is registered, at most one epoch write happens after its saved one. -/
  f2 : ∀ u i jr sn e, (G u).2.c = .reg i jr sn e → (WE.hist m).size ≤ i + 2
  /-- … none yet while a signaller is between its post and its epoch write … -/
  f3 : ∀ u i jr sn e v q n h, (G u).2.c = .reg i jr sn e → (G v).2.c = .inc q n h →
    (WE.hist m).size ≤ i + 1
  /-- … and after it every registered waiter is signalled, so no post follows. -/
  f4 : ∀ u i jr sn e, (G u).2.c = .reg i jr sn e → (WE.hist m).size = i + 2 → C.Sated m
  /-- After a post, every registered waiter is signalled. -/
  incS : ∀ v q n h, (G v).2.c = .inc q n h → C.Sated m

/-- The rest of the invariant (module doc). -/
structure U (G : ThreadId → Gh) (rX : Res) (m : Mem) : Prop where
  um : UM G rX m
  cinv : C.Inv L G m
  sinv : S.Inv G m
  lg : Lg G m

variable {Tgt : Type}

/-- The protocol, in strict mode; `semOf` reads the kid's argument from a spawn target. -/
def proto (semOf : Tgt → Option Ptr) : Proto Tgt Gh where
  inv G m := ∃ rX, L.Inv G rX m ∧ U G rX m
  init tgt g := semOf tgt = some sPtr ∧ ∃ rp, plain rp ∧
    g = (⟨.out, rp, rnil⟩, { ph := .work 0 false 0 })
  fin g := g.1.ph = .gone ∧ g.2 = { ph := .fin } ∧ ∀ l, g.1.part.shared l = none
  strict := true
  joins g := g.1.ph = .out ∧ g.2 = { ph := .joins }

/-- **The protocol gives the semaphore's environment**, from the globals in its rest. -/
theorem gives {semOf : Tgt → Option Ptr} : (proto semOf).Gives StructSite.env :=
  fun _ _ ⟨_, hi, hu⟩ => hu.um.rest.knows hi

omit [Site] in
/-- `main`'s post: the result. -/
def QM : Except ErrName (BitVec 32) → (ThreadId → Gh) → Mem → Nat → Prop :=
  fun v _ m _ => v = .ok 4 ∧ allConsumed m

end SemCounter
end Zig
