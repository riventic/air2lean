import ZigLean.Sep.Sync.Mutex
import ZigLean.Sep.Sync.LockTurns
import ZigLean.Sep.Sync.StructRest
import ZigLean.Sep.Thread.ThreadFacts
import ZigLean.Sep.Mem.Local
import ZigLean.Sep.Sync.Word
import ZigLean.Conc.Share
import ZigLean.Sep.Sync.LockTls
import ZigLean.Sep.Fsym.Auto
import ZigLean.Sep.Sync.LockSteps
import ZigLean.Sep.Thread.WPSteps

/-!
# The protocol of `mutexCounter`, once for every version

`mutexCounter` (examples/sync, Zig 0.16.0 and 0.17.1 `std.Io`; examples/threadsync, Zig 0.15.2
`std.Thread`) is the same program in each version: `main` spawns one thread; each of the two
threads adds 1 two times to a counter under a mutex; `main` joins the kid and reads 4. The
versions differ in the `Counter`'s layout (0.16.0 has `io` first), in the mutex's contended value,
and in the generated code of the mutex (proved once per version against the contract
`MutexImpl`). This file is the protocol of that program for every layout (`Layout`) and every
mutex implementation: each version's file (`Proofs/Sync/Mutex.lean`, `Proofs/Threadsync/Mutex.lean`)
walks `main` and `work` of its generated code with the steps here.

- **Ghost values** (`Gh = FLG × Ph`): the lock's part (`FLG`), and where the thread is in `main`
  or `work` (`Ph`), with its number of increments.
- **The lock** (`L`, `FLock.prod`): the mutex owns the counter, whose value is the number of
  increments of both threads (`R`).
- **The protocol's rest** (`Lo.st.IoRest`, the library's `StructLo` with no words in the rest):
  the bytes of `io` (0.16.0 and 0.17.1: read-shared, `Lo.st.IoR`) and the `Counter`'s full
  extent, which pins the block for every thread's step (`StructLo.blk_ofG`).
- **The rest of the invariant** (`U`): the threads (`Shape`) and the read shares of `io`.
  Actual caller parts, including each thread's plain fragments, remain owned by `FLock.Inv`.
-/

namespace Zig
namespace MutexCounter

open Conc Conc.Proto Zig Zig.FAssn

/-- The `Counter`'s layout (module doc): its size and alignment, the length of the `io` prefix
(`0` when there is none), the offset of the mutex (the counter follows it), the mutex's contended
value `c`, the block `b` and what the bytes of `io` hold (`StructLo.b`, `StructLo.ioB`), and the
mutex's environment `env` (`MutexImpl.env`), which the program's globals hold. -/
structure Layout where
  size : Nat
  align : Nat
  io : Nat
  mo : Nat
  c : Nat
  b : BlockId := 0
  ioB : Array Byte → Prop := fun bs => bs.size = Enc.size Io → Enc.decode bs = pure (⟨⟩ : Io)
  env : FAssn := emp
  /-- The protocol counts turns (`FLock.Counts`), so its proof shows that the program ends. -/
  counts : Bool := false
  c_ok : c = 1 ∨ c = 2 ∨ c = 3
  /-- `io`, then the mutex and the counter at the end, 4-aligned. -/
  ok : io ≤ mo ∧ mo + 8 = size ∧ mo % 4 = 0 ∧ 0 < align ∧ 4 ∣ align

/-- The `Counter` as a struct on the stack (at `Lo.st.ptr`) whose part of the protocol's rest is
`io` and the extent alone (`StructLo`, no words in the rest). -/
def Layout.st (Lo : Layout) : StructLo where
  size := Lo.size
  align := Lo.align
  io := Lo.io
  b := Lo.b
  ioB := Lo.ioB
  env := Lo.env
  W _ := False
  dec _ := instDecidableFalse
  w_in _ h := h.elim

/-- `n` turns, if the protocol counts them. -/
def Layout.tn (Lo : Layout) (n : Nat) : Nat := if Lo.counts then n else 0

/-- The turns of a thread in `work` after `k` increments: four for each increment left (two for
`lock` and two for `unlock`, `IoMutexCode.turns`), and one for its last stop, `main`'s join or the
kid's end. -/
def Layout.left (Lo : Layout) (k : Nat) : Nat := Lo.tn (4 * (2 - k) + 1)

/-- The turns of a thread that holds the mutex for its increment `k + 1`: `lock`'s two are gone. -/
def Layout.held (Lo : Layout) (k : Nat) : Nat := Lo.tn (4 * (2 - k) - 1)

/-- Where a thread is, outside the lock's code. -/
inductive Ph where
  | none
  /-- `main` before its spawn. -/
  | pre
  /-- A thread in `work`: it did `k` increments. The kid's record lists the instances `ids` of the
  program's `threadlocal` globals, which its end frees. -/
  | work (ids : Array (BlockId × BlockId)) (k : Nat)
  /-- `main` waits at its join: it consumed the kid's handle. -/
  | joins
  /-- The kid has ended. -/
  | fin

/-- The increments of a thread. -/
def Ph.count : Ph → Nat
  | .work _ k => k
  | .joins | .fin => 2
  | _ => 0

/-- The kid's joiner while `main` is there: `main` from its join call on. -/
def Ph.joiner : Ph → Option ThreadId
  | .joins => some 0
  | _ => Option.none

abbrev Gh := FLG × Ph

/-- The increments of both threads. -/
def sum (X : ThreadId → Ph) : Nat := (X 0).count + (X 1).count

variable (Lo : Layout)

/-- The counter holds the increments of both threads. -/
def R (X : ThreadId → Ph) : FAssn :=
  up (pts (Lo.st.ptr.add (Lo.mo + 4)) 4 (BitVec.ofNat 32 (sum X)))

/-- The mutex. It owns the counter. -/
abbrev L : FLock Gh := FLock.prod Lo.b Lo.mo (R Lo) Lo.c Lo.c_ok

/-- The threads: `main` alone before its spawn; then `main` and the kid, which `main` spawned
and did not join yet. While the kid runs, its record lists the instances of its place. -/
def Shape (X : ThreadId → Ph) (m : Mem) : Prop :=
  (∃ tls, m.threads[0]? = some { spawner := 0, joined := true, tls }) ∧
  ((m.threads.size = 1 ∧ X 0 = .pre ∧ ∀ u, 1 ≤ u → X u = .none) ∨
   (m.threads.size = 2 ∧ (X 0 = .joins ∨ ∃ k ≤ 2, X 0 = .work #[] k) ∧
    (∃ tls, m.threads[1]? = some { spawner := 0, joined := false, joiner := (X 0).joiner, tls } ∧
      (X 1 = .fin ∨ ∃ k ≤ 2, X 1 = .work tls k)) ∧
    ∀ u, 2 ≤ u → X u = .none))

/-- The rest of the invariant (module doc). -/
structure U (G : ThreadId → Gh) (rX : Res) (m : Mem) : Prop where
  shape : Shape (fun u => (G u).2) m
  io : ReadShared Lo.st.IoR m
  /-- The bytes of `io` and the `Counter`'s full extent, which pins the block (its size and kind)
  in every memory of the protocol (`StructLo.blk_ofG`), and the program's globals, which hold the
  mutex's environment (`gives`). -/
  rest : Lo.st.IoRest rX

variable {Tgt : Type}

/-- The protocol, in strict mode; `workOf` reads the kid's argument from a spawn target. The kid
starts with its turns, and the turn cost is the lock's (`FLock.Counts`, for the two threads). -/
def proto (workOf : Tgt → Option Ptr) : Proto Tgt Gh where
  inv G m := ∃ rX, (L Lo).Inv G rX m ∧ U Lo G rX m
  init tgt g := workOf tgt = some Lo.st.ptr ∧
    ∃ rp, plain rp ∧ g = (⟨.out, rp.addTurns (Lo.left 0), rnil⟩, .work #[] 0)
  fin g := g.1.ph = .gone ∧ g.2 = .fin ∧ ∀ l, g.1.part.shared l = none
  strict := true
  joins g := g.1.ph = .out ∧ g.2 = .joins
  cost := if Lo.counts then some (turnCost (L Lo).part 2 ((L Lo).waits 2)) else none
  due G u := (L Lo).Acts (G u)

/-- `main`'s post: the result. -/
def QM : Except ErrName (BitVec 32) → (ThreadId → Gh) → Mem → Nat → Prop :=
  fun v _ m _ => v = .ok 4 ∧ allConsumed m

variable {Lo} {workOf : Tgt → Option Ptr}

/-- `io`'s part of the rest. -/
theorem U.ioPart {G : ThreadId → Gh} {rX : Res} {m : Mem} (hu : U Lo G rX m) :
    ∃ rIO, Lo.st.IoRest rIO ∧ ∀ l fc, rIO.heap l = some fc → rX.heap l = some fc :=
  ⟨rX, hu.rest, fun _ _ h => h⟩

/-- The rest has the bytes of `io`. -/
theorem U.rest_io {G : ThreadId → Gh} {rX : Res} {m : Mem} (hu : U Lo G rX m) {x : Nat}
    (hx : x < Lo.io) : rX.heap (Lo.b, x) ≠ none :=
  hu.rest.rest_io (S := Lo.st) hx

/-- The `Counter`'s block (the extent in the rest). -/
theorem U.blk {G G' : ThreadId → Gh} {rX : Res} {m m' : Mem} (hu : U Lo G rX m)
    (hi : (L Lo).Inv G' rX m') : Lo.st.BlkOk m' :=
  StructLo.blk_ofG hi hu.rest rfl

/-- **The protocol gives the mutex's environment**, from the globals in its rest. -/
theorem gives : (proto Lo workOf).Gives Lo.env := fun _ _ ⟨_, hi, hu⟩ => hu.rest.knows hi

/-! ## The protocol has the lock -/

/-- The access `e` of the mutex's word is not to `io`. -/
theorem io_notL {e : FootprintEntry} (h : e.off = (L Lo).o) : ¬ Lo.st.IoR e := fun ⟨_, _, h2⟩ => by
  have := Lo.ok; simp [L, FLock.prod, Layout.st] at h h2; omega

theorem stable (G : ThreadId → Gh) (rX : Res) (m m' : Mem) (t : ThreadId) (p : LPh) (h : Res)
    (_ : ((L Lo).ph (G t)).next p = true) (_ : (L Lo).Inv G rX m)
    (hu : U Lo G rX m)
    (hs : (L Lo).Step t m m')
    (_ : (L Lo).ph (G t) = .holds → p ≠ .holds → (L Lo).Before m' (m.clocks[t]!))
    (_ : (L Lo).Transfer G rX m m' t p h) : U Lo (upd G t ((L Lo).set (G t) p h)) rX m' := by
  obtain ⟨hsh, hio, hrest⟩ := hu
  refine ⟨?_, hio.lockStep hs io_notL, hrest⟩
  · rw [FLock.snd_set]; unfold Shape at hsh ⊢; rw [hs.threads]; exact hsh

/-- Caller-part updates leave the physical observations unchanged; ownership stays in `Inv`. -/
theorem U_part {G : ThreadId → Gh} {rX : Res} {m : Mem} {t : ThreadId} {r : Res}
    (hu : U Lo G rX m) : U Lo (upd G t ((L Lo).setPart (G t) r)) rX m := by
  have hx : (fun u => (upd G t ((L Lo).setPart (G t) r) u).2) = fun u => (G u).2 := by
    rw [upd_snd]; exact upd_same _ _
  exact ⟨by rw [hx]; exact hu.shape, hu.io, hu.rest⟩

/-- A step of thread `t` (not joined) that keeps the protocol's rest `rX` (`FStepIn`) keeps `U`,
with `t`'s new ghost value `g` and the shape `hsh`. -/
theorem U_step {G : ThreadId → Gh} {rX : Res} {m m' : Mem} {t : ThreadId} {g : Gh}
    (hu : U Lo G rX m) (hs : FStepIn rX.heap.erase m m')
    (hsh : Shape (upd (fun u => (G u).2) t g.2) m) : U Lo (upd G t g) rX m' := by
  refine ⟨?_,
    Conc.ReadShared.prefixStep (b := Lo.b) (n := Lo.io) hu.io hs
      (fun x hx => by simpa [FHeap.erase] using hu.rest_io hx), hu.rest⟩
  · rw [upd_snd]; unfold Shape at hsh ⊢; rw [hs.threads]; exact hsh

/-- **A step on a thread's own part keeps `U`** (`FLock.PartStep`, `Fits.pstep`) at the same
rest: the step frames the rest (`FStepIn.restX`, `U_step`). -/
theorem partStable (t : ThreadId) (G : ThreadId → Gh) (rX : Res) (m : Mem)
    (G' : ThreadId → Gh) (m' : Mem) (hs : (L Lo).PartStep t G rX m G' m') (hu : U Lo G rX m) :
    ∃ rX', Res.Sim rX' rX ∧ U Lo G' rX' m' := by
  have hfs := hs.fstep
  obtain ⟨-, -, -, r, _, -, -, rfl, -⟩ := hs
  have hx : upd (fun u => (G u).2) t ((L Lo).setPart (G t) r).2 = fun u => (G u).2 :=
    upd_same _ _
  exact ⟨rX, .refl _, U_step hu hfs.restX (by rw [hx]; exact hu.shape)⟩

theorem fits : (L Lo).Fits (FPrim.empty Gh) (proto Lo workOf) (U Lo) fun _ => True :=
  .ofLockAll (fun _ _ => Iff.rfl) (fun _ h => h.1) (fun _ h => h.1) stable
    (fun _ _ _ _ _ hu => ⟨hu.shape, hu.io, hu.rest⟩) partStable
    (.of_R fun _ => .up _)

instance : (proto Lo workOf).ErrnoStable := fits.errnoStable

/-- **The protocol counts no turns, or it counts the turns of the lock** (`FLock.Counts`). -/
theorem counts : (proto Lo workOf).cost = none ∧ (∀ n, Lo.tn n = 0) ∨
    (L Lo).Counts (proto Lo workOf) 2 ∧ ∀ n, Lo.tn n = n := by
  cases h : Lo.counts
  · exact .inl ⟨by simp [proto, h], fun n => by simp [Layout.tn, h]⟩
  · refine .inr ⟨⟨by simp [proto, h], fun _ _ => Iff.rfl, ?_⟩, fun n => by simp [Layout.tn, h]⟩
    rintro G m ⟨_, -, hu⟩
    rcases hu.shape.2 with ⟨h, -⟩ | ⟨h, -⟩ <;> omega

theorem tn_add (a b : Nat) : Lo.tn (a + b) = Lo.tn a + Lo.tn b := by
  unfold Layout.tn; split <;> rfl

/-! ## The `Counter` -/

/-- A field pointer of the `Counter` from the protocol's invariant (`StructLo.proj`; the extent in
the rest pins the block, `StructLo.blk_ofG`). -/
theorem projI {G : ThreadId → Gh} {m : Mem} (hi : (proto Lo workOf).inv G m) {k : Nat}
    (hk : k ≤ Lo.size) : (ptrProject Lo.st.ptr (·.add k)).run m = pure (Lo.st.ptr.add k, m) := by
  obtain ⟨rX, hiL, hu⟩ := hi
  exact StructLo.proj (S := Lo.st) (hu.blk hiL) hk

/-! ## `io` -/

/-- **A read of `n` bytes of `io`** by the current thread keeps `U` (`io` is read-shared). -/
theorem U_rec {G : ThreadId → Gh} {rX : Res} {m : Mem} (n : Nat) (hu : U Lo G rX m)
    (ht : m.current < m.threads.size) (hcs : m.clocks.size = m.threads.size) :
    U Lo G rX (m.recordAt Lo.st.b 0 n .read) :=
  ⟨hu.shape, hu.io.read ht hcs Lo.b 0 n, hu.rest⟩

/-! ## The threads -/

variable {ids : Array (BlockId × BlockId)}

theorem shape_work {X : ThreadId → Ph} {m : Mem} {t k : Nat} (h : Shape X m)
    (hx : X t = .work ids k) : t < 2 ∧ m.threads.size = 2 ∧ k ≤ 2 := by
  obtain ⟨-, ⟨-, h0, h1⟩ | ⟨hs, h0, ⟨_, -, h1⟩, h2⟩⟩ := h
  · by_cases ht : t = 0
    · subst ht; rw [h0] at hx; cases hx
    · rw [h1 t (Nat.pos_of_ne_zero ht)] at hx; cases hx
  · have htl : t < 2 := by
      by_cases hc : t < 2
      · exact hc
      · rw [h2 t (Nat.le_of_not_lt hc)] at hx; cases hx
    refine ⟨htl, hs, ?_⟩
    rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
    · rcases h0 with h0 | ⟨k', hk, h0⟩ <;> rw [h0] at hx <;> cases hx; exact hk
    · rcases h1 with h1 | ⟨k', hk, h1⟩ <;> rw [h1] at hx <;> cases hx; exact hk

/-- A thread in `work` goes to `work k'` (`k' ≤ 2`), or to its end. -/
theorem shape_upd {X : ThreadId → Ph} {m : Mem} {t k k' : Nat} (h : Shape X m)
    (hx : X t = .work ids k) (hk : k' ≤ 2) (p : Ph) (hp : p = .work ids k' ∨ (t = 1 ∧ p = .fin)) :
    Shape (upd X t p) m := by
  obtain ⟨htl, -, -⟩ := shape_work h hx
  obtain ⟨h00, ⟨-, h0, h1⟩ | ⟨hs, h0, ⟨tls, hr, h1⟩, h2⟩⟩ := h
  · rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
    · rw [h0] at hx; cases hx
    · rw [h1 1 (Nat.le_refl _)] at hx; cases hx
  refine ⟨h00, .inr ⟨hs, ?_, ⟨tls, ?_, ?_⟩, fun u hu => ?_⟩⟩
  · by_cases ht : t = 0
    · subst ht; rw [upd_self]
      rcases hp with rfl | ⟨h, -⟩
      · obtain rfl : ids = #[] := by
          rcases h0 with h0 | ⟨_, -, h0⟩ <;> rw [h0] at hx <;> cases hx; rfl
        exact .inr ⟨k', hk, rfl⟩
      · cases h
    · rw [upd_ne _ _ (Ne.symm ht)]; exact h0
  · by_cases ht : t = 0
    · subst ht; rw [upd_self, hr, hx]
      rcases hp with rfl | ⟨h, -⟩
      · rfl
      · cases h
    · rw [upd_ne _ _ (Ne.symm ht)]; exact hr
  · by_cases ht : t = 1
    · subst ht; rw [upd_self]
      rcases hp with rfl | ⟨-, rfl⟩
      · obtain rfl : ids = tls := by
          rcases h1 with h1 | ⟨_, -, h1⟩ <;> rw [h1] at hx <;> cases hx; rfl
        exact .inr ⟨k', hk, rfl⟩
      · exact .inl rfl
    · rw [upd_ne _ _ (Ne.symm ht)]; exact h1
  · rw [upd_ne _ _ (by unfold ThreadId at *; omega)]; exact h2 u hu

/-- While the kid runs, its record lists the instances of its place. -/
theorem shape_tls {X : ThreadId → Ph} {m : Mem} {k : Nat} (h : Shape X m)
    (hx : X 1 = .work ids k) : m.tlsOf 1 = ids := by
  obtain ⟨-, ⟨-, -, h1⟩ | ⟨-, -, ⟨tls, hr, h1⟩, -⟩⟩ := h
  · rw [h1 1 (Nat.le_refl _)] at hx; cases hx
  · unfold Mem.tlsOf; rw [hr]
    rcases h1 with h1 | ⟨_, -, h1⟩ <;> rw [h1] at hx <;> cases hx; rfl

/-- **The kid's start** registers its instances `ids'`. -/
theorem shape_setTls {X : ThreadId → Ph} {m : Mem} {k : Nat} (h : Shape X m)
    (hx : X 1 = .work ids k) (ids' : Array (BlockId × BlockId)) :
    Shape (upd X 1 (.work ids' k)) (m.setTls 1 ids') := by
  obtain ⟨-, hs, hk⟩ := shape_work h hx
  obtain ⟨h00, ⟨hs1, -⟩ | ⟨-, h0, ⟨tls, hr, -⟩, h2⟩⟩ := h
  · omega
  refine ⟨?_, .inr ⟨by simpa using hs, by rw [upd_ne _ _ (by decide)]; exact h0,
    ⟨ids', ?_, .inr ⟨k, hk, upd_self _ _ _⟩⟩, fun u hu => ?_⟩⟩
  · simpa [Mem.setTls, Array.getElem?_modify] using h00
  · simp only [Mem.setTls, Array.getElem?_modify, hr]; rfl
  · rw [upd_ne _ _ (by unfold ThreadId at *; omega)]; exact h2 u hu

/-- The sum, when one thread did `k` increments: at most `k + 2`. -/
theorem sum_le {X : ThreadId → Ph} {m : Mem} {t k : Nat} (h : Shape X m)
    (hx : X t = .work ids k) : sum X ≤ k + 2 := by
  obtain ⟨htl, hs2, -⟩ := shape_work h hx
  obtain ⟨-, ⟨hs1, -, -⟩ | ⟨-, h0, ⟨_, -, h1⟩, -⟩⟩ := h
  · omega
  have c0 : (X 0).count ≤ 2 := by
    rcases h0 with h0 | ⟨k', hk, h0⟩
    · rw [h0]; decide
    · rw [h0]; exact hk
  have c1 : (X 1).count ≤ 2 := by
    rcases h1 with h1 | ⟨k', hk, h1⟩
    · rw [h1]; decide
    · rw [h1]; exact hk
  unfold sum
  rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
  · rw [hx]; exact Nat.add_le_add_left c1 k
  · rw [hx, Nat.add_comm]; exact Nat.add_le_add_left c0 k

/-- One more increment of thread `t`: the sum is one more. -/
theorem sum_succ {X : ThreadId → Ph} {t k : Nat} (ht : t < 2) (hx : X t = .work ids k) :
    sum (upd X t (.work ids (k + 1))) = sum X + 1 := by
  unfold sum
  rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
  · rw [upd_self, upd_ne _ _ (by decide : (1 : Nat) ≠ 0), hx]; simp only [Ph.count]; omega
  · rw [upd_self, upd_ne _ _ (by decide : (0 : Nat) ≠ 1), hx]; simp only [Ph.count]; omega

/-! ## The holder's increment -/

/-- A thread in `work` out of the lock's code, after `k` increments. -/
def gOut (ids : Array (BlockId × BlockId)) (rp : Res) (k : Nat) : Gh :=
  (⟨.out, rp, rnil⟩, .work ids k)

/-- A thread in `work` that holds the mutex and the counter `rL`, after `k` increments. -/
def gHold (ids : Array (BlockId × BlockId)) (rp : Res) (k : Nat) (rL : Res) : Gh :=
  (⟨.holds, rp, rL⟩, .work ids k)

/-! The ghost values of the lock's product (`rfl`), for the walks of `work`. -/
theorem set_out (rp : Res) (k : Nat) (rL : Res) :
    (L Lo).set (gOut ids rp k) .holds rL = gHold ids rp k rL := rfl
theorem set_hold (rp : Res) (k : Nat) (rL : Res) :
    (L Lo).set (gHold ids rp k rL) .out rnil = gOut ids rp k := rfl
theorem ph_out (rp : Res) (k : Nat) : (L Lo).ph (gOut ids rp k) = .out := rfl
theorem ph_hold (rp : Res) (k : Nat) (rL : Res) : (L Lo).ph (gHold ids rp k rL) = .holds := rfl
theorem setPart_out (rp r : Res) (k : Nat) : (L Lo).setPart (gOut ids rp k) r = gOut ids r k := rfl
theorem setPart_hold (rp r : Res) (k : Nat) (rL : Res) :
    (L Lo).setPart (gHold ids rp k rL) r = gHold ids r k rL := rfl

/-- `lock` takes two of the turns that thread `t` has left before its increment `k + 1`. -/
theorem part_lock {rp : Res} {k : Nat} (hk : k < 2) :
    (L Lo).part (gOut ids (rp.addTurns (Lo.left k)) k) = rp.addTurns (Lo.held k + Lo.tn 2) := by
  show rp.addTurns _ = _
  rw [Layout.held, ← tn_add, Layout.left]; congr 2; omega

/-- `unlock` takes two of the holder's turns. -/
theorem part_unlock {rp rL : Res} {k : Nat} (hk : k < 2) :
    (L Lo).part (gHold ids (rp.addTurns (Lo.held k)) (k + 1) rL) =
      rp.addTurns (Lo.left (k + 1) + Lo.tn 2) := by
  show rp.addTurns _ = _
  rw [Layout.left, ← tn_add, Layout.held]; congr 2; omega

/-- **Thread `t` is in `work` after `k` increments**, out of the lock's code, with the plain part `rp`
and the turns that its increments left need; it has given up no turn since its last stop. -/
def AtWork (Lo : Layout) (workOf : Tgt → Option Ptr) (ids : Array (BlockId × BlockId)) (rp : Res)
    (t : ThreadId) (k : Nat) (G : ThreadId → Gh) (m : Mem) : Prop :=
  (proto Lo workOf).inv (upd G t (gOut ids (rp.addTurns (Lo.left k)) k)) m ∧
    (proto Lo workOf).TurnsLe ((L Lo).part (gOut ids (rp.addTurns (Lo.left k)) k))
      ((L Lo).part (G t))

/-- `AtWork` in a protocol that counts no turns. -/
theorem atWork_free (h : Lo.counts = false) {rp : Res} {t : ThreadId} {k : Nat}
    {G : ThreadId → Gh} {m : Mem} :
    AtWork Lo workOf ids rp t k G m ↔ (proto Lo workOf).inv (upd G t (gOut ids rp k)) m := by
  have hl : Lo.left k = 0 := by simp [Layout.left, Layout.tn, h]
  have hc : (proto Lo workOf).cost = none := by simp [proto, h]
  simp only [AtWork, hl, Res.addTurns_zero, Proto.TurnsLe, hc, true_or, and_true]

/-! The protocol's facts for the holder's increment (`FLock.Fits.wp_hold` in the walk of `work`):
the counter's bound and next value (forward facts of the shape), the shape and `U` at the next
place. -/

/-- The counter is at most 4 (each thread adds at most 2). -/
theorem sum_le4 {X : ThreadId → Ph} {m : Mem} (h : Shape X m) : sum X ≤ 4 := by
  obtain ⟨-, ⟨-, h0, h1⟩ | ⟨-, h0, ⟨_, -, h1⟩, -⟩⟩ := h
  · unfold sum; rw [h0, h1 1 (Nat.le_refl _)]; decide
  have c0 : (X 0).count ≤ 2 := by
    rcases h0 with h0 | ⟨k, hk, h0⟩
    · rw [h0]; decide
    · rw [h0]; exact hk
  have c1 : (X 1).count ≤ 2 := by
    rcases h1 with h1 | ⟨k, hk, h1⟩
    · rw [h1]; decide
    · rw [h1]; exact hk
  unfold sum; omega

/-- One more increment of thread `t` at `work k`: the sum is one more. -/
theorem sum_next {X : ThreadId → Ph} {m : Mem} {t k : Nat} (h : Shape (upd X t (.work ids k)) m) :
    sum (upd X t (.work ids (k + 1))) = sum (upd X t (.work ids k)) + 1 := by
  have := sum_succ (shape_work h (upd_self _ _ _)).1 (upd_self X t (.work ids k))
  rwa [upd_upd] at this

/-- The shape after an increment of thread `t` at `work k`, `k < 2`. -/
theorem shape_next {X : ThreadId → Ph} {m : Mem} {t k : Nat}
    (h : Shape (upd X t (.work ids k)) m) (hk : k < 2) : Shape (upd X t (.work ids (k + 1))) m := by
  have := shape_upd h (upd_self _ _ _) (k' := k + 1) (by omega) _ (.inl rfl)
  rwa [upd_upd] at this

/-- The holder's step keeps `U` (the obligation of `FLock.Fits.wp_hold`): the shape at
its new place `work k₁`. -/
theorem U_hold {G : ThreadId → Gh} {t : ThreadId} {k₀ k₁ : Nat} {rp rL r rX : Res} {hO : Heap}
    {m m' : Mem}
    (hsh : Shape (upd (fun u => (G u).2) t (.work ids k₁)) m)
    (hu : U Lo (upd G t (gHold ids rp k₀ rL)) rX m)
    (hs : FStepIn (rsum ((L Lo).wordR m) rX).owned m m' ((rsum ((L Lo).wordR m) rX).shared.inter hO)) :
    U Lo (upd (upd G t (gHold ids rp k₀ rL)) t (gHold ids rp k₁ r)) rX m' :=
  U_step hu hs.restX (by rw [upd_snd, upd_upd]; exact hsh)

/-! ## The steps of `work`

One iteration of `work` in terms of its places: `lock`, the store of the counter's next value, `unlock`. The protocol counts no
turns here (`hn`), as for the `std.Thread` program. -/

section WorkSteps

variable {ι : Type} (mi : MutexImpl Tgt ι)

/-- **`lock`** in `work` after `k` increments. -/
theorem wp_lock (hn : (proto Lo workOf).cost = none) (hLc : Lo.c = mi.c) {p : Ptr} (hp : p = (L Lo).ptr) (io : ι)
    (hgv : (proto Lo workOf).Gives (mi.env io)) {t : ThreadId} {G : ThreadId → Gh} {m : Mem} {d : Nat} {rp : Res} {k : Nat}
    (hpl : rp.Plain) (hi : (proto Lo workOf).inv (upd G t (gOut ids rp k)) m) :
    (proto Lo workOf).WP t (mi.lock p io) (fun _ G' m' d' => d' < d ∧ m'.current = t ∧
      ∃ rL, (proto Lo workOf).inv (upd G' t (gHold ids rp k rL)) m') G m d :=
  mi.lock_wp fits hn hp hLc t (gOut ids rp k) rfl trivial trivial hpl io hgv G m d hi

/-- **The holder's store of the counter's next value**: its increment `k + 1`. -/
theorem wp_incr (hn : (proto Lo workOf).cost = none) {p : Ptr} (hp : p = Lo.st.ptr.add (Lo.mo + 4)) {v : BitVec 32} {t : ThreadId} {G : ThreadId → Gh}
    {m : Mem} {d : Nat} {rp rL : Res} {k : Nat} (hk : k < 2)
    (hv : v = BitVec.ofNat 32 (sum (upd (fun u => (G u).2) t (.work ids k)) + 1))
    (hi : (proto Lo workOf).inv (upd G t (gHold ids rp k rL)) m) (hc : m.current = t) :
    (proto Lo workOf).WP t (ConcM.liftMem (store 4 p v)) (fun _ G' m' d' => d' ≤ d ∧ m'.current = t ∧
      ∃ rL', (proto Lo workOf).inv (upd G' t (gHold ids rp (k + 1) rL')) m') G m d := by
  subst hp hv
  have hX : ∀ g : Gh, (fun u => (upd G t g u).2) = upd (fun u => (G u).2) t g.2 := fun g => upd_snd _ _ _
  obtain ⟨_, -, hu₀⟩ := id hi
  have hsh := hu₀.shape
  rw [hX] at hsh
  refine fits.wp_hold (g' := gHold ids rp (k + 1)) hi hc (by rw [upd_self]; rfl)
    (Pa := up (pts (Lo.st.ptr.add (Lo.mo + 4)) 4 (BitVec.ofNat 32 (sum (upd (fun u => (G u).2) t (.work ids k))))))
    (Qa := fun _ => up (pts (Lo.st.ptr.add (Lo.mo + 4)) 4
      (BitVec.ofNat 32 (sum (upd (fun u => (G u).2) t (.work ids k)) + 1))))
    (by fsym) (fun r hr => ?_) (fun _ r hr => ?_) (fun r => by rw [upd_self]; exact ⟨rfl, rfl, rfl⟩)
    (fun rX m' r _ hu _ hs _ _ => U_hold (shape_next hsh hk) hu hs)
    (fun _ m' r hc' _ _ hi' => ⟨Nat.le_refl _, hc', r, by rwa [upd_upd] at hi'⟩) (.inr hn)
  · have hr' : R Lo (fun u => (upd G t (gHold ids rp k rL) u).2) r := hr
    rw [hX] at hr'; exact hr'
  · show R Lo (fun u => (upd (upd G t (gHold ids rp k rL)) t (gHold ids rp (k + 1) r) u).2) r
    rw [upd_upd, hX]
    show up (pts _ 4 (BitVec.ofNat 32 (sum (upd (fun u => (G u).2) t (.work ids (k + 1)))))) r
    rw [sum_next hsh]; exact hr

/-- **`unlock`** in `work` after `k` increments. -/
theorem wp_unlock (hn : (proto Lo workOf).cost = none) (hLc : Lo.c = mi.c) {p : Ptr} (hp : p = (L Lo).ptr) (io : ι)
    (hgv : (proto Lo workOf).Gives (mi.env io)) {t : ThreadId} {G : ThreadId → Gh} {m : Mem} {d : Nat} {rp rL : Res}
    {k : Nat} (hpl : rp.Plain) (hi : (proto Lo workOf).inv (upd G t (gHold ids rp k rL)) m) (hc : m.current = t) :
    (proto Lo workOf).WP t (mi.unlock p io) (fun _ G' m' d' => d' ≤ d ∧ m'.current = t ∧
      (proto Lo workOf).inv (upd G' t (gOut ids rp k)) m') G m d :=
  mi.unlock_wp fits hn hp hLc t (gHold ids rp k rL) rfl trivial (mi.unlock_unmetered_pre _ _ hpl.unmetered) io hgv G m d
    hi hc

end WorkSteps

/-! ## `main`'s start -/

/-- The start: no thread. -/
def G0 : ThreadId → Gh := fun _ => (⟨.gone, rnil, rnil⟩, .none)

/-- `main` before its spawn. -/
def gPre (rp : Res) : Gh := (⟨.out, rp, rnil⟩, .pre)

/-- `main` at its join. -/
def gJoin (rp : Res) : Gh := (⟨.out, rp, rnil⟩, .joins)

/-- The `Counter`'s bytes `bs` in three parts: `io`, the mutex, the counter. -/
theorem split3 {A : Nat} {bs : Array Byte} {r : Res} (hs : bs.size = Lo.size)
    (h : up (bytesAt Lo.st.ptr A Lo.size .stack bs) r) :
    (up (bytesAt Lo.st.ptr A Lo.size .stack (bs.extract 0 Lo.io)) ⋆
      (up (bytesAt (Lo.st.ptr.add Lo.io) A Lo.size .stack
          ((bs.extract Lo.io bs.size).extract 0 4)) ⋆
       up (bytesAt ((Lo.st.ptr.add Lo.io).add 4) A Lo.size .stack
        ((bs.extract Lo.io bs.size).extract 4 (bs.extract Lo.io bs.size).size)))) r := by
  have hok := Lo.ok
  exact sep_mono_right (fun _ h => up_sep ⟨bytesAt_split h.1 (k := 4) (by simp; omega), h.2⟩)
    (up_sep ⟨bytesAt_split h.1 (k := Lo.io) (by omega), h.2⟩)

theorem sep_start {I W C b pl : FAssn} {r : Res} (h : (((I ⋆ (W ⋆ C)) ⋆ b) ⋆ pl) r) :
    ((pl ⋆ (C ⋆ W)) ⋆ (I ⋆ b)) r := by
  have e : (((I ⋆ (W ⋆ C)) ⋆ b) ⋆ pl) = ((pl ⋆ (C ⋆ W)) ⋆ (I ⋆ b)) := by ac_rfl
  rw [e] at h; exact h

theorem sep_word {I W C b pl : FAssn} {r : Res} (h : ((pl ⋆ (C ⋆ W)) ⋆ (I ⋆ b)) r) :
    ((W ⋆ b) ⋆ (C ⋆ (I ⋆ pl))) r := by
  have e : ((pl ⋆ (C ⋆ W)) ⋆ (I ⋆ b)) = ((W ⋆ b) ⋆ (C ⋆ (I ⋆ pl))) := by ac_rfl
  rw [e] at h; exact h

/-- **Before the spawn**: `main` owns the `Counter` after its stores (the bytes `bs`, whose mutex
and counter are 0, and `io`), with its extent; the program's globals are in the rest (`hB`). It
gives `io` and the extent to the protocol's rest (`FOwned.give`), and the mutex and the counter to
the lock (`FLock.Inv.make`). The rest of its resource (`Pl`) remains in its caller part. -/
theorem inv_start {Pl : FAssn} {m : Mem} {r rB : Res} {A : Nat} {bs : Array Byte}
    (hB : Backdrop Lo.env rB)
    (ho : FOwned (upd (fun _ => rnil) 0 r) rB m)
    (hF : ((up (bytesAt Lo.st.ptr A Lo.size .stack bs) ⋆ bext Lo.b Lo.size .stack) ⋆ Pl) r)
    (hs : bs.size = Lo.size) (hio : Lo.io = Lo.mo)
    (hW : (bs.extract Lo.io bs.size).extract 0 4 = Enc.encode (0 : BitVec 32))
    (hC : (bs.extract Lo.io bs.size).extract 4 (bs.extract Lo.io bs.size).size =
      Enc.encode (0 : BitVec 32))
    (hIo : Lo.ioB (bs.extract 0 Lo.io))
    (hA : A % Lo.align = 0) (hth : m.threads = #[{ spawner := 0, joined := true, tls := ids }])
    (hat : m.atomics = #[]) (hq : m.waiters = #[]) :
    ∃ rp, Pl rp ∧ (proto Lo workOf).inv (upd G0 0 (gPre rp)) m := by
  have hok := Lo.ok
  have hA4 : A % 4 = 0 := StructLo.mod_of_dvd (S := Lo.st) hok.2.2.2.2 hA
  have h1 : m.threads.size = 1 := by rw [hth]; rfl
  have ht : 0 < m.threads.size := by rw [h1]; decide
  have hs4 : (Enc.encode (0 : BitVec 32)).size = 4 := LawfulEnc.size_encode _
  have hpW : Lo.st.ptr.add Lo.io = Lo.st.ptr.add Lo.mo := by rw [hio]
  have hpC : (Lo.st.ptr.add Lo.io).add 4 = Lo.st.ptr.add (Lo.mo + 4) := by
    simp only [Layout.st, Ptr.add, hio]; congr 1
  have hF' := sep_start (sep_mono_left (fun _ h => sep_mono_left (fun _ h => split3 hs h) h) hF)
  rw [hW, hC, hpC, hpW] at hF'
  obtain ⟨_, rIO, hd, rfl, ⟨rp, _, hdP, rfl, hp, ⟨rC, rW, hdCW, rfl, hC₁, hW₁⟩⟩, hIO⟩ := hF'
  refine ⟨rp, hp, ?_⟩
  -- the word's block and bytes
  have hown0 := sep_word (show ((Pl ⋆ (up (bytesAt (Lo.st.ptr.add (Lo.mo + 4)) A Lo.size .stack
      (Enc.encode (0 : BitVec 32))) ⋆ up (bytesAt (Lo.st.ptr.add Lo.mo) A Lo.size .stack
      (Enc.encode (0 : BitVec 32))))) ⋆
      (up (bytesAt Lo.st.ptr A Lo.size .stack (bs.extract 0 Lo.io)) ⋆
      bext Lo.b Lo.size .stack)) (upd (fun _ => rnil) 0 (rsum (rsum rp (rsum rC rW)) rIO) 0) by
    rw [upd_self]; exact ⟨_, _, hd, rfl, ⟨_, _, hdP, rfl, hp, ⟨_, _, hdCW, rfl, hC₁, hW₁⟩⟩, hIO⟩)
  obtain ⟨blk, hblk, hl, hA', hS', hK', hx⟩ :=
    ho.bytesOf ht (rfl : (Lo.st.ptr.add Lo.mo).block = some Lo.b) (by rw [hs4]; decide) hown0
  replace hblk : m.blocks[Lo.b]? = some blk := hblk
  have hoff : (Lo.st.ptr.add Lo.mo).off.toNat = Lo.mo := by simp [Layout.st, Ptr.add]
  rw [hoff, hs4] at hx
  have h0 : (L Lo).U32 m 0 := by
    show (intOfBytes 32 (curBytes m Lo.b Lo.mo 4)).run = _
    unfold curBytes; rw [hblk]
    simp only [Option.map_some, Option.getD_some]
    rw [hx]; exact intOfBytes_rmw 0
  -- `io` and the extent to the rest
  obtain ⟨hrest, ho'⟩ := StructLo.IoRest.start (S := Lo.st) ht ho hd
    ⟨A, _, hA, by show _ = Lo.io; simp; omega, hIo, hIO⟩ hB
  have hGu : ∀ u, u ≠ 0 → upd G0 0 (gPre rp) u = G0 u := fun u h => upd_ne _ _ h
  have hjb : ∀ u, joinedB m u = false := by
    intro u; unfold joinedB
    by_cases hu : u = 0
    · subst hu; rw [hth]; rfl
    · have : m.threads.size ≤ u := by rw [h1]; unfold ThreadId at *; omega
      simp [Array.getElem?_eq_none this]
  refine ⟨rsum rIO rB, FLock.Inv.make (t := 0) (rL := rC) (rW := rW) ho' (hjb 0) ht (fun u hu => ?_)
    (by rw [upd_self, upd_self]; rfl)
    (by rw [upd_self]; exact hdP)
    hdCW (fun l => ?_) hW₁.2.1 hW₁.2.2
    (fun u => ?_) (fun u => ?_) ?_ ⟨blk, hblk, hl, by rw [hS']; show Lo.mo + 4 ≤ Lo.size; omega,
      by show (blk.addr + Lo.mo) % 4 = 0; rw [hA']; omega, by rw [hK']; decide,
      by rw [hK']; simp [BlockKind.mappedLo]⟩ h0 (by rw [hat]; simp)
      (LockWord.waiters_empty hq) ((allLe_of_one h1 (VClock.le_refl _)).on _), ?_⟩
  · rw [upd_ne _ _ hu]
    unfold FLock.own; rw [hGu u hu]; split <;> simp [G0, FLock.prod, rnil_rsum]
  · rw [up_bytesAt_some hW₁ rfl l, hoff, hs4]
    exact (L Lo).in_iff.symm
  · by_cases hu : u = 0
    · subst hu; rw [upd_self]; exact .inl ⟨.inl rfl, ht, hjb 0⟩
    · rw [hGu u hu]; exact .inr rfl
  · by_cases hu : u = 0
    · subst hu; rw [upd_self]; rfl
    · rw [hGu u hu]; rfl
  · -- the counter holds `0`
    show R Lo _ rC
    have hsum : sum (fun u => (upd G0 0 (gPre rp) u).2) = 0 := by
      show (upd G0 0 (gPre rp) 0).2.count + (upd G0 0 (gPre rp) 1).2.count = 0
      rw [upd_self, hGu 1 (by decide)]; rfl
    unfold R; rw [hsum]
    exact ⟨⟨A, Lo.size, .stack, Enc.encode (0 : BitVec 32), by simp [Layout.st, Ptr.add]; omega,
      LawfulEnc.size_encode _, LawfulEnc.decode_encode _, hC₁.1, by decide⟩, hC₁.2.1, hC₁.2.2⟩
  · refine ⟨⟨⟨ids, by rw [hth]; rfl⟩, .inl ⟨h1, by show (upd G0 0 (gPre rp) 0).2 = _; rw [upd_self]; rfl,
      fun u hu => ?_⟩⟩, fun e he hr => .inr fun u hu => ?_, hrest⟩
    · show (upd G0 0 (gPre rp) u).2 = _; rw [hGu u (by unfold ThreadId at *; omega)]; rfl
    · -- every access to `io` happened before `main`, which owned it
      obtain rfl : u = 0 := by rw [h1] at hu; omega
      have hx : rIO.heap (e.block, e.off) ≠ none := by
        obtain ⟨r₁, r₂, hd₁, rfl, h₁, -⟩ := hIO
        exact rsum_heap_ne_l ((up_bytesAt_some h₁ rfl (e.block, e.off)).mpr
          ⟨hr.1, by simp, by have : e.off < Lo.io := hr.2.2; simp [Layout.st, hs]; omega⟩)
      refine (ho.owns 0 ht).1 e he (.inl ⟨e.off, Nat.le_refl _, by have := hr.2.1; omega, ?_⟩)
      rw [upd_self]
      exact Res.excl_of_heap (rsum_heap_ne_r hx)

/-! ## The spawn, the ends -/

/-- **`main`'s spawn is charged** (`Charged.spawn`): it pays for the stop, and it keeps the kid's
turns until the spawn. -/
theorem charged_spawn {G : ThreadId → Gh} {m : Mem} {r : Res} {tgt : Tgt} (hr : plain r)
    (h0 : 0 < m.threads.size) (ht : Lo.tn 28 ≤ (G 0).1.part.turns) :
    (proto Lo workOf).Charged 0 (.spawn tgt) m.threads.size G
      (gPre (r.addTurns (Lo.left 0 + Lo.left 0))) := by
  rcases counts (Lo := Lo) (workOf := workOf) with ⟨hc, -⟩ | ⟨hC, hn⟩
  · exact .of_none hc
  · have hf : ∀ g : Gh, (proto Lo workOf).fin g → (L Lo).ph g = .gone := fun _ h => h.1
    refine .spawn hC.cost (hC.due_iff hf) h0 (j := 9) ?_ (fun h => nomatch h.1) ?_
    · show (r.addTurns (Lo.left 0 + Lo.left 0)).turns + 9 + 1 ≤ (G 0).1.part.turns
      rw [hn] at ht
      simp only [Layout.left, hn, Res.turns_addTurns, plain_turns hr]; omega
    · rintro g₀ ⟨-, rp, hp, rfl⟩
      refine ⟨fun h => (nomatch h.1), ?_, fun G m _ => ?_⟩
      · show (rp.addTurns (Lo.left 0)).turns ≤ 9
        simp only [Layout.left, hn, Res.turns_addTurns, plain_turns hp]; omega
      · rw [FLock.waits_new (by rfl)]; exact Nat.le_refl _

/-- **The spawn** after copying the caller's plain fragments: each thread retains its own
actual caller part and goes to `work 0`. -/
theorem inv_spawnParts {G : ThreadId → Gh} {m m' : Mem} {c : ThreadId} {rM rP : Res}
    (hP : rP.heap = FHeap.empty) (hi : (proto Lo workOf).inv G m) (hg : G 0 = gPre (rsum rM rP))
    (hf : (Thread.fork.run { m with current := 0 }).run = some (.ok (c, m'))) :
    c = 1 ∧ m'.current = 0 ∧
      (proto Lo workOf).inv (upd (upd G 1 (gOut #[] rP 0)) 0 (gOut #[] rM 0)) m' := by
  obtain ⟨rX, hL, hu⟩ := hi
  obtain ⟨h00, ⟨hs1, -, hnone⟩ | ⟨-, h0, -⟩⟩ := hu.shape
  rotate_left
  · exfalso
    have e : (G 0).2 = .pre := by rw [hg]; rfl
    rcases h0 with h0 | ⟨_, _, h0⟩ <;> (change (G 0).2 = _ at h0; rw [e] at h0; cases h0)
  have hcs : m.clocks.size = m.threads.size := hL.w.csize
  have hG1 : (G 1).2 = .none := hnone 1 (Nat.le_refl _)
  have hf' := hf
  rw [Proto.fork_run] at hf'
  simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at hf'
  obtain ⟨rfl, rfl⟩ := hf'
  have hX : ∀ u, (upd (upd G 1 (gOut #[] rP 0)) 0 (gOut #[] rM 0) u).2 =
      if u = 0 then .work #[] 0 else if u = 1 then .work #[] 0 else (G u).2 := fun u => by
    unfold upd; split
    · rfl
    · split <;> rfl
  have hL' := hL.fork (t := 0) (g₁ := gOut #[] rM 0) (g₀ := gOut #[] rP 0) (gt := false)
    (by rw [hg]; rfl) hf (by rw [hg]; rfl)
    (by show rM.heap.Disjoint rP.heap; rw [hP]; exact FHeap.disjoint_empty _) rfl rfl
    rfl rfl fun r hR => by
      have hR' : R Lo (fun u => (G u).2) r := hR
      show R Lo (fun u => (upd (upd G m.threads.size (gOut #[] rP 0)) 0 (gOut #[] rM 0) u).2) r
      rw [hs1]
      have e : sum (fun u => (upd (upd G 1 (gOut #[] rP 0)) 0 (gOut #[] rM 0) u).2) =
          sum fun u => (G u).2 := by
        show (upd (upd G 1 (gOut #[] rP 0)) 0 (gOut #[] rM 0) 0).2.count +
          (upd (upd G 1 (gOut #[] rP 0)) 0 (gOut #[] rM 0) 1).2.count = (G 0).2.count + (G 1).2.count
        rw [hX, hX, hg, hG1]; rfl
      unfold R at hR' ⊢; rw [e]; exact hR'
  rw [hs1] at hL' ⊢
  refine ⟨rfl, rfl, rX, hL', ⟨⟨?_, .inr ⟨by simp [hs1],
      .inr ⟨0, by decide, by dsimp only; rw [hX]; rfl⟩,
      ⟨#[], ?_, .inr ⟨0, by decide, by dsimp only; rw [hX]; rfl⟩⟩, fun u hu => ?_⟩⟩, ?_, hu.rest⟩⟩
  · simp only [Array.getElem?_push]; rw [ite_eq_right (by omega)]; exact h00
  · simp only [Array.getElem?_push, hs1, ↓reduceIte]; rfl
  · dsimp only
    rw [hX, ite_eq_right (by unfold ThreadId at *; omega),
      ite_eq_right (by unfold ThreadId at *; omega)]
    exact hnone u (by unfold ThreadId at *; omega)
  · obtain ⟨hcl, hcn, -⟩ := Conc.fork_clocks (cs := m.clocks) (t := 0) (by rw [hcs, hs1]; decide)
    exact hu.io.fork (t := 0) (by rw [hs1]; decide) (by simp)
      (fun u hu => hcl u (by rw [hcs]; exact hu)) (by rw [← hcs]; exact hcn) fun _ he _ => he

/-- `main` duplicates its real plain mode before the native fork and gives `j` of its turns to the
kid. No held resource or protocol rest is borrowed, and `main` retains the rest of its original caller
part. -/
theorem inv_spawn {G : ThreadId → Gh} {m m' : Mem} {c : ThreadId} {rM : Res} {n j : Nat}
    (hp : rM.Plain) (hi : (proto Lo workOf).inv G m) (hg : G 0 = gPre (rM.addTurns (n + j)))
    (hf : (Thread.fork.run { m with current := 0 }).run = some (.ok (c, m'))) :
    c = 1 ∧ m'.current = 0 ∧ ∃ rP, plain rP ∧
      (proto Lo workOf).inv
        (upd (upd G 1 (gOut #[] (rP.addTurns j) 0)) 0 (gOut #[] (rM.addTurns n) 0)) m' := by
  obtain ⟨rX, hL, hu⟩ := hi
  have hL₀ : (L Lo).Inv (upd G 0 (G 0)) rX { m with current := 0 } := by
    rw [upd_same]; exact hL.cur 0
  have hsplit : EUpd (fun r => r = (L Lo).part (G 0))
      ((fun r => r = rM.addTurns n) ⋆ (plain ⋆ turns j)) := by
    refine (EUpd.plain_split (P := fun r => r = (L Lo).part (G 0)) fun r hr => by
      rw [hr, hg]; exact Res.addTurns_plain.mpr hp).trans (.of_imp fun r h => ?_)
    refine sep_mono_right (fun _ => sep_comm) (sep_assoc (sep_mono_left (fun r hr => ?_) h))
    have h0 := rM.addTurns_sep (n + j)
    rw [turns_add] at h0
    rw [show r = rM.addTurns (n + j) by rw [hr, hg]; rfl]
    exact sep_mono_left (fun _ => Res.eq_addTurns) (sep_assoc' h0)
  obtain ⟨r, ⟨r₁, r₂, hd, rfl, rfl, ⟨rP, rT, hdP, e, hpP, hT⟩⟩, hL'⟩ :=
    hL₀.eupdPart (proto Lo workOf) rfl (by rw [hg]; exact fun h => nomatch h) hsplit
  obtain rfl : r₂ = rP.addTurns j := Res.eq_addTurns ⟨rP, rT, hdP, e, rfl, hT⟩
  have hu₀ : U Lo G rX { m with current := 0 } := ⟨hu.shape, hu.io, hu.rest⟩
  have hG' : upd G 0 ((L Lo).setPart (G 0) (rsum (rM.addTurns n) (rP.addTurns j))) 0 =
      gPre (rsum (rM.addTurns n) (rP.addTurns j)) := by
    rw [upd_self, hg]; rfl
  obtain ⟨hc, hcur, hi'⟩ := inv_spawnParts (rM := rM.addTurns n) (rP := rP.addTurns j)
    (plain_ghost hpP).1 ⟨rX, by simpa only [upd_same] using hL', U_part hu₀⟩ hG' hf
  refine ⟨hc, hcur, rP, hpP, ?_⟩
  rwa [upd_comm G _ _ (by decide : (0 : ThreadId) ≠ 1), upd_upd] at hi'

/-- `main`'s ghost values at the start, with its turns: nine for its own `work` and join, nine for the
kid, nine that pay for the kid's until the spawn, and one for the spawn. -/
def GS (Lo : Layout) : ThreadId → Gh :=
  upd G0 0 (⟨.gone, rnil.addTurns (Lo.tn 28), rnil⟩, .none)

/-- **`main`'s spawn from its start**, with and without a turn cost: the protocol starts
(`inv_start`), `main` pays (`charged_spawn`), and both threads are in `work`
(`inv_spawn`). -/
theorem wp_spawn {σ : Type} {s : σ} {tgt : Tgt} {m : Mem} {n : Nat} {r rB : Res} {A : Nat}
    {bs : Array Byte} (hw : workOf tgt = some Lo.st.ptr) (hcur : m.current = 0)
    (hB : Backdrop Lo.env rB) (ho : FOwned (upd (fun _ => rnil) 0 r) rB m)
    (hF : ((up (bytesAt Lo.st.ptr A Lo.size .stack bs) ⋆ bext Lo.b Lo.size .stack) ⋆
      (plain ⋆ turns (Lo.tn 28))) r)
    (hs : bs.size = Lo.size) (hio : Lo.io = Lo.mo)
    (hW : (bs.extract Lo.io bs.size).extract 0 4 = Enc.encode (0 : BitVec 32))
    (hC : (bs.extract Lo.io bs.size).extract 4 (bs.extract Lo.io bs.size).size =
      Enc.encode (0 : BitVec 32))
    (hIo : Lo.ioB (bs.extract 0 Lo.io))
    (hA : A % Lo.align = 0) (hth : m.threads = #[{ spawner := 0, joined := true, tls := ids }])
    (hat : m.atomics = #[]) (hq : m.waiters = #[])
    {Q : Except ErrName ThreadId × σ → (ThreadId → Gh) → Mem → Nat → Prop}
    (h : ∀ k G₁ m' rM, n = k + 1 → rM.Plain → m'.current = 0 → AtWork Lo workOf #[] rM 0 0 G₁ m' →
      Q (.ok 1, s) G₁ m' k) :
    (proto Lo workOf).WP 0 ((spawnC tgt : CM Tgt σ (Except ErrName ThreadId)).run s) Q (GS Lo) m
      n := by
  refine WP.spawnC_after_charged fun k hk => ?_
  obtain ⟨_, ⟨rM, rT, hd, rfl, hM, hT⟩, hi⟩ :=
    inv_start (workOf := workOf) hB ho hF hs hio hW hC hIo hA hth hat hq
  rw [Res.eq_addTurns (r := rM) ⟨rM, rT, hd, rfl, rfl, hT⟩] at hi
  have hle : Lo.left 0 + Lo.left 0 ≤ Lo.tn 28 := by
    unfold Layout.left Layout.tn; split <;> decide
  have hi := fits.dropTurns hi rfl (fun h => nomatch h) hle (.inr hcur)
  refine ⟨gPre (rM.addTurns (Lo.left 0 + Lo.left 0)), by rw [GS, upd_upd]; exact hi,
    charged_spawn hM (by rw [hth]; exact Nat.one_pos)
      (by simp only [GS, upd_self, Res.turns_addTurns]; exact Nat.le_add_left _ _),
    fun G₁ m₁ hg hi₁ => ⟨⟨_, hw, rM, hM, rfl⟩, fun child m' hf => ?_⟩⟩
  obtain ⟨rfl, hc', rP, hP, hi'⟩ := inv_spawn (Res.plain_of hM) hi₁ hg hf
  refine ⟨_, ⟨hw, rP, hP, rfl⟩, h k _ m' rM hk (Res.plain_of hM) hc' ⟨hi', .inr ?_⟩⟩
  rw [upd_ne _ _ (by decide : (0 : ThreadId) ≠ 1), hg]
  show (rM.addTurns _).turns ≤ (rM.addTurns _).turns
  simp only [Res.turns_addTurns]; omega

/-- **`main`'s join call** at the end of `work`: it consumes the kid's handle (`Shape`). -/
theorem Shape.claim {X : ThreadId → Ph} {m : Mem} {rec : ThreadRec} (h : Shape X m)
    (hx : X 0 = .work ids 2) (hc : m.current = 0) (hr : m.threads[1]? = some rec) :
    Shape (upd X 0 .joins) (m.claimed 1 rec) := by
  obtain ⟨h00, ⟨-, h0, -⟩ | ⟨hs, -, ⟨tls, hr1, h1⟩, h2⟩⟩ := h
  · rw [h0] at hx; cases hx
  refine ⟨by rw [claimed_ne (by decide)]; exact h00, .inr ⟨by simp [hs], .inl (upd_self ..),
    ⟨tls, ?_, ?_⟩, fun u hu => ?_⟩⟩
  · rw [claimed_rec hr, hc, upd_self]; rw [hr1] at hr; cases hr; rfl
  · rw [upd_ne _ _ (by decide)]; exact h1
  · rw [upd_ne _ _ (by unfold ThreadId at *; omega)]; exact h2 u hu

/-- **The kid's start** (`FLock.Fits.wp_tlsEnter`): the instances `ids'` of the program's
`threadlocal` globals are in its record. -/
theorem inv_setTls {G : ThreadId → Gh} {m : Mem} {k : Nat} {rp : Res}
    (hi : (proto Lo workOf).inv (upd G 1 (gOut #[] rp k)) m) (ids' : Array (BlockId × BlockId)) :
    (proto Lo workOf).inv (upd G 1 (gOut ids' rp k)) (m.setTls 1 ids') := by
  obtain ⟨rX, hiL, hU⟩ := hi
  have hx : (fun u => (upd G 1 (gOut #[] rp k) u).2) 1 = .work #[] k := by
    show (upd G 1 (gOut #[] rp k) 1).2 = _; rw [upd_self]; rfl
  have hR : ∀ r, R Lo (fun u => (upd G 1 (gOut #[] rp k) u).2) r →
      R Lo (fun u => (upd (upd G 1 (gOut #[] rp k)) 1 (gOut ids' rp k) u).2) r := fun r hR => by
    have hs : sum (fun u => (upd (upd G 1 (gOut #[] rp k)) 1 (gOut ids' rp k) u).2) =
        sum (fun u => (upd G 1 (gOut #[] rp k) u).2) := by
      rw [upd_snd]; unfold sum
      rw [upd_self, upd_ne _ _ (by decide : (0 : Nat) ≠ 1), hx]; rfl
    unfold R at hR ⊢; rw [hs]; exact hR
  have hl := hiL.ghost (t := 1) (g := gOut ids' rp k) (by rw [upd_self]; rfl) (.inl rfl)
    (by rw [upd_self]; rfl) rfl
    (fun _ => hiL.ht (by rw [upd_self]; exact (by decide : LPh.out ≠ LPh.gone))) hR
  rw [upd_upd] at hl
  refine ⟨rX, hl.setTls 1 ids' (shape_tls hU.shape hx), ?_, hU.io.setTls 1 ids', hU.rest⟩
  have := shape_setTls hU.shape hx ids'
  rw [upd_snd, upd_upd] at this
  rw [upd_snd]; exact this

/-- **A thread at the end of `work`**: `main` consumes the kid's handle and waits, the kid goes to its
end (`gone`). -/
theorem inv_end {G : ThreadId → Gh} {m m' : Mem} {t : ThreadId} {g : Gh} {rp : Res}
    (hi : (proto Lo workOf).inv (upd G t (gOut ids rp 2)) m)
    (hp : (t = 0 ∧ g = gJoin rp) ∨ (t = 1 ∧ g = (⟨.gone, rp, rnil⟩, .fin)))
    (hm : (t = 0 ∧ m.current = 0 ∧ ∃ rec, m.threads[1]? = some rec ∧ m' = m.claimed 1 rec) ∨
      (t = 1 ∧ m' = m)) :
    (proto Lo workOf).inv (upd G t g) m' := by
  obtain ⟨rX, hiL, hU⟩ := hi
  have hx : (fun u => (upd G t (gOut ids rp 2) u).2) t = .work ids 2 := by
    show (upd G t (gOut ids rp 2) t).2 = _; rw [upd_self]; rfl
  have hsum : sum (fun u => (upd (upd G t (gOut ids rp 2)) t g u).2) =
      sum (fun u => (upd G t (gOut ids rp 2) u).2) := by
    rw [upd_snd]; unfold sum
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [upd_self, upd_ne _ _ (by decide : (1 : Nat) ≠ 0)]; show 2 + _ = _; rw [hx]; rfl
    · rw [upd_self, upd_ne _ _ (by decide : (0 : Nat) ≠ 1)]; show _ + 2 = _; rw [hx]; rfl
  have hl := hiL.ghost (t := t) (g := g) (by rw [upd_self]; rfl)
    (by rcases hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
        · exact .inl rfl
        · exact .inr (.inl rfl))
    (by rw [upd_self]; rcases hp with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl)
    (by rcases hp with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl)
    (fun _ => hiL.ht (by rw [upd_self]; exact (by decide : LPh.out ≠ LPh.gone)))
    (fun r hR => by
      have hR' : R Lo (fun u => (upd G t (gOut ids rp 2) u).2) r := hR
      show R Lo _ r; unfold R at hR' ⊢; rw [hsum]; exact hR')
  rw [upd_upd] at hl
  rcases hm with ⟨rfl, hc, rec, hr, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨-, rfl⟩ | ⟨h, -⟩ := hp
    · have := hU.shape.claim hx hc hr
      rw [upd_snd, upd_upd] at this
      exact ⟨rX, hl.claim hr, by rw [upd_snd]; exact this, hU.io.claim, hU.rest⟩
    · cases h
  · obtain ⟨h, -⟩ | ⟨-, rfl⟩ := hp
    · cases h
    · have := shape_upd hU.shape hx (Nat.le_refl 2) .fin (.inr ⟨rfl, rfl⟩)
      rw [upd_snd, upd_upd] at this
      exact ⟨rX, hl, by rw [upd_snd]; exact this, hU.io, hU.rest⟩

/-- A thread at the end of `work` gives up its last turn for its last stop. -/
theorem dropLast {G : ThreadId → Gh} {m : Mem} {t : ThreadId} {r : Res}
    (hi : (proto Lo workOf).inv (upd G t (gOut ids (r.addTurns (Lo.left 2)) 2)) m)
    (hc : m.current = t) : (proto Lo workOf).inv (upd G t (gOut ids r 2)) m := by
  have := fits.dropTurns (b := 0) hi rfl (fun h => nomatch h) (Nat.zero_le _) (.inr hc)
  rwa [Res.addTurns_zero] at this

/-- **The kid's end** (`QEnd`): it is `gone` at `fin`, spawned no thread and pays its last turn if the
protocol counts them. Its part holds no read share (`hr`), so `main`'s join gathers none
(`FLock.Inv.join`). -/
theorem qend {G : ThreadId → Gh} {m : Mem} {d : Nat} {r : Res} (hr : ∀ l, r.shared l = none)
    (hw : AtWork Lo workOf ids r 1 2 G m) (hc : m.current = 1) :
    (proto Lo workOf).QEnd 1 () G m d := by
  obtain ⟨hi, ht⟩ := hw
  refine ⟨_, inv_end (dropLast hi hc) (.inr ⟨rfl, rfl⟩) (.inr ⟨rfl, rfl⟩), ⟨rfl, rfl, hr⟩, ?_⟩
  rcases counts (Lo := Lo) (workOf := workOf) with ⟨hc, -⟩ | ⟨hC, hn⟩
  · exact fun cr h => nomatch hc.symm.trans h
  · obtain ⟨_, -, hu⟩ := hi
    have h2 := (shape_work hu.shape (t := 1) (k := 2) (by
      show (upd G 1 _ 1).2 = _; rw [upd_self]; rfl)).2.1
    refine .pay hC.cost (by rw [h2]; decide) ?_
    have ht : (r.addTurns (Lo.left 2)).turns ≤ (G 1).1.part.turns :=
      ht.resolve_left fun h => nomatch h.symm.trans hC.cost
    simp only [Layout.left, hn, Res.turns_addTurns] at ht
    exact ht

/-! ## `main`'s join and free -/

/-- **`main`'s join is charged**: it pays with its last turn, and it is not due, since it is out of the
lock's code. -/
theorem charged_join {G : ThreadId → Gh} {m : Mem} {r : Res} (hw : AtWork Lo workOf ids r 0 2 G m) :
    (proto Lo workOf).Charged 0 (.join 1) m.threads.size G (gJoin r) := by
  obtain ⟨⟨_, -, hu⟩, ht⟩ := hw
  have h0 : 0 < m.threads.size := by
    rw [(shape_work hu.shape (t := 0) (k := 2) (by
      show (upd G 0 _ 0).2 = _; rw [upd_self]; rfl)).2.1]; decide
  rcases counts (Lo := Lo) (workOf := workOf) with ⟨hc, -⟩ | ⟨hC, hn⟩
  · exact .of_none hc
  · refine Covered.charged (.pay hC.cost h0 ?_) fun _ _ =>
      ⟨fun h => (nomatch h.1), fun G' _ hG _ hd => ?_⟩
    · have ht : (r.addTurns (Lo.left 2)).turns ≤ (G 0).1.part.turns :=
        ht.resolve_left fun h => nomatch h.symm.trans hC.cost
      simp only [Layout.left, hn, Res.turns_addTurns] at ht
      exact ht
    · exact absurd ((hC.due G' 0).mp hd.1) (by rw [hG]; exact FLock.not_acts_of_out rfl)

/-- **`main`'s join of the kid** at the end of its `work`: it consumes the handle and waits; then it
takes the counter (4) and the mutex's word back (`FLock.Inv.take`); every thread is joined, the
`Counter` is block 0 and every clock is below `main`'s. -/
theorem wp_join {σ : Type} {s : σ} {G : ThreadId → Gh} {m : Mem} {n : Nat} {rp : Res}
    (hw : AtWork Lo workOf ids rp 0 2 G m) (hcur : m.current = 0)
    {Q : Unit × σ → (ThreadId → Gh) → Mem → Nat → Prop}
    (h : ∀ k G₁ m' (own : ThreadId → Res) (rX r : Res), n = k + 1 → m'.current = 0 →
      FOwned (upd own 0 r) rX m' →
      ((fun r => r = own 0) ⋆ (up (pts (Lo.st.ptr.add (Lo.mo + 4)) 4 (BitVec.ofNat 32 4)) ⋆
        fun r => r = (L Lo).wordR m')) r →
      Lo.st.BlkOk m' → m'.ClocksLe → allConsumed m' → m'.threads.size = 2 →
      (∃ w, (L Lo).U32 m' (BitVec.ofNat 32 w)) → Q ((), s) G₁ m' k) :
    (proto Lo workOf).WP 0 ((joinC 1 : CM Tgt σ Unit).run s) Q G m n := by
  have hi := dropLast hw.1 hcur
  obtain ⟨tls₁, hr⟩ : ∃ tls, m.threads[1]? = some { spawner := 0, joined := false, tls } := by
    obtain ⟨_, -, hu⟩ := hi
    have hx : (fun u => (upd G 0 (gOut ids rp 2) u).2) 0 = .work ids 2 := by
      dsimp only; rw [upd_self]; rfl
    obtain ⟨-, ⟨-, h, -⟩ | ⟨-, -, ⟨tls, h, -⟩, -⟩⟩ := hu.shape
    · rw [h] at hx; cases hx
    · exact ⟨tls, by rw [h, hx]; rfl⟩
  refine WP.joinC_charged hr (handleOpen_own hr hcur.symm rfl) (by rw [hcur]; decide) fun k hk =>
    ⟨gJoin rp, inv_end hi (.inl ⟨rfl, rfl⟩) (.inl ⟨rfl, hcur, _, hr, rfl⟩), charged_join hw,
      fun G₁ m₁ hg hi₁ => ?_⟩
  obtain ⟨rX, hL, hu⟩ := hi₁
  obtain ⟨⟨tls₀, h00⟩, ⟨-, h0, -⟩ | ⟨hs2, -, ⟨tls, hr1, -⟩, -⟩⟩ := hu.shape
  · exfalso; change (G₁ 0).2 = _ at h0; rw [hg] at h0; cases h0
  refine ⟨fun _ => ⟨by show (0 : Nat) < 1; decide, by rw [hs2]; decide, ⟨rfl, rfl⟩,
    joinValid_main h00 rfl (hr1.trans (by dsimp only; rw [hg]; rfl))⟩,
    fun hfin m' hj => ?_⟩
  have hcs : m₁.clocks.size = 2 := by rw [hL.w.csize, hs2]
  have hcl := Mem.ClocksLe.join2 hj hcs
  obtain ⟨rec, -, -, hm'⟩ := join_eq hj
  have hc' : m'.current = 0 := by rw [hm']
  have hth : m'.threads = m₁.threads.set! 1 { rec with joined := true } := by rw [hm']
  have hs2' : m'.threads.size = 2 := by rw [hth, Array.size_set!, hs2]
  -- `main` takes the kid's entire actual caller part, including its copied plain fragments.
  let g := gJoin (rsum rp ((L Lo).own G₁ m₁ 1))
  have hX : (fun u => (upd G₁ 0 g u).2) = fun u => (G₁ u).2 := by
    rw [upd_snd, show g.2 = (G₁ 0).2 by rw [hg]; rfl]
    exact upd_same (fun u => (G₁ u).2) 0
  have hL' := hL.join (t := 0) (u := 1) (g := g) (by decide) (by decide) (by rw [hg]; rfl)
    hfin.1 hj (by rw [hg]; rfl) rfl rfl (fun r hR => by
      show R Lo (fun u => (upd G₁ 0 g u).2) r
      rw [hX]; exact hR)
    (.none fun l => .inr (hL.own_unshared
      (by rw [show (L Lo).ph (G₁ 1) = .gone from hfin.1]; rfl) hfin.2.2 l))
  have hF : (L Lo).Free (upd G₁ 0 g) := by
    intro u hu'
    by_cases h0 : u = 0
    · subst h0; simp only [FLock.pl, upd_self] at hu'; cases hu'
    · by_cases h1 : u = 1
      · subst h1; simp only [FLock.pl, upd_ne _ _ (by decide : (1 : ThreadId) ≠ 0)] at hu'
        rw [show (L Lo).ph (G₁ 1) = .gone from hfin.1] at hu'; cases hu'
      · have := (hL'.w.live u (LPh.ne_gone_of_held hu')).1
        rw [hs2'] at this; unfold ThreadId at *; omega
  have hall : ∀ u < m'.threads.size, VClock.le (m'.clocks[u]!) (m'.clocks[0]!) = true :=
    fun u hu' => by
      have := hcl u (by rw [hL'.w.csize]; exact hu'); rwa [hc'] at this
  obtain ⟨rL, hR, hsep, ho⟩ := hL'.take (t := 0) hF
    (by rw [upd_self]; exact (by decide : LPh.out ≠ LPh.gone)) hall
    (.of_R fun _ => .up _)
  have hR4 : up (pts (Lo.st.ptr.add (Lo.mo + 4)) 4 (BitVec.ofNat 32 4)) rL := by
    have hR' : R Lo (fun u => (upd G₁ 0 g u).2) rL := hR
    rw [hX] at hR'
    have h4 : sum (fun u => (G₁ u).2) = 4 := by
      show (G₁ 0).2.count + (G₁ 1).2.count = 4
      rw [hg, hfin.2.1]; rfl
    unfold R at hR'; rw [h4] at hR'; exact hR'
  refine h k G₁ m' _ rX _ hk hc' ho (sep_mono_right (fun _ h => sep_mono_left
    (fun r (h : r = rL) => by subst h; exact hR4) h) hsep) (hu.blk hL') hcl
    (allConsumed_join hj fun i hi hne => ⟨_, by
      obtain rfl : i = 0 := by unfold ThreadId at *; omega
      exact h00, rfl⟩) hs2' (by
      obtain ⟨w, -, hw, hz⟩ := hL'.w.word
      exact ⟨0, (L Lo).word_zero.mp (by rwa [hz.mpr hF] at hw)⟩)

/-- **`main`'s mutex and counter after its join** (`wp_join`): its block holds the mutex's word
`w` and the counter 4 at an address that is a multiple of 4, and an access by `main` to them
does not race (`main` owns their bytes). For a version whose `main` reads the whole `Counter`
(0.15.2). -/
theorem main_counter {own : ThreadId → Res} {rX r : Res} {m : Mem} {w : Nat}
    (ho : FOwned (upd own 0 r) rX m) (hc : m.current = 0) (ht : 0 < m.threads.size)
    (hp : ((fun r => r = own 0) ⋆ (up (pts (Lo.st.ptr.add (Lo.mo + 4)) 4 (BitVec.ofNat 32 4)) ⋆
      fun r => r = (L Lo).wordR m)) r) (hb : Lo.st.BlkOk m) (hw : (L Lo).U32 m (BitVec.ofNat 32 w)) :
    ∃ blk, m.blocks[Lo.b]? = some blk ∧ blk.live = true ∧ blk.bytes.size = Lo.size ∧
      blk.kind = .stack ∧ blk.addr % 4 = 0 ∧
      (intOfBytes 32 (blk.bytes.extract Lo.mo (Lo.mo + 4))).run = some (.ok (BitVec.ofNat 32 w)) ∧
      Enc.decode (blk.bytes.extract (Lo.mo + 4) (Lo.mo + 4 + 4)) = pure (BitVec.ofNat 32 4) ∧
      ∀ k, NoRace m Lo.b Lo.mo 8 k := by
  have hok := Lo.ok
  obtain ⟨blk, hblk, hl, hsz, hk⟩ := hb
  replace hblk : m.blocks[Lo.b]? = some blk := hblk
  replace hsz : blk.bytes.size = Lo.size := hsz
  obtain ⟨rR, -, -, hh⟩ := ho.part ht
  rw [upd_self] at hh
  have hp' := Zig.sep_comm hp
  obtain ⟨r₁₂, r₀, hd, e, ⟨r₁, r₂, hd', e', hpts, hr₂⟩, hr₀⟩ := hp'
  obtain ⟨⟨A, S, K, bs, hal, hbs, hdec, hbA, -⟩, hkn, hgh⟩ := hpts
  rw [e] at hh
  have hh₀ := Holds.split (r₁ := r₁₂) (r₂ := r₀) hd hh
  rw [e'] at hh₀
  have hh₁ := Holds.split (r₁ := r₁) (r₂ := r₂) hd' hh₀
  obtain ⟨b, blk', hpb, hblk', -, -, -, -, hA, -, hx⟩ :=
    hh₁.bytesAt_block (p := Lo.st.ptr.add (Lo.mo + 4)) ⟨hbA, hkn, hgh⟩ (by rw [hbs]; decide)
  obtain rfl : b = Lo.b := by cases hpb; rfl
  rw [hblk] at hblk'; cases hblk'
  have hoff : (Lo.st.ptr.add (Lo.mo + 4)).off.toNat = Lo.mo + 4 := by simp [Ptr.add]; omega
  have h4 : Enc.size (BitVec 32) = 4 := rfl
  rw [hoff, hbs, h4] at hx
  refine ⟨blk, hblk, hl, hsz, hk, by rw [hA]; rw [hoff] at hal; omega,
    ((L Lo).u32_bytes hblk).mp hw, by rw [hx]; exact hdec, fun k => ?_⟩
  -- `main` owns the word's and the counter's bytes
  refine Mem.Owns.noRace (h := (upd own 0 r 0).excl) (by rw [hc]; exact (ho.owns 0 ht).1)
    fun x h1 h2 => ?_
  have hne : ∀ {a b : Res} {l : Zig.Loc}, a.heap l ≠ none ∨ b.heap l ≠ none →
      (rsum a b).heap.erase l ≠ none := fun h => by
    simp only [FHeap.erase, FHeap.union_apply, ne_eq, Option.map_eq_none_iff,
      Option.or_eq_none_iff, not_and]
    rcases h with h | h
    · exact fun h' => absurd h' h
    · exact fun _ => h
  rw [upd_self, e, e']
  show (rsum (rsum r₁ r₂) r₀).excl (Lo.b, x) ≠ none
  refine Res.excl_of_erase (hne (.inl ?_))
  by_cases hx4 : x < Lo.mo + 4
  · have hcell : m.heap (Lo.b, x) ≠ none := by
      simp [Mem.heap, hblk, hl, hk, BlockKind.mappedLo]; omega
    refine rsum_heap_ne.mpr (.inr ?_)
    rw [hr₂]; exact cellsAt_some ((L Lo).in_iff.mpr ⟨rfl, h1, hx4⟩) hcell
  · refine rsum_heap_ne.mpr (.inl ?_)
    exact (up_bytesAt_some ⟨hbA, hkn, hgh⟩ (rfl : (Lo.st.ptr.add (Lo.mo + 4)).block = some Lo.b)
      (Lo.b, x)).mpr ⟨rfl, by rw [hoff]; omega, by rw [hoff, hbs, h4]; omega⟩

end MutexCounter
end Zig
