import Proofs.Iogroup.Lock
import ZigLean.Sep.Thread.ThreadFacts
import ZigLean.Sep.Mem.Local
import ZigLean.Sep.Sync.LockSteps
import ZigLean.Sep.Sync.LockGroup
import ZigLean.Conc.Share
import ZigLean.Conc.SpawnLemmas
import ZigLean.Conc.RunResult
import ZigLean.Witness
import ZigLean.Sep.Fsym.AutoWP

/-!
# `groupCounter` over all schedules

`groupCounter` runs three tasks in an `Io.Group` (`Group.async`); each task adds 1 to a counter
under an `Io.Mutex` (translated from Zig 0.16.0's std code). `Group.async` is an oracle choice
(`ZigLean/Conc/Spawn.lean`): the task gets its own thread, runs in `main` at once (eager), or is
deferred until `Group.await` (a gated thread). After `Group.await` the result is 3 under every
schedule and every choice (`groupCounter_spec`), and no schedule gives an error
(`groupCounter_safe`).

The proof is in the full-state concurrent separation logic (`docs/sep-threads.md`): the threads'
parts are full-state resources (`FOwned`), a thread's `MemM` step is a thread triple
(`FTTriple`), and the mutex is a lock that owns a resource (`ZigLean/Sep/Sync/Lock.lean`). The
client uses only the mutex contract (`MutexImpl`, `ZigLean/Sep/Sync/Mutex.lean`): `lock` and
`unlock` of this program's `Io.Mutex` are `ioMutex` (`Proofs/Iogroup/Lock.lean`). The mutex
(bytes 16..20 of the `Counter`, block 0) owns the counter (bytes 20..24, `R`), whose value is the
number of increments done. This file proves the rest:

- **Ghost values** (`Gh = FLG × Ph`): the lock's part, and where the thread is: `main` after `j`
  asyncs of which `k` made a task (`spawn j k`; the other `j - k` it ran itself) and at its joins
  (`joins i k`), a task before and after its increment. `main`'s eager increments count with the
  tasks' (`sum`).
- **Resources**: the protocol's rest frames `MainPart`, both blocks' extents and the `Io.Group`
  bytes, alongside `io` (0..16 of the `Counter`). The group's token is its last task (`UAt`,
  `inv_setGroup`); its operations and its tasks also record accesses to the group's bytes
  (`GroupCell`, `inv_records`). Each thread owns its real plain fragments in its caller part; a spawn
  copies them and a join transfers the actual child part.
  The tasks only
  read them (`FLock.Inv.recordX`), and they are read-shared (`ReadShared`).
- **The rest of the invariant** (`U`): the threads and the group's tasks (`Shape`), the read
  shares of `io`, the parts, `io` in the rest, and each joined task has ended and happened before
  `main` (`Jle`).
- **`main`**: before its first spawn it gives `io` to the rest (`FOwned.give`) and the mutex and
  the counter to the lock (`FLock.Inv.make`). `Group.async` is a spawn (`FLock.Inv.fork`), a
  deferred spawn, or `main`'s own `add`; `Group.await` joins the `k` tasks (`FLock.Inv.join`);
  then `main` takes the counter back (`FLock.Inv.take`) and reads 3.
-/

open Zig Zig.Conc Zig.Conc.Proto Zig.FAssn Iogroup

namespace Iogroup.GroupCounter

/-- Where a thread is, outside the lock's code. -/
inductive Ph where
  | none
  /-- `main` after `j` asyncs, `k` of which made a task (threads `1 … k`). -/
  | spawn (j k : Nat)
  /-- `main` after `Group.await` took its `k` tasks and `i` joins; `w`: it waits at the next one
  (it consumed the handle of task `i + 1`). -/
  | joins (i k : Nat) (w : Bool)
  /-- A task; `done`: it did its increment. -/
  | task (done : Bool)
  /-- A task that has ended. -/
  | fin

/-- The increments of a thread: one for a task that did its increment; for `main`, the asyncs
it ran itself. -/
def Ph.count : Ph → Nat
  | .spawn j k => j - k
  | .joins _ k _ => 3 - k
  | .task true | .fin => 1
  | _ => 0

/-- Who consumed the handle of thread `u ≥ 1`, at `main`'s place: `main`, for the tasks that it
joined and for the one it waits for. -/
def Ph.joinerOf : Ph → ThreadId → Option ThreadId
  | .joins i _ w, u => if u ≤ i + w.toNat then some 0 else Option.none
  | _, _ => Option.none

abbrev Gh := FLG × Ph

/-- The `Counter` (block 0). -/
def cPtr : Ptr := ⟨some 0, 0⟩

/-- The `Io.Group` (block 1). -/
def gPtr : Ptr := ⟨some 1, 0⟩

/-- The increments of `main` and of the tasks. -/
def sum (X : ThreadId → Ph) : Nat := (X 0).count + (X 1).count + (X 2).count + (X 3).count

/-- The sum reads only the threads 0 … 3. -/
theorem sum_congr {X X' : ThreadId → Ph} (h : ∀ u, u ≤ 3 → (X' u).count = (X u).count) :
    sum X' = sum X := by
  unfold sum
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)]

/-- The counter holds the increments of the tasks. -/
def R (X : ThreadId → Ph) : FAssn := up (pts (cPtr.add 20) 4 (BitVec.ofNat 32 (sum X)))

/-- The `Io.Mutex`: bytes 16..20 of the `Counter`. It owns the counter. -/
abbrev L : FLock Gh := FLock.prod 0 16 R

/-- The accesses to the bytes of `io` (0..16 of the `Counter`; a zero-length access touches
none). -/
def IoR (e : FootprintEntry) : Prop := e.block = 0 ∧ 0 < e.len ∧ e.off < 16

theorem covers_io : Covers IoR 0 0 16 := fun _ hb hl _ h2 => ⟨hb, hl, by omega⟩

/-- The tasks of the group after `j` tasks. -/
def grp (j : Nat) : Array (Ptr × GroupEntry) := (Array.range j).map fun i => (gPtr, .task (i + 1))

/-- The threads: `main` and its tasks (spawned or deferred, `gated`), which it spawned; a joined
task has ended. Before the `await` the group records the tasks; from its take on, the group records
no task, and `main` joins them in order. -/
def Shape (X : ThreadId → Ph) (m : Mem) : Prop :=
  m.threads[0]? = some { spawner := 0, joined := true } ∧
  (∀ u, 1 ≤ u → u < m.threads.size → ∃ jn gt,
    m.threads[u]? = some
      { spawner := 0, joined := jn, gated := gt, joiner := (X 0).joinerOf u } ∧
    (jn = true → X u = .fin) ∧ ((∃ d, X u = .task d) ∨ X u = .fin)) ∧
  (∀ u, m.threads.size ≤ u → X u = .none) ∧
  ((∃ j k, k ≤ j ∧ j ≤ 3 ∧ X 0 = .spawn j k ∧ m.threads.size = k + 1 ∧ m.groups = grp k ∧
      ∀ u, joinedB m u = false) ∨
   (∃ i k w, i ≤ k ∧ k ≤ 3 ∧ X 0 = .joins i k w ∧ m.threads.size = k + 1 ∧
      (∀ u, m.groups.any (·.2 == .task u) = false) ∧
      ∀ u, joinedB m u = true ↔ 1 ≤ u ∧ u ≤ i))

/-- The initial `Io.Group` (the model handle `Zig.IoGroup`). -/
def group0 : IoGroup := .init

theorem enc_group : (Enc.encode group0).size = 16 := LawfulEnc.size_encode group0

/-- The resource framed by the protocol: both extents and the group's bytes with the token `v`, at a
multiple of 8. -/
def MainPart (v : Option ThreadId) : FAssn :=
  bext 0 24 .stack ⋆ (bext 1 16 .stack ⋆ fun r => ∃ A' : Nat, A' % 8 = 0 ∧
    up (bytesAt gPtr A' 16 .stack (groupBytes v)) r)

/-- The protocol's own rest: `io`'s bytes and the resource `MainPart`. -/
def IoRest (v : Option ThreadId) (rX : Res) : Prop :=
  ∃ A bs, A % 8 = 0 ∧ bs.size = 16 ∧ Enc.decode bs = pure (⟨⟩ : Io) ∧
    (up (bytesAt cPtr A 24 .stack bs) ⋆ MainPart v) rX

/-- A joined task has ended, and its clock happened before `main`'s. -/
def Jle (G : ThreadId → Gh) (m : Mem) : Prop :=
  ∀ v, joinedB m v = true → (G v).1.ph = .gone ∧ VClock.le (m.clocks[v]!) (m.clocks[0]!) = true

/-- The tasks that the group has had: every thread but `main`. -/
def kids (m : Mem) : List ThreadId := List.range' 1 (m.threads.size - 1)

/-- The rest of the invariant (module doc), when the group has the token `v`. -/
structure UAt (v : Option ThreadId) (G : ThreadId → Gh) (rX : Res) (m : Mem) : Prop where
  shape : Shape (fun u => (G u).2) m
  io : ReadShared IoR m
  rest : IoRest v rX
  jle : Jle G m
  grp : GroupCell gPtr 0 (kids m) m

/-- The rest of the invariant: the group's token is its last task. -/
abbrev U (G : ThreadId → Gh) (rX : Res) (m : Mem) : Prop := UAt (kids m).getLast? G rX m

/-- The invariant when the group has the token `v`. -/
def InvAt (v : Option ThreadId) (G : ThreadId → Gh) (m : Mem) : Prop :=
  ∃ rX, L.Inv G rX m ∧ UAt v G rX m

/-- The protocol, in strict mode. -/
def proto : Proto Tgt Gh where
  inv G m := ∃ rX, L.Inv G rX m ∧ U G rX m
  init tgt g := match tgt with
    | .add_task gr p => gr = gPtr ∧ p = cPtr ∧
        ∃ rp, plain rp ∧ g = (⟨.out, rp, rnil⟩, .task false)
  fin g := g.1.ph = .gone ∧ g.2 = .fin ∧ ∀ l, g.1.part.shared l = none
  strict := true
  spawnFails := true
  joins g := g.1.ph = .out ∧ ((∃ i k, g.2 = .joins i k true) ∨ g.2 = .task false)

/-- Join before free: block 0 (the `Counter`, with the read-shared `io`) is freed, and every
access to `io` happened before `main` (`ZigLean/Conc/Share.lean`'s `RegionOwned`). -/
def Reclaimed (m : Mem) : Prop :=
  (∃ blk, m.blocks[0]? = some blk ∧ blk.live = false) ∧ RegionOwned IoR m (m.clocks[0]!)

/-- `main`'s post: the result, all tasks joined, and `io` reclaimed. -/
def QM : Except ErrName (BitVec 32) → (ThreadId → Gh) → Mem → Nat → Prop :=
  fun v _ m _ => v = .ok 3 ∧ allConsumed m ∧ Reclaimed m

/-- The group's bytes are in the protocol's rest. -/
theorem rest_group {v : Option ThreadId} {rX : Res} (h : IoRest v rX) :
    ∃ rG, GroupRes gPtr v rG ∧ ∀ l, rG.heap l ≠ none → rX.heap l = rG.heap l := by
  obtain ⟨A, bs, -, -, -, rIO, _, hd, rfl, -, r0, _, -, rfl, h0, r1, rG, -, rfl, h1, A', hA', hG⟩ := h
  refine ⟨rG, .of_bytes hG (by simpa [gPtr] using hA') (by decide), fun l hl => ?_⟩
  obtain rfl := bauth_eq h0
  obtain rfl := bauth_eq h1
  have hIO : rIO.heap l = none := (hd l).resolve_right (by
    simp only [FHeap.union_apply, FHeap.empty, Option.none_or]; exact hl)
  simp [FHeap.union_apply, hIO]

/-- A byte of the group is a byte of the protocol's rest. -/
theorem rest_group_at {v : Option ThreadId} {rX : Res} (h : IoRest v rX) (l : Loc)
    (hl : GroupAt gPtr l) : rX.heap l ≠ none := by
  obtain ⟨rG, hG, hsub⟩ := rest_group h
  rw [hsub l (hG.cell l hl)]; exact hG.cell l hl

/-- The protocol's rest with another token of the group. -/
theorem rest_setGroup {v : Option ThreadId} {rX : Res} (h : IoRest v rX) (v' : Option ThreadId) :
    IoRest v' (rX.setGroup gPtr v') := by
  obtain ⟨A, bs, hA, hbs, hdec, r₁, _, hd₁, rfl, h₁, r₂, _, hd₂, rfl, h₂, r₃, rG, hd₃, rfl, h₃,
    A', hA', hG⟩ := h
  have e : ∀ w : Option ThreadId, (up (bytesAt cPtr A 24 .stack bs) ⋆ (bext 0 24 .stack ⋆
      (bext 1 16 .stack ⋆ up (bytesAt gPtr A' 16 .stack (groupBytes w))))) =
      (up (bytesAt gPtr A' 16 .stack (groupBytes w)) ⋆
        (up (bytesAt cPtr A 24 .stack bs) ⋆ (bext 0 24 .stack ⋆ bext 1 16 .stack))) := fun w => by
    ac_rfl
  have hr : (up (bytesAt cPtr A 24 .stack bs) ⋆ (bext 0 24 .stack ⋆
      (bext 1 16 .stack ⋆ up (bytesAt gPtr A' 16 .stack (groupBytes v)))))
      (rsum r₁ (rsum r₂ (rsum r₃ rG))) :=
    ⟨r₁, _, hd₁, rfl, h₁, r₂, _, hd₂, rfl, h₂, r₃, rG, hd₃, rfl, h₃, hG⟩
  rw [e] at hr
  have hr := sep_groupBytes_set hr v'
  rw [← e] at hr
  exact ⟨A, bs, hA, hbs, hdec, sep_mono_right (fun _ h => sep_mono_right (fun _ h =>
    sep_mono_right (fun _ h => ⟨A', hA', h⟩) h) h) hr⟩

/-- A byte of the group is in block 1. -/
theorem group_block {l : Loc} (hl : GroupAt gPtr l) : l.1 = 1 := (Option.some.inj hl.1).symm

/-! ## The protocol has the lock -/

theorem stable (G : ThreadId → Gh) (rX : Res) (m m' : Mem) (t : ThreadId) (p : LPh) (h : Res)
    (hn : (L.ph (G t)).next p = true) (_ : L.Inv G rX m) (hu : U G rX m)
    (hs : L.Step t m m')
    (_ : L.ph (G t) = .holds → p ≠ .holds → L.Before m' (m.clocks[t]!))
    (_ : L.Transfer G rX m m' t p h) : U (upd G t (L.set (G t) p h)) rX m' := by
  have hg := LPh.ne_gone_of_next hn
  obtain ⟨hsh, hio, hrest, hjle, hgrp⟩ := hu
  have hjb : joinedB m' = joinedB m := LockWord.joinedB_congr hs.threads
  refine ⟨?_, hio.lockStep hs (fun {_} ho hr => absurd hr.2.2 (by rw [ho]; decide)),
    by unfold kids; rw [hs.threads]; exact hrest, fun v hv => ?_, ?_⟩
  · rw [FLock.snd_set]; unfold Shape at hsh ⊢; rw [hs.threads, hs.groups, hjb]; exact hsh
  · rw [hjb] at hv
    obtain ⟨hgv, hle⟩ := hjle v hv
    have hvt : v ≠ t := fun e => by rw [e] at hgv; exact hg hgv
    refine ⟨by rw [upd_ne _ _ hvt]; exact hgv, ?_⟩
    rw [hs.others v hvt]
    exact VClock.le_trans hle (hs.clocks 0)
  · -- the lock's word is in block 0
    unfold kids; rw [hs.threads]
    refine hgrp.mono (Nat.le_of_eq hs.csize.symm) (fun u _ => hs.clocks u) fun e he hg => ?_
    rcases hs.fp e he with h | ⟨hb, -⟩
    · exact .inl ⟨e, h, .refl e⟩
    · have := hg.1; rw [hb] at this; cases this

/-- Caller-part changes preserve the protocol's observations; the immutable ownership stays
in the complete framed rest, rather than in expendable caller ghost fragments. -/
theorem U_part {G : ThreadId → Gh} {rX : Res} {m : Mem} {t : ThreadId} {r : Res}
    (hu : U G rX m) : U (upd G t (L.setPart (G t) r)) rX m := by
  have hx : (fun u => (upd G t (L.setPart (G t) r) u).2) = fun u => (G u).2 := by
    rw [upd_snd]; exact upd_same _ _
  refine ⟨by rw [hx]; exact hu.shape, hu.io, hu.rest, fun v hv => ?_, hu.grp⟩
  obtain ⟨hp, hc⟩ := hu.jle v hv
  refine ⟨?_, hc⟩
  by_cases e : v = t
  · subst e; rw [upd_self]; exact hp
  · rw [upd_ne _ _ e]; exact hp

/-! ## The blocks -/

/-- The immutable resource's extent authorities are true in the actual memory, from ownership
of the full framed rest. Caller-part updates cannot discard them. -/
theorem rest_main {v : Option ThreadId} {G : ThreadId → Gh} {rX : Res} {m : Mem} (hi : L.Inv G rX m)
    (hr : IoRest v rX) : ∃ rM, MainPart v rM ∧ ExtTrue m rM.gh := by
  obtain ⟨A, bs, -, -, -, rIO, rM, -, rfl, -, hM⟩ := hr
  obtain ⟨rL, ho, -⟩ := hi.rest
  obtain ⟨rT, -, hh⟩ := ho.holds
  have he : ExtTrue m ((L.wordR m).gh.add (rL.gh.add (rIO.gh.add rM.gh))) := hh.swap.extTrue
  rw [Ghost.add_comm (L.wordR m).gh, Ghost.add_comm rL.gh, Ghost.add_comm rIO.gh] at he
  exact ⟨rM, hM, he.of_add.of_add.of_add⟩

theorem main_lt {X : ThreadId → Ph} {m : Mem} (h : Shape X m) : 0 < m.threads.size := by
  obtain ⟨-, -, -, ⟨_, _, _, _, _, hs, _⟩ | ⟨_, _, _, _, _, _, hs, _⟩⟩ := h <;> omega

/-- A byte of `io` is a byte of the protocol's rest at the `Counter`'s address. -/
theorem io_cell {v : Option ThreadId} {G : ThreadId → Gh} {rX : Res} {m : Mem} (hi : L.Inv G rX m)
    {A : Nat} {bs : Array Byte} (hR : (up (bytesAt cPtr A 24 .stack bs) ⋆ MainPart v) rX)
    {x : Nat} (hx : x < bs.size) :
    ∃ blk, m.blocks[0]? = some blk ∧ blk.addr = A := by
  obtain ⟨rIO, rM, -, rfl, hX, -⟩ := hR
  obtain ⟨fc, hfc, hc⟩ := up_bytesAt_cell hX rfl hx
  have hA : fc.cell.addr = A := by rw [hc]
  simp only [cPtr, Int.toNat_zero, Nat.zero_add] at hfc
  have hfcX : (rsum rIO rM).heap (0, x) = some fc := by simp [FHeap.union_apply, hfc]
  obtain ⟨rL, ho, -, hLX, -⟩ := hi.rest
  have hL : rL.heap (0, x) = none := (hLX (0, x)).resolve_right (by rw [hfcX]; simp)
  obtain ⟨blk, hblk, -, -, hA'⟩ := ho.rest_addr (b := 0) (x := x) (fc := fc) (by
    have hW : (L.wordR m).heap (0, x) = none := cellsAt_none fun ⟨_, h2, h3⟩ => by
      have := (LockWord.off_erase.mp hi.xoff (0, x) ⟨rfl, h2, h3⟩)
      simp [hfc] at this
    simp [FHeap.union_apply, hW, hL, hfc])
  exact ⟨blk, hblk, by rw [hA', hA]⟩

/-- **The `Counter` is block 0**: live, 24 bytes on the stack, at an address that is a multiple of
8 (`main`'s extent and `io`'s address). -/
theorem blk0 {v : Option ThreadId} {G : ThreadId → Gh} {rX : Res} {m : Mem} (hi : L.Inv G rX m)
    (hr : IoRest v rX) : m.BlkOk 0 24 8 .stack := by
  obtain ⟨rM, ⟨r0, r1, -, rfl, h0, -⟩, he⟩ := rest_main hi hr
  have he0 := ExtTrue.of_add he
  rw [bauth_eq h0] at he0
  obtain ⟨blk, hblk, hl, hs, hk, -⟩ := (he0 0).1 24 .stack (by simp [Ghost.atExt, ECell.auth1])
  obtain ⟨A, bs, hA, hbs, -, hX⟩ := hr
  obtain ⟨blk', hblk', hA'⟩ := io_cell hi hX (x := 0) (by omega)
  rw [hblk] at hblk'; cases hblk'
  exact ⟨blk, hblk, hl, hs, by rw [hA']; exact hA, hk⟩

/-- **The `Io.Group` is block 1**: live, 16 bytes on the stack (`main`'s extent). -/
theorem blk1 {v : Option ThreadId} {G : ThreadId → Gh} {rX : Res} {m : Mem} (hi : L.Inv G rX m)
    (hr : IoRest v rX) : m.BlkOk 1 16 1 .stack := by
  obtain ⟨rM, ⟨r0, _, -, rfl, -, r1, rG, -, rfl, h1, -⟩, he⟩ := rest_main hi hr
  have he1 : ExtTrue m (rsum r1 rG).gh :=
    ExtTrue.of_add (b := r0.gh) (by rw [Ghost.add_comm]; exact he)
  replace he := ExtTrue.of_add he1
  rw [bauth_eq h1] at he
  obtain ⟨blk, hblk, hl, hs, hk, -⟩ := (he 1).1 16 .stack (by simp [Ghost.atExt, ECell.auth1])
  exact ⟨blk, hblk, hl, hs, Nat.mod_one _, hk⟩

/-- The group can be accessed, and has its token. -/
theorem grpBlk {G : ThreadId → Gh} {m : Mem} (hi : proto.inv G m) :
    GroupBlk gPtr (kids m).getLast? m := by
  obtain ⟨rX, hiL, hU⟩ := hi
  obtain ⟨rG, hG, hsub⟩ := rest_group hU.rest
  exact hiL.groupBlk hG hsub

theorem kids_setGroup (m : Mem) (g : Ptr) (v : Option ThreadId) : kids (m.setGroup g v) = kids m := by
  rw [Mem.setGroup_eq]; rfl

/-- A new token of the group changes only its bytes, which are in the protocol's rest. -/
theorem inv_setGroup {v : Option ThreadId} {G : ThreadId → Gh} {m : Mem} (hi : InvAt v G m)
    (v' : Option ThreadId) : InvAt v' G (m.setGroup gPtr v') := by
  obtain ⟨rX, hiL, hU⟩ := hi
  obtain ⟨rG, hG, hsub⟩ := rest_group hU.rest
  have hiL := hiL.setGroup v' hG hsub
  rw [Mem.setGroup_eq] at hiL ⊢
  exact ⟨_, hiL, hU.shape, hU.io, rest_setGroup hU.rest v', hU.jle, hU.grp.congr rfl rfl⟩

/-- Accesses to the group's bytes, which are in the protocol's rest, by a thread that is not joined
keep the invariant. -/
theorem inv_records {v : Option ThreadId} {G : ThreadId → Gh} {m m' : Mem} (hi : InvAt v G m)
    (hm : joinedB m m.current = false) (hr : m.Records (GroupAt gPtr) m')
    (hc : GroupCell gPtr 0 (kids m) m') : InvAt v G m' := by
  obtain ⟨rX, hiL, hU⟩ := hi
  have hjb : joinedB m' = joinedB m := LockWord.joinedB_congr hr.threads
  refine ⟨rX, hiL.records hr (rest_group_at hU.rest), ?_, ?_, hU.rest, fun v hv => ?_, ?_⟩
  · have := hU.shape
    unfold Shape at this ⊢; rw [hr.threads, hr.groups, hjb]; exact this
  · refine hU.io.keep (by rw [hr.threads]) (fun u _ => hr.clock u) fun e he hR => ?_
    refine (hr.new e he).resolve_right fun ⟨h, _⟩ => ?_
    have := group_block (h e.off (Nat.le_refl _) (by have := hR.2.1; omega))
    rw [show e.block = 0 from hR.1] at this; cases this
  · rw [hjb] at hv
    obtain ⟨h1, h2⟩ := hU.jle v hv
    refine ⟨h1, ?_⟩
    rw [hr.others v fun e => by rw [e, hm] at hv; cases hv]
    exact VClock.le_trans h2 (hr.clock 0)
  · unfold kids at hc ⊢; rw [hr.threads]; exact hc

/-- `inv_records` for the invariant of the protocol. -/
theorem proto_records {G : ThreadId → Gh} {m m' : Mem} (hi : proto.inv G m)
    (hm : joinedB m m.current = false) (hr : m.Records (GroupAt gPtr) m')
    (hc : GroupCell gPtr 0 (kids m) m') : proto.inv G m' := by
  have h := inv_records (v := (kids m).getLast?) hi hm hr hc
  rw [show kids m = kids m' by unfold kids; rw [hr.threads]] at h
  exact h

/-- A field pointer of the 24-byte `Counter` (block 0) is formed (`ptrProject`, MM-3). -/
theorem projC {m : Mem} (hb : m.BlkOk 0 24 8 .stack) {k : Nat} (hk : k ≤ 24) :
    (ptrProject cPtr (·.add k)).run m = pure (cPtr.add k, m) := by
  obtain ⟨blk, hb, -, hsz, -⟩ := hb
  exact ptrProject_block_run hb rfl (by decide) (by simp [cPtr, hsz]; omega)

/-! ## The threads -/

theorem shape_size {X : ThreadId → Ph} {m : Mem} (h : Shape X m) : m.threads.size ≤ 4 := by
  obtain ⟨-, -, -, ⟨j, k, hk, hj, -, hs, -⟩ | ⟨i, k, w, -, hk, -, hs, -⟩⟩ := h <;> omega

/-- A task is thread 1, 2 or 3. -/
theorem task_at {X : ThreadId → Ph} {m : Mem} {t : ThreadId} {d : Bool} (h : Shape X m)
    (hx : X t = .task d) : 1 ≤ t ∧ t < m.threads.size ∧ t ≤ 3 := by
  have hs4 := shape_size h
  obtain ⟨-, -, hn, hph⟩ := h
  have ht : t < m.threads.size := by
    by_cases hc : t < m.threads.size
    · exact hc
    · rw [hn t (Nat.le_of_not_lt hc)] at hx; cases hx
  have h1 : 1 ≤ t := by
    by_cases hc : t = 0
    · subst hc
      rcases hph with ⟨j, k, -, -, h0, -⟩ | ⟨i, k, w, -, -, h0, -⟩ <;> rw [h0] at hx <;> cases hx
    · exact Nat.pos_of_ne_zero hc
  exact ⟨h1, ht, Nat.le_of_lt_succ (Nat.lt_of_lt_of_le ht hs4)⟩

/-- A task changes its place: a task again, or it has ended. -/
theorem shape_task {X : ThreadId → Ph} {m : Mem} {t : ThreadId} {d : Bool} (h : Shape X m)
    (hx : X t = .task d) (p : Ph) (hp : (∃ d', p = .task d') ∨ p = .fin) :
    Shape (upd X t p) m := by
  obtain ⟨h1, hlt, -⟩ := task_at h hx
  obtain ⟨h00, hrec, hn, hph⟩ := h
  have h0t : (0 : Nat) ≠ t := by unfold ThreadId at *; omega
  refine ⟨h00, fun u hu1 hu => ?_, fun u hu => ?_, ?_⟩
  · obtain ⟨jn, gt, hr, hj, hk⟩ := hrec u hu1 hu
    refine ⟨jn, gt, by rw [upd_ne _ _ h0t]; exact hr, fun hjn => ?_, ?_⟩
    · by_cases hut : u = t
      · subst hut; rw [hj hjn] at hx; cases hx
      · rw [upd_ne _ _ hut]; exact hj hjn
    · by_cases hut : u = t
      · subst hut; rw [upd_self]
        rcases hp with ⟨d', rfl⟩ | rfl
        · exact .inl ⟨d', rfl⟩
        · exact .inr rfl
      · rw [upd_ne _ _ hut]; exact hk
  · rw [upd_ne _ _ (by unfold ThreadId at *; omega)]; exact hn u hu
  · rw [upd_ne _ _ h0t]; exact hph

/-- `main`'s own increment, at its `j`-th async (`j < 3`): `spawn j k` to `spawn (j + 1) k`. -/
theorem shape_main {X : ThreadId → Ph} {m : Mem} {j k : Nat} (h : Shape X m)
    (hx : X 0 = .spawn j k) (hj : j < 3) : Shape (upd X 0 (.spawn (j + 1) k)) m := by
  obtain ⟨h00, hrec, hn, hph⟩ := h
  refine ⟨h00, fun u hu1 hu => ?_, fun u hu => ?_, ?_⟩
  · have hu0 : u ≠ 0 := by unfold ThreadId at *; omega
    obtain ⟨jn, gt, hr, hj', hk⟩ := hrec u hu1 hu
    rw [hx] at hr
    exact ⟨jn, gt, by rw [upd_self]; exact hr, fun h => by rw [upd_ne _ _ hu0]; exact hj' h, by rw [upd_ne _ _ hu0]; exact hk⟩
  · by_cases hu0 : u = 0
    · exfalso; subst hu0
      have h4 : 0 < m.threads.size := by
        rcases hph with ⟨_, _, _, _, _, hs, _⟩ | ⟨_, _, _, _, _, _, hs, _⟩
        · rw [hs]; exact Nat.succ_pos _
        · rw [hs]; exact Nat.succ_pos _
      exact absurd hu (Nat.not_le.mpr h4)
    · rw [upd_ne _ _ hu0]; exact hn u hu
  · rcases hph with ⟨j', k', hk, -, h0, hs, hg, hjb⟩ | ⟨i, k', w, -, -, h0, -⟩
    · rw [hx] at h0; cases h0
      exact .inl ⟨j + 1, k, by omega, by omega, upd_self _ _ _, hs, hg, hjb⟩
    · rw [hx] at h0; cases h0

/-- The increments of thread `u ≥ 1`: at most one, and none for a thread that does not exist. -/
theorem count_kid {X : ThreadId → Ph} {m : Mem} {u : ThreadId} (h : Shape X m) (h1 : 1 ≤ u) :
    (X u).count ≤ 1 ∧ (m.threads.size ≤ u → (X u).count = 0) := by
  obtain ⟨-, hrec, hn, -⟩ := h
  by_cases hu : u < m.threads.size
  · obtain ⟨jn, gt, -, -, hk⟩ := hrec u h1 hu
    refine ⟨?_, fun h => absurd h (Nat.not_le.mpr hu)⟩
    rcases hk with ⟨d, hd⟩ | hd <;> rw [hd]
    · cases d <;> decide
    · decide
  · rw [hn u (Nat.le_of_not_lt hu)]; exact ⟨by decide, fun _ => rfl⟩

/-- `main`'s increments and the number of threads: `j - k` or `3 - k` with `k + 1` threads. -/
theorem count_main {X : ThreadId → Ph} {m : Mem} (h : Shape X m) :
    ∃ k, k ≤ 3 ∧ m.threads.size = k + 1 ∧
      ((∃ j, k ≤ j ∧ j ≤ 3 ∧ X 0 = .spawn j k ∧ (X 0).count = j - k) ∨
       (∃ i w, X 0 = .joins i k w ∧ (X 0).count = 3 - k)) := by
  obtain ⟨-, -, -, ⟨j, k, hk, hj, h0, hs, -⟩ | ⟨i, k, w, -, hk, h0, hs, -⟩⟩ := h
  · exact ⟨k, by omega, hs, .inl ⟨j, hk, hj, h0, by rw [h0]; rfl⟩⟩
  · exact ⟨k, hk, hs, .inr ⟨i, w, h0, by rw [h0]; rfl⟩⟩

/-- The sum, when task `t` did not do its increment: at most 2. -/
theorem sum_le {X : ThreadId → Ph} {m : Mem} {t : ThreadId} (h : Shape X m)
    (hx : X t = .task false) : sum X ≤ 2 := by
  obtain ⟨h1, htl, h3⟩ := task_at h hx
  obtain ⟨k, hk3, hs, hm⟩ := count_main h
  obtain ⟨c1, z1⟩ := count_kid h (u := 1) (by decide)
  obtain ⟨c2, z2⟩ := count_kid h (u := 2) (by decide)
  obtain ⟨c3, z3⟩ := count_kid h (u := 3) (by decide)
  have c0 : (X t).count = 0 := by rw [hx]; rfl
  unfold sum
  rw [hs] at z1 z2 z3 htl
  have ht : t = 1 ∨ t = 2 ∨ t = 3 := by unfold ThreadId at *; omega
  rcases hm with ⟨j, -, hj, -, e0⟩ | ⟨i, -, -, e0⟩ <;> rw [e0] <;>
    rcases ht with rfl | rfl | rfl <;>
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
    simp_all <;> omega

/-- The sum at `main`'s `j`-th async (`j < 3`): at most 2. -/
theorem sum_le_main {X : ThreadId → Ph} {m : Mem} {j k : Nat} (h : Shape X m)
    (hx : X 0 = .spawn j k) (hj : j < 3) : sum X ≤ 2 := by
  obtain ⟨k', -, hs, hm⟩ := count_main h
  obtain ⟨c1, z1⟩ := count_kid h (u := 1) (by decide)
  obtain ⟨c2, z2⟩ := count_kid h (u := 2) (by decide)
  obtain ⟨c3, z3⟩ := count_kid h (u := 3) (by decide)
  rcases hm with ⟨j', hk, -, e, e0⟩ | ⟨i, w, e, -⟩
  · rw [hx] at e; cases e
    unfold sum
    rw [hs] at z1 z2 z3
    rw [e0]
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> simp_all <;> omega
  · rw [hx] at e; cases e

/-- Task `t`'s increment: the sum is one more. -/
theorem sum_succ {X : ThreadId → Ph} {t : ThreadId} (h1 : 1 ≤ t) (h3 : t ≤ 3)
    (hx : X t = .task false) : sum (upd X t (.task true)) = sum X + 1 := by
  have c0 : (X t).count = 0 := by rw [hx]; rfl
  unfold sum
  rcases (by unfold ThreadId at *; omega : t = 1 ∨ t = 2 ∨ t = 3) with rfl | rfl | rfl
  · rw [upd_self, upd_ne _ _ (by decide : (0 : Nat) ≠ 1), upd_ne _ _ (by decide : (2 : Nat) ≠ 1),
      upd_ne _ _ (by decide : (3 : Nat) ≠ 1)]
    show _ + 1 + _ + _ = _; omega
  · rw [upd_self, upd_ne _ _ (by decide : (0 : Nat) ≠ 2), upd_ne _ _ (by decide : (1 : Nat) ≠ 2),
      upd_ne _ _ (by decide : (3 : Nat) ≠ 2)]
    show _ + _ + 1 + _ = _; omega
  · rw [upd_self, upd_ne _ _ (by decide : (0 : Nat) ≠ 3), upd_ne _ _ (by decide : (1 : Nat) ≠ 3),
      upd_ne _ _ (by decide : (2 : Nat) ≠ 3)]
    show _ + _ + _ + 1 = _; omega

/-- `main`'s own increment: the sum is one more. -/
theorem sum_succ_main {X : ThreadId → Ph} {j k : Nat} (hk : k ≤ j) (hx : X 0 = .spawn j k) :
    sum (upd X 0 (.spawn (j + 1) k)) = sum X + 1 := by
  unfold sum
  rw [upd_self, upd_ne _ _ (by decide : (1 : Nat) ≠ 0), upd_ne _ _ (by decide : (2 : Nat) ≠ 0),
    upd_ne _ _ (by decide : (3 : Nat) ≠ 0), hx]
  show (j + 1 - k) + _ + _ + _ = (j - k) + _ + _ + _ + 1
  omega

/-! ## Steps on a thread's own part -/

/-- A step of thread `t` (not joined) that keeps the complete protocol rest `rX` (`FStepIn`)
keeps its observations `U`, with `t`'s new ghost value `g` and the shape `hsh`. -/
theorem U_step {G : ThreadId → Gh} {rX : Res} {m m' : Mem} {t : ThreadId} {g : Gh}
    (hu : U G rX m) (hc : m.current = t) (hjt : joinedB m t = false)
    (hs : FStepIn rX.heap.erase m m')
    (hsh : Shape (upd (fun u => (G u).2) t g.2) m) : U (upd G t g) rX m' := by
  have hjb : joinedB m' = joinedB m := LockWord.joinedB_congr hs.threads
  obtain ⟨A, bs, -, hbs, -, rIO, rM, -, hRX, hX, -⟩ := hu.rest
  refine ⟨?_, Conc.ReadShared.prefixStep (b := 0) (n := 16) hu.io hs ?_,
    by unfold kids; rw [hs.threads]; exact hu.rest, fun v hv => ?_, ?_⟩
  · rw [upd_snd]; unfold Shape at hsh ⊢; rw [hs.threads, hs.groups, hjb]; exact hsh
  · intro x hx
    have := (up_bytesAt_some hX rfl (0, x)).mpr ⟨rfl, by simp [cPtr], by simp [cPtr, hbs]; omega⟩
    rw [hRX]
    simpa [FHeap.erase, FHeap.union_apply] using
      (show (rIO.heap (0, x)).or (rM.heap (0, x)) ≠ none from by
        intro h; exact this (Option.or_eq_none_iff.mp h).1)
  · rw [hjb] at hv
    have hvt : v ≠ t := fun e => by rw [e, hjt] at hv; cases hv
    obtain ⟨h1, h2⟩ := hu.jle v hv
    refine ⟨by rw [upd_ne _ _ hvt]; exact h1, ?_⟩
    rw [hs.others v (hc ▸ hvt)]
    exact VClock.le_trans h2 (hs.clock 0)
  · unfold kids; rw [hs.threads]
    exact hu.grp.step hs fun l hl => by
      have := rest_group_at hu.rest l hl
      simpa [FHeap.erase] using this

/-- **A step on a thread's own part keeps `U`** (`FLock.PartStep`, `Fits.pstep`) at the same
rest: the step frames the rest (`FStepIn.restX`, `U_step`). -/
theorem partStable (t : ThreadId) (G : ThreadId → Gh) (rX : Res) (m : Mem)
    (G' : ThreadId → Gh) (m' : Mem) (hs : L.PartStep t G rX m G' m') (hu : U G rX m) :
    ∃ rX', Res.Sim rX' rX ∧ U G' rX' m' := by
  have hfs := hs.fstep
  obtain ⟨hc, hg, hi, r, _, -, -, rfl, -⟩ := hs
  have hx : upd (fun u => (G u).2) t (L.setPart (G t) r).2 = fun u => (G u).2 := upd_same _ _
  exact ⟨rX, .refl _, U_step hu hc (hi.ht_or hg).2 hfs.restX (by rw [hx]; exact hu.shape)⟩

theorem fits : L.Fits (FPrim.empty Gh) proto U fun _ => True :=
  .ofLockAll (fun _ _ => Iff.rfl) (fun _ h => h.1) (fun _ h => h.1) stable
    (fun _ _ _ _ _ hu => ⟨hu.shape, hu.io, hu.rest, hu.jle, hu.grp.congr rfl rfl⟩) partStable
    (.of_R fun _ => .up _)

instance : proto.ErrnoStable := fits.errnoStable

/-! ## `io` -/

/-- **`io` is the protocol's rest** (the obligation of `FLock.Fits.wp_readRest`, the read of
`io`): its bytes decode to `io`, at the `Counter`'s 8-aligned address. -/
theorem io_rest (G : ThreadId → Gh) (rX : Res) (m : Mem) (hu : U G rX m) :
    ∃ r A S K' bs, up (bytesAt cPtr A S K' bs) r ∧
      (∀ l fc, r.heap l = some fc → rX.heap l = some fc) ∧ bs.size = Enc.size Io ∧
      Enc.decode bs = pure (⟨⟩ : Io) ∧ (A + cPtr.off.toNat) % 8 = 0 ∧ K' ≠ .constGlobal := by
  obtain ⟨A, bs, hA, hbs, hdec, rIO, rM, -, hRX, hX, -⟩ := hu.rest
  exact ⟨rIO, A, _, _, bs, hX, fun _ _ h => by rw [hRX]; simp [FHeap.union_apply, h],
    hbs, hdec, by simpa [cPtr] using hA, by decide⟩

/-- **A read of `io`** by a live thread keeps `U` (the tasks read-share `io`; a joined task's
clock stays below `main`'s). -/
theorem U_read {G : ThreadId → Gh} {rX : Res} {m : Mem} (hu : U G rX m)
    (ht : m.current < m.threads.size) (hjt : joinedB m m.current = false)
    (hcs : m.clocks.size = m.threads.size) : U G rX (m.recordAt 0 0 16 .read) := by
  refine ⟨hu.shape, hu.io.read ht hcs 0 0 16, hu.rest, fun v hv => ?_, ?_⟩
  · have hv' : joinedB m v = true := hv
    obtain ⟨h1, h2⟩ := hu.jle v hv'
    refine ⟨h1, ?_⟩
    have hvc : v ≠ m.current := fun e => by rw [e, hjt] at hv'; cases hv'
    show VClock.le ((m.clocks.set! m.current _)[v]!) ((m.clocks.set! m.current _)[0]!) = true
    rw [Proto.getElem!_set!_ite, if_neg (fun h => hvc h.1)]
    exact VClock.le_trans h2 (Conc.recordAt_le m 0 0 16 .read 0)
  · refine hu.grp.mono (by simp [Mem.recordAt]) (fun u _ => Conc.recordAt_le m 0 0 16 .read u)
      fun e he hg => ?_
    simp only [Mem.recordAt, Array.mem_push] at he
    rcases he with he | rfl
    · exact .inl ⟨e, he, .refl e⟩
    · have := hg.1; cases this

/-! ## The holder's increment -/

/-- A thread out of the lock's code with the part `rp`, at the place `p`. -/
def gOut (rp : Res) (p : Ph) : Gh := (⟨.out, rp, rnil⟩, p)

/-- A thread with the part `rp` at the place `p` that holds the mutex and the counter `rL`. -/
def gHold (rp : Res) (p : Ph) (rL : Res) : Gh := (⟨.holds, rp, rL⟩, p)

/-- The ghost values `X` after a new ghost value for `t` with the place `p`. -/
theorem snd_upd_upd (G : ThreadId → Gh) (t : ThreadId) (g g' : Gh) (h : g'.2 = g.2) :
    (fun u => (upd (upd G t g) t g' u).2) = fun u => (upd G t g u).2 := by
  funext u; unfold upd; split
  · exact h
  · rfl

/-- The place `p₀` of thread `t` before its increment and `p₁` after it: in every shape the sum is
at most 2 before it, one more after it, and the shape stays. -/
def IncStep (t : ThreadId) (p₀ p₁ : Ph) : Prop :=
  ∀ X m, Shape X m → X t = p₀ → sum X ≤ 2 ∧ sum (upd X t p₁) = sum X + 1 ∧ Shape (upd X t p₁) m

/-- A task's increment. -/
theorem incStep_task (t : ThreadId) : IncStep t (.task false) (.task true) := fun _ _ hsh hx => by
  obtain ⟨h1, -, h3⟩ := task_at hsh hx
  exact ⟨sum_le hsh hx, sum_succ h1 h3 hx, shape_task hsh hx _ (.inl ⟨true, rfl⟩)⟩

/-- `main`'s own increment at its `j`-th async. -/
theorem incStep_main {j k : Nat} (hj : j < 3) : IncStep 0 (.spawn j k) (.spawn (j + 1) k) :=
  fun _ _ hsh hx => by
    obtain ⟨k', -, -, ⟨j', hk, -, e, -⟩ | ⟨i, w, e, -⟩⟩ := count_main hsh
    · rw [hx] at e; cases e
      exact ⟨sum_le_main hsh hx hj, sum_succ_main hk hx, shape_main hsh hx hj⟩
    · rw [hx] at e; cases e

/-! The ghost values of the lock's product (`rfl`), for the walk of `add`. -/
theorem set_out (rp : Res) (p : Ph) (rL : Res) : L.set (gOut rp p) .holds rL = gHold rp p rL := rfl
theorem set_hold (rp : Res) (p : Ph) (rL : Res) : L.set (gHold rp p rL) .out rnil = gOut rp p := rfl
theorem ph_out (rp : Res) (p : Ph) : L.ph (gOut rp p) = .out := rfl
theorem ph_hold (rp : Res) (p : Ph) (rL : Res) : L.ph (gHold rp p rL) = .holds := rfl

/-! The protocol's facts for the holder's increment `p₀ → p₁` (`FLock.Fits.wp_hold` in the walk
of `add`): the counter's bound and next value (forward facts of the shape), the shape and `U` at
the next place. -/

/-- The counter before and after the increment of `t` (`IncStep`). -/
theorem sum_inc {t : ThreadId} {p₀ p₁ : Ph} (hinc : IncStep t p₀ p₁) {X : ThreadId → Ph} {m : Mem}
    (h : Shape (upd X t p₀) m) :
    sum (upd X t p₀) ≤ 2 ∧ sum (upd X t p₁) = sum (upd X t p₀) + 1 := by
  obtain ⟨h1, h2, -⟩ := hinc _ _ h (upd_self _ _ _)
  rw [upd_upd] at h2; exact ⟨h1, h2⟩

/-- The shape after the increment of `t` (`IncStep`). -/
theorem shape_inc {t : ThreadId} {p₀ p₁ : Ph} (hinc : IncStep t p₀ p₁) {X : ThreadId → Ph}
    {m : Mem} (h : Shape (upd X t p₀) m) : Shape (upd X t p₁) m := by
  have := (hinc _ _ h (upd_self _ _ _)).2.2; rwa [upd_upd] at this

/-- The holder's step keeps `U` (the obligation of `FLock.Fits.wp_hold`): the same part, the
shape at its new place `p₁`. -/
theorem U_hold {G : ThreadId → Gh} {t : ThreadId} {rp rL r rX : Res} {hO : Heap} {p₀ p₁ : Ph}
    {m m' : Mem}
    (hsh : Shape (upd (fun u => (G u).2) t p₁) m) (hu : U (upd G t (gHold rp p₀ rL)) rX m)
    (hc : m.current = t) (hjt : joinedB m t = false)
    (hs : FStepIn (rsum (L.wordR m) rX).owned m m' ((rsum (L.wordR m) rX).shared.inter hO)) :
    U (upd (upd G t (gHold rp p₀ rL)) t (gHold rp p₁ r)) rX m' :=
  U_step hu hc hjt hs.restX (by rw [upd_snd, upd_upd]; exact hsh)

/-- `add` by thread `t` with the part `rp` at the place `p₀` (a task, or `main` that runs the
task itself): `io`, `lock`, the increment of the counter, `io`, `unlock`; then `t` is at `p₁`.
Walked by `fsym` in its `WP` mode, with the steps above and the mutex contract as rules. -/
theorem add_spec (t : ThreadId) (rp : Res) (hp : rp.Plain) (p₀ p₁ : Ph) (hinc : IncStep t p₀ p₁)
    (G : ThreadId → Gh) (m : Mem) (d : Nat) (hi : proto.inv (upd G t (gOut rp p₀)) m)
    (hc : m.current = t) :
    proto.WP t (add cPtr) (fun _ G' m' d' => d' ≤ d ∧ m'.current = t ∧
      proto.inv (upd G' t (gOut rp p₁)) m') G m d := by
  have hb0 : ∀ {G' : ThreadId → Gh} {m' : Mem}, proto.inv G' m' → m'.BlkOk 0 24 8 .stack :=
    fun hi' => by obtain ⟨rX, hiL, hU⟩ := hi'; exact blk0 hiL hU.rest
  unfold add
  fsym [WP.liftMem_pure (projC (hb0 _) _) rfl,
    fits.wp_readRest rfl (by decide) io_rest (fun _ _ _ hu => hu.io) covers_io
      fun _ _ _ hu ht hjt hcs => U_read hu ht hjt hcs,
    ioMutex.lock_wp fits rfl rfl rfl _ (gOut rp p₀) _ _ trivial hp
      (hgv := Gives.emp),
    ioMutex.unlock_wp fits rfl rfl rfl _ (gHold rp p₁ _) _ _
      (ioMutex.unlock_unmetered_pre _ _ hp.unmetered) _ Gives.emp,
    fits.wp_hold (g' := gHold rp p₀), fits.wp_hold (g' := gHold rp p₁), U_hold, shape_inc hinc,
    sum_inc hinc, set_out, set_hold, ph_out, ph_hold]

/-! ## A task -/

/-- A task at its end: `out` to `gone`, `task true` to `fin`. -/
theorem inv_end {G : ThreadId → Gh} {m : Mem} {t : ThreadId} {rp : Res}
    (hi : proto.inv (upd G t (gOut rp (.task true))) m) :
    proto.inv (upd G t (⟨.gone, rp, rnil⟩, .fin)) m := by
  obtain ⟨rX, hiL, hU⟩ := hi
  have hx : (fun u => (upd G t (gOut rp (.task true)) u).2) t = .task true := by
    show (upd G t _ t).2 = _; rw [upd_self]; rfl
  have hsum : sum (fun u => (upd (upd G t (gOut rp (.task true))) t
      (⟨.gone, rp, rnil⟩, .fin) u).2) = sum (fun u => (upd G t (gOut rp (.task true)) u).2) := by
    rw [upd_snd]; apply sum_congr; intro u _
    by_cases h : u = t
    · subst h; simp [upd, gOut, Ph.count]
    · simp [upd, h]
  have hl := hiL.ghost (t := t) (g := (⟨.gone, rp, rnil⟩, .fin)) (by rw [upd_self]; rfl)
    (.inr (.inl rfl)) (by rw [upd_self]; rfl) rfl (fun h => absurd rfl h)
    (fun r hR => by
      have hR' : R (fun u => (upd G t (gOut rp (.task true)) u).2) r := hR
      show R _ r; unfold R at hR' ⊢; rw [hsum]; exact hR')
  rw [upd_upd] at hl
  refine ⟨rX, hl, ?_⟩
  have hsh := shape_task hU.shape hx .fin (.inr rfl)
  rw [upd_snd, upd_upd] at hsh
  refine ⟨by rw [upd_snd]; exact hsh, hU.io, hU.rest, fun v hv => ?_, hU.grp⟩
  · obtain ⟨h1, h2⟩ := hU.jle v hv
    refine ⟨?_, h2⟩
    unfold upd; split
    · rfl
    · rename_i h; rwa [upd_ne _ _ h] at h1

/-- A task is one of the group's. -/
theorem task_kid {G : ThreadId → Gh} {m : Mem} {t : ThreadId} {rp : Res} {d : Bool}
    (hi : proto.inv (upd G t (gOut rp (.task d))) m) : t ∈ kids m := by
  obtain ⟨rX, -, hU⟩ := hi
  have := task_at (t := t) (d := d) hU.shape (by show (upd G t _ t).2 = _; rw [upd_self]; rfl)
  unfold kids ThreadId at *; rw [List.mem_range'_1]; omega

/-- The token of a group that has the task `t`. -/
theorem kid_token {m : Mem} {t : ThreadId} (h : t ∈ kids m) : ∃ u, (kids m).getLast? = some u :=
  ⟨_, List.getLast?_eq_some_getLast (List.ne_nil_of_mem h)⟩

/-- A task's accesses to the token keep the invariant: `main` did not join it. -/
theorem task_records {G : ThreadId → Gh} {m m' : Mem} {t : ThreadId} {rp : Res} {d : Bool}
    (hi : proto.inv (upd G t (gOut rp (.task d))) m) (hm : m.current = t)
    (hr : m.Records (GroupAt gPtr) m') (hc : GroupCell gPtr 0 (kids m) m') :
    proto.inv (upd G t (gOut rp (.task d))) m' :=
  proto_records hi (Bool.eq_false_iff.mpr fun hj => by
    obtain ⟨rX, -, hU⟩ := hi
    have h := (hU.jle _ hj).1
    rw [hm, upd_self] at h; cases h) hr hc

/-- A task: `add` on the `Counter` between its two accesses to the group, then its end. -/
theorem dispatch_spec (tgt : Tgt) (g : Gh) (hg : proto.init tgt g) (u : ThreadId)
    (G : ThreadId → Gh) (m : Mem) (d : Nat) (hu : 0 < u) (hgu : G u = g) (hi : proto.inv G m) :
    proto.WP u (dispatch tgt) (proto.QKid u) G { m with current := u } d := by
  cases tgt with
  | add_task gr p =>
    obtain ⟨rfl, rfl, rp, hp, rfl⟩ := hg
    have hi : proto.inv (upd G u (gOut rp (.task false))) { m with current := u } := by
      rw [show gOut rp (.task false) = G u from hgu.symm, upd_same]
      exact fits.inv_cur u hi (by rw [hgu]; exact (by decide : LPh.out ≠ LPh.gone))
    show proto.WP u (ConcM.groupTask gPtr ((fun _ => ()) <$> add cPtr)) _ G _ d
    refine WP.groupTask (task_kid hi) (grpBlk hi) hi.choose_spec.2.grp fun m₁ hr₁ hc₁ => ?_
    refine WP.map (WP.mono ?_ (add_spec u rp (Res.plain_of hp) _ _ (incStep_task u) G _ d
      (task_records hi rfl hr₁ hc₁) hr₁.current))
    rintro _ G' m' _ ⟨-, hc', hi'⟩
    have hk := task_kid hi'
    obtain ⟨last, hlast⟩ := kid_token hk
    refine ⟨0, kids m', last, hc' ▸ hk, hlast ▸ grpBlk hi', hi'.choose_spec.2.grp,
      fun m₃ hr₃ hc₃ => ?_⟩
    have hi'' := inv_end (task_records hi' hc' hr₃ hc₃)
    exact ⟨_, hi'', rfl, rfl, FAssn.Unshared.plain rp hp⟩

/-! ## `main`'s spawns and joins -/

/-- `main` after `j` asyncs, `k` of which made a task. -/
abbrev gSpawn (rM : Res) (j k : Nat) : Gh := gOut rM (.spawn j k)

theorem setPart_gSpawn {rM r : Res} {j k : Nat} : L.setPart (gSpawn rM j k) r = gSpawn r j k := rfl

/-- `main` after the `await` of `k` tasks and `i` joins (`w`: it waits at the next one). -/
abbrev gJoins (rM : Res) (i k : Nat) (w : Bool := false) : Gh := gOut rM (.joins i k w)

theorem grp_succ (j : Nat) : grp (j + 1) = (grp j).push (gPtr, .task (j + 1)) := by
  simp [grp, Array.range_succ]

/-- A new ghost value for `main` with the same count keeps the counter's resource. -/
theorem R_main {G : ThreadId → Gh} {r : Res} {g : Gh} (hR : L.R G r)
    (hc : g.2.count = (G 0).2.count) : L.R (upd G 0 g) r := by
  have hR' : R (fun u => (G u).2) r := hR
  show R _ r; unfold R at hR' ⊢
  rw [sum_congr (X := fun u => (G u).2) fun u _ => by
    show (upd G 0 g u).2.count = _
    by_cases hu : u = 0
    · subst hu; rw [upd_self]; exact hc
    · rw [upd_ne _ _ hu]]
  exact hR'

/-- Copy `main`'s real plain fragments before choosing the child's ghost value at a native
spawn or deferred spawn. The complete immutable rest stays framed. -/
theorem inv_copy_plain {G : ThreadId → Gh} {m : Mem} {rM : Res} {j k : Nat}
    (hp : rM.Plain) (hi : proto.inv G m) (hg : G 0 = gSpawn rM j k) :
    ∃ rP, plain rP ∧ proto.inv (upd G 0 (gSpawn (rsum rM rP) j k)) { m with current := 0 } := by
  obtain ⟨rX, hL, hu⟩ := hi
  have hL₀ : L.Inv (upd G 0 (G 0)) rX { m with current := 0 } := by
    rw [upd_same]; exact hL.cur 0
  obtain ⟨r, ⟨r₁, rP, hd, rfl, hr₁, hpP⟩, hL'⟩ := hL₀.eupdPart proto rfl
    (by rw [hg]; exact fun h => nomatch h) (EUpd.plain_split (P := fun r => r = L.part (G 0))
      fun r hr => by rw [hr, hg]; exact hp)
  have hrM : rM = r₁ := by rw [hr₁, hg]; rfl
  subst hrM
  have hu₀ : U G rX { m with current := 0 } :=
    ⟨hu.shape, hu.io, hu.rest, hu.jle, hu.grp.congr rfl rfl⟩
  refine ⟨rP, hpP, rX, ?_, ?_⟩
  · simpa only [upd_same, hg, setPart_gSpawn] using hL'
  · simpa only [hg, setPart_gSpawn] using (U_part (t := 0) (r := rsum rM rP) hu₀)

/-- Spawn task `k + 1` after the real plain copy has been split off. `main` retains all of rM;
the child receives rP, and the group records it (`m₂`: after the accesses to the group) and has it as
its token. -/
theorem inv_spawnParts {G₁ : ThreadId → Gh} {m₁ m' m₂ : Mem} {ts : List ThreadId} {child : ThreadId} {rM rP : Res} {j k : Nat}
    {gt : Bool} (hP : plain rP) (hj : j < 3) (hi : proto.inv G₁ m₁)
    (hg : G₁ 0 = gSpawn (rsum rM rP) j k)
    (hf : ((Thread.forkWith gt).run { m₁ with current := 0 }).run = some (.ok (child, m')))
    (hr : m'.Records (GroupAt gPtr) m₂) (hcell : GroupCell gPtr 0 (child :: ts) m₂)
    (hts : ts = kids m₁) :
    child = k + 1 ∧ m₂.current = 0 ∧
      proto.inv (upd (upd G₁ child (gOut rP (.task false))) 0 (gSpawn rM (j + 1) (k + 1)))
        (Mem.setGroup { m₂ with
          scOff := m₂.scOffIf true, groups := m₂.groups.push (gPtr, .task child) } gPtr
            (some child)) := by
  suffices h : child = k + 1 ∧ m'.current = 0 ∧ (∀ u, u ∈ kids m' ↔ u = child ∨ u ∈ kids m₁) ∧
      (kids m').getLast? = some child ∧
      InvAt (kids m₁).getLast? (upd (upd G₁ child (gOut rP (.task false))) 0
          (gSpawn rM (j + 1) (k + 1)))
        { m' with scOff := m'.scOffIf true, groups := m'.groups.push (gPtr, .task child) } by
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    refine ⟨h1, hr.current.trans h2, ?_⟩
    have hi := inv_setGroup (inv_records
      (m' := { m₂ with scOff := m₂.scOffIf true, groups := m₂.groups.push (gPtr, .task child) }) h5
      (by show joinedB _ m'.current = _; rw [h2]; simp [joinedB])
      (by rw [hr.groups]; exact hr.withGroups _ _ _) ((hcell.ofTasks fun u => by
        rw [List.mem_cons, hts]; exact h3 u).congr rfl rfl))
      (some child)
    rw [← h4, show kids m' = kids m₂ by unfold kids; rw [hr.threads]] at hi ⊢
    show InvAt (kids (Mem.setGroup _ _ _)).getLast? _ _
    rw [kids_setGroup]
    exact hi
  obtain ⟨rX, hiL, hU⟩ := hi
  obtain ⟨h00, hrec, hnone, hph⟩ := hU.shape
  have hX0 : (G₁ 0).2 = .spawn j k := by rw [hg]; rfl
  obtain ⟨j', k', hk', -, h0, hsz, hgr, hjb⟩ | ⟨i, k', w, -, -, h0, -⟩ := hph
  rotate_left
  · exfalso; change (G₁ 0).2 = _ at h0; rw [hX0] at h0; cases h0
  obtain ⟨e1, e2⟩ : j' = j ∧ k' = k := by
    change (G₁ 0).2 = _ at h0; rw [hX0] at h0; cases h0; exact ⟨rfl, rfl⟩
  subst j' k'
  have hcs : m₁.clocks.size = k + 1 := by rw [hiL.w.csize, hsz]
  have hX : ∀ u, (upd (upd G₁ (k + 1) (gOut rP (.task false))) 0
      (gSpawn rM (j + 1) (k + 1)) u).2 =
      if u = 0 then .spawn (j + 1) (k + 1) else if u = k + 1 then .task false else (G₁ u).2 := by
    intro u; unfold upd; split
    · rfl
    · split <;> rfl
  have hfk := hf
  have hsz' : m'.threads.size = k + 2 := by
    rw [Proto.forkWith_run] at hf; cases hf; simp [hsz]
  have hchild : child = k + 1 := by
    rw [Proto.forkWith_run] at hf; cases hf; exact hsz
  have hkids : ∀ u, u ∈ kids m' ↔ u = child ∨ u ∈ kids m₁ := fun u => by
    unfold kids; rw [hsz', hsz, hchild]
    simp only [List.mem_range'_1]; unfold ThreadId at *; omega
  have hgrp : GroupCell gPtr 0 (kids m') m' := hU.grp.fork hfk hiL.w.csize hkids
  rw [Proto.forkWith_run] at hf
  simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at hf
  obtain ⟨rfl, rfl⟩ := hf
  have hne : (k + 1 : Nat) ≠ 0 := by omega
  have hl := hiL.fork (t := 0) (g₁ := gSpawn rM (j + 1) (k + 1)) (g₀ := gOut rP (.task false))
    (by rw [hg]; rfl) hfk (by rw [hg]; rfl)
    (by show rM.heap.Disjoint rP.heap; rw [(plain_ghost hP).1]; exact FHeap.disjoint_empty _) rfl rfl
    rfl rfl fun r hR => by
      -- the counter does not change: the new task has not done its increment, and `main` made
      -- one more task
      have hR' : R (fun u => (G₁ u).2) r := hR
      show R _ r; unfold R at hR' ⊢
      rw [sum_congr (X := fun u => (G₁ u).2) fun u _ => by
        show (upd (upd G₁ m₁.threads.size (gOut rP (.task false))) 0
          (gSpawn rM (j + 1) (k + 1)) u).2.count = _
        rw [hsz, hX u]
        by_cases hu0 : u = 0
        · subst hu0; rw [if_pos rfl, hX0]; show (j + 1) - (k + 1) = j - k; omega
        · rw [if_neg hu0]
          by_cases hu : u = k + 1
          · subst hu
            rw [if_pos rfl, show (G₁ (k + 1)).2 = .none from
              hnone _ (by rw [hsz]; exact Nat.le_refl _)]
            rfl
          · rw [if_neg hu]]
      exact hR'
  rw [hsz] at hl ⊢
  refine ⟨rfl, rfl, by rw [← hsz]; exact hkids,
    by unfold kids; simp [hsz, List.getLast?_range', Nat.add_comm],
    rX, hl.groups _, ⟨⟨?_, fun u hu1 hu => ?_, fun u hu => ?_,
      .inl ⟨j + 1, k + 1, by omega, by omega,
        by show (upd (upd G₁ (k + 1) (gOut rP (.task false))) 0 (gSpawn rM (j + 1) (k + 1)) 0).2 = _
           rw [upd_self]; rfl, by simp [hsz],
        by rw [hgr, grp_succ], fun u => ?_⟩⟩, ?_, hU.rest, fun v hv => ?_, hgrp.congr rfl rfl⟩⟩
  · simp only [Array.getElem?_push]; rw [if_neg (by omega)]; exact h00
  · simp only [Array.size_push] at hu
    show ∃ jn gt', (m₁.threads.push _)[u]? = _ ∧ _
    simp only [Array.getElem?_push]
    rw [hX u, hX 0, ite_eq_left rfl]
    by_cases hu' : u = k + 1
    · subst hu'
      refine ⟨false, gt, by simp [hsz, Ph.joinerOf], fun h => absurd h (by decide), ?_⟩
      simp [hne]
    · have hu0 : u ≠ 0 := by unfold ThreadId at *; omega
      rw [if_neg (by rw [hsz]; exact hu'), if_neg hu0, if_neg hu']
      have := hrec u hu1 (by rw [hsz]; unfold ThreadId at *; omega)
      dsimp only at this; rw [hX0] at this; exact this
  · simp only [Array.size_push] at hu
    show (upd (upd G₁ (k + 1) (gOut rP (.task false))) 0 (gSpawn rM (j + 1) (k + 1)) u).2 = _
    rw [hX u, if_neg (by unfold ThreadId at *; omega),
      if_neg (by rw [hsz] at hu; unfold ThreadId at *; omega)]
    exact hnone u (by rw [hsz] at hu ⊢; unfold ThreadId at *; omega)
  · unfold joinedB
    simp only [Array.getElem?_push]
    by_cases hu : u = m₁.threads.size
    · simp [hu]
    · rw [if_neg hu]; have := hjb u; unfold joinedB at this; exact this
  · obtain ⟨hcl, hcn, -⟩ := Conc.fork_clocks (cs := m₁.clocks) (t := 0) (by
      rw [hcs]; exact Nat.succ_pos _)
    exact hU.io.fork (t := 0) (by rw [← hiL.w.csize, hcs]; exact Nat.succ_pos _)
      (by show (m₁.threads.push _).size = _; simp)
      (fun u hu => hcl u (by rw [hiL.w.csize]; exact hu)) (by rw [← hiL.w.csize]; exact hcn)
      fun _ he _ => he
  · exfalso
    have : joinedB m₁ v = true := by
      unfold joinedB at hv ⊢
      simp only [Array.getElem?_push] at hv
      by_cases h : v = m₁.threads.size
      · simp [h] at hv
      · rwa [if_neg h] at hv
    rw [hjb v] at this; cases this

/-- `Group.await` takes the three tasks (`hgs`: the group records no task now): `main` goes to its
joins. -/
theorem inv_await {G : ThreadId → Gh} {m : Mem} {rM : Res} {k : Nat} {gs : Array (Ptr × GroupEntry)}
    (hi : proto.inv (upd G 0 (gSpawn rM 3 k)) m) (hgs : ∀ u, gs.any (·.2 == .task u) = false) :
    proto.inv (upd G 0 (gJoins rM 0 k)) { m with scOff := m.scOffIf true, groups := gs } := by
  obtain ⟨rX, hiL, hU⟩ := hi
  obtain ⟨h00, hrec, hnone, hph⟩ := hU.shape
  have hX0 : (upd G 0 (gSpawn rM 3 k) 0).2 = .spawn 3 k := by rw [upd_self]; rfl
  obtain ⟨j, k', hk, -, h0, hsz, -, hjb⟩ | ⟨i, k', w, -, -, h0, -⟩ := hph
  rotate_left
  · exfalso; change (upd G 0 (gSpawn rM 3 k) 0).2 = _ at h0; rw [hX0] at h0; cases h0
  obtain ⟨e1, e2⟩ : j = 3 ∧ k' = k := by
    change (upd G 0 (gSpawn rM 3 k) 0).2 = _ at h0; rw [hX0] at h0; cases h0; exact ⟨rfl, rfl⟩
  subst j k'
  have hl := hiL.ghost (t := 0) (g := gJoins rM 0 k) (by rw [upd_self]; rfl) (.inl rfl)
    (by rw [upd_self]; rfl) rfl (fun _ => ⟨by rw [hsz]; exact Nat.succ_pos _, rfl⟩)
    fun r hR => R_main hR (by rw [upd_self]; rfl)
  rw [upd_upd] at hl
  have hX : ∀ u, u ≠ 0 → upd G 0 (gJoins rM 0 k) u = upd G 0 (gSpawn rM 3 k) u := fun u hu => by
    rw [upd_ne _ _ hu, upd_ne _ _ hu]
  refine ⟨rX, hl.groups _, ⟨⟨h00, fun u hu1 hu => ?_, fun u hu => ?_, .inr ⟨0, k, false, Nat.zero_le _,
    by omega, by show (upd G 0 (gJoins rM 0 k) 0).2 = _; rw [upd_self]; rfl, hsz, hgs,
    fun u => ?_⟩⟩, hU.io, hU.rest, fun v hv => ?_, hU.grp.congr rfl rfl⟩⟩
  · obtain ⟨jn, gt, hr, hj, hk'⟩ := hrec u hu1 hu
    have hu0 : u ≠ 0 := by unfold ThreadId at *; omega
    dsimp only at hr; rw [hX0] at hr
    refine ⟨jn, gt, ?_, by show _ → (upd G 0 _ u).2 = _; rw [hX u hu0]; exact hj,
      by show (∃ d, (upd G 0 _ u).2 = _) ∨ (upd G 0 _ u).2 = _; rw [hX u hu0]; exact hk'⟩
    dsimp only; rw [upd_self]
    show m.threads[u]? = some
      { spawner := 0, joined := jn, gated := gt, joiner := if u ≤ 0 + false.toNat then some 0 else none }
    rw [ite_eq_right (show ¬ u ≤ 0 + false.toNat from Nat.not_le.mpr hu1)]; exact hr
  · show (upd G 0 _ u).2 = _
    rw [hX u (by rw [hsz] at hu; unfold ThreadId at *; omega)]; exact hnone u hu
  · have := hjb u
    constructor
    · intro h; change joinedB m u = true at h; rw [this] at h; cases h
    · intro h; exfalso; unfold ThreadId at *; omega
  · change joinedB m v = true at hv; rw [hjb v] at hv; cases hv

/-- `main` before the join of task `i + 1 ≤ k`: the handle is open (`main` spawned the task, consumed
no such handle, and the group no longer records it: a deferred task is released). -/
theorem task_rec {G : ThreadId → Gh} {m : Mem} {i k : Nat} {w : Bool} (hik : i < k)
    (hi : proto.inv G m) (hg : (G 0).2 = .joins i k w) :
    i + 1 < m.threads.size ∧ (∀ u, m.groups.any (·.2 == .task u) = false) ∧ m.threads[0]? = some { spawner := 0, joined := true } ∧
      ∃ gt, m.threads[i + 1]? = some
        { spawner := 0, joined := false, gated := gt, joiner := if w then some 0 else none } := by
  obtain ⟨rX, -, hU⟩ := hi
  obtain ⟨h00, hrec, -, hph⟩ := hU.shape
  obtain ⟨j, k', -, -, h0, -⟩ | ⟨i', k', w', -, -, h0, hsz, hgr, hjb⟩ := hph
  · exfalso; change (G 0).2 = _ at h0; rw [hg] at h0; cases h0
  obtain ⟨e1, e2, e3⟩ : i' = i ∧ k' = k ∧ w' = w := by
    change (G 0).2 = _ at h0; rw [hg] at h0; cases h0; exact ⟨rfl, rfl, rfl⟩
  subst i' k' w'
  have hlt : i + 1 < m.threads.size := by rw [hsz]; omega
  obtain ⟨jn, gt, hr, -, -⟩ := hrec (i + 1) (by omega) hlt
  have hjn : jn = false := by
    have := hjb (i + 1)
    unfold joinedB at this; rw [hr] at this
    cases jn
    · rfl
    · simp at this; exfalso; unfold ThreadId at *; omega
  subst hjn
  refine ⟨hlt, hgr, h00, gt, ?_⟩
  dsimp only at hr; rw [hg] at hr
  cases w <;> simpa [Ph.joinerOf, Nat.not_succ_le_self] using hr

/-- **`main`'s join call** for task `i + 1`: it consumes the handle and waits. -/
theorem inv_claim {G : ThreadId → Gh} {m : Mem} {rM : Res} {i k : Nat} {rec : ThreadRec}
    (hc : m.current = 0) (hi : proto.inv (upd G 0 (gJoins rM i k)) m)
    (hr : m.threads[i + 1]? = some rec) :
    proto.inv (upd G 0 (gJoins rM i k true)) (m.claimed (i + 1) rec) := by
  obtain ⟨rX, hiL, hU⟩ := hi
  have hl := hiL.relabel (t := 0) (g := gJoins rM i k true) (by rw [upd_self]; rfl)
    (by rw [upd_self]; rfl) (by rw [upd_self]; rfl) fun r hR => R_main hR (by rw [upd_self]; rfl)
  rw [upd_upd] at hl
  obtain ⟨h00, hrec, hnone, hph⟩ := hU.shape
  have hX0 : (upd G 0 (gJoins rM i k) 0).2 = .joins i k false := by rw [upd_self]; rfl
  obtain ⟨j, k', -, -, h0, -⟩ | ⟨i', k', w, hik, hk3, h0, hsz, hgr, hjb⟩ := hph
  · exfalso; change (upd G 0 (gJoins rM i k) 0).2 = _ at h0; rw [hX0] at h0; cases h0
  obtain ⟨e1, e2⟩ : i' = i ∧ k' = k := by
    change (upd G 0 (gJoins rM i k) 0).2 = _ at h0; rw [hX0] at h0; cases h0; exact ⟨rfl, rfl⟩
  subst i' k'
  have hX : ∀ u, u ≠ 0 → upd G 0 (gJoins rM i k true) u = upd G 0 (gJoins rM i k) u := fun u hu => by
    rw [upd_ne _ _ hu, upd_ne _ _ hu]
  refine ⟨rX, hl.claim hr, ⟨⟨by rw [claimed_ne (by unfold ThreadId; omega)]; exact h00,
    fun u hu1 hu => ?_, fun u hu => ?_, .inr ⟨i, k, true, hik, hk3, by dsimp only; rw [upd_self]; rfl,
    claimed_size.trans hsz, hgr, fun u => by rw [joinedB_claimed hr]; exact hjb u⟩⟩,
    hU.io.claim, by unfold kids; rw [claimed_size]; exact hU.rest, fun v hv => ?_, by
      unfold kids; rw [claimed_size]; exact hU.grp.congr rfl rfl⟩⟩
  · rw [claimed_size] at hu
    have hu0 : u ≠ 0 := by unfold ThreadId at *; omega
    obtain ⟨jn, gt, hr', hj, hk'⟩ := hrec u hu1 hu
    dsimp only at hr' hj hk' ⊢; rw [hX0] at hr'
    rw [hX u hu0, upd_self]
    refine ⟨jn, gt, ?_, hj, hk'⟩
    show (m.claimed (i + 1) rec).threads[u]? = some
      { spawner := 0, joined := jn, gated := gt, joiner := if u ≤ i + 1 then some 0 else none }
    replace hr' : m.threads[u]? = some
      { spawner := 0, joined := jn, gated := gt, joiner := if u ≤ i then some 0 else none } := hr'
    by_cases hui : u = i + 1
    · subst hui
      obtain rfl : rec = _ := Option.some.inj (hr.symm.trans hr')
      rw [claimed_rec hr, hc, ite_eq_left (Nat.le_refl _)]
    · rw [claimed_ne hui, hr']
      have : u ≤ i + 1 ↔ u ≤ i := by unfold ThreadId at *; omega
      simp only [this]
  · rw [claimed_size] at hu
    dsimp only
    rw [hX u (by unfold ThreadId at *; omega)]; exact hnone u hu
  · rw [joinedB_claimed hr] at hv
    have hv0 : v ≠ 0 := by rintro rfl; simp [joinedB] at hv
    rw [hX v hv0]; exact hU.jle v hv

/-- `main`'s join of task `i + 1`: it takes the task's (empty) part. -/
theorem inv_join {G₁ : ThreadId → Gh} {m m' : Mem} {rM : Res} {i k : Nat} (hik : i < k)
    (hi : proto.inv G₁ m) (hg : G₁ 0 = gJoins rM i k true) (hfin : proto.fin (G₁ (i + 1)))
    (hj : ((Thread.join (i + 1)).run { m with current := 0 }).run = some (.ok ((), m'))) :
    m'.current = 0 ∧ ∃ rM', proto.inv (upd G₁ 0 (gJoins rM' (i + 1) k)) m' := by
  obtain ⟨rX, hiL, hU⟩ := hi
  obtain ⟨h00, hrec, hnone, hph⟩ := hU.shape
  have hX0 : (G₁ 0).2 = .joins i k true := by rw [hg]; rfl
  obtain ⟨j, k', -, -, h0, -⟩ | ⟨i', k', w, -, hk3, h0, hsz, hgr, hjb⟩ := hph
  · exfalso; change (G₁ 0).2 = _ at h0; rw [hX0] at h0; cases h0
  obtain ⟨e1, e2⟩ : i' = i ∧ k' = k := by
    change (G₁ 0).2 = _ at h0; rw [hX0] at h0; cases h0; exact ⟨rfl, rfl⟩
  subst i k
  have hu0 : (i' + 1 : Nat) ≠ 0 := by omega
  let rJ := rsum rM (L.own G₁ m (i' + 1))
  have hl := hiL.join (t := 0) (u := i' + 1) (g := gJoins rJ (i' + 1) k') hu0 hu0
    (by rw [hg]; rfl) hfin.1 hj (by
      show rJ = rsum (G₁ 0).1.part _
      rw [hg]; rfl) rfl rfl (fun r hR => R_main hR (by rw [hg]; rfl))
    (.none fun l => .inr (hiL.own_unshared
      (by rw [show L.ph (G₁ (i' + 1)) = .gone from hfin.1]; rfl) hfin.2.2 l))
  obtain ⟨rec, hrec', hjf, hm'⟩ := Proto.join_eq hj
  have hcs : m.clocks.size = k' + 1 := by rw [hiL.w.csize, hsz]
  have hth : m'.threads = m.threads.set! (i' + 1) { rec with joined := true } := by rw [hm']
  have hsz' : m'.threads.size = k' + 1 := by rw [hth, Array.size_set!, hsz]
  have hc0 : m'.clocks[0]! = VClock.merge (VClock.bump (m.clocks[0]!) 0) (m.clocks[i' + 1]!) := by
    rw [hm']; show (m.clocks.set! 0 _)[0]! = _
    rw [Proto.getElem!_set!_ite]; simp [hcs]
  have hcv : ∀ v, v ≠ 0 → m'.clocks[v]! = m.clocks[v]! := fun v hv => by
    rw [hm']; show (m.clocks.set! 0 _)[v]! = _
    rw [Proto.getElem!_set!_ite, if_neg (fun h => hv h.1)]
  have hgrow : VClock.le (m.clocks[0]!) (m'.clocks[0]!) = true := by
    rw [hc0]; exact VClock.le_trans (VClock.le_bump _ _) (VClock.le_merge_left _ _)
  have hjb' : ∀ u, joinedB m' u = (if u = i' + 1 then true else joinedB m u) := joinedB_join hu0 hj
  -- the records' joiners at `main`'s new place are the same: it consumed this handle at the call
  have hjo : ∀ u, (Ph.joins i' k' true).joinerOf u = (Ph.joins (i' + 1) k' false).joinerOf u :=
    fun _ => rfl
  obtain ⟨gt₀, hrec_r⟩ : ∃ gt, rec =
      { spawner := 0, joined := false, gated := gt,
        joiner := (Ph.joins (i' + 1) k' false).joinerOf (i' + 1) } := by
    obtain ⟨jn, gt, hr, -, -⟩ := hrec (i' + 1) (by omega) (by rw [hsz]; omega)
    simp only at hrec' hr
    rw [hr, hX0, hjo] at hrec'; cases hrec'; simp only at hjf; subst hjf; exact ⟨gt, rfl⟩
  have hX : ∀ u, u ≠ 0 → upd G₁ 0 (gJoins rJ (i' + 1) k') u = G₁ u := fun u hu => by
    rw [upd_ne _ _ hu]
  refine ⟨by rw [hm'], rJ, rX, hl, ⟨⟨?_, fun u hu1 hu => ?_, fun u hu => ?_, .inr ⟨i' + 1, k', false, by omega,
    hk3, by show (upd G₁ 0 _ 0).2 = _; rw [upd_self]; rfl, hsz', by rw [hm']; exact hgr,
    fun u => ?_⟩⟩, ?_, by unfold kids; rw [hsz', ← hsz]; exact hU.rest, fun v hv => ?_, by
      unfold kids; rw [hsz', ← hsz]; exact hU.grp.join hj⟩⟩
  · rw [hth, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, if_neg (by omega)]
    exact h00
  · rw [hsz'] at hu
    have hu0' : u ≠ 0 := by unfold ThreadId at *; omega
    obtain ⟨jn, gt, hr, hj, hk⟩ := hrec u hu1 (by rw [hsz]; exact hu)
    dsimp only at hr ⊢; rw [hX0, hjo] at hr
    rw [hX u hu0', upd_self]
    by_cases hui : u = i' + 1
    · subst hui
      refine ⟨true, gt₀, ?_, fun _ => hfin.2.1, hk⟩
      rw [hth, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, if_pos rfl,
        if_pos (by rw [hsz]; omega), hrec_r]
      rfl
    · refine ⟨jn, gt, ?_, hj, hk⟩
      rw [hth, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, if_neg (Ne.symm hui)]
      exact hr
  · rw [hsz'] at hu
    show (upd G₁ 0 _ u).2 = _
    rw [hX u (by unfold ThreadId at *; omega)]; exact hnone u (by rw [hsz]; exact hu)
  · rw [hjb' u]
    by_cases hu : u = i' + 1
    · subst hu; simp
    · rw [if_neg hu, hjb u]
      constructor <;> intro h <;> unfold ThreadId at * <;> omega
  · refine hU.io.keep (by rw [hsz', hsz]) (fun u _ => ?_) fun e he _ => by rw [hm'] at he; exact he
    by_cases hu0 : u = 0
    · subst hu0; exact hgrow
    · rw [hcv u hu0]; exact VClock.le_refl _
  · rw [hjb' v] at hv
    have hv0 : v ≠ 0 := by
      intro e; subst e; rw [if_neg (Ne.symm hu0)] at hv; simp [joinedB] at hv
    by_cases hvi : v = i' + 1
    · subst hvi
      refine ⟨by rw [upd_ne _ _ hv0]; exact hfin.1, ?_⟩
      rw [hcv _ hv0, hc0]; exact VClock.le_merge_right _ _
    · rw [if_neg hvi] at hv
      obtain ⟨h1, h2⟩ := hU.jle v hv
      refine ⟨by rw [upd_ne _ _ hv0]; exact h1, ?_⟩
      rw [hcv _ hv0]; exact VClock.le_trans h2 hgrow

/-! ## `main`'s asyncs and joins -/

/-- `main` runs the task itself at its `j`-th async: its own increment. -/
theorem eager_spec {σ : Type} {s : σ} {rM : Res} {j k : Nat} (hp : rM.Plain) (hj : j < 3) (hk : k ≤ j)
    {G₁ : ThreadId → Gh} {m₁ : Mem} {d : Nat}
    (hi₁' : proto.inv (upd G₁ 0 (gSpawn rM j k)) { m₁ with current := 0 }) :
    proto.WP 0 ((callC ((fun a => (do discard (add a) : ConcM Tgt Unit)) cPtr) :
        CM Tgt σ Unit).run s)
      (fun r G' m' d' => r = ((), s) ∧ d' ≤ d ∧ m'.current = 0 ∧
        ∃ k' ≤ j + 1, proto.inv (upd G' 0 (gSpawn rM (j + 1) k')) m') G₁
      { m₁ with current := 0 } d := by
  refine WP.callC ?_
  show proto.WP 0 ((fun _ => ()) <$> add cPtr) _ G₁ _ d
  refine WP.map (WP.mono ?_ (add_spec 0 rM hp _ _ (incStep_main (k := k) hj) G₁ _ d hi₁' rfl))
  rintro _ G' m' d' ⟨hd', hc', hi'⟩
  exact ⟨rfl, hd', hc', k, by omega, hi'⟩

/-- At `main`'s stops before the await, the group records its `k` tasks. -/
theorem groups_spawn {G : ThreadId → Gh} {m : Mem} {rM : Res} {j k : Nat}
    (hi : proto.inv (upd G 0 (gSpawn rM j k)) m) : m.groups = grp k := by
  obtain ⟨rX, -, hU⟩ := hi
  obtain ⟨-, -, -, ⟨j, k', -, -, h0, -, hgr, -⟩ | ⟨i, k', w, -, -, h0, -⟩⟩ := hU.shape
  · change (upd G 0 (gSpawn rM _ k) 0).2 = _ at h0; rw [upd_self] at h0; cases h0; exact hgr
  · change (upd G 0 (gSpawn rM _ k) 0).2 = _ at h0; rw [upd_self] at h0; cases h0

/-- The tasks that `grp k` records. -/
theorem grp_tasks {m : Mem} {k : Nat} (hg : m.groups = grp k) (hk : k ≤ 3) :
    m.groupTasks gPtr = ⟨List.range' 1 k⟩ := by
  unfold Mem.groupTasks; rw [hg]
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> decide +kernel

/-- At `main`'s stops before the await, the group's token is the last task that it records. -/
theorem token_spawn {G : ThreadId → Gh} {m : Mem} {rM : Res} {j k : Nat}
    (hi : proto.inv (upd G 0 (gSpawn rM j k)) m) :
    (kids m).getLast? = (m.groupTasks gPtr).back? := by
  obtain ⟨rX, -, hU⟩ := hi
  obtain ⟨-, -, -, ⟨j', k', hk, hj, -, hsz, hgr, -⟩ | ⟨i, k', w, -, -, h0, -⟩⟩ := hU.shape
  · rw [grp_tasks hgr (by omega)]; unfold kids; rw [hsz]; exact (List.back?_toArray _).symm
  · change (upd G 0 (gSpawn rM j k) 0).2 = _ at h0; rw [upd_self] at h0; cases h0

theorem grp_unawaited {m : Mem} {k : Nat} (hg : m.groups = grp k) (g : Ptr) :
    m.groupAwaited g = false := by
  refine Bool.eq_false_iff.mpr fun h => ?_
  obtain ⟨i, hi, h⟩ := Array.any_iff_exists.mp h
  simp [hg, grp, GroupEntry.isAwaiter] at h

/-- Every thread has a clock (the memory at any current thread). -/
theorem inv_csize {G : ThreadId → Gh} {m : Mem} {c : ThreadId}
    (hi : proto.inv G { m with current := c }) : m.clocks.size = m.threads.size := by
  obtain ⟨rX, hiL, -⟩ := hi; exact hiL.w.csize

/-- `main` may use the group (the memory at any current thread). -/
theorem inv_cell {G : ThreadId → Gh} {m : Mem} {c : ThreadId}
    (hi : proto.inv G { m with current := c }) : GroupCell gPtr 0 (kids m) m := by
  obtain ⟨rX, -, hU⟩ := hi; exact hU.grp.congr rfl rfl

/-- One `Group.async` by `main` at its `j`-th async (`j < 3`, `k` tasks so far), under every
execution that an environment can pick: a thread (task `k + 1`; on an assignment failure, `main`
runs the task), `main`'s own `add`, or a deferred task (task `k + 1`, gated until the `await`). -/
theorem async_spec {σ : Type} {s : σ} {rM : Res} {j k : Nat}
    (hp : rM.Plain) (hj : j < 3) (hk : k ≤ j) (io : Io)
    {G : ThreadId → Gh} {m : Mem} {d : Nat} (hi : proto.inv (upd G 0 (gSpawn rM j k)) m) :
    proto.WP 0 ((groupAsyncWithPolicyC .available gPtr io (Tgt.add_task gPtr cPtr)
        ((fun a => (do discard (add a) : ConcM Tgt Unit)) cPtr) : CM Tgt σ Unit).run s)
      (fun r G' m' d' => r = ((), s) ∧ d' < d ∧ m'.current = 0 ∧
        ∃ k' ≤ j + 1, proto.inv (upd G' 0 (gSpawn rM (j + 1) k')) m') G m d := by
  refine WP.groupAsyncWithPolicyC fun k₁ hk₁ => ⟨gSpawn rM j k, hi, fun G₁ m₁ hg₁ hi₁ c hc3 => ?_⟩
  have hi₁' : proto.inv (upd G₁ 0 (gSpawn rM j k)) { m₁ with current := 0 } := by
    rw [← hg₁, upd_same]; exact fits.inv_cur 0 hi₁ (by rw [hg₁]; exact (by decide : LPh.out ≠ LPh.gone))
  have heager := eager_spec (s := s) (d := k₁) hp hj hk hi₁'
  unfold groupAsyncOutcomes at hc3
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl
  · -- a thread, or `main` when the assignment fails
    rw [groupAsyncOutcomeC, if_pos rfl]
    refine WP.groupAsyncCFail fun k₂ hk₂ => ⟨gSpawn rM j k, hi₁', fun G₂ m₂ hg₂ hi₂ => ?_⟩
    obtain ⟨rP, hpP, hiP⟩ := inv_copy_plain hp hi₂ hg₂
    refine ⟨fun _ => ?_, gOut rP (.task false), kids m₂, (kids m₂).getLast?, ⟨rfl, rfl, rP, hpP, rfl⟩,
      inv_csize hiP, grp_unawaited (groups_spawn hiP) _,
      token_spawn (m := { m₂ with current := 0 }) hiP, (grpBlk hiP).of_blocks rfl, inv_cell hiP, fun child m' m₃ hf hr hcell => ?_⟩
    · have hi₂' : proto.inv (upd G₂ 0 (gSpawn rM j k)) { m₂ with current := 0 } := by
        rw [← hg₂, upd_same]
        exact fits.inv_cur 0 hi₂ (by rw [hg₂]; exact (by decide : LPh.out ≠ LPh.gone))
      exact WP.mono (fun r G' m' d' ⟨h1, h2, h3, h4⟩ => ⟨h1, by omega, h3, h4⟩)
        (eager_spec (s := s) (d := k₂) hp hj hk hi₂')
    · obtain ⟨rfl, hc', hi'⟩ := inv_spawnParts hpP hj hiP (by rw [upd_self]) hf hr hcell rfl
      rw [upd_comm G₂ _ _ (Nat.succ_ne_zero k).symm, upd_upd] at hi'
      exact ⟨rfl, by omega, by rw [Mem.setGroup_eq]; exact hc', k + 1, by omega, hi'⟩
  · -- `main` runs the task itself
    rw [groupAsyncOutcomeC, if_neg (by decide), if_pos rfl]
    exact WP.mono (fun r G' m' d' ⟨h1, h2, h3, h4⟩ => ⟨h1, by omega, h3, h4⟩) heager
  · -- a deferred task
    rw [groupAsyncOutcomeC, if_neg (by decide), if_neg (by decide)]
    refine WP.groupDeferC fun k₂ hk₂ => ⟨gSpawn rM j k, hi₁', fun G₂ m₂ hg₂ hi₂ => ?_⟩
    obtain ⟨rP, hpP, hiP⟩ := inv_copy_plain hp hi₂ hg₂
    refine ⟨gOut rP (.task false), kids m₂, (kids m₂).getLast?, ⟨rfl, rfl, rP, hpP, rfl⟩,
      fun _ => ⟨rfl, .inr rfl⟩, inv_csize hiP, grp_unawaited (groups_spawn hiP) _,
      token_spawn (m := { m₂ with current := 0 }) hiP, (grpBlk hiP).of_blocks rfl, inv_cell hiP,
      fun child m' m₃ hf hr hcell => ?_⟩
    obtain ⟨rfl, hc', hi'⟩ := inv_spawnParts hpP hj hiP (by rw [upd_self]) hf hr hcell rfl
    rw [upd_comm G₂ _ _ (Nat.succ_ne_zero k).symm, upd_upd] at hi'
    exact ⟨rfl, by omega, by rw [Mem.setGroup_eq]; exact hc', k + 1, by omega, hi'⟩

/-- The async loop's invariant: `main` did `local10` asyncs. -/
def spawnInv (rM : Res) (s : groupCounterLocals) (G : ThreadId → Gh) (m : Mem) (_ : Nat) : Prop :=
  m.current = 0 ∧ s.local10.toNat ≤ 3 ∧
    ∃ k ≤ s.local10.toNat, proto.inv (upd G 0 (gSpawn rM s.local10.toNat k)) m

/-- The async loop ends after 3 asyncs. -/
def spawnPost (rM : Res) (r : groupCounterExit × groupCounterLocals) (G : ThreadId → Gh) (m : Mem)
    (_ : Nat) : Prop :=
  r.1 = .br12 ∧ m.current = 0 ∧ ∃ k ≤ 3, proto.inv (upd G 0 (gSpawn rM 3 k)) m

theorem loop13_body (rM : Res) (hp : rM.Plain) (io : Io) (s : groupCounterLocals) (G : ThreadId → Gh) (m : Mem)
    (d : Nat) (h : spawnInv rM s G m d) :
    proto.WP 0 ((groupCounter.loop13 io cPtr gPtr).run s) (fun r G' m' d' =>
      if groupCounter.again13 r.1 then spawnInv rM r.2 G' m' d' ∧
        (d' < d ∨ d' = d ∧ (fun _ => 0) r.2 < (fun (_ : groupCounterLocals) => 0) s)
      else spawnPost rM r G' m' d') G m d := by
  obtain ⟨hc, hle, k, hk, hi⟩ := h
  unfold groupCounter.loop13
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  refine WP.bind ?_
  show proto.WP 0 (ConcM.liftMem Zig.tick >>= fun a => pure (a, s)) _ _ _ _
  refine WP.bind (fits.wp_tick_plain hi hc (fun h => nomatch h) hp fun m' hc' hi' => WP.pure' ?_)
  simp only [StateT.run_get, pure_bind]
  split
  · rename_i hlt
    have hlt' : s.local10.toNat < 3 := by simpa [lt, BitVec.ult] using hlt
    simp only [StateT.run_bind, bind_assoc, pure_bind]
    refine WP.bind (WP.mono ?_ (async_spec hp hlt' hk io hi'))
    rintro r G' m' d' ⟨rfl, hd', hc', k', hk', hi'⟩
    simp only [StateT.run_pure, pure_bind, StateT.run_bind]
    refine WP.bind (WP.callRC (fun e he =>
      (add_one_noErr (a := s.local10) (by have := s.local10.isLt; omega) e he).elim) fun i23 hadd => ?_)
    have h23 := add_one_ok (a := s.local10) hadd (by have := s.local10.isLt; omega)
    simp only [StateT.run_modify, StateT.run_pure, pure_bind]
    refine WP.pure' ?_
    simp only [groupCounter.again13, ↓reduceIte]
    refine ⟨⟨hc', by simp only; omega, k', by simp only; omega, by simp only; rw [h23]; exact hi'⟩,
      .inl hd'⟩
  · rename_i hge
    have hge' : ¬ s.local10.toNat < 3 := by simpa [lt, BitVec.ult] using hge
    have heq : s.local10.toNat = 3 := by omega
    simp only [StateT.run_pure, pure_bind]
    refine WP.pure' ?_
    simp only [groupCounter.again13, Bool.false_eq_true, ↓reduceIte]
    exact ⟨rfl, hc', k, by omega, heq ▸ hi'⟩

/-- `main`'s join of task `i + 1`, at `joins i k`. -/
theorem wp_join {σ : Type} {s : σ} {rM : Res} {i k : Nat} (u : ThreadId) (hu : u = i + 1)
    (hik : i < k) {G : ThreadId → Gh} {m : Mem} {n : Nat} (hc : m.current = 0)
    (hi : proto.inv (upd G 0 (gJoins rM i k)) m)
    {Q : Unit × σ → (ThreadId → Gh) → Mem → Nat → Prop}
    (h : ∀ k₁, n = k₁ + 1 → ∀ G₁ m', m'.current = 0 →
      ∀ rM', proto.inv (upd G₁ 0 (gJoins rM' (i + 1) k)) m' → Q ((), s) G₁ m' k₁) :
    proto.WP 0 ((joinC u : CM Tgt σ Unit).run s) Q G m n := by
  subst hu
  obtain ⟨-, hgr, -, gt, hr⟩ := task_rec (w := false) hik hi (by rw [upd_self]; rfl)
  refine WP.joinC hr (handleOpen_own hr hc.symm rfl rfl (.inr (hgr _)))
    (by rw [hc]; unfold ThreadId; omega) fun k₁ hk₁ => ⟨_, inv_claim hc hi hr, fun G₁ m₁ hg₁ hi₁ => ?_⟩
  have hX : (G₁ 0).2 = .joins i k true := by rw [hg₁]; rfl
  obtain ⟨hlt, hgr₁, h00, gt₁, hr₁⟩ := task_rec hik hi₁ hX
  have hcyc : Thread.joinCycle m₁ 0 = false :=
    joinCycle_of_free fun r hr => .inl (by rw [h00] at hr; cases hr; rfl)
  refine ⟨fun _ => ⟨Nat.succ_pos _, hlt, ⟨rfl, .inl ⟨i, k, rfl⟩⟩,
    by simp [Thread.joinValid, Mem.isGated, hr₁, hgr₁, hcyc]⟩, fun hfin m' hj => ?_⟩
  obtain ⟨hc', rM', hi'⟩ := inv_join hik hi₁ hg₁ hfin hj
  exact h k₁ hk₁ G₁ m' hc' rM' hi'

/-- `Group.await`'s joins of the tasks `i + 1 … k`, in order. -/
theorem joins_spec {σ : Type} {s : σ} {k : Nat} :
    ∀ (n i : Nat), i + n = k → ∀ {rM : Res} {G : ThreadId → Gh} {m : Mem} {d : Nat}, m.current = 0 →
      proto.inv (upd G 0 (gJoins rM i k)) m →
      ∀ {Q : PUnit × σ → (ThreadId → Gh) → Mem → Nat → Prop},
      (∀ rM' G' m' d', m'.current = 0 → proto.inv (upd G' 0 (gJoins rM' k k)) m' →
        Q (PUnit.unit, s) G' m' d') →
      proto.WP 0 ((forIn (List.range' (i + 1) n) PUnit.unit fun tid (_ : PUnit) =>
        (do joinC tid; pure (ForInStep.yield PUnit.unit) : CM Tgt σ (ForInStep PUnit))).run s)
        Q G m d
  | 0, i, hik, rM, G, m, d, hc, hi, Q, h => by
    simp only [List.range'_zero, List.forIn_nil, StateT.run_pure]
    obtain rfl : i = k := by omega
    exact WP.pure' (h rM G m d hc hi)
  | n + 1, i, hik, rM, G, m, d, hc, hi, Q, h => by
    rw [List.range'_succ]
    simp only [List.forIn_cons, StateT.run_bind, bind_assoc]
    refine WP.bind (wp_join (i + 1) rfl (by omega) hc hi fun k₁ _ G₁ m' hc' rM' hi' => ?_)
    simp only [StateT.run_pure, pure_bind]
    exact joins_spec n (i + 1) (by omega) hc' hi' h

/-- The group after `Group.await`'s take of its `k` tasks: `main` is its awaiter, if it had one. -/
def taken (k : Nat) : Array (Ptr × GroupEntry) := if k = 0 then #[] else #[(gPtr, .awaiter 0)]

/-- `Group.await`'s take of the group's `k` tasks: 1 … k. -/
theorem take_run {G : ThreadId → Gh} {m : Mem} {rM : Res} {k : Nat} (hk : k ≤ 3)
    (hi : proto.inv (upd G 0 (gSpawn rM 3 k)) m) (hc : m.current = 0) :
    ∃ m', ((Thread.groupTake gPtr).run m).run = some (.ok (⟨List.range' 1 k⟩,
        { m' with scOff := m'.scOffIf true, groups := taken k })) ∧
      m'.threads = m.threads ∧ m'.current = 0 ∧ proto.inv (upd G 0 (gSpawn rM 3 k)) m' := by
  have hg := groups_spawn hi
  have ht := grp_tasks hg hk
  have hr : (grp k).filter (·.1 != gPtr) ++
      (if (⟨List.range' 1 k⟩ : Array ThreadId).isEmpty then #[] else #[(gPtr, .awaiter 0)]) =
        taken k := by
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> decide +kernel
  obtain ⟨m', hrun, hrec, hcell⟩ := Thread.groupTake_run (grp_unawaited hg _) (grpBlk hi)
    (hc.symm ▸ (inv_cell (c := m.current) hi)) (token_spawn hi)
  rw [ht, hc, hg, hr] at hrun
  rw [hc] at hcell
  exact ⟨m', hrun, hrec.threads, hrec.current.trans hc,
    proto_records hi (by rw [hc]; simp [joinedB]) hrec hcell⟩

theorem taken_no_task (k : Nat) (u : ThreadId) : (taken k).any (·.2 == .task u) = false := by
  unfold taken; split <;> simp

/-- After the `k` joins and the end of the await (`Thread.groupDone`): `main` takes the counter back (`FLock.Inv.take`), which holds 3 (`k`
tasks and `3 - k` of its own increments); every thread is joined, and the tasks' read shares of
`io` are back: `main` owns `io` alone (`ReadShared.reclaim`). -/
theorem inv_final {G : ThreadId → Gh} {m₀ : Mem} {rM : Res} {k : Nat} (hc : m₀.current = 0)
    (hi : proto.inv (upd G 0 (gJoins rM k k)) m₀) :
    ∃ m, ((Thread.groupDone gPtr ⟨List.range' 1 k⟩).run m₀).run = some (.ok ((), m)) ∧
    m.threads.size = m₀.threads.size ∧ m.current = 0 ∧
    ∃ own rX r, FOwned (upd own 0 r) rX m ∧
      ((fun r => r = own 0) ⋆ (up (pts (cPtr.add 20) 4 (BitVec.ofNat 32 3)) ⋆
        fun r => r = L.wordR m)) r ∧
      m.threads.size = k + 1 ∧ allConsumed m ∧ m.BlkOk 0 24 8 .stack ∧ m.BlkOk 1 16 1 .stack ∧
      RegionOwned IoR m (m.clocks[0]!) ∧
      ∀ u < m.threads.size, VClock.le (m.clocks[u]!) (m.clocks[0]!) = true := by
  obtain ⟨rX, hiL, hU⟩ := hi
  obtain ⟨h00, hrec, hnone, hph⟩ := hU.shape
  have hX0 : (upd G 0 (gJoins rM k k) 0).2 = .joins k k false := by rw [upd_self]; rfl
  obtain ⟨j, k', -, -, h0, -⟩ | ⟨i, k', w, -, hk3, h0, hsz, -, hjb⟩ := hph
  · exfalso; change (upd G 0 (gJoins rM k k) 0).2 = _ at h0; rw [hX0] at h0; cases h0
  obtain ⟨e1, e2⟩ : i = k ∧ k' = k := by
    change (upd G 0 (gJoins rM k k) 0).2 = _ at h0; rw [hX0] at h0; cases h0; exact ⟨rfl, rfl⟩
  subst i k'
  have hfinu : ∀ u, 1 ≤ u → u ≤ k → (upd G 0 (gJoins rM k k) u).2 = .fin := by
    intro u h1 h3
    obtain ⟨jn, gt, hr, hj, -⟩ := hrec u h1 (by rw [hsz]; unfold ThreadId at *; omega)
    have hjt := (hjb u).mpr ⟨h1, h3⟩
    unfold joinedB at hjt; rw [hr] at hjt
    have : jn = true := by
      cases jn
      · simp at hjt
      · rfl
    exact hj this
  have hF : L.Free (upd G 0 (gJoins rM k k)) := by
    intro u hu
    by_cases h0 : u = 0
    · subst h0; simp only [FLock.pl] at hu; rw [upd_self] at hu; cases hu
    · by_cases h3 : u ≤ k
      · have := (hU.jle u ((hjb u).mpr ⟨Nat.pos_of_ne_zero h0, h3⟩)).1
        simp only [FLock.pl] at hu
        rw [show L.ph (upd G 0 (gJoins rM k k) u) = (upd G 0 (gJoins rM k k) u).1.ph from rfl,
          this] at hu
        cases hu
      · have := (hiL.w.live u (LPh.ne_gone_of_held hu)).1
        rw [hsz] at this; unfold ThreadId at *; omega
  have hall : ∀ u < m₀.threads.size, VClock.le (m₀.clocks[u]!) (m₀.clocks[0]!) = true := fun u hu => by
    by_cases h0 : u = 0
    · subst h0; exact VClock.le_refl _
    · rw [hsz] at hu
      exact (hU.jle u ((hjb u).mpr ⟨Nat.pos_of_ne_zero h0, by unfold ThreadId at *; omega⟩)).2
  -- the end of the await: an access to the group and its new token, both in the protocol's rest
  have hio := hU.io.reclaim (by rw [hsz]; exact Nat.succ_pos _) hall
  have hcell : GroupCell gPtr m₀.current [] m₀ := hc.symm ▸ hU.grp.drain fun u hu => hall u (by
    unfold kids at hu; have := (List.mem_range'_1.mp hu).2; unfold ThreadId at *; omega)
  obtain ⟨m₁, hrun, hrec', -, hle⟩ := Thread.groupDone_run (tids := ⟨List.range' 1 k⟩)
    (grpBlk ⟨rX, hiL, hU⟩) hcell fun he => by
      unfold kids; rw [hsz]; cases k with
      | zero => rfl
      | succ k => cases he
  rw [hc] at hle
  obtain ⟨rG, hG, hsub⟩ := rest_group hU.rest
  have hiL := ((hiL.records hrec' (rest_group_at hU.rest)).groups
    (m₁.groups.filter (· != (gPtr, .awaiter m₁.current))) (so := m₁.scOff)).setGroup none hG hsub
  have hrest := rest_setGroup hU.rest none
  generalize hm : Mem.setGroup { m₁ with groups := _ } gPtr none = m at hrun
  replace hiL : L.Inv _ (rX.setGroup gPtr none) m := hm ▸ hiL
  rw [Mem.setGroup_eq] at hm
  have hth : m.threads = m₀.threads := by rw [← hm]; exact hrec'.threads
  have hcl : m.clocks = m₁.clocks := by rw [← hm]
  have hall₁ : ∀ u < m.threads.size, VClock.le (m.clocks[u]!) (m.clocks[0]!) = true := fun u hu => by
    rw [hcl]; exact hle u (hall u (hth ▸ hu))
  obtain ⟨rL, hR, hsep, ho⟩ := hiL.take (t := 0) hF
    (by rw [upd_self]; exact (by decide : LPh.out ≠ LPh.gone)) hall₁
    (.of_R fun _ => .up _)
  have hR3 : up (pts (cPtr.add 20) 4 (BitVec.ofNat 32 3)) rL := by
    have : R (fun u => (upd G 0 (gJoins rM k k) u).2) rL := hR
    have hc : ∀ u, 1 ≤ u → u ≤ 3 →
        (upd G 0 (gJoins rM k k) u).2.count = if u ≤ k then 1 else 0 := by
      intro u h1 h3
      split
      · rename_i h; rw [hfinu u h1 h]; rfl
      · rename_i h
        rw [show (upd G 0 (gJoins rM k k) u).2 = .none from
          hnone u (by rw [hsz]; unfold ThreadId at *; omega)]; rfl
    have h3 : sum (fun u => (upd G 0 (gJoins rM k k) u).2) = 3 := by
      show (upd G 0 (gJoins rM k k) 0).2.count + (upd G 0 (gJoins rM k k) 1).2.count +
        (upd G 0 (gJoins rM k k) 2).2.count + (upd G 0 (gJoins rM k k) 3).2.count = 3
      rw [hc 1 (by decide) (by decide), hc 2 (by decide) (by decide),
        hc 3 (by decide) (by decide), upd_self]
      show 3 - k + _ + _ + _ = 3
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> rfl
    unfold R at this; rw [h3] at this; exact this
  have hcons : allConsumed m₀ := allConsumed_of_recs fun u hu => by
    by_cases hu0 : u = 0
    · subst hu0; exact ⟨_, h00, rfl⟩
    · obtain ⟨jn, gt, hr', -, -⟩ := hrec u (Nat.pos_of_ne_zero hu0) hu
      have hjt := (hjb u).mpr ⟨Nat.pos_of_ne_zero hu0, by rw [hsz] at hu; unfold ThreadId at *; omega⟩
      unfold joinedB at hjt
      rw [hr'] at hjt
      simp only [Option.map_some, Option.getD_some, Bool.and_eq_true] at hjt
      exact ⟨_, hr', by simpa using hjt.2⟩
  refine ⟨m, hrun, congrArg Array.size hth, by rw [← hm]; exact hrec'.current.trans hc, _, _, _, ho,
    sep_mono_right (fun _ h => sep_mono_left (fun r (h : r = rL) => by subst h; exact hR3) h) hsep,
    (congrArg Array.size hth).trans hsz, allConsumed_of_threads hcons hth, blk0 hiL hrest, blk1 hiL hrest,
    fun e he hR => ?_, hall₁⟩
  have he : e ∈ m₁.footprint := by rw [← hm] at he; exact he
  rw [hcl]
  refine VClock.le_trans (hio e ((hrec'.new e he).resolve_right fun ⟨h, _⟩ => ?_) hR)
    (hrec'.clock 0)
  have := group_block (h e.off (Nat.le_refl _) (by have := hR.2.1; omega))
  rw [show e.block = 0 from hR.1] at this; cases this

/-! ## `main` -/

/-- The start: no thread. -/
def G0 : ThreadId → Gh := fun _ => (⟨.gone, rnil, rnil⟩, .none)

theorem enc_io (io : Io) : (Enc.encode io).size = 16 := LawfulEnc.size_encode io

/-- The initial mutex. -/
def mutex0 : Io_Mutex := { state := { raw := Io_Mutex_State.unlocked } }

theorem enc_mutex : Enc.encode mutex0 = Enc.encode (0 : BitVec 32) := by decide +kernel

theorem enc_mutex_size : (Enc.encode mutex0).size = 4 := by
  rw [enc_mutex]; exact LawfulEnc.size_encode _

/-- Before the first spawn, `main` retains its real plain caller part. It gives `io`, both
extents and the immutable Group bytes to the framed rest, and the mutex/counter to the lock. -/
theorem inv_start {m : Mem} {own : ThreadId → Res} {io : Io} {A A' : Nat} {rIO rStable rM rC rW : Res}
    (ho : FOwned (upd own 0 (rsum (rsum rM (rsum rC rW)) (rsum rIO rStable))) rnil m)
    (hown : ∀ u, u ≠ 0 → own u = rnil)
    (hd : FHeap.Disjoint (rsum rM (rsum rC rW)).heap (rsum rIO rStable).heap)
    (hdM : FHeap.Disjoint rM.heap (rsum rC rW).heap) (hdCW : FHeap.Disjoint rC.heap rW.heap)
    (hIO : up (bytesAt cPtr A 24 .stack (Enc.encode io)) rIO)
    (hW : up (bytesAt (cPtr.add 16) A 24 .stack (Enc.encode mutex0)) rW)
    (hC : up (bytesAt ((cPtr.add 16).add 4) A 24 .stack (Enc.encode (0 : BitVec 32))) rC)
    (hM : plain rM) (hdStable : FHeap.Disjoint rIO.heap rStable.heap)
    (hStable : (bext 0 24 .stack ⋆ (bext 1 16 .stack ⋆
      up (bytesAt gPtr A' 16 .stack (Enc.encode group0)))) rStable)
    (hA : A % 8 = 0) (hA'' : A' % 8 = 0) (hth : m.threads = #[{ spawner := 0, joined := true }])
    (hat : m.atomics = #[]) (hq : m.waiters = #[]) (hgr : m.groups = #[]) :
    proto.inv (upd G0 0 (gSpawn rM 0 0)) m := by
  have h1 : m.threads.size = 1 := by rw [hth]; rfl
  have ht : 0 < m.threads.size := by rw [h1]; decide
  -- the word's block and bytes
  have hown0 : (((up (bytesAt (cPtr.add 16) A 24 .stack (Enc.encode mutex0)) ⋆
      bext 0 24 .stack) ⋆ (plain ⋆ (bext 1 16 .stack ⋆ (up (bytesAt gPtr A' 16 .stack (Enc.encode group0)) ⋆
        (up (bytesAt ((cPtr.add 16).add 4) A 24 .stack (Enc.encode (0 : BitVec 32))) ⋆
          up (bytesAt cPtr A 24 .stack (Enc.encode io))))))))
      (upd own 0 (rsum (rsum rM (rsum rC rW)) (rsum rIO rStable)) 0) := by
    rw [upd_self]
    have h : ((plain ⋆
        (up (bytesAt ((cPtr.add 16).add 4) A 24 .stack (Enc.encode (0 : BitVec 32))) ⋆
          up (bytesAt (cPtr.add 16) A 24 .stack (Enc.encode mutex0)))) ⋆
        (up (bytesAt cPtr A 24 .stack (Enc.encode io)) ⋆ (bext 0 24 .stack ⋆
          (bext 1 16 .stack ⋆ up (bytesAt gPtr A' 16 .stack (Enc.encode group0))))))
        (rsum (rsum rM (rsum rC rW)) (rsum rIO rStable)) :=
      ⟨_, _, hd, rfl, ⟨_, _, hdM, rfl, hM, _, _, hdCW, rfl, hC, hW⟩,
        _, _, hdStable, rfl, hIO, hStable⟩
    have e : ((plain ⋆
        (up (bytesAt ((cPtr.add 16).add 4) A 24 .stack (Enc.encode (0 : BitVec 32))) ⋆
          up (bytesAt (cPtr.add 16) A 24 .stack (Enc.encode mutex0)))) ⋆
        (up (bytesAt cPtr A 24 .stack (Enc.encode io)) ⋆ (bext 0 24 .stack ⋆
          (bext 1 16 .stack ⋆ up (bytesAt gPtr A' 16 .stack (Enc.encode group0)))))) =
        ((up (bytesAt (cPtr.add 16) A 24 .stack (Enc.encode mutex0)) ⋆ bext 0 24 .stack) ⋆
        (plain ⋆ (bext 1 16 .stack ⋆ (up (bytesAt gPtr A' 16 .stack (Enc.encode group0)) ⋆
          (up (bytesAt ((cPtr.add 16).add 4) A 24 .stack (Enc.encode (0 : BitVec 32))) ⋆
            up (bytesAt cPtr A 24 .stack (Enc.encode io))))))) := by ac_rfl
    rw [e] at h; exact h
  obtain ⟨blk, hblk, hl, hA', hS', hK', hx⟩ :=
    ho.bytesOf ht (rfl : (cPtr.add 16).block = some 0) (by rw [enc_mutex_size]; decide) hown0
  have h0 : L.U32 m 0 := by
    show (intOfBytes 32 (curBytes m 0 16 4)).run = _
    unfold curBytes; rw [hblk]
    simp only [Option.map_some, Option.getD_some]
    rw [show (16 : Nat) = (cPtr.add 16).off.toNat from rfl,
      show 4 = (Enc.encode mutex0).size from enc_mutex_size.symm, hx, enc_mutex]
    exact intOfBytes_rmw 0
  -- `io` to the rest
  have ho' := ho.give (t := 0) ht (by rw [upd_self]) hd
  rw [upd_upd] at ho'
  have hGu : ∀ u, u ≠ 0 → upd G0 0 (gSpawn rM 0 0) u = G0 u := fun u h => upd_ne _ _ h
  have hjb : ∀ u, joinedB m u = false := by
    intro u; unfold joinedB
    by_cases hu : u = 0
    · subst hu; rfl
    · have : m.threads.size ≤ u := by rw [h1]; unfold ThreadId at *; omega
      simp [hu, Array.getElem?_eq_none this]
  have hkids : kids m = [] := by unfold kids; rw [h1]; rfl
  have hRest : IoRest none (rsum rIO rStable) := ⟨A, _, hA, enc_io io,
    by cases io; exact LawfulEnc.decode_encode _, rIO, rStable, hdStable, rfl, hIO,
    sep_mono_right (fun _ h => sep_mono_right (fun _ h' =>
      ⟨A', hA'', by rw [← encode_group]; exact h'⟩) h) hStable⟩
  refine ⟨rsum (rsum rIO rStable) rnil, FLock.Inv.make (t := 0) (rL := rC) (rW := rW) ho' rfl ht (fun u hu => ?_)
    (by rw [upd_self, upd_self]; rfl) (by rw [upd_self]; exact hdM) hdCW (fun l => ?_) hW.2.1 hW.2.2
    (fun u => ?_) (fun u => ?_) ?_ ⟨blk, hblk, hl, by rw [hS']; decide,
      by show (blk.addr + 16) % 4 = 0; rw [hA']; omega, by rw [hK']; decide,
      by rw [hK']; decide⟩ h0 (by rw [hat]; simp) (LockWord.waiters_empty hq)
    ((allLe_of_one h1 (VClock.le_refl _)).on _), ?_⟩
  · rw [upd_ne _ _ hu, hown u hu]
    unfold FLock.own; rw [hGu u hu]; split <;> simp [G0, FLock.prod, rnil_rsum]
  · rw [up_bytesAt_some hW rfl l, enc_mutex_size]
    refine .trans ?_ L.in_iff.symm
    show _ ↔ l.1 = 0 ∧ 16 ≤ l.2 ∧ l.2 < 16 + 4
    simp [cPtr, Ptr.add]
  · by_cases hu : u = 0
    · subst hu; rw [upd_self]; exact .inl ⟨.inl rfl, ht, rfl⟩
    · rw [hGu u hu]; exact .inr rfl
  · by_cases hu : u = 0
    · subst hu; rw [upd_self]; rfl
    · rw [hGu u hu]; rfl
  · -- the counter holds `0`
    show R _ rC
    have hsum : sum (fun u => (upd G0 0 (gSpawn rM 0 0) u).2) = 0 := by
      show (upd G0 0 (gSpawn rM 0 0) 0).2.count + (upd G0 0 (gSpawn rM 0 0) 1).2.count +
        (upd G0 0 (gSpawn rM 0 0) 2).2.count + (upd G0 0 (gSpawn rM 0 0) 3).2.count = 0
      rw [upd_self, hGu 1 (by decide), hGu 2 (by decide), hGu 3 (by decide)]; rfl
    unfold R; rw [hsum]
    exact ⟨⟨A, 24, .stack, Enc.encode (0 : BitVec 32), by simp [cPtr, Ptr.add]; omega,
      LawfulEnc.size_encode _, LawfulEnc.decode_encode _, hC.1, by decide⟩, hC.2.1, hC.2.2⟩
  · refine ⟨⟨by rw [hth]; rfl, fun u hu1 hu => by rw [h1] at hu; unfold ThreadId at *; omega,
      fun u hu => ?_, .inl ⟨0, 0, Nat.le_refl _, by decide, ?_, h1, by rw [hgr]; simp [grp], hjb⟩⟩,
      fun e he hr => .inr fun u hu => ?_, by rw [rsum_rnil, hkids]; exact hRest,
      fun v hv => (by rw [hjb v] at hv; cases hv), ?_⟩
    · show (upd G0 0 (gSpawn rM 0 0) u).2 = _
      rw [hGu u (by rw [h1] at hu; unfold ThreadId at *; omega)]; rfl
    · show (upd G0 0 (gSpawn rM 0 0) 0).2 = _; rw [upd_self]; rfl
    · -- every access to `io` happened before `main`, which owned it
      have : u = 0 := by rw [h1] at hu; unfold ThreadId at *; omega
      subst this
      have hio : rIO.heap (e.block, e.off) ≠ none :=
        (up_bytesAt_some hIO rfl _).mpr ⟨hr.1, by simp [cPtr], by rw [enc_io]; simp [cPtr]; exact hr.2.2⟩
      refine (ho.owns 0 ht).1 e he (.inl ⟨e.off, Nat.le_refl _, by have := hr.2.1; omega, ?_⟩)
      rw [upd_self]
      exact Res.excl_sep rfl rfl (.inr (Res.excl_of_heap (rsum_heap_ne_l (b := rStable) hio)))
    · rw [hkids]
      refine .of_owns (ho.owns 0 ht).1 (by rw [ho.csize]; exact ht) fun l hl => ?_
      rw [upd_self]
      exact Res.excl_sep rfl rfl (.inr (Res.excl_of_heap (rest_group_at hRest l hl)))

/-- The start memory holds the parts: `main` holds the plain mode (for its stack blocks), no
thread owns anything else, the rest is empty. -/
theorem start (σ : Placement) : FOwned plainOwn rnil { mem0 σ with current := 0 } :=
  FOwned.start0_plain σ

/-- The fresh `Counter`'s bytes in three parts: `io`, the mutex, the counter. -/
theorem split_counter {A : Nat} {r : Res}
    (h : up (bytesAt cPtr A 24 .stack (Array.replicate 24 .undef)) r) :
    (up (bytesAt cPtr A 24 .stack ((Array.replicate 24 Byte.undef).extract 0 16)) ⋆
      (up (bytesAt (cPtr.add 16) A 24 .stack
        (((Array.replicate 24 Byte.undef).extract 16).extract 0 4)) ⋆
       up (bytesAt ((cPtr.add 16).add 4) A 24 .stack
        (((Array.replicate 24 Byte.undef).extract 16).extract 4)))) r :=
  sep_mono_right (fun _ h => up_sep ⟨bytesAt_split h.1 (k := 4) (by simp), h.2⟩)
    (up_sep ⟨bytesAt_split h.1 (k := 16) (by simp), h.2⟩)

/-! The order of `main`'s resources at its stores: the store's bytes next to their block's extent. -/

theorem sep_lcomm {P Q R : FAssn} {r : Res} (h : (P ⋆ (Q ⋆ R)) r) : (Q ⋆ (P ⋆ R)) r :=
  sep_assoc (sep_mono_left (fun _ h => sep_comm h) (sep_assoc' h))

theorem order₁ {I W C b G : FAssn} {r : Res} (h : (((I ⋆ (W ⋆ C)) ⋆ b) ⋆ G) r) :
    ((I ⋆ b) ⋆ ((W ⋆ C) ⋆ G)) r := by
  have e : (((I ⋆ (W ⋆ C)) ⋆ b) ⋆ G) = ((I ⋆ b) ⋆ ((W ⋆ C) ⋆ G)) := by ac_rfl
  rw [e] at h; exact h

theorem order₂ {I W C b G : FAssn} {r : Res} (h : ((I ⋆ b) ⋆ ((W ⋆ C) ⋆ G)) r) :
    ((W ⋆ b) ⋆ (I ⋆ (C ⋆ G))) r := by
  have e : ((I ⋆ b) ⋆ ((W ⋆ C) ⋆ G)) = ((W ⋆ b) ⋆ (I ⋆ (C ⋆ G))) := by ac_rfl
  rw [e] at h; exact h

theorem order₃ {I W C b G : FAssn} {r : Res} (h : ((W ⋆ b) ⋆ (I ⋆ (C ⋆ G))) r) :
    ((C ⋆ b) ⋆ (I ⋆ (W ⋆ G))) r := by
  have e : ((W ⋆ b) ⋆ (I ⋆ (C ⋆ G))) = ((C ⋆ b) ⋆ (I ⋆ (W ⋆ G))) := by ac_rfl
  rw [e] at h; exact h

theorem order₄ {I W C b G : FAssn} {r : Res} (h : ((C ⋆ b) ⋆ (I ⋆ (W ⋆ G))) r) :
    (((C ⋆ b) ⋆ (I ⋆ W)) ⋆ G) r := by
  have e : ((C ⋆ b) ⋆ (I ⋆ (W ⋆ G))) = (((C ⋆ b) ⋆ (I ⋆ W)) ⋆ G) := by ac_rfl
  rw [e] at h; exact h

theorem order₅ {I W C b₀ b₁ G pl : FAssn} {r : Res}
    (h : (((C ⋆ b₀) ⋆ (I ⋆ W)) ⋆ ((G ⋆ b₁) ⋆ pl)) r) :
    ((pl ⋆ (C ⋆ W)) ⋆ (I ⋆ (b₀ ⋆ (b₁ ⋆ G)))) r := by
  have e : (((C ⋆ b₀) ⋆ (I ⋆ W)) ⋆ ((G ⋆ b₁) ⋆ pl)) =
      ((pl ⋆ (C ⋆ W)) ⋆ (I ⋆ (b₀ ⋆ (b₁ ⋆ G)))) := by ac_rfl
  rw [e] at h; exact h

/-- A field pointer of the `Counter` from `main`'s extent of block 0. -/
theorem projOf {m : Mem} {own : ThreadId → Res} {rO : Res} {R : FAssn} (ho : FOwned own rO m)
    (ht : 0 < m.threads.size) (h : (bext 0 24 .stack ⋆ R) (own 0)) {k : Nat} (hk : k ≤ 24) :
    (ptrProject cPtr (·.add k)).run m = pure (cPtr.add k, m) := by
  obtain ⟨blk, hb, -, hsz, -⟩ := ho.blkOf ht h
  exact ptrProject_block_run hb rfl (by decide) (by simp [cPtr, hsz]; omega)

set_option maxHeartbeats 4000000 in
theorem main_spec (σ : Placement) (io : Io) (d : Nat) :
    proto.WP 0 (groupCounter io) QM G0 { mem0 σ with current := 0 } d := by
  unfold groupCounter
  have ht0 : ({ mem0 σ with current := 0 } : Mem).threads = #[{ spawner := 0, joined := true }] :=
    rfl
  -- the `Counter`: block 0
  refine WP.bind (WP.liftMem_fownedS (by fsym : FTTriple plain _ _)
    (start σ) rfl (by rw [ht0]; decide) (by rw [plainOwn_zero]; exact plain_intro)
    fun s1 m₁ r₁ _ hr₁ ho₁ hq₁ hs₁ => ?_)
  obtain ⟨rfl, hm₁e⟩ := alloc_ok hr₁
  obtain ⟨A, b, hq₁⟩ := hq₁
  obtain ⟨⟨hpb, -, -, hA8⟩, hb₁⟩ := sep_lift.mp hq₁
  obtain rfl : b = 0 := by cases hpb; rfl
  rw [show (⟨some ({ mem0 σ with current := 0 } : Mem).blocks.size, 0⟩ : Ptr) = cPtr from rfl]
    at hb₁ ⊢
  -- the `Io.Group`: block 1; `main` retains its real plain resource for the loop and its tasks
  refine WP.bind (WP.liftMem_fownedS ((by fsym [FTriple.allocStack'] : FTTriple plain _ _).frameL
    (R := up (bytesAt cPtr A 24 .stack (Array.replicate 24 .undef)) ⋆ bext 0 24 .stack))
    ho₁ hs₁.current (by rw [hs₁.threads, ht0]; decide)
    (by rw [upd_self]; exact hb₁) fun s8 m₂ r₂ _ hr₂ ho₂ hq₂ hs₂ => ?_)
  simp only [plainOwn, upd_upd] at ho₂
  obtain ⟨rfl, hm₂e⟩ := alloc_ok hr₂
  obtain ⟨A', b', ⟨hpb', -, -, hA8'⟩, hq₂⟩ := sep_ex_ex_lift hq₂
  have hgp : (⟨some m₁.blocks.size, 0⟩ : Ptr) = gPtr := by rw [hm₁e]; rfl
  rw [hgp] at hpb' hq₂ ⊢
  obtain rfl : b' = 1 := by cases hpb'; rfl
  have hc₂ : m₂.current = 0 := hs₂.current.trans hs₁.current
  have ht₂ : m₂.threads = #[{ spawner := 0, joined := true }] := by
    rw [hs₂.threads, hs₁.threads]; rfl
  -- the `Counter`'s three parts
  have F₂ := order₁ (sep_mono_left (fun _ h => sep_mono_left (fun _ h => split_counter h) h) hq₂)
  have hsI : ((Array.replicate 24 Byte.undef).extract 0 16).size = 16 := by simp
  have hsW : (((Array.replicate 24 Byte.undef).extract 16).extract 0 4).size = 4 := by simp
  have hsC : (((Array.replicate 24 Byte.undef).extract 16).extract 4).size = 4 := by simp
  have hsG : (Array.replicate 16 Byte.undef).size = 16 := by simp
  refine WP.bind ?_
  rw [StateT.run'_eq]
  refine WP.map ?_
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  -- `io`
  refine WP.bind (WP.callMC_fownedS (by fsym [cPtr] : FTTriple _ _ _).frame ho₂ hc₂
    (by rw [ht₂]; decide) F₂ fun _ m₃ r₃ _ hr₃ ho₃ F₃ hs₃ => ?_)
  rw [upd_upd] at ho₃
  have hc₃ : m₃.current = 0 := hs₃.current.trans hc₂
  have ht₃ : m₃.threads = #[{ spawner := 0, joined := true }] := hs₃.threads.trans ht₂
  -- `&counter.mutex` (`ptrProject`, MM-3)
  refine WP.bind (WP.callMC_ptrProject (projOf ho₃ (by rw [ht₃]; decide)
    (by rw [upd_self]; exact sep_lcomm (sep_assoc F₃)) (k := 16) (by decide)) ?_)
  dsimp only
  refine WP.bind (WP.callMC_fownedS
    (by fsym [cPtr, Ptr.add, enc_mutex_size] : FTTriple _ _ _).frame ho₃ hc₃
    (by rw [ht₃]; decide) (order₂ F₃) fun _ m₄ r₄ _ hr₄ ho₄ F₄ hs₄ => ?_)
  rw [upd_upd] at ho₄
  have hc₄ : m₄.current = 0 := hs₄.current.trans hc₃
  have ht₄ : m₄.threads = #[{ spawner := 0, joined := true }] := hs₄.threads.trans ht₃
  -- `&counter.count` (`ptrProject`, MM-3)
  refine WP.bind (WP.callMC_ptrProject (projOf ho₄ (by rw [ht₄]; decide)
    (by rw [upd_self]; exact sep_lcomm (sep_assoc F₄)) (k := 20) (by decide)) ?_)
  dsimp only
  refine WP.bind (WP.callMC_fownedS (by fsym [cPtr, Ptr.add] : FTTriple _ _ _).frame ho₄ hc₄
    (by rw [ht₄]; decide) (order₃ F₄) fun _ m₅ r₅ _ hr₅ ho₅ F₅ hs₅ => ?_)
  rw [upd_upd] at ho₅
  have hc₅ : m₅.current = 0 := hs₅.current.trans hc₄
  have ht₅ : m₅.threads = #[{ spawner := 0, joined := true }] := hs₅.threads.trans ht₄
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  -- the `Io.Group`
  refine WP.bind (WP.callMC_fownedS (by fsym [gPtr, enc_group] : FTTriple _ _ _).frame.frameL
    ho₅ hc₅ (by rw [ht₅]; decide) (order₄ F₅) fun _ m₆ r₆ _ hr₆ ho₆ F₆ hs₆ => ?_)
  rw [upd_upd] at ho₆
  have hc₆ : m₆.current = 0 := hs₆.current.trans hc₅
  have hth₆ : m₆.threads = #[{ spawner := 0, joined := true }] := hs₆.threads.trans ht₅
  have hat₆ : m₆.atomics = #[] := by
    rw [store_atomics hr₆, store_atomics hr₅, store_atomics hr₄, store_atomics hr₃, hm₂e, hm₁e]
    rfl
  have hq₆ : m₆.waiters = #[] := by
    rw [hs₆.waiters, hs₅.waiters, hs₄.waiters, hs₃.waiters, hs₂.waiters, hs₁.waiters]; rfl
  have hgr₆ : m₆.groups = #[] := by
    rw [hs₆.groups, hs₅.groups, hs₄.groups, hs₃.groups, hs₂.groups, hs₁.groups]; rfl
  rw [writeBytes_all (a := (Array.replicate 24 Byte.undef).extract 0 16) (by rw [hsI, enc_io]),
    writeBytes_all (a := ((Array.replicate 24 Byte.undef).extract 16).extract 0 4)
      (by rw [hsW]; exact enc_mutex_size),
    writeBytes_all (a := ((Array.replicate 24 Byte.undef).extract 16).extract 4)
      (by rw [hsC]; exact LawfulEnc.size_encode _),
    writeBytes_all (a := Array.replicate 16 Byte.undef) (by rw [hsG]; exact enc_group)] at F₆
  obtain ⟨_, _, hd, rfl, ⟨rM, _, hdM, rfl, hM, rC, rW, hdCW, rfl, hC, hW⟩,
    rIO, rStable, hdStable, rfl, hIO, hStable⟩ := order₅ F₆
  have hpM : rM.Plain := Res.plain_of hM
  have hi₀ := inv_start (own := fun _ => rnil) ho₆ (fun _ _ => rfl) hd hdM hdCW hIO hW hC hM
    hdStable hStable hA8 hA8'
    hth₆ hat₆ hq₆ hgr₆
  -- the asyncs
  simp only [StateT.run_modify, pure_bind]
  refine WP.bind (WP.mono ?_ (WP.loop _ _ (spawnInv rM) (fun _ => 0) (spawnPost rM)
    (loop13_body rM hpM io) { c := cPtr, g := gPtr, local10 := 0 } G0 m₆ d
    ⟨hc₆, by decide, 0, Nat.le_refl _, by simpa using hi₀⟩))
  rintro ⟨e, s'⟩ G₁ m₇ d₁ ⟨rfl, hc₇, k, hk3, hi₇⟩
  -- `Group.await`: a stop, the take of the tasks, then the joins
  simp only [StateT.run_bind]
  unfold groupAwaitC
  simp only [StateT.run_bind]
  refine WP.bind (WP.bind (WP.yieldC fun d₂ _ => ⟨gSpawn rM 3 k, hi₇, fun G₂ m₇' hg₂ hi₂ => ?_⟩))
  have hi₇ : proto.inv (upd G₂ 0 (gSpawn rM 3 k)) { m₇' with current := 0 } := by
    rw [← hg₂, upd_same]
    exact fits.inv_cur 0 hi₂ (by rw [hg₂]; exact (by decide : LPh.out ≠ LPh.gone))
  generalize hm₇ : ({ m₇' with current := 0 } : Mem) = m₇ at hi₇ ⊢
  have hc₇ : m₇.current = 0 := by rw [← hm₇]
  obtain ⟨mT, hrun, hthT, hcT, hiT⟩ := take_run hk3 hi₇ hc₇
  refine WP.bind (WP.callMC_ok hrun (congrArg Array.size hthT) ?_)
  -- `main` is not an `Io` task: no cancelation
  refine WP.bind (WP.callMC (fun e he => by rw [isTask_run] at he; cases he) fun b m₈ hr => ?_)
  rw [isTask_run] at hr
  simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at hr
  obtain ⟨hb, rfl⟩ := hr
  obtain rfl : b = false := by rw [← hb]; simp [hcT]
  refine ⟨rfl, ?_⟩
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hiA := inv_await hiT (taken_no_task k)
  rw [← Array.forIn_toList]
  simp only [StateT.run_bind]
  refine WP.bind (joins_spec (k := k) (m := { mT with
      scOff := mT.scOffIf true, groups := taken k }) k 0 (by omega) hcT hiA
    fun rJoined G₄ m₁₀ d₄ hc₁₀ hi₁₀ => ?_)
  simp only [StateT.run_pure, pure_bind]
  -- `main` is no longer the group's awaiter, and the counter holds 3
  obtain ⟨mD, hdone, hszD, hc₁₁, own, rX, r, ho, hp, hsz, hja, hbk, hb1, hio, hall⟩ :=
    inv_final hc₁₀ hi₁₀
  refine WP.bind (WP.callMC_ok hdone hszD (WP.callC (WP.errnoReturn ?_)))
  -- the change of `errno` at the end of the await keeps all of that
  replace ho := ho.changeErrno
  replace hbk := hbk.changeErrno nofun
  replace hb1 := hb1.changeErrno nofun
  obtain ⟨_, _, hmD⟩ := mD.changeErrno_eq
  generalize mD.changeErrno = m₁₁ at ho hbk hb1 hmD ⊢
  replace hc₁₁ : m₁₁.current = 0 := by rw [hmD]; exact hc₁₁
  replace hsz : m₁₁.threads.size = k + 1 := by rw [hmD]; exact hsz
  replace hja : allConsumed m₁₁ := by rw [hmD]; exact hja
  replace hio : RegionOwned IoR m₁₁ (m₁₁.clocks[0]!) := by rw [hmD]; exact hio
  replace hall : ∀ u < m₁₁.threads.size, VClock.le (m₁₁.clocks[u]!) (m₁₁.clocks[0]!) = true := by
    rw [hmD]; exact hall
  simp only [StateT.run_bind]
  refine WP.bind (WP.callMC_ptrProject (projC hbk (k := 20) (by decide)) ?_)
  dsimp only
  refine WP.bind (WP.liftM_fowned
    (by fsym : FTTriple (up (pts (cPtr.add 20) 4 (BitVec.ofNat 32 3))) _ _).frame.frameL ho hc₁₁
    (by rw [hsz]; exact Nat.succ_pos _)
    (by rw [upd_self]; exact hp) fun a m₁₂ r' hr ho' hq _ _ => ?_)
  obtain ⟨-, -, -, -, -, ⟨r₃, -, -, -, hq₃, -⟩⟩ := hq
  obtain ⟨rfl, -⟩ := sep_lift.mp hq₃
  obtain ⟨b, blk, o, -, -, -, hm₁₂⟩ := load_ok hr
  simp only [StateT.run_pure]
  refine WP.pure' ?_
  -- the frees
  obtain ⟨blk₀, hblk₀, hl₀, -, -, hkc₀⟩ := hbk
  obtain ⟨blk₁, hblk₁, hl₁, -, -, hkc₁⟩ := hb1
  have hb₁₂ : m₁₂.blocks = m₁₁.blocks := by rw [hm₁₂, Mem.readAt_blocks]
  -- every task is joined: the ends of the blocks race with no access
  have hcl : m₁₂.ClocksLe := by
    rw [hm₁₂]
    exact (Mem.ClocksLe.of_threads ho.csize (by rw [hc₁₁]; exact hall)).readAt _ _ _ _ _
  refine WP.bind (WP.liftMem (fun e he => (free_noErr (by rw [hb₁₂]; exact hblk₁) hl₁
    (hcl.freeRaces _ _) (by rw [hkc₁]; nofun) e he).elim)
    fun _ m₁₃ hfr => ?_)
  obtain ⟨b', blk', hb', -, rfl⟩ := free_ok hfr
  cases hb'
  refine ⟨rfl, ?_⟩
  refine WP.bind (WP.liftMem (fun e he => (free_noErr (b := 0)
    (m := m₁₂.afterFree 1 blk') (by
    simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]; rw [hb₁₂]; simpa using hblk₀)
    hl₀ (hcl.freeRaces _ _) (by rw [hkc₀]; nofun) e he).elim) fun _ m₁₄ hfr' => ?_)
  obtain ⟨b'', blk'', hb'', hblk'', rfl⟩ := free_ok hfr'
  cases hb''
  refine ⟨rfl, WP.pure' ⟨rfl, fun r hr => ?_, ⟨{ blk'' with live := false }, ?_, rfl⟩, ?_⟩⟩
  · have hth : m₁₂.threads = m₁₁.threads := by rw [hm₁₂, Mem.readAt_threads]
    exact hja r (by simpa [hth] using hr)
  · simp only [Array.set!_eq_setIfInBounds]
    exact Array.getElem?_setIfInBounds_self_of_lt (Array.getElem?_eq_some_iff.mp hblk'').1
  · show RegionOwned IoR m₁₂ (m₁₂.clocks[0]!)
    rw [hm₁₂]
    exact hio.readAt hc₁₁ (by rw [ho.csize, hsz]; exact Nat.succ_pos _) blk b o 4 .read

/-! ## The results -/

/-- **`groupCounter` gives 3 under every schedule** (every oracle `o`, every `fuel`). -/
theorem groupCounter_spec (env : Env) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {v : Except ErrName (BitVec 32)} {m : Mem}
    (io : Io) (h : (Sched.run env dispatch fuel o (groupCounter io) (mem0 σ)).run = some (.ok (v, m))) :
    v = .ok 3 := by
  obtain ⟨_, _, hv, -⟩ := proto.run_sound env (fun _ => rfl) dispatch G0 dispatch_spec
    (fun _ _ _ _ _ hq => hq.2.1) rfl (main_spec σ io) h
  exact hv

/-- **No run of `groupCounter` gives an error**: no data race on the counter, no deadlock at the
futex or at `Group.await`, no panic, under every schedule. -/
theorem groupCounter_safe (env : Env) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {e : Error} (io : Io) :
    e ≠ .stackOverflow → (Sched.run env dispatch fuel o (groupCounter io) (mem0 σ)).run ≠ some (.error e) :=
  proto.run_safe env (fun _ => rfl) dispatch G0 rfl dispatch_spec (fun _ _ _ _ hq => hq.2.1) rfl (main_spec σ io)

/-- One schedule completes: under the oracle that always picks option 0, the `Io.Group` counter returns 3 within
fuel 1000, from `mem0` with the translation's spawn policy. The kernel computes the run once the
loops on its path are unfolded by their defining equation (`docs/proof-tools.md`, concrete runs of
programs with loops). -/
theorem groupCounter_completes :
    ∃ σ, Witness.okVal (Sched.run ⟨.any, .available⟩ dispatch 1000 (fun _ => 0) (groupCounter ⟨⟩) (mem0 σ)) = some 3 := by
  refine ⟨.fresh, ?_⟩
  iterate 8 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

/-- **Join before free, under every schedule.** Three tasks read-share `io` (bytes 0..16 of block
0, `ZigLean/Conc/Share.lean`'s `ReadShared`); `main` frees the block only with every task joined
and every access to `io` happened before it. The run ends right after the frees, which change no
thread, clock or footprint entry, so the final memory gives these facts at the free. -/
theorem groupCounter_reclaim (env : Env) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {v : Except ErrName (BitVec 32)}
    {m : Mem} (io : Io)
    (h : (Sched.run env dispatch fuel o (groupCounter io) (mem0 σ)).run = some (.ok (v, m))) :
    allConsumed m ∧ Reclaimed m := by
  obtain ⟨_, _, -, hq⟩ := proto.run_sound env (fun _ => rfl) dispatch G0 dispatch_spec
    (fun _ _ _ _ _ hq => hq.2.1) rfl (main_spec σ io) h
  exact hq

end Iogroup.GroupCounter
