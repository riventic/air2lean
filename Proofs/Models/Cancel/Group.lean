import Proofs.Models.Cancel.Client
import ZigLean.Conc.Lemmas
import ZigLean.Conc.Progress
import ZigLean.Sep.Thread.ThreadOwned
import ZigLean.Sep.Thread.ThreadFacts
import ZigLean.Sep.Thread.Group
import ZigLean.Sep.Mem.Local
import ZigLean.Sep.Sync.IoFutexOwned
import ZigLean.Sep.Fsym.Auto
import ZigLean.Sep.Fsym.AutoWP

/-!
# `cancelClient` over all schedules (C05)

`cancelClient` (`Proofs/Models/Cancel/Client.lean`) makes two heap words `status = 0` and `done = 0`,
runs `worker(status, done)` as a task of an `Io.Group`, gives the task a chance to run
(`spinLoopHint`), cancels the group, reads both words and frees every block. The worker passes
three cancelation points (`Io.futexWait` on a word that does not hold the expected value); after
each it does one step (`done = i + 1`). It writes `status = 1` when it completed all three
steps, and `status = 2` when a cancelation point returned `error.Canceled`.

**Results** (every oracle, every fuel, every implementation `F` of `std.Io`'s futex slots that is
ready for a cancelable wait at the task's cancelation points, `ReadyTask`; `cancelClient_spec`).
Which implementations are ready today: `docs/interfaces.md`.
The task's cancelation point is proved from the contract alone (`OwnedWait.waitCancelable_wp`, the
contract's wait on a word of the thread's own part): the client handles both of its results, and the
hand instance (`hand_readyTask`) is the one the program runs today:

- the result `(status, done)` satisfies `Outcome`: `(1, 3)` (completed, all work done) or
  `(2, d)` with `d < 3` (canceled, work left). A canceled task is never reported as a completed
  one, and a completion is never reported for unfinished work;
- `main` gets the task's two words back at the join that `Group.cancel` does (`FOwned.fork`
  hands them over at the spawn, `FOwned.join` returns them) and frees them: when `main` returns,
  no byte of the heap is live (`m.heap = Heap.empty`), so cancelation loses no owned resource.

The proof is partial correctness (`run_sound`): a run that gives an error or no result satisfies
the spec. `Proofs/Models/Cancel/Client.lean` and `tests/roadmap/cancellation/Runtime.lean` show that
both outcomes happen and that sampled schedules give no error.

It is in the full-state concurrent separation logic (`docs/sep-threads.md`): a word is its
bytes with its block's full extent (`word`), a thread's `MemM` step is a thread triple
(`FTTriple`) on its part, and the parts are `FOwned`'s. `main` and each case of the task's
steps are one `fsym` walk; what the protocol does at a step is a lemma about its invariant
(`wp_async`, `inv_stay`, `wp_take`, `wp_request`, `inv_join`, `wp_pureOwned`, `freed`; the
task's `wp_wait`, `inv_task`, `inv_task_end`).

**Protocol.** A thread's ghost value (`Gh`) is `main` at a phase (`MPh`: at its spawn, before
the take of the group, at its request or join) with its resource, the task's words `W` and
the group `g`, or the task with the resource it owns, the values of its words and whether it
ended. In its cancelation point the task is at `wait c x`: its words `c` stay, and the spare part
`x` (the plain mode, from `main`) is the implementation's to change in its own steps. `main` owns its
resource until the spawn; from then on the resource is the group's block, which `main` lends to the
protocol's rest (`Gh.lent`) while the group has a task, since the task accesses the token too. The
invariant (`Inv`): the parts (`FOwned`: every live byte belongs to a part or is lent, `FOwned.cover`),
the task's part holds its two words with values allowed by `TaskOk`, the threads and the group's tasks
at each phase of `main` (`Shape`), and `main`'s right to use the lent group (`GroupCell`). The
cancelation state (`Mem.cancels`), the futex queue and `current` are not in the invariant: every step
that changes only them keeps it (`inv_keep`).
-/

open Zig Zig.Conc Zig.Conc.Proto Zig.FAssn

namespace Cancel.Group

/-! ## Words -/

theorem enc_u32 (v : BitVec 32) : (Enc.encode v).size = 4 := LawfulEnc.size_encode v

/-- A 4-byte heap word at `p` (address `A`, block `k`) that holds `v`, with its block's extent. -/
abbrev word (p : Ptr) (A : Nat) (v : BitVec 32) (k : BlockId) : FAssn :=
  up (bytesAt p A 4 .heap (Enc.encode v)) ⋆ bext k 4 .heap

theorem decode_u32 (v : BitVec 32) :
    Enc.decode ((Enc.encode v).extract 0 (0 + Enc.size (BitVec 32))) =
      (pure v : Result (BitVec 32)) := by
  rw [show 0 + Enc.size (BitVec 32) = (Enc.encode v).size from (enc_u32 v).symm,
    Array.extract_size]
  exact LawfulEnc.decode_encode v

theorem word_init {p : Ptr} {A : Nat} {k : BlockId} (hpb : p.block = some k) (h0 : p.off = 0)
    (hA : A % 4 = 0) (w : BitVec 32) :
    FTTriple (up (bytesAt p A 4 .heap (Array.replicate 4 .undef)) ⋆ bext k 4 .heap)
      (Zig.store 4 p w) (fun _ => word p A w k) :=
  (by fsym : FTTriple (up (bytesAt p A 4 .heap (Array.replicate 4 .undef)) ⋆ bext k 4 .heap)
    (Zig.store 4 p w) _).post fun _ _ h => by rwa [writeBytes_all (by simp [enc_u32])] at h

theorem word_store {p : Ptr} {A : Nat} {v : BitVec 32} {k : BlockId} (hpb : p.block = some k)
    (h0 : p.off = 0) (hA : A % 4 = 0) (w : BitVec 32) :
    FTTriple (word p A v k) (Zig.store 4 p w)
      (fun _ => up (bytesAt p A 4 .heap (Enc.encode w)) ⋆ bauth k 4 .heap Frac.one) :=
  (by fsym : FTTriple (word p A v k) (Zig.store 4 p w) _).post fun _ _ h => by
    rwa [writeBytes_all (by rw [enc_u32, enc_u32])] at h

theorem word_load {p : Ptr} {A : Nat} {v : BitVec 32} {k : BlockId} (hpb : p.block = some k)
    (h0 : p.off = 0) (hA : A % 4 = 0) :
    FTTriple (word p A v k) (Zig.load (BitVec 32) 4 p)
      (fun r => ⟪r = v⟫ ⋆ up (bytesAt p A 4 .heap (Enc.encode v)) ⋆ bauth k 4 .heap Frac.one) := by
  fsym [FTotalTriple.loadBlock (T := BitVec 32) (A := A) (S := 4) (K := .heap) (al := 4) hpb
    (by decide) (by rw [enc_u32]; decide) (decode_u32 v) (by simp [h0, hA])]

/-- `var g: Io.Group = .init`. -/
theorem group_init {g : Ptr} {A : Nat} {k : BlockId} (hgb : g.block = some k) (h0 : g.off = 0)
    (hA : A % 8 = 0) :
    FTTriple (up (bytesAt g A 16 .stack (Array.replicate 16 .undef)) ⋆ bext k 16 .stack)
      (Zig.store 8 g IoGroup.init)
      (fun _ => up (bytesAt g A 16 .stack (groupBytes none)) ⋆ bext k 16 .stack) :=
  (by fsym : FTTriple (up (bytesAt g A 16 .stack (Array.replicate 16 .undef)) ⋆ bext k 16 .stack)
    (Zig.store 8 g IoGroup.init) _).post fun _ _ h => by
      rwa [encode_group, writeBytes_all (by simp [groupBytes_size])] at h

/-! ## Protocol -/

/-- The task's group `g` and its two words: `status` at `st` (address `As`, block `ks`), the steps done
at `dn` (`Ad`, `kd`). -/
structure Words where
  g : Ptr
  st : Ptr
  dn : Ptr
  As : Nat
  Ad : Nat
  ks : BlockId
  kd : BlockId

def Words.Ok (W : Words) : Prop :=
  W.st.block = some W.ks ∧ W.dn.block = some W.kd ∧ W.st.off = 0 ∧ W.dn.off = 0 ∧ W.As % 4 = 0 ∧
    W.Ad % 4 = 0

/-- The two words hold `s` and `d`. -/
def Words.A (W : Words) (s d : BitVec 32) : FAssn := word W.st W.As s W.ks ⋆ word W.dn W.Ad d W.kd

/-- The values of the task's words: while it runs, `status = 0` and at most three steps are
done; when it has ended, `Outcome`. -/
def TaskOk (s d : BitVec 32) : Bool → Prop
  | false => s = 0 ∧ d.toNat ≤ 3
  | true => Outcome (s, d)

/-- Where `main` is: at its spawn, at a stop before the take of the group (its spin hint and the one
of `Group.cancel`), at its request or its join call, waiting for the task (the call consumed the
handle). -/
inductive MPh where
  | spawn | hint | join | wait
  deriving DecidableEq

/-- A thread's ghost value. -/
inductive Gh where
  | none
  /-- `main` with the resource `r`: its own at `spawn`, then the lent block of the group. -/
  | main (ph : MPh) (r : Res) (W : Words)
  | task (r : Res) (W : Words) (s d : BitVec 32) (ended : Bool)
  | wait (c x : Res) (W : Words) (s d : BitVec 32)

/-- The resource that a thread owns. -/
def Gh.res : Gh → Res
  | .main .spawn r _ | .task r _ _ _ _ => r
  | .wait c x _ _ _ => rsum c x
  | _ => rnil

/-- The resource that a thread lends to the protocol's rest: the block of a group with a task. -/
def Gh.lent : Gh → Res
  | .main .hint r _ | .main .join r _ | .main .wait r _ => r
  | _ => rnil

/-- The task with the words `W`. -/
def Gh.IsTask (W : Words) : Gh → Prop
  | .task _ W' _ _ _ | .wait _ _ W' _ _ => W' = W
  | _ => False

theorem Gh.IsTask.inj {g : Gh} {W W' : Words} (h : g.IsTask W) (h' : g.IsTask W') : W = W' := by
  cases g with
  | none | main => cases h
  | task | wait => exact h.symm.trans h'

/-- What the task owns at its ghost value: its two words, next to the plain mode or, in its
cancelation point, to the spare part. -/
def Gh.Ok : Gh → Prop
  | .task r W s d e => W.Ok ∧ (W.A s d ⋆ plain) r ∧ TaskOk s d e
  | .wait c x W s d =>
    W.Ok ∧ W.A s d c ∧ c.untag = c ∧ FHeap.Disjoint c.heap x.heap ∧ TaskOk s d false
  | _ => True

/-- The parts of the threads: a joined thread owns nothing. -/
def ownOf (G : ThreadId → Gh) (m : Mem) (u : ThreadId) : Res :=
  if joinedB m u then rnil else (G u).res

/-- The protocol's rest: what `main` lends. (`main` starts with the plain mode in its part,
`FOwned.start0_facts`, allocates its stack block with it and gives it to the task, for the
implementation's own stack.) -/
def rest (G : ThreadId → Gh) : Res := (G 0).lent

theorem rest_upd (G : ThreadId → Gh) (g : Gh) : rest (upd G 1 g) = rest G := rfl

/-- The threads and the group at each phase of `main`; at its spawn, the task's words are
valid. -/
def Shape (W : Words) (G : ThreadId → Gh) (m : Mem) : MPh → Prop
  | .spawn => m.threads.size = 1 ∧ m.groups = #[] ∧ (∀ u, 1 ≤ u → G u = .none) ∧ W.Ok
  | .hint => m.threads.size = 2 ∧ m.threads[1]? = some { spawner := 0, joined := false } ∧
      m.groups = #[(W.g, .task 1)] ∧ (G 1).IsTask W ∧ ∀ u, 2 ≤ u → G u = .none
  | .join => m.threads.size = 2 ∧ m.threads[1]? = some { spawner := 0, joined := false } ∧
      (G 1).IsTask W ∧ ∀ u, 2 ≤ u → G u = .none
  | .wait => m.threads.size = 2 ∧
      m.threads[1]? = some { spawner := 0, joined := false, joiner := some 0 } ∧
      (G 1).IsTask W ∧ ∀ u, 2 ≤ u → G u = .none

/-- The invariant (module doc). -/
structure Inv (G : ThreadId → Gh) (m : Mem) : Prop where
  own : FOwned (ownOf G m) (rest G) m
  task : ∀ u, (G u).Ok
  main : ∃ ph r W, G 0 = .main ph r W ∧ Shape W G m ph
  t0 : m.threads[0]? = some { spawner := 0, joined := true }
  /-- `main` may use the group, whose task is thread 1. -/
  grp : ∀ ph r W, G 0 = .main ph r W → ph ≠ .spawn →
    GroupRes W.g (some 1) r ∧ GroupCell W.g 0 [1] m

/-- The protocol (partial correctness). The task starts with its two words, which hold `0`, and the
plain mode (`init`: the words fix the task's part at the spawn). -/
def proto : Proto Tgt Gh where
  inv := Inv
  init tgt gh := match tgt with
    | .worker_task g st dn => ∃ r As Ad ks kd, ((word st As 0 ks ⋆ word dn Ad 0 kd) ⋆ plain) r ∧
        gh = .task r ⟨g, st, dn, As, Ad, ks, kd⟩ 0 0 false
  fin g := ∃ r W s d, g = .task r W s d true

instance : proto.ErrnoStable := .of_fowned fun _ _ _ _ _ hi ho =>
  ⟨ho _ _ hi.own, hi.task, hi.main, hi.t0,
    fun ph r W h0 hp => (hi.grp ph r W h0 hp).imp_right (·.congr rfl rfl)⟩

/-- No live byte is left. -/
def Freed (m : Mem) : Prop := m.heap = Heap.empty

/-- `main`'s post: the declared outcome, and no live byte is left. -/
def QM : BitVec 32 × BitVec 32 → (ThreadId → Gh) → Mem → Nat → Prop :=
  fun r _ m _ => Outcome r ∧ Freed m

/-! ## Frames -/

theorem joinedB_congr {m m' : Mem} (ht : m'.threads = m.threads) : joinedB m' = joinedB m := by
  funext u; simp only [joinedB, ht]

/-- A step that changes no block, atomic location, thread, clock or recorded access (only
`current`, the futex queue, the cancelation requests or the groups) keeps the invariant if it
keeps the groups. -/
theorem inv_keep {G : ThreadId → Gh} {m m' : Mem} (hi : Inv G m)
    (hb : m'.blocks = m.blocks) (ha : m'.atomics = m.atomics) (ht : m'.threads = m.threads)
    (hc : m'.clocks = m.clocks) (hf : m'.footprint = m.footprint) (hg : m'.groups = m.groups)
    (hx : m.Aux m' := by exact ⟨rfl, rfl, rfl, rfl⟩) :
    Inv G m' := by
  have hown : ownOf G m' = ownOf G m := by funext u; simp only [ownOf, joinedB_congr ht]
  refine ⟨hown ▸ hi.own.keep hb ha ht hc hf hx, hi.task, ?_, ?_, fun ph r W h0 hp =>
    (hi.grp ph r W h0 hp).imp_right (·.congr hc hf)⟩
  · obtain ⟨ph, r, W, h0, hs⟩ := hi.main
    refine ⟨ph, r, W, h0, ?_⟩
    cases ph with
    | spawn => exact ⟨by rw [ht]; exact hs.1, by rw [hg]; exact hs.2.1, hs.2.2⟩
    | hint => exact ⟨by rw [ht]; exact hs.1, by rw [ht]; exact hs.2.1, by rw [hg]; exact hs.2.2.1,
        hs.2.2.2⟩
    | join | wait => exact ⟨by rw [ht]; exact hs.1, by rw [ht]; exact hs.2.1, hs.2.2⟩
  · rw [ht]; exact hi.t0

/-! ## The task -/

/-- A task is thread 1, not joined, and `main` is at its spin hint or at its join. -/
theorem task_live {G : ThreadId → Gh} {m : Mem} {u : ThreadId} {W : Words}
    (hi : Inv G m) (hg : (G u).IsTask W) :
    u = 1 ∧ joinedB m 1 = false ∧ m.threads.size = 2 := by
  obtain ⟨ph, hm, W', h0, hs⟩ := hi.main
  have hu0 : u ≠ 0 := fun e => by subst e; rw [h0] at hg; cases hg
  have hrec : ∀ {o}, m.threads[1]? = some { spawner := 0, joined := false, joiner := o } →
      joinedB m 1 = false := by
    intro o hr; simp [joinedB, hr]
  cases ph with
  | spawn =>
    rw [hs.2.2.1 u (by unfold ThreadId at *; omega)] at hg; cases hg
  | hint =>
    obtain ⟨hsz, hr, -, -, hn⟩ := hs
    have hu1 : u = 1 := by
      by_cases h2 : 2 ≤ u
      · rw [hn u h2] at hg; cases hg
      · unfold ThreadId at *; omega
    exact ⟨hu1, hrec hr, hsz⟩
  | join | wait =>
    obtain ⟨hsz, hr, -, hn⟩ := hs
    have hu1 : u = 1 := by
      by_cases h2 : 2 ≤ u
      · rw [hn u h2] at hg; cases hg
      · unfold ThreadId at *; omega
    exact ⟨hu1, hrec hr, hsz⟩

/-- While there is a task, `main` has started it, with the task's group and words. -/
theorem task_main {G : ThreadId → Gh} {m : Mem} {W : Words} (hi : Inv G m)
    (hg : (G 1).IsTask W) : ∃ ph rG, G 0 = .main ph rG W ∧ ph ≠ .spawn := by
  obtain ⟨ph, rG, W', h0, hs⟩ := hi.main
  cases ph with
  | spawn => have := hs.2.2.1 1 (Nat.le_refl _); rw [this] at hg; cases hg
  | hint =>
    obtain ⟨-, -, -, h1, -⟩ := hs
    rw [hg.inj h1]; exact ⟨_, _, h0, nofun⟩
  | join | wait =>
    obtain ⟨-, -, h1, -⟩ := hs
    rw [hg.inj h1]; exact ⟨_, _, h0, nofun⟩

/-- After its spawn, `main` lends the group. -/
theorem rest_main {G : ThreadId → Gh} {ph : MPh} {rG : Res} {W : Words} (h0 : G 0 = .main ph rG W)
    (hp : ph ≠ .spawn) : rest G = rG := by
  unfold rest; rw [h0]; cases ph <;> first | exact absurd rfl hp | rfl

theorem ownOf_upd {G : ThreadId → Gh} {m m' : Mem} {u : ThreadId} {g : Gh}
    (ht : m'.threads = m.threads) (hj : joinedB m u = false) :
    ownOf (upd G u g) m' = upd (ownOf G m) u g.res := by
  funext w
  unfold ownOf
  rw [joinedB_congr ht]
  by_cases hw : w = u
  · subst hw; simp only [upd_self]; rw [hj]; rfl
  · rw [upd_ne _ _ hw, upd_ne _ _ hw]

/-- The task's step to its new ghost value `g'` with the part `g'.res` keeps the invariant. -/
theorem inv_task_step {G : ThreadId → Gh} {m m' : Mem} {W : Words} {g' : Gh} {hF : Heap}
    (hi : Inv G m)
    (hg : (G 1).IsTask W) (hg' : g'.IsTask W) (hok : g'.Ok)
    (ho : FOwned (upd (ownOf G m) 1 g'.res) (rest G) m')
    (hs : FStepIn ((rest G).heap.erase ∪ hF) m m') : Inv (upd G 1 g') m' := by
  obtain ⟨-, hj, -⟩ := task_live hi hg
  have ht := hs.threads
  have hgr := hs.groups
  have hown := ownOf_upd (G := G) (g := g') ht hj
  refine ⟨by rw [hown]; exact ho, fun u => ?_, ?_, ?_, fun ph rG W' h0 hp => ?_⟩
  · by_cases h1 : u = 1
    · subst h1; rw [upd_self]; exact hok
    · rw [upd_ne _ _ h1]; exact hi.task u
  · obtain ⟨ph, hm, W', h0, hs⟩ := hi.main
    refine ⟨ph, hm, W', by rw [upd_ne _ _ (by decide)]; exact h0, ?_⟩
    have hnone : ∀ w, 2 ≤ w → G w = .none → upd G 1 g' w = .none :=
      fun w hw hn => by rw [upd_ne _ _ (by unfold ThreadId at *; omega)]; exact hn
    cases ph with
    | spawn => have := hs.2.2.1 1 (Nat.le_refl _); rw [this] at hg; cases hg
    | hint =>
      obtain ⟨hsz, hr, hgr0, h1, hn⟩ := hs
      exact ⟨by rw [ht]; exact hsz, by rw [ht]; exact hr, by rw [hgr]; exact hgr0,
        by rw [upd_self, ← hg.inj h1]; exact hg', fun w hw => hnone w hw (hn w hw)⟩
    | join | wait =>
      obtain ⟨hsz, hr, h1, hn⟩ := hs
      exact ⟨by rw [ht]; exact hsz, by rw [ht]; exact hr,
        by rw [upd_self, ← hg.inj h1]; exact hg', fun w hw => hnone w hw (hn w hw)⟩
  · rw [ht]; exact hi.t0
  · rw [upd_ne _ _ (by decide)] at h0
    obtain ⟨hG, hc⟩ := hi.grp ph rG W' h0 hp
    refine ⟨hG, hc.step hs fun l hl => ?_⟩
    simp [FHeap.erase, rest_main h0 hp, hG.cell l hl]

/-- The task's accesses to its group (`hr`) keep the invariant: `main` lent the bytes. -/
theorem inv_records {G : ThreadId → Gh} {m m' : Mem} {W : Words} (hi : Inv G m)
    (hg : (G 1).IsTask W) (hr : m.Records (GroupAt W.g) m')
    (hc : GroupCell W.g 0 [1] m') : Inv G m' := by
  obtain ⟨ph, rG, h0, hp⟩ := task_main hi hg
  have hG := (hi.grp _ _ _ h0 hp).1
  have hrest := rest_main h0 hp
  have hown : ownOf G m' = ownOf G m := by funext u; simp only [ownOf, joinedB_congr hr.threads]
  obtain ⟨ph₁, rG₁, W₁, h0₁, hs⟩ := hi.main
  rw [h0] at h0₁; cases h0₁
  refine ⟨hown ▸ hi.own.records hr (hrest ▸ hG.cell), hi.task, ⟨ph, rG, W, h0, ?_⟩,
    by rw [hr.threads]; exact hi.t0, fun ph₁ rG₁ W₁ h0₁ _ => ?_⟩
  · cases ph with
    | spawn => exact absurd rfl hp
    | hint => exact ⟨by rw [hr.threads]; exact hs.1, by rw [hr.threads]; exact hs.2.1,
        by rw [hr.groups]; exact hs.2.2.1, hs.2.2.2⟩
    | join | wait => exact ⟨by rw [hr.threads]; exact hs.1, by rw [hr.threads]; exact hs.2.1, hs.2.2⟩
  · rw [h0] at h0₁; cases h0₁; exact ⟨hG, hc⟩

/-- The task's group is in the protocol's rest, with the task as its token. -/
theorem task_group {G : ThreadId → Gh} {m : Mem} {W : Words} (hi : Inv G m)
    (hg : (G 1).IsTask W) :
    GroupBlk W.g (some 1) m ∧ GroupCell W.g 0 [1] m := by
  obtain ⟨ph, rG, h0, hp⟩ := task_main hi hg
  obtain ⟨hG, hc⟩ := hi.grp _ _ _ h0 hp
  exact ⟨hi.own.groupBlk hG fun l _ => by rw [rest_main h0 hp], hc⟩

/-! ## Steps that change no heap byte -/

theorem requestCancel_run (tids : Array ThreadId) (m : Mem) :
    ((Thread.requestCancel tids).run m).run = some (.ok ((), { m with
      scOff := m.scOffIf true, cancels := m.cancels ++ tids.filter (· != 0),
      waiters := m.waiters.filter (fun w => !tids.contains w.1),
      woken := m.woken ++ (m.waiters.filter (fun w => tids.contains w.1)).map (·.1) })) := rfl

theorem dropCancels_run (tids : Array ThreadId) (m : Mem) :
    ((Thread.dropCancels tids).run m).run = some (.ok ((), { m with
      cancels := m.cancels.filter (fun u => !tids.contains u) })) := rfl

/-- A `callMC` step whose run is known and keeps the threads. -/
theorem WP.callMC_keep {σ α : Type} {t : ThreadId} {G : ThreadId → Gh} {m m' : Mem} {n : Nat}
    {x : MemM α} {s : σ} {a₀ : α} {Q : α × σ → (ThreadId → Gh) → Mem → Nat → Prop}
    (hx : (x.run m).run = some (.ok (a₀, m'))) (h : Q (a₀, s) G m' n)
    (hth : m'.threads = m.threads) : proto.WP t ((callMC x : CM Tgt σ α).run s) Q G m n :=
  WP.callMC (fun e he => by rw [hx] at he; cases he) fun a m'' hr => by
    rw [hx] at hr
    simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact ⟨by rw [hth], h⟩

theorem not_strict : ¬ proto.strict = true := by decide

/-! ## The task's cancelation point -/

/-- The task's part from the invariant. -/
theorem task_part {G : ThreadId → Gh} {m : Mem} {g : Gh} {W : Words} (hg : g.IsTask W)
    (hi : Inv (upd G 1 g) m) :
    ownOf (upd G 1 g) m 1 = g.res ∧ g.Ok ∧ m.threads.size = 2 := by
  obtain ⟨-, hj, hsz⟩ := task_live hi (u := 1) (by rw [upd_self]; exact hg)
  have hok := hi.task 1
  rw [upd_self] at hok
  exact ⟨by simp [ownOf, hj], hok, hsz⟩

/-- The task's part as the walk's segments take it: `upd own 1 g.res`, with `g.res` the part that its
words are at. -/
theorem task_own {G : ThreadId → Gh} {m : Mem} {g : Gh} {W : Words} (hg : g.IsTask W)
    (hi : Inv (upd G 1 g) m) : FOwned (upd (ownOf (upd G 1 g) m) 1 g.res) (rest G) m := by
  rw [← (task_part hg hi).1, upd_same]; exact hi.own

/-- In its cancelation point the task waits on a word of its own part: its words stay, and the
invariant survives its steps on the spare part. -/
theorem ownedWait {c : Res} {W : Words} {s d : BitVec 32} (hW : W.Ok) (hA : W.A s d c)
    (hu : c.untag = c) (hT : TaskOk s d false) :
    OwnedWait proto 1 (fun x => .wait c x W s d) W.st ownOf rest c where
  word := ⟨W.As, 4, .heap, s, _, sep_assoc hA, by rw [hW.2.2.1]; simpa using hW.2.2.2.2.1,
    by decide⟩
  untag := hu
  part x G m hg hi := by
    have hg' : Gh.IsTask W (.wait c x W s d) := rfl
    have hi' : Inv (upd G 1 (.wait c x W s d)) m := by rw [← hg, upd_same]; exact hi
    obtain ⟨ho, hok, hsz⟩ := task_part hg' hi'
    rw [← hg, upd_same] at ho
    exact ⟨hi.own, by rw [hsz]; decide, by rw [ho, hg]; rfl, hok.2.2.2.1⟩
  step x x' G m m' hF hg hi ho hd hs :=
    inv_task_step (W := W) hi (by rw [hg]; rfl) rfl ⟨hW, hA, hu, hd, hT⟩ ho hs
  sched _ _ _ _ _ hi := fun ⟨hb, ha, ht, hcl, hf, hg, hx⟩ => inv_keep hi hb ha ht hcl hf hg hx

/-- **The implementation is ready** for a cancelable wait at each of the task's cancelation points
(`IoFutexImpl.Ready`): the premise of the client's proof for an implementation with state of its
own (none for the hand instance). -/
def ReadyTask (F : IoFutexImpl Tgt) : Prop :=
  ∀ G m c x W s d, G 1 = .wait c x W s d → plain x → m.current = 1 → Inv G m → F.Ready 1 x m

/-- The task enters its cancelation point: its words without their tag constraints, and the plain
mode as the spare part. -/
theorem inv_enter {G : ThreadId → Gh} {m : Mem} {r : Res} {W : Words} {s d : BitVec 32}
    (hc : m.current = 1) (hi : Inv (upd G 1 (.task r W s d false)) m) :
    ∃ c x, plain x ∧ W.Ok ∧ W.A s d c ∧ c.untag = c ∧ TaskOk s d false ∧
      Inv (upd G 1 (.wait c x W s d)) m := by
  have hg : Gh.IsTask W (.task r W s d false) := rfl
  obtain ⟨ho, ⟨hW, hA, hT⟩, hsz⟩ := task_part hg hi
  obtain ⟨c, x, hd, rfl, hA, hx⟩ := hA
  have hb : ∀ k r, bext k 4 .heap r → bext k 4 .heap r.untag := fun k r h => by
    rw [Res.untag_empty h.1]; exact h
  have hA' : W.A s d c.untag := sep_untag (fun _ => sep_untag (fun _ => up_untag) (hb _))
    (fun _ => sep_untag (fun _ => up_untag) (hb _)) hA
  have hx0 : x.heap = FHeap.empty := (plain_ghost hx).1
  have ho' := hi.own.untag hc (by rw [hsz]; decide)
  rw [ho] at ho'
  refine ⟨c.untag, x, hx, hW, hA', Res.untag_untag c, hT, ?_⟩
  have := inv_task_step (g' := .wait c.untag x W s d) hi (by rw [upd_self]; exact hg) rfl
    ⟨hW, hA', Res.untag_untag c, by rw [hx0]; exact FHeap.disjoint_empty _, hT⟩
    (by
      show FOwned (upd _ 1 (rsum c.untag x)) (rest G) m
      rw [← Res.untag_empty hx0, ← Res.untag_rsum, Res.untag_empty hx0]
      exact ho') (.refl m (_ ∪ Heap.empty))
  rwa [upd_upd] at this

/-- The task leaves its cancelation point with the words' part and the plain mode. -/
theorem inv_leave {G : ThreadId → Gh} {m : Mem} {c x : Res} {W : Words} {s d : BitVec 32}
    (hx : plain x) (hi : Inv (upd G 1 (.wait c x W s d)) m) :
    Inv (upd G 1 (.task (rsum c x) W s d false)) m := by
  have hg : Gh.IsTask W (.wait c x W s d) := rfl
  obtain ⟨ho, ⟨hW, hA, -, hd, hT⟩, -⟩ := task_part hg hi
  have := inv_task_step (g' := .task (rsum c x) W s d false) hi (by rw [upd_self]; exact hg) rfl
    ⟨hW, ⟨c, x, hd, rfl, hA, hx⟩, hT⟩ (task_own hg hi)
    (.refl m (_ ∪ Heap.empty))
  rwa [upd_upd] at this

/-- The task's cancelation point (`io.futexWait(u32, status, 7)`) of every implementation `F` of
`std.Io`'s futex slots (`OwnedWait.waitCancelable_wp`): whatever it returns, the invariant holds
with the task's words, in a part `r'` as the walk's next segment takes it (`task_own`). It may
sleep, return spuriously, see the value differ, or return `error.Canceled`. -/
theorem wp_wait (F : IoFutexImpl Tgt) (hrdy : ReadyTask F) {G : ThreadId → Gh} {m : Mem} {n : Nat}
    {r : Res} {W : Words} {s d : BitVec 32}
    (hc : m.current = 1) (hi : Inv (upd G 1 (.task r W s d false)) m)
    {Q : Except ErrName Unit × Unit → (ThreadId → Gh) → Mem → Nat → Prop}
    (hQ : ∀ x r' G' m' k, m'.current = 1 → Inv (upd G' 1 (.task r' W s d false)) m' →
      (W.A s d ⋆ plain) r' →
      FOwned (upd (ownOf (upd G' 1 (.task r' W s d false)) m') 1 r') (rest G') m' →
      1 < m'.threads.size →
      Q (x, ()) G' m' k) :
    proto.WP 1 ((F.waitCancelableC ⟨⟩ W.st (7 : BitVec 32) : CM Tgt Unit _).run ()) Q G m n := by
  obtain ⟨c, x, hx, hW, hA, hu, hT, hi⟩ := inv_enter hc hi
  refine WP.callC ((ownedWait hW hA hu hT).waitCancelable_wp F ⟨⟩ rfl rfl hc
    (F.waitPre_plain 1 x (Res.plain_of hx))
    (hrdy _ m c x W s d (upd_self _ _ _) hx hc hi) hi fun k _ a G' m' hc' hi' _ => ?_)
  have hi' := inv_leave hx hi'
  have hg : Gh.IsTask W (.task (rsum c x) W s d false) := rfl
  obtain ⟨-, ⟨-, hA', -⟩, hsz⟩ := task_part hg hi'
  exact hQ a _ G' m' k hc' hi' hA' (task_own hg hi') (by rw [hsz]; decide)

/-! ## The task's steps -/

/-- The task's step to the part `r'` with its words at `0`, `d'` keeps the invariant: it still
runs. -/
theorem inv_task {G : ThreadId → Gh} {m m' : Mem} {r r' : Res} {W : Words}
    {s d s' d' : BitVec 32} {e : Bool} {hF : Heap} (hi : Inv (upd G 1 (.task r W s d e)) m)
    (ho : FOwned (upd (ownOf (upd G 1 (.task r W s d e)) m) 1 r') (rest G) m')
    (hstep : FStepIn ((rest G).heap.erase ∪ hF) m m') (hA : (W.A s' d' ⋆ plain) r')
    (hs : s' = 0) (hd : d'.toNat ≤ 3) :
    Inv (upd G 1 (.task r' W s' d' false)) m' := by
  have hg : Gh.IsTask W (.task r W s d e) := rfl
  have := inv_task_step (g' := .task r' W s' d' false) hi (by rw [upd_self]; exact hg) rfl
    ⟨(task_part hg hi).2.1.1, hA, hs, hd⟩ ho hstep
  rwa [upd_upd] at this

/-- The task's last step to the part `r'` with its words at `s'`, `d'`: it ends with
`Outcome`. -/
theorem inv_task_end {G : ThreadId → Gh} {m m' : Mem} {r r' : Res} {W : Words}
    {s d s' d' : BitVec 32} {e : Bool} {hF : Heap} (hi : Inv (upd G 1 (.task r W s d e)) m)
    (ho : FOwned (upd (ownOf (upd G 1 (.task r W s d e)) m) 1 r') (rest G) m')
    (hstep : FStepIn ((rest G).heap.erase ∪ hF) m m') (hA : (W.A s' d' ⋆ plain) r')
    (hout : Outcome (s', d')) :
    proto.inv (upd G 1 (.task r' W s' d' true)) m' := by
  have hg : Gh.IsTask W (.task r W s d e) := rfl
  have := inv_task_step (g' := .task r' W s' d' true) hi (by rw [upd_self]; exact hg) rfl
    ⟨(task_part hg hi).2.1.1, hA, hout⟩ ho hstep
  rwa [upd_upd] at this

/-- The task at its step `i` with `k` steps left: it keeps the invariant at every stop and ends
with `Outcome`. Each case is one `fsym` walk: the cancelation point (`wp_wait`), the stores
(`word_store`), the protocol's step (`inv_task`) and the rest of the steps (`ih`). -/
theorem steps_spec (F : IoFutexImpl Tgt) (hrdy : ReadyTask F) (k : Nat) :
    ∀ (i : Nat) (G : ThreadId → Gh) (m : Mem) (n : Nat) (r : Res) (W : Words),
    i + k = 3 → m.current = 1 →
    Inv (upd G 1 (.task r W 0 (BitVec.ofNat 32 i) false)) m →
    proto.WP 1 ((steps F W.st W.dn i k).run ()) (fun _ G m _ => m.current = 1 ∧
      ∃ r s d, proto.inv (upd G 1 (.task r W s d true)) m) G m n := by
  induction k with
  | zero =>
    intro i G m n r W hik hc hi
    obtain rfl : i = 3 := by omega
    have hg : Gh.IsTask W (.task r W 0 (BitVec.ofNat 32 3) false) := rfl
    obtain ⟨-, ⟨hW, hA, -⟩, hsz⟩ := task_part hg hi
    have ho : FOwned (upd _ 1 r) (rest G) m := task_own hg hi
    fsym [steps, word_store, inv_task_end, Words.Ok, Words.A, Outcome]
  | succ k ih =>
    intro i G m n r W hik hc hi
    have hg : Gh.IsTask W (.task r W 0 (BitVec.ofNat 32 i) false) := rfl
    obtain ⟨-, ⟨hW, -, -⟩, -⟩ := task_part hg hi
    fsym [steps, wp_wait F hrdy, word_store, inv_task_end, inv_task, ih, Words.Ok,
      Words.A, Outcome]

theorem dispatch_spec (F : IoFutexImpl Tgt) (hrdy : ReadyTask F) (tgt : Tgt) (g : Gh)
    (hg : proto.init tgt g) (u : ThreadId)
    (G : ThreadId → Gh) (m : Mem) (n : Nat) (_hu : 0 < u) (hgu : G u = g) (hi : Inv G m) :
    proto.WP u (dispatch F tgt) (proto.QKid u) G { m with current := u } n := by
  cases tgt with
  | worker_task gp st dn =>
    obtain ⟨r, As, Ad, ks, kd, -, rfl⟩ := hg
    let W : Words := ⟨gp, st, dn, As, Ad, ks, kd⟩
    have hgt : (G u).IsTask W := by rw [hgu]; rfl
    obtain ⟨rfl, -, -⟩ := task_live hi hgt
    have hi : Inv G { m with current := 1 } := inv_keep hi rfl rfl rfl rfl rfl rfl
    obtain ⟨hb, hc⟩ := task_group hi hgt
    -- the task's accesses to its group, around its steps
    refine WP.groupTask (List.mem_singleton.mpr rfl) hb hc fun m₁ hr hc₁ => ?_
    show proto.WP 1 ((steps F W.st W.dn 0 3).run' ()) _ G _ n
    rw [StateT.run'_eq]
    have e : upd G 1 (Gh.task r W 0 (BitVec.ofNat 32 0) false) = G := by
      rw [show BitVec.ofNat 32 0 = (0 : BitVec 32) from rfl, ← hgu, upd_same]
    refine WP.map (WP.mono ?_ (steps_spec F hrdy 3 0 G _ n r W rfl hr.current
      (e.symm ▸ inv_records hi hgt hr hc₁)))
    rintro _ G₂ m₂ n₂ ⟨hcur, r', s, d, hi₂⟩
    have hg₂ : (upd G₂ 1 (Gh.task r' W s d true) 1).IsTask W := by rw [upd_self]; rfl
    obtain ⟨hb₂, hc₂⟩ := task_group hi₂ hg₂
    exact ⟨0, [1], 1, List.mem_singleton.mpr hcur, hb₂, hc₂, fun m₃ hr₃ hc₃ =>
      ⟨_, inv_records hi₂ hg₂ hr₃ hc₃, r', W, s, d, rfl⟩⟩

/-! ## `main` -/

theorem ownOf_main (m : Mem) (g : Gh) :
    ownOf (upd (fun _ => .none) 0 g) m = upd (fun _ => rnil) 0 g.res := by
  funext u
  by_cases hu : u = 0
  · subst hu; simp [ownOf, joinedB, upd]
  · simp only [ownOf, upd, hu, ↓reduceIte, Gh.res]; split <;> rfl

/-- The protocol's start before the spawn: `main` alone owns the two words and the plain mode (`rW`,
which it gives to the task) and the group's stack block (`rG`, which it lends at the spawn). -/
theorem inv_start {m : Mem} {r : Res} {st dn g : Ptr} {As Ad Ag : Nat} {ks kd kg : BlockId}
    (ho : FOwned (upd (fun _ => rnil) 0 r) rnil m)
    (hF : (((word st As 0 ks ⋆ word dn Ad 0 kd) ⋆ plain) ⋆
      (up (bytesAt g Ag 16 .stack (groupBytes none)) ⋆ bext kg 16 .stack)) r)
    (hsb : st.block = some ks) (hdb : dn.block = some kd) (hs0 : st.off = 0) (hd0 : dn.off = 0)
    (hAs : As % 4 = 0) (hAd : Ad % 4 = 0)
    (hth : m.threads = #[{ spawner := 0, joined := true }]) (hgr : m.groups = #[]) :
    ∃ rW rG, FHeap.Disjoint rW.heap rG.heap ∧ ((word st As 0 ks ⋆ word dn Ad 0 kd) ⋆ plain) rW ∧
      (up (bytesAt g Ag 16 .stack (groupBytes none)) ⋆ bext kg 16 .stack) rG ∧
      proto.inv (upd (fun _ => .none) 0 (.main .spawn (rsum rW rG) ⟨g, st, dn, As, Ad, ks, kd⟩))
        m := by
  obtain ⟨rW, rG, hd, rfl, hWa, hGa⟩ := hF
  refine ⟨rW, rG, hd, hWa, hGa, ?_⟩
  show Inv _ m
  refine ⟨by rw [ownOf_main]; exact ho, fun u => ?_,
    ⟨.spawn, _, _, upd_self _ _ _, ?_⟩, by rw [hth]; rfl, fun ph _ _ h0 hp => ?_⟩
  · by_cases h0 : u = 0
    · subst h0; rw [upd_self]; trivial
    · rw [upd_ne _ _ h0]; trivial
  · exact ⟨by rw [hth]; rfl, hgr, fun u hu => by rw [upd_ne _ _ (by unfold ThreadId at *; omega)],
      hsb, hdb, hs0, hd0, hAs, hAd⟩
  · rw [upd_self] at h0; cases h0; exact absurd rfl hp

/-- Before the spawn `main` lends the group's block: it may use the group, which has no task. -/
theorem spawn_lend {G : ThreadId → Gh} {m : Mem} {rW rG : Res} {W : Words} {g : Ptr}
    (hi : proto.inv G m) (hg : G 0 = .main .spawn (rsum rW rG) W)
    (hd : FHeap.Disjoint rW.heap rG.heap) (hG : GroupRes g none rG) :
    FOwned (upd (ownOf G m) 0 rW) rG m ∧ GroupCell g 0 [] m ∧ GroupBlk g none m := by
  have hi : Inv G m := hi
  have hr : rest G = rnil := by unfold rest; rw [hg]; rfl
  have hown : ownOf G m 0 = rsum rW rG := by simp [ownOf, joinedB, hg, Gh.res]
  obtain ⟨ho, hc⟩ := (hr ▸ hi.own).lendGroup (Array.getElem?_eq_some_iff.mp hi.t0).1 hown hd hG
  rw [rsum_rnil] at ho
  exact ⟨ho, hc, ho.groupBlk hG fun _ _ => rfl⟩

/-- The spawn: the task is thread 1, the group's only task; `main` gives it the two words and the
plain mode, and has lent the group's block (`spawn_lend`), to which the group's operation records
accesses and where it stores the task. -/
theorem inv_spawn {G : ThreadId → Gh} {m m' m₂ : Mem} {rW rG : Res} {W : Words}
    {c : ThreadId} (hi : proto.inv G m) (hg : G 0 = .main .spawn (rsum rW rG) W)
    (ho : FOwned (upd (ownOf G m) 0 rW) rG m) (hG : GroupRes W.g none rG)
    (hA : ((word W.st W.As 0 W.ks ⋆ word W.dn W.Ad 0 W.kd) ⋆ plain) rW)
    (hf : (Thread.fork.run { m with current := 0 }).run = some (.ok (c, m')))
    (hr : m'.Records (GroupAt W.g) m₂) (hcell : GroupCell W.g 0 [c] m₂) :
    c = 1 ∧ proto.inv (upd (upd G 1 (.task rW W 0 0 false)) 0
        (.main .hint (rG.setGroup W.g (some 1)) W))
      (Mem.setGroup { m₂ with scOff := m₂.scOffIf true, groups := m₂.groups.push (W.g, .task 1) }
        W.g (some 1)) := by
  have hi : Inv G m := hi
  obtain ⟨ph, hm, W', h0, hsh⟩ := hi.main
  rw [hg] at h0; cases h0
  obtain ⟨hsz, hgr, hn, hW⟩ := hsh
  have ho := FOwned.fork (r₁ := rnil) (r₂ := rW) (ho.current 0) (by rw [hsz]; decide)
    (by rw [upd_self]; exact (rnil_rsum rW).symm) (fun _ => .inl rfl) hf
  replace ho := ho.records hr hG.cell
  have hth₂ := hr.threads
  rw [Proto.fork_run] at hf
  simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at hf
  obtain ⟨rfl, rfl⟩ := hf
  rw [hsz] at ho hcell
  refine ⟨hsz, ?_⟩
  have hjb : ∀ u, joinedB m u = false := by
    intro u; unfold joinedB
    by_cases hu : u = 0
    · subst hu; rfl
    · rw [Array.getElem?_eq_none (by rw [hsz]; unfold ThreadId at *; omega)]; simp
  have hjb' : ∀ M : Mem, M.threads = m.threads.push { spawner := 0, joined := false } →
      ∀ u, joinedB M u = false := by
    intro M hM u; unfold joinedB
    by_cases hu : u = 0
    · subst hu; rfl
    · rw [hM]; simp only [Array.getElem?_push, hsz]
      split
      · simp
      · rw [Array.getElem?_eq_none (by rw [hsz]; unfold ThreadId at *; omega)]; simp
  have e : ∀ M : Mem, M.threads = m.threads.push { spawner := 0, joined := false } →
      ownOf (upd (upd G 1 (.task rW W 0 0 false)) 0 (.main .hint (rG.setGroup W.g (some 1)) W)) M =
        upd (upd (upd (ownOf G m) 0 rW) 0 rnil) 1 rW := by
    intro M hM
    funext u
    simp only [ownOf, hjb' M hM, Bool.false_eq_true, ↓reduceIte]
    by_cases h0 : u = 0
    · subst h0; simp [upd, Gh.res]
    · by_cases h1 : u = 1
      · subst h1; simp [upd, Gh.res]
      · simp [upd, h0, h1, ownOf, hjb]
  replace ho := (ho.keep (m' := { m₂ with
    scOff := m₂.scOffIf true, groups := m₂.groups.push (W.g, .task 1) }) rfl rfl rfl rfl rfl).setGroup
      (some 1) hG fun _ _ => rfl
  show Inv _ _
  generalize hmf : Mem.setGroup _ W.g (some 1) = mf at ho ⊢
  rw [Mem.setGroup_eq] at hmf
  have hth₂ : mf.threads = m.threads.push { spawner := 0, joined := false } := by
    rw [← hmf]; exact hth₂
  have hgr₂ : mf.groups = m₂.groups.push (W.g, .task 1) := by rw [← hmf]
  refine ⟨?_, fun u => ?_,
    ⟨.hint, _, W, upd_self _ _ _, ?_⟩, ?_, fun ph _ _ h0 _ => ?_⟩
  · exact Eq.mpr (congrArg (FOwned · _ _) (e _ hth₂)) ho
  · by_cases h0 : u = 0
    · subst h0; rw [upd_self]; trivial
    · rw [upd_ne _ _ h0]
      by_cases h1 : u = 1
      · subst h1; rw [upd_self]
        exact ⟨hW, hA, rfl, by decide⟩
      · rw [upd_ne _ _ h1, hn u (by unfold ThreadId at *; omega)]; trivial
  · refine ⟨by simp [hth₂, hsz], by simp [hth₂, Array.getElem_push, hsz],
      by rw [hgr₂, hr.groups]; simp [hgr],
      by rw [upd_ne _ _ (by decide), upd_self]; rfl, fun u hu => ?_⟩
    rw [upd_ne _ _ (by unfold ThreadId at *; omega), upd_ne _ _ (by unfold ThreadId at *; omega),
      hn u (by unfold ThreadId at *; omega)]
  · simp only [hth₂, Array.getElem?_push, hsz]; exact hi.t0
  · rw [upd_self] at h0; cases h0
    exact ⟨hG.setGroup _, hcell.congr (by rw [← hmf]) (by rw [← hmf])⟩

/-- The group is empty at `main`'s spawn. -/
theorem spawn_groups {G : ThreadId → Gh} {m : Mem} {r : Res} {W : Words}
    (hi : proto.inv G m) (hg : G 0 = .main .spawn r W) : m.groups = #[] := by
  obtain ⟨ph, hm, W', h0, hsh⟩ := (show Inv G m from hi).main
  rw [hg] at h0; cases h0
  exact hsh.2.1

/-- `Io.Group.async` of the task (`WP.groupAsyncC`): `main` gives the task the two words and the
plain mode (`rW`, `inv_start`, `inv_spawn`) and lends the group's stack block (`rG`, `spawn_lend`).
The command fixes which word is `status` and which is `done`. -/
theorem wp_async {F : IoFutexImpl Tgt} {m : Mem} {n : Nat} {r : Res} {st dn g : Ptr}
    {As Ad Ag : Nat} {ks kd kg : BlockId} {io : Io} {Q : Unit × Unit → (ThreadId → Gh) → Mem → Nat → Prop}
    (ho : FOwned (upd (fun _ => rnil) 0 r) rnil m)
    (hF : (((word st As 0 ks ⋆ word dn Ad 0 kd) ⋆ plain) ⋆
      (up (bytesAt g Ag 16 .stack (groupBytes none)) ⋆ bext kg 16 .stack)) r)
    (hsb : st.block = some ks) (hdb : dn.block = some kd) (hs0 : st.off = 0) (hd0 : dn.off = 0)
    (hAs : As % 4 = 0) (hAd : Ad % 4 = 0) (hAg : (Ag + g.off.toNat) % 8 = 0)
    (hth : m.threads = #[{ spawner := 0, joined := true }]) (hgr : m.groups = #[])
    (h : ∀ rG G' m' k,
      (up (bytesAt g Ag 16 .stack (groupBytes (some 1))) ⋆ bext kg 16 .stack) rG →
      proto.inv (upd G' 0 (.main .hint rG ⟨g, st, dn, As, Ad, ks, kd⟩)) m' → Q ((), ()) G' m' k) :
    proto.WP 0 ((groupAsyncC g io (Tgt.worker_task g st dn) (worker F st dn) :
      CM Tgt Unit Unit).run ()) Q (fun _ => .none) m n := by
  obtain ⟨rW, rG, hd, hWa, hGa, hi⟩ := inv_start ho hF hsb hdb hs0 hd0 hAs hAd hth hgr
  refine WP.groupAsyncC fun k _ => ⟨_, hi, fun G₁ m₁ hg₁ hi₁ => ?_⟩
  have hG := GroupRes.of_block hGa hAg nofun
  obtain ⟨ho₁, hc₁, hb₁⟩ := spawn_lend hi₁ hg₁ hd hG
  have hgr₁ := spawn_groups hi₁ hg₁
  refine ⟨.task rW ⟨g, st, dn, As, Ad, ks, kd⟩ 0 0 false, [], none, ⟨rW, As, Ad, ks, kd, hWa, rfl⟩,
    ho₁.csize, by simp [Mem.groupAwaited, hgr₁], by simp [Mem.groupTasks, hgr₁], hb₁, hc₁,
    fun c m' m₂ hf hr hc₂ => ?_⟩
  obtain ⟨rfl, hi'⟩ := inv_spawn hi₁ hg₁ ho₁ hG hWa hf hr hc₂
  exact h _ _ _ k (sep_groupBytes_set hGa _) hi'

/-- `inv_keep` from the protocol's invariant as a rule's continuation gives it (`proto.inv`). -/
theorem inv_keep' {G : ThreadId → Gh} {m m' : Mem} (hi : proto.inv G m)
    (hb : m'.blocks = m.blocks) (ha : m'.atomics = m.atomics) (ht : m'.threads = m.threads)
    (hc : m'.clocks = m.clocks) (hf : m'.footprint = m.footprint) (hg : m'.groups = m.groups)
    (hx : m.Aux m') : Inv G m' :=
  inv_keep hi hb ha ht hc hf hg hx

/-- A stop of `main` with the group as it is (the one before `Group.cancel`'s take): it stays at
its phase. -/
theorem inv_stay {G : ThreadId → Gh} {m m' : Mem} {ph : MPh} {rG : Res} {W : Words}
    (hi : proto.inv G m) (hg : G 0 = .main ph rG W) (hb : m'.blocks = m.blocks)
    (ha : m'.atomics = m.atomics) (ht : m'.threads = m.threads) (hc : m'.clocks = m.clocks)
    (hf : m'.footprint = m.footprint) (hgr : m'.groups = m.groups) (hx : m.Aux m') :
    Inv (upd G 0 (.main ph rG W)) m' := by
  rw [← hg, upd_same]
  exact inv_keep hi hb ha ht hc hf hgr hx

/-- `Group.cancel`'s take of the group's tasks at `main`'s spin hint: the one task, thread 1.
`main` is the group's awaiter and goes to its join. -/
theorem wp_take {G : ThreadId → Gh} {m : Mem} {n : Nat} {rG : Res} {W : Words} {g : Ptr}
    {Q : Array ThreadId → (ThreadId → Gh) → Mem → Nat → Prop}
    (hi : proto.inv G m) (hg : G 0 = .main .hint rG W) (hw : W.g = g) (hc : m.current = 0)
    (h : ∀ m', m'.current = 0 → Inv (upd G 0 (.main .join rG W)) m' → Q #[1] G m' n) :
    proto.WP 0 (ConcM.liftMem (Thread.groupTake g)) Q G m n := by
  subst hw
  have hi : Inv G m := hi
  obtain ⟨ph, hm, W', h0, hsh⟩ := hi.main
  rw [hg] at h0; cases h0
  obtain ⟨hsz, hr, hgr, h1, hn⟩ := hsh
  obtain ⟨hG, hcell⟩ := hi.grp _ _ _ hg nofun
  have ho := hi.own
  rw [rest_main hg nofun] at ho
  have htasks : m.groupTasks W.g = #[1] := by simp [Mem.groupTasks, hgr, GroupEntry.task?]
  obtain ⟨m', hrun, hrec, hcell'⟩ := Thread.groupTake_run (g := W.g) (ts := [1])
    (by simp [Mem.groupAwaited, hgr, GroupEntry.isAwaiter]) (ho.groupBlk hG fun _ _ => rfl)
    (by rw [hc]; exact hcell) (by rw [htasks]; rfl)
  have ho' := ho.records hrec hG.cell
  have ht := hrec.threads
  rw [hc] at hcell'
  rw [htasks] at hrun
  refine WP.liftMem_pure hrun (by show m'.threads.size = _; rw [ht])
    (h _ (hrec.current.trans hc) ⟨?_, fun u => ?_,
      ⟨.join, rG, W, upd_self _ _ _, by rw [ht]; exact hsz, by rw [ht]; exact hr,
        by rw [upd_ne _ _ (by decide)]; exact h1, fun u hu => by
          rw [upd_ne _ _ (by unfold ThreadId at *; omega)]; exact hn u hu⟩,
      by rw [ht]; exact hi.t0, fun ph _ _ h0 _ => ?_⟩)
  · have hown : ∀ M : Mem, M.threads = m.threads →
        ownOf (upd G 0 (.main .join rG W)) M = ownOf G m := fun M hM => by
      funext u
      unfold ownOf
      rw [joinedB_congr hM]
      by_cases hu : u = 0
      · subst hu; rw [upd_self, hg]; rfl
      · rw [upd_ne _ _ hu]
    exact Eq.mpr (congrArg (FOwned · _ _) (hown _ ht)) (ho'.keep rfl rfl rfl rfl rfl)
  · by_cases h0 : u = 0
    · subst h0; rw [upd_self]; trivial
    · rw [upd_ne _ _ h0]; exact hi.task u
  · rw [upd_self] at h0; cases h0; exact ⟨hG, hcell'.congr rfl rfl⟩

/-- The request to the task keeps the invariant, with `main` at its phase. -/
theorem inv_request {G : ThreadId → Gh} {m m' : Mem} {tids : Array ThreadId}
    {ph : MPh} {rG : Res} {W : Words} (hi : proto.inv (upd G 0 (.main ph rG W)) m)
    (hr : ((Thread.requestCancel tids).run m).run = some (.ok ((), m'))) :
    proto.inv (upd G 0 (.main ph rG W)) m' := by
  rw [requestCancel_run] at hr
  cases hr
  exact inv_keep hi rfl rfl rfl rfl rfl rfl

/-- **`main`'s join call**: it consumes the task's handle and waits. -/
theorem inv_call {G : ThreadId → Gh} {m : Mem} {rG : Res} {W : Words} {rec : ThreadRec}
    (hi : Inv (upd G 0 (.main .join rG W)) m) (hc : m.current = 0)
    (hr : m.threads[1]? = some rec) :
    Inv (upd G 0 (.main .wait rG W)) (m.claimed 1 rec) := by
  have hne : ∀ g u, u ≠ 0 → upd G 0 g u = G u := fun g u hu => upd_ne _ _ hu
  obtain ⟨ph, hm, W', h0, hsh⟩ := hi.main
  rw [upd_self] at h0; cases h0
  obtain ⟨hsz, h1, hT, hn⟩ := hsh
  rw [hr] at h1; cases h1
  refine ⟨?_, fun u => ?_, ⟨.wait, rG, W, upd_self _ _ _, ?_⟩, ?_,
    fun ph _ _ h0 _ => ?_⟩
  · have e : ownOf (upd G 0 (.main .wait rG W)) (m.claimed 1 { spawner := 0, joined := false }) =
        ownOf (upd G 0 (.main .join rG W)) m := by
      funext u
      unfold ownOf; rw [joinedB_claimed hr]
      by_cases h0 : u = 0
      · subst h0; rw [upd_self, upd_self]; rfl
      · rw [hne _ _ h0, hne _ _ h0]
    rw [e]; exact hi.own.setThread 1 _ fun _ => by rw [Mem.tlsOf, hr]; rfl
  · by_cases h0 : u = 0
    · subst h0; rw [upd_self]; trivial
    · have := hi.task u; rwa [hne _ _ h0] at this ⊢
  · refine ⟨claimed_size.trans hsz, by rw [claimed_rec hr, hc], ?_, fun u hu => ?_⟩
    · rw [hne _ _ (by decide)] at hT ⊢; exact hT
    · have := hn u hu
      rwa [hne _ _ (by unfold ThreadId at *; omega)] at this ⊢
  · rw [claimed_ne (by decide)]; exact hi.t0
  · rw [upd_self] at h0; cases h0
    obtain ⟨hG, hcell⟩ := hi.grp _ _ _ (upd_self _ _ _) nofun
    exact ⟨hG, hcell.congr rfl rfl⟩

/-- The join: the task ended with `Outcome`; `main` takes its words and the plain mode back. The
group's block is still lent, but the group has no task any more. -/
theorem inv_join {G : ThreadId → Gh} {m m' : Mem} {rG : Res} {W : Words} {g : Ptr}
    {rT' : Res} {W'' : Words} {s' d' : BitVec 32} (hi : proto.inv G m)
    (hg : G 0 = .main .wait rG W) (hw : W.g = g) (hfin : G 1 = .task rT' W'' s' d' true)
    (hj : ((Thread.join 1).run { m with current := 0 }).run = some (.ok ((), m'))) :
    ∃ rT s d, Outcome (s, d) ∧ m'.current = 0 ∧ m'.threads.size = 2 ∧
      FOwned (upd (upd (ownOf G m) 1 rnil) 0 rT) rG m' ∧ GroupCell g 0 [] m' ∧
        (W.A s d ⋆ plain) rT := by
  subst hw
  have hi : Inv G m := hi
  obtain ⟨ph, hm, W', h0, hsh⟩ := hi.main
  rw [hg] at h0; cases h0
  obtain ⟨hsz, hr, h1, -⟩ := hsh
  have hok := hi.task 1
  rw [hfin] at h1 hok
  obtain rfl : W'' = W := h1
  obtain ⟨-, hTA, hout⟩ := hok
  have hown0 : ownOf G m 0 = rnil := by simp [ownOf, joinedB, hg, Gh.res]
  have hrest : rest G = rG := by unfold rest; rw [hg]; rfl
  have hown1 : ownOf G m 1 = rT' := by simp [ownOf, joinedB, hr, hfin, Gh.res]
  have ho := FOwned.join (hi.own.current 0) (by rw [hsz]; decide)
    (show (1 : ThreadId) ≠ 0 by decide) hj
    -- the task's part (`Words.A`, the plain mode) has no read shares: the join gathers none
    (.none fun l => .inr (by
      rw [hown1]
      exact FAssn.Unshared.sep (P := Words.A _ _ _)
        (.sep (.sep (.up _) (.bext _ _ _)) (.sep (.up _) (.bext _ _ _)))
        (.of_share fun _ h => funext fun l => ((plain_ghost h).2.2.2 l).eq) rT' hTA l))
  obtain ⟨rec, -, -, hm'⟩ := Proto.join_eq hj
  rw [hown0, hown1, hrest, rnil_rsum] at ho
  exact ⟨rT', s', d', hout, by rw [hm'], by rw [hm']; simp [hsz], ho,
    (hi.grp _ _ _ hg nofun).2.joinLast hj, hTA⟩

/-- **`main`'s join** (a stop): it consumes the handle, waits for the task and takes its words. -/
theorem wp_join {σ : Type} {s : σ} {G : ThreadId → Gh} {m : Mem} {n : Nat} {rG : Res} {W : Words}
    {g : Ptr} (hi : Inv (upd G 0 (.main .join rG W)) m) (hw : W.g = g) (hcur : m.current = 0)
    {Q : Unit × σ → (ThreadId → Gh) → Mem → Nat → Prop}
    (h : ∀ k G₁ m₁ m' rT s' d, n = k + 1 → proto.inv G₁ m₁ → G₁ 0 = .main .wait rG W →
      Outcome (s', d) → m'.current = 0 → m'.threads.size = 2 →
      FOwned (upd (upd (ownOf G₁ m₁) 1 rnil) 0 rT) rG m' → GroupCell g 0 [] m' →
      (W.A s' d ⋆ plain) rT → Q ((), s) G₁ m' k) :
    proto.WP 0 ((joinC 1 : CM Tgt σ Unit).run s) Q G m n := by
  have hr : m.threads[1]? = some { spawner := 0, joined := false } := by
    obtain ⟨_, _, _, h0, hsh⟩ := hi.main
    rw [upd_self] at h0; cases h0; exact hsh.2.1
  refine WP.joinC hr (handleOpen_own hr hcur.symm rfl) (by rw [hcur]; decide) fun k hk =>
    ⟨_, inv_call hi hcur hr, fun G₁ m₁ hg hi₁ => ⟨fun hs => absurd hs not_strict,
      fun ⟨_, _, _, _, hf⟩ m' hj => ?_⟩⟩
  obtain ⟨rT, s', d, ho, hc', hsz, hown, hcell, hA⟩ := inv_join hi₁ hg hw hf hj
  exact h k G₁ m₁ m' rT s' d hk hi₁ hg ho hc' hsz hown hcell hA

/-- `main`'s end: its part has no byte after the frees (it is the plain mode), the task gave its part
back at the join and no other thread owns anything, so no byte is live. -/
theorem freed {G : ThreadId → Gh} {m₀ m : Mem} {rG r : Res} {W : Words}
    (hi : proto.inv G m₀) (hg : G 0 = .main .wait rG W)
    (ho : FOwned (upd (upd (ownOf G m₀) 1 rnil) 0 r) rnil m) (he : plain r) : Freed m := by
  have hi : Inv G m₀ := hi
  obtain ⟨ph, hm, W', h0, hsh⟩ := hi.main
  rw [hg] at h0; cases h0
  obtain ⟨-, -, -, hn⟩ := hsh
  refine ho.heap_empty (fun u _ => ?_) (Res.owned_eq_empty rfl)
  by_cases h0 : u = 0
  · subst h0; rw [upd_self]
    exact Res.owned_eq_empty (plain_ghost he).1 (funext fun l => ((plain_ghost he).2.2.2 l).eq)
  · rw [upd_ne _ _ h0]
    by_cases h1 : u = 1
    · subst h1; rw [upd_self]; exact Res.owned_eq_empty rfl
    · rw [upd_ne _ _ h1]
      simp [ownOf, hn u (by unfold ThreadId at *; omega), Gh.res]
      exact Res.owned_eq_empty rfl

/-- `Group.cancel`'s requests (`WP.groupRequestC`): `main` keeps its part and its phase. -/
theorem wp_request {G : ThreadId → Gh} {m : Mem} {n : Nat} {rG : Res} {W : Words}
    {tids : List ThreadId} {Q : Unit × Unit → (ThreadId → Gh) → Mem → Nat → Prop}
    (hi : Inv (upd G 0 (.main .join rG W)) m) (hc : m.current = 0)
    (h : ∀ G₁ m₁ k, proto.inv (upd G₁ 0 (.main .join rG W)) m₁ → m₁.current = 0 →
      Q ((), ()) G₁ m₁ k) :
    proto.WP 0 ((groupRequestC tids : CM Tgt Unit Unit).run ()) Q G m n :=
  WP.groupRequestC hi hc (fun _ _ _ _ _ hi _ hr => inv_request hi hr)
    (fun _ _ hi => inv_keep hi rfl rfl rfl rfl rfl rfl) h

/-- `Group.cancel`'s drop as a pure memory step (`WP.liftMem_pure`). -/
theorem dropCancels_pure (tids : Array ThreadId) (m : Mem) :
    (Thread.dropCancels tids).run m = pure ((), { m with
      cancels := m.cancels.filter (fun u => !tids.contains u) }) := rfl

/-- A pure memory step that changes no field a part reads (`dropCancels`): the thread's
part stays (`WP.liftMem_pure`, `FOwned.keep`). -/
theorem wp_pureOwned {γ : Type} {P : Conc.Proto Tgt γ} {t : ThreadId} {G : ThreadId → γ}
    {α : Type} {x : MemM α} {v : α} {m m' : Mem} {own : ThreadId → Res} {rO : Res}
    {n : Nat} {Q : α → (ThreadId → γ) → Mem → Nat → Prop} (hx : x.run m = pure (v, m'))
    (ho : FOwned own rO m) (hb : m'.blocks = m.blocks) (ha : m'.atomics = m.atomics)
    (ht : m'.threads = m.threads) (hc : m'.clocks = m.clocks) (hf : m'.footprint = m.footprint)
    (hx' : m.Aux m') (h : FOwned own rO m' → Q v G m' n) :
    P.WP t (ConcM.liftMem x : ConcM Tgt α) Q G m n :=
  WP.liftMem_pure hx (by rw [ht]) (h (ho.keep hb ha ht hc hf hx'))

set_option maxHeartbeats 4000000 in
/-- `main`, from the start facts (`FOwned.start0_facts`), as one `fsym` walk. -/
theorem main_spec (F : IoFutexImpl Tgt) (n : Nat) :
    proto.WP 0 (cancelClient F) QM (fun _ => .none) { ({} : Mem) with current := 0 } n := by
  have := FOwned.start0_facts (σ := ({} : Mem).place) (m := ({} : Mem)) rfl
  fsym [cancelClient, StateT.run'_eq (m := ConcM Tgt), word_init, group_init, wp_async, groupCancelC,
    wp_take, wp_request, inv_stay, inv_keep', wp_join,
    List.forIn_toArray (m := CM Tgt Unit), List.forIn_cons (m := CM Tgt Unit),
    List.forIn_nil (m := CM Tgt Unit),
    wp_pureOwned (dropCancels_pure _ _), WP.groupDone_block, GroupCell.congr, word_load, enc_u32, freed, QM,
    Mem.Aux, Mem.env_eq_iff, not_strict, Words.A]

/-! ## The results -/

/-- **Every result of `cancelClient` is the declared outcome, and no heap byte is live when
`main` returns** (every oracle `o`, every `fuel`), for every implementation `F` of `std.Io`'s
futex slots that is ready at the task's cancelation points (`ReadyTask`): the task completed all its
work (`(1, 3)`) or was canceled with work left (`(2, d)`, `d < 3`), and its words came back to
`main`, which freed them. -/
theorem cancelClient_spec (F : IoFutexImpl Tgt) (hrdy : ReadyTask F) (env : Env)
    (henv : env.spawn = .available) {fuel : Nat} {o : Nat → Nat} {v : BitVec 32 × BitVec 32}
    {m : Mem} (h : (Sched.run env (dispatch F) fuel o (cancelClient F) {}).run = some (.ok (v, m))) :
    Outcome v ∧ m.heap = Heap.empty := by
  obtain ⟨_, _, hq⟩ := proto.run_sound env (Proto.of_available henv) (dispatch F) (fun _ => .none)
    (dispatch_spec F hrdy) (fun h => absurd h not_strict) rfl (main_spec F) h
  exact hq

/-- A canceled task is never reported as a completed one, and a result always names an
outcome (`status` is never the initial `0`). -/
theorem cancelClient_canceled_not_completed (F : IoFutexImpl Tgt) (hrdy : ReadyTask F)
    (env : Env) (henv : env.spawn = .available) {fuel : Nat} {o : Nat → Nat}
    {v : BitVec 32 × BitVec 32} {m : Mem}
    (h : (Sched.run env (dispatch F) fuel o (cancelClient F) {}).run = some (.ok (v, m))) :
    v.1 ≠ 0 ∧ (v.1 = 2 → v.2 ≠ 3) ∧ (v.2 = 3 ∨ v.1 = 2) := by
  rcases (cancelClient_spec F hrdy env henv h).1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨by rw [h1]; decide, fun h' => absurd (h1 ▸ h' : (1 : BitVec 32) = 2) (by decide),
      .inl h2⟩
  · refine ⟨by rw [h1]; decide, fun _ h3 => ?_, .inr h1⟩
    rw [h3] at h2; exact absurd h2 (by decide)

/-- The hand instance (STD-05, transitional) has no state of its own: it is ready anywhere. -/
theorem hand_readyTask : ReadyTask hand := fun _ _ _ _ _ _ _ _ _ _ _ => trivial

/-! ## Strength (`docs/sep-threads.md`): the legacy proof's statements, verbatim, at the hand
instance that the program runs today -/

example (env : Env) (henv : env.spawn = .available) {fuel : Nat} {o : Nat → Nat} {v : BitVec 32 × BitVec 32} {m : Mem}
    (h : (Sched.run env (dispatch hand) fuel o (cancelClient hand) {}).run = some (.ok (v, m))) :
    Outcome v ∧ m.heap = Heap.empty :=
  cancelClient_spec hand hand_readyTask env henv h

example (env : Env) (henv : env.spawn = .available) {fuel : Nat} {o : Nat → Nat}
    {v : BitVec 32 × BitVec 32} {m : Mem}
    (h : (Sched.run env (dispatch hand) fuel o (cancelClient hand) {}).run = some (.ok (v, m))) :
    v.1 ≠ 0 ∧ (v.1 = 2 → v.2 ≠ 3) ∧ (v.2 = 3 ∨ v.1 = 2) :=
  cancelClient_canceled_not_completed hand hand_readyTask env henv h

end Cancel.Group
