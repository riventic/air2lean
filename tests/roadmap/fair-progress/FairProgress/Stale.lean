import FairProgress.Futex
import ZigLean.Conc.Lemmas

/-!
# Weak fairness does not make a store visible

`main` spawns a thread that stores `1`, and polls the word with acquire loads until it reads `1`.
The model lets each load return an older message. The oracle `ones` runs both threads, is weakly
fair (`stale_weakFair`) and gives every load the old message, so the program never returns
(`stale_never`). A loop that polls with a plain atomic load thus needs a premise about the memory
beside SCH-01 (`docs/research/C13.md`).
-/

namespace Zig.StaleCx
open Zig Zig.Sched Zig.FutexCx Zig.Conc.Proto

/-- Read the word with an acquire load (`atomicLoadC`: the pick of a message, then the load) until
it is `1`, then join. -/
def poll : (n : Nat) → Mem → CoN Unit (Unit × Mem) n
  | 0, _ => .leaf none
  | n + 1, m => .sync (.pick (loadCount 32 .acquire 4 w)) m fun c m' =>
    match ((atomicLoadAt (n := 32) c .acquire 4 w).run m').run with
    | none => .leaf none
    | some (.error e) => .leaf (some (.error e))
    | some (.ok (v, m'')) => if v = 1 then ConcM.sync (.join 1) n m'' else poll n m''

/-- Spawn the thread that stores, then poll. -/
def main : (n : Nat) → Mem → CoN Unit (Unit × Mem) n
  | 0, _ => .leaf none
  | n + 1, m => .sync (.spawn ()) m fun _ m' => poll n m'

/-- Store `1` with release order. -/
def store : (n : Nat) → Mem → CoN Unit (Unit × Mem) n
  | 0, _ => .leaf none
  | _ + 1, m => .sync (.pick (storeCount 32 .release 4 w)) m fun c m' =>
    .leaf ((atomicStoreAt c .release 4 w (1 : BitVec 32)).run m').run

abbrev dispatch : Unit → ConcM Unit Unit := fun _ => store

/-! ## The memories of the loop -/

deriving instance DecidableEq for Msg
deriving instance DecidableEq for ALoc

/-- The load that returns the older message. -/
def ld : MemM (BitVec 32) := atomicLoadAt 1 .acquire 4 w
/-- After the spawned thread's store. -/
def MS : Mem := after (atomicStoreAt 0 .release 4 w (1 : BitVec 32)) (cur P1 1)
/-- After the spawned thread's store and end (`P1`: after the spawn). -/
def M2 : Mem := after (Thread.checkJoinedByChild 1) MS
/-- After the first load. -/
def B : Mem := after ld (cur M2 0)

/-- `B` after more loads: only `main`'s clock and the race record change. -/
def St (n : Nat) (fp : Array FootprintEntry) : Mem := { B with clocks := #[#[n], #[1, 1]], footprint := fp }

/-- Every recorded access is an atomic one. -/
def Atomic (fp : Array FootprintEntry) : Prop := ∀ e ∈ fp, e.kind = .atomicWrite ∨ e.kind = .atomicRead

def old : Msg := { id := 0, bytes := #[.int 0, .int 0, .int 0, .int 0], clock := #[], relClock := #[] }
def new : Msg := { id := 1, bytes := #[.int 1, .int 0, .int 0, .int 0], clock := #[1, 1],
                   relClock := #[1, 1], writer := some 1 }

theorem B_atomics : B.atomics = #[{ block := 0, off := 0, len := 4, msgs := #[old, new] }] := by
  decide +kernel
theorem B_seen : B.seen = #[(1, 0, 1), (0, 0, 0)] := by decide +kernel
theorem B_scOff : B.scOff = #[] := by decide +kernel
theorem B_current : B.current = 0 := by decide +kernel
theorem B_solo : B.solo = false := by decide +kernel
theorem B_compared : B.compared = #[] := by decide +kernel
theorem B_bytes : curBytes B 0 0 4 = #[.int 1, .int 0, .int 0, .int 0] := by decide +kernel
theorem B_clocks : B.clocks = #[#[2], #[1, 1]] := by decide +kernel
theorem B_atomic : ∀ e ∈ B.footprint, e.kind = .atomicWrite ∨ e.kind = .atomicRead := by decide +kernel

theorem B_access : ∃ blk, B.access w (intSize 32) 4 = pure (0, blk, 0) := by
  have h : (match (B.access w (intSize 32) 4).run with
    | some (.ok (b, _, o)) => b == 0 && o == 0 | _ => false) = true := by decide +kernel
  split at h
  · rename_i b blk o hr
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨blk, access_pure hr⟩
  · cases h

/-- The race record of `main`'s load. -/
def entry (n : Nat) : FootprintEntry :=
  { tid := 0, clock := #[n + 1], block := 0, off := 0, len := 4, kind := .atomicRead }

theorem St_noRace (n : Nat) {fp : Array FootprintEntry} (hfp : Atomic fp) :
    NoRace (St n fp) 0 0 4 .atomicRead := by
  unfold NoRace raceCheck
  split
  · rfl
  · unfold raceAt
    rw [Array.findSome?_eq_none_iff]
    intro e he
    split
    · rcases hfp e he with h | h <;> rw [h] <;> rfl
    · rfl

theorem St_record (n : Nat) (fp : Array FootprintEntry) :
    (St n fp).recordAt 0 0 4 .atomicRead = St (n + 1) (fp.push (entry n)) := by
  simp [Mem.recordAt, St, B_current, entry, VClock.bump, VClock.get, Mem.scOffIf, Mem.writesCompared,
    AccessKind.isAtomicWrite]

theorem St_atomic (n : Nat) {fp : Array FootprintEntry} (hfp : Atomic fp) :
    Atomic (fp.push (entry n)) := by
  intro e he
  rcases Array.mem_push.mp he with h | rfl
  · exact hfp e h
  · exact .inr rfl

theorem St_plain (n : Nat) {fp : Array FootprintEntry} (hfp : Atomic fp) (c : VClock) :
    plainSince (St n fp) 0 0 4 c = false := by
  unfold plainSince
  rw [Array.any_eq_false']
  intro e he
  rcases hfp e he with h | h <;> simp [plainHit, h]

theorem range1 : Array.range 1 = #[0] := by decide
theorem range2 : Array.range 2 = #[0, 1] := by decide

/-- The store did not happen before `main`'s loads. -/
theorem not_le (n : Nat) : VClock.le #[1, 1] #[n] = false := by
  simp [VClock.le, VClock.get, range2, show Nat.ble 1 0 = false from rfl]

theorem St_locIdx (n : Nat) {fp : Array FootprintEntry} (hfp : Atomic fp) :
    (locIdx 0 0 4).run (St n fp) = pure (0, St n fp) := by
  have ha : (St n fp).atomics = _ := B_atomics
  have hb : (((St n fp).blocks[0]?.map (·.bytes)).getD #[]).extract 0 (0 + 4) = _ := B_bytes
  unfold locIdx
  simp [StateT.run_bind, hb, ha, new, St_plain n hfp]
  exact congrArg (fun a => (pure (0, { St n fp with atomics := a }) : ExceptT Error Option (Nat × Mem))) ha.symm

theorem St_opts (n : Nat) (fp : Array FootprintEntry) :
    loadOpts (St n fp) 0 .acquire false = #[1, 0] := by
  have ha : (St n fp).atomics = _ := B_atomics
  have hs : (St n fp).seen = _ := B_seen
  have hc : (St n fp).current = 0 := B_current
  have hk : (St n fp).clocks = #[#[n], #[1, 1]] := rfl
  have hf : floorPos (St n fp) 0 = 0 := by
    unfold floorPos
    simp only [ha, hs, hc, hk]
    simp [old, new, not_le, ALoc.pos]
    rfl
  have hr : (St n fp).scReadOk 0 .acquire = fun _ => true := by
    funext p; simp [Mem.scReadOk, AtomicOrder.isSc]
  simp [loadOpts, readOpts, hf, ha, hr, range2]

theorem St_loadM (n : Nat) (fp : Array FootprintEntry) :
    loadM (St n fp) 0 .acquire old = St n fp := by
  have hs : (St n fp).seen = _ := B_seen
  have hc : (St n fp).current = 0 := B_current
  have hm : (St n fp).clocks.setIfInBounds 0 ((St n fp).clocks[0]!.merge #[]) = (St n fp).clocks := by
    show #[#[n], #[1, 1]].setIfInBounds 0 (VClock.merge #[n] #[]) = #[#[n], #[1, 1]]
    simp [VClock.merge, VClock.get, range1]
  simp [loadM, observeM, acqM, Mem.weakRead, old, AtomicOrder.isAcq, Mem.leaveSc, Mem.scOffIf, hs, hc, hm]
  rw [← hs, ← hc]

theorem St_prep (n : Nat) {fp : Array FootprintEntry} (hfp : Atomic fp) :
    (loadPrep 32 .acquire 4 w false).run (St n fp) =
      pure ((0, #[1, 0]), St (n + 1) (fp.push (entry n))) := by
  obtain ⟨blk, hacc⟩ := B_access
  have hacc : (St n fp).access w (intSize 32) 4 = pure (0, blk, 0) := hacc
  have hr : (recordAccess 0 0 (intSize 32) .atomicRead).run (St n fp) =
      pure ((), St (n + 1) (fp.push (entry n))) :=
    (recordAccess_run (St_noRace n hfp)).trans (congrArg (fun m => pure ((), m)) (St_record n fp))
  have hl : (locIdx 0 0 (intSize 32)).run (St (n + 1) (fp.push (entry n))) = _ :=
    St_locIdx (n + 1) (St_atomic n hfp)
  unfold loadPrep
  simp [StateT.run_bind, hacc, hr, hl, St_opts]

/-- **One old load**: the value is `0`, and the loop is where it was. -/
theorem ld_step (n : Nat) {fp : Array FootprintEntry} (hfp : Atomic fp) :
    (ld.run (St n fp)).run = some (.ok (0, St (n + 1) (fp.push (entry n)))) := by
  have ha : (St (n + 1) (fp.push (entry n))).atomics = _ := B_atomics
  have hm : (readMsg 0 .acquire old).run (St (n + 1) (fp.push (entry n))) =
      pure ((), St (n + 1) (fp.push (entry n))) := by
    have h := MemM.readMsg_run (li := 0) (ord := .acquire) (rd := old) (k := pure ())
      (m := St (n + 1) (fp.push (entry n)))
    rw [St_loadM] at h
    simpa using h
  have hv : intOfBytes 32 old.bytes = pure 0 := rfl
  unfold ld atomicLoadAt
  simp [StateT.run_bind, St_prep n hfp, ha, hm, hv]

theorem count (n : Nat) {fp : Array FootprintEntry} (hfp : Atomic fp) :
    loadCount 32 .acquire 4 w (St n fp) = 2 := by
  unfold loadCount optCount
  have h : (((·.2) <$> loadPrep 32 .acquire 4 w false).run (St n fp)).run =
      some (.ok (#[1, 0], St (n + 1) (fp.push (entry n)))) := by
    simp [St_prep n hfp]
  rw [h]; rfl

/-! ## The run -/

/-- What `main` does with the picked message: `poll`'s continuation. -/
def cont (d : Nat) (c : Nat) (m' : Mem) : CoN Unit (Unit × Mem) d :=
  match ((atomicLoadAt (n := 32) c .acquire 4 w).run m').run with
  | none => .leaf none
  | some (.error e) => .leaf (some (.error e))
  | some (.ok (v, m'')) => if v = 1 then ConcM.sync (.join 1) d m'' else poll d m''

/-- `main` polls, the spawned thread has ended. -/
def staleAt (d n : Nat) (fp : Array FootprintEntry) (st : Nat) (tr : Array Nat) : State Unit Unit :=
  { main := .paused ⟨d, .pick (loadCount 32 .acquire 4 w), cont d⟩, kids := #[.done], mem := St n fp,
    step := st, trace := tr }

theorem staleAt_ready (d n fp st tr) : (staleAt d n fp st tr).ready = #[0] := by
  simp [staleAt, State.ready, canGo]

theorem St_cur (n fp) : { St n fp with current := 0 } = St n fp := by
  have h : (St n fp).current = 0 := B_current
  rw [← h]

theorem cont_step (d n : Nat) {fp : Array FootprintEntry} (hfp : Atomic fp) :
    cont d 1 (St n fp) = poll d (St (n + 1) (fp.push (entry n))) := by
  have h : ((atomicLoadAt (n := 32) 1 .acquire 4 w).run (St n fp)).run = _ := ld_step n hfp
  unfold cont
  rw [h]
  simp

theorem poll_succ (d : Nat) (m : Mem) :
    poll (d + 1) m = .sync (.pick (loadCount 32 .acquire 4 w)) m (cont d) := rfl

theorem next_stale (g d n : Nat) {fp : Array FootprintEntry} (hfp : Atomic fp) (st : Nat)
    (tr : Array Nat) : next env dispatch ones g (staleAt (d + 1) n fp st tr) =
      .inl (0, staleAt d (n + 1) (fp.push (entry n)) (st + 2) ((tr.push 1).push 2)) := by
  have hc := count n hfp
  have hk := cont_step (d + 1) n hfp
  have hu := St_cur n fp
  simp only [next, nextWith, staleAt_ready]
  simp only [staleAt, State.choose, turnTrace]
  simp [hu, hc, hk, ones, settle, poll_succ]

theorem next_stale0 (g n : Nat) {fp : Array FootprintEntry} (hfp : Atomic fp) (st : Nat)
    (tr : Array Nat) : ∃ t, next env dispatch ones g (staleAt 0 n fp st tr) = .inr (none, t) := by
  have hc := count n hfp
  have hk := cont_step 0 n hfp
  have hu := St_cur n fp
  simp only [next, nextWith, staleAt_ready]
  simp only [staleAt, State.choose, turnTrace]
  simp [hu, hc, hk, ones, settle, poll, outOf]

theorem go_stale : ∀ g d n fp st tr, Atomic fp →
    (go env dispatch ones g (staleAt d n fp st tr)).1 = none := by
  intro g
  induction g with
  | zero => intros; rfl
  | succ g ih =>
    intro d n fp st tr hfp
    rw [go_succ]
    cases d with
    | zero => obtain ⟨t, h⟩ := next_stale0 g n hfp st tr; rw [h]
    | succ d => rw [next_stale g d n hfp]; exact ih _ _ _ _ _ (St_atomic n hfp)

/-! The first four turns: the spawn, the thread's start, its store and end, the first load. -/

theorem f_fork : (Thread.fork.run { m0 with current := 0 }).run = some (.ok (1, P1)) := s_fork
theorem f_count : storeCount 32 .release 4 w (cur P1 1) = 1 := by decide +kernel
theorem f_store : ((atomicStoreAt 0 .release 4 w (1 : BitVec 32)).run (cur P1 1)).run =
    some (.ok ((), MS)) := run_unit (by decide +kernel)
theorem f_end : ((Thread.checkJoinedByChild 1).run MS).run = some (.ok ((), M2)) :=
  run_unit (by decide +kernel)
theorem f_load : loadCount 32 .acquire 4 w (cur M2 0) = 2 := by decide +kernel
theorem f_old : (ld.run (cur M2 0)).run = some (.ok (0, B)) := by
  obtain ⟨a, ha, he⟩ := run_after (x := ld) (m := cur M2 0) (f := fun a => a == 0) (by decide +kernel)
  rw [ha, eq_of_beq he]; rfl

/-- The state before turn `j < 4`. -/
def s0 (n : Nat) : State Unit Unit :=
  { main := .paused ⟨n, .spawn (), fun _ m => poll n m⟩, kids := #[], mem := cur m0 0, step := 0,
    trace := #[] }
def s1 (n : Nat) (st : Nat) (tr : Array Nat) : State Unit Unit :=
  { main := .paused ⟨n, .pick (loadCount 32 .acquire 4 w), cont n⟩,
    kids := #[.paused ⟨n + 1, .yield, fun _ m => store (n + 1) m⟩], mem := P1, step := st, trace := tr }
def s2 (n : Nat) (st : Nat) (tr : Array Nat) : State Unit Unit :=
  { main := .paused ⟨n, .pick (loadCount 32 .acquire 4 w), cont n⟩,
    kids := #[.paused ⟨n, .pick (storeCount 32 .release 4 w), fun c m' =>
      .leaf ((atomicStoreAt c .release 4 w (1 : BitVec 32)).run m').run⟩],
    mem := cur P1 1, step := st, trace := tr }
def s3 (n : Nat) (st : Nat) (tr : Array Nat) : State Unit Unit :=
  { main := .paused ⟨n, .pick (loadCount 32 .acquire 4 w), cont n⟩, kids := #[.done], mem := M2,
    step := st, trace := tr }

theorem start_eq (n : Nat) : start main m0 (n + 1) = some (s0 n) := rfl

theorem n0 (n : Nat) : ∃ st tr, next env dispatch ones (n + 1) (s0 (n + 1)) = .inl (0, s1 n st tr) := by
  simp [next, nextWith, s0, s1, State.ready, State.choose, canGo, turnTrace, settle, ones,
    State.spawnOutcome, State.onMem, f_fork, poll_succ, fm0, bind, Except.bind]

theorem n1 (g n st tr) : ∃ st' tr', next env dispatch ones g (s1 n st tr) = .inl (1, s2 n st' tr') := by
  simp [next, nextWith, s1, s2, State.ready, State.choose, canGo, turnTrace, settle, ones, store]

theorem n2 (g n st tr) : ∃ st' tr', next env dispatch ones g (s2 n st tr) = .inl (1, s3 n st' tr') := by
  have h1 := f_count
  have h2 := f_store
  have h3 := f_end
  simp at h1 h2
  simp [next, nextWith, s2, s3, State.ready, State.choose, canGo, turnTrace, settle, ones, h1, h2, h3]

theorem B_St : B = St 2 B.footprint := by
  unfold St; rw [← B_clocks]

theorem cont_first (n : Nat) : cont n 1 (cur M2 0) = poll n (St 2 B.footprint) := by
  have h : ((atomicLoadAt (n := 32) 1 .acquire 4 w).run (cur M2 0)).run = _ := f_old
  unfold cont
  rw [h, ← B_St]
  simp

theorem s3_ready (n st tr) : (s3 n st tr).ready = #[0] := by
  simp [s3, State.ready, canGo]

theorem n3 (g n st tr) : ∃ st' tr', next env dispatch ones g (s3 (n + 1) st tr) =
    .inl (0, staleAt n 2 B.footprint st' tr') := by
  have h1 := f_load
  have h2 := cont_first (n + 1)
  have hr := s3_ready (n + 1) st tr
  unfold s3 at hr ⊢
  simp [next, nextWith, hr, State.choose, turnTrace, h1, h2, ones, settle, poll_succ, staleAt]

/-- **The program never returns**, for any fuel. -/
theorem stale_never (F : Nat) : (run env dispatch F ones main m0).run = none := by
  match F with
  | 0 | 1 | 2 | 3 | 4 => exact Option.isNone_iff_eq_none.mp (by decide +kernel)
  | n + 5 =>
    show (runTrace env dispatch (n + 5) ones main m0).1 = none
    rw [runTrace_of_start (start_eq (n + 4)), go_succ]
    obtain ⟨_, _, h⟩ := n0 (n + 3); rw [h]; dsimp only; rw [go_succ]
    obtain ⟨_, _, h⟩ := n1 (n + 3) (n + 3) _ _; rw [h]; dsimp only; rw [go_succ]
    obtain ⟨_, _, h⟩ := n2 (n + 2) (n + 3) _ _; rw [h]; dsimp only; rw [go_succ]
    obtain ⟨_, _, h⟩ := n3 (n + 1) (n + 2) _ _; rw [h]
    exact go_stale _ _ _ _ _ _ B_atomic

theorem stateAt_stale : ∀ j g d n fp st tr f s, Atomic fp →
    stateAt env dispatch ones g (staleAt d n fp st tr) j = some (f, s) →
    ∃ d n fp st tr, s = staleAt d n fp st tr := by
  intro j
  induction j with
  | zero =>
    intro g d n fp st tr f s _ h
    simp only [stateAt, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨_, _, _, _, _, h.2.symm⟩
  | succ j ih =>
    intro g d n fp st tr f s hfp h
    cases g with
    | zero => simp [stateAt] at h
    | succ g =>
      simp only [stateAt] at h
      cases d with
      | zero => obtain ⟨t, hn⟩ := next_stale0 g n hfp st tr; rw [hn] at h; cases h
      | succ d => rw [next_stale g d n hfp] at h; exact ih _ _ _ _ _ _ _ _ (St_atomic n hfp) h

theorem stateAt_inl {fuel j : Nat} {t : ThreadId} {s s' : State Unit Unit}
    (h : next env dispatch ones fuel s = .inl (t, s')) :
    stateAt env dispatch ones (fuel + 1) s (j + 1) = stateAt env dispatch ones fuel s' j := by
  simp only [stateAt, h]

/-- From turn `4` on the run is in the loop. -/
theorem turnState_stale {F j : Nat} {s : State Unit Unit}
    (h : turnState env dispatch ones main m0 F (j + 4) = some s) :
    ∃ d n fp st tr, s = staleAt d n fp st tr := by
  have hlt := turnState_lt h
  obtain ⟨n, rfl⟩ : ∃ n, F = n + 5 := ⟨F - 5, by omega⟩
  unfold turnState at h
  rw [start_eq] at h
  simp only [Option.bind_some] at h
  split at h
  · rename_i f s' heq
    cases h
    obtain ⟨_, _, h⟩ := n0 (n + 3)
    replace heq := (stateAt_inl h).symm.trans heq
    obtain ⟨_, _, h⟩ := n1 (n + 3) (n + 3) _ _
    replace heq := (stateAt_inl h).symm.trans heq
    obtain ⟨_, _, h⟩ := n2 (n + 2) (n + 3) _ _
    replace heq := (stateAt_inl h).symm.trans heq
    obtain ⟨_, _, h⟩ := n3 (n + 1) (n + 2) _ _
    replace heq := (stateAt_inl h).symm.trans heq
    exact stateAt_stale j _ _ _ B.footprint _ _ _ _ B_atomic heq
  · cases h

/-- **The oracle is weakly fair**: from turn `4` on `main` is the only thread that is ready. -/
theorem stale_weakFair : WeakFair env dispatch main m0 ones := by
  intro t i
  refine ⟨i + 4, fun F h => ?_⟩
  obtain ⟨s, hs, ht⟩ := h (i + 4) (by omega) (Nat.le_refl _)
  refine ⟨i + 4, by omega, Nat.le_refl _, s, hs, ?_⟩
  obtain ⟨d, n, fp, st, tr, rfl⟩ := turnState_stale hs
  rw [staleAt_ready] at ht
  obtain rfl : t = 0 := by simpa using ht
  simp [State.pick, staleAt_ready, Nat.mod_one]

/-- The program can return: with the same first choices, and loads that then read the newest
message, it does. -/
theorem fresh_returns : (run env dispatch 5 (fun j => if j < 3 then 1 else 0) main m0).run.isSome = true := by
  decide +kernel

end Zig.StaleCx
