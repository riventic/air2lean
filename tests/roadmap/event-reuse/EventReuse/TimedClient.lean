import EventReuse.Timed
import EventReuse.Client

/-!
# A client that waits on std's `Io.Event` with a timeout, for every `std.Io` and every timeout

`twiceTimed` of `event_reuse.zig` is `twice` with a wait with a timeout first in each round. When that
wait ends with `error.Timeout` or `error.Canceled`, `main` waits again without one: neither error says
that the event is not set, and the event can be waited on again. `twiceTimed_spec`: the result is 36
under every schedule. `twiceTimed_safe`: no schedule gives an error (no race, no deadlock, no failed
assertion, no panic, no overflow in std's clock arithmetic).

They hold for **every implementation `F` of the futex contract** with the wait with every timeout next
to a lock (`IoFutexImpl.TimedWord`) that is ready for `main`'s waits (`ReadyMain`), **every clock**
with a range `V` and a state `R` of its own, every `Io` whose vtable meets both, and every timeout
with `TOk V`. The clock's state is a resource of the program's globals (`Mem.Has`), and `main` owns
it. Which implementations are ready today: `docs/interfaces.md`. The names of `Timed.lean` are those
of the version that the file is checked over (`check.sh`: 0.17.1 and 0.16.0).

The proof uses the contracts of the sync objects only. The protocol, the tasks and the steps are
`Client.lean`'s.
-/

namespace EventReuse.Client

open Zig Zig.Conc Zig.Conc.Proto Zig.FAssn EventReuse.Spec EventReuse.Reuse
open Zig.Handoff (timed timed_plain)

variable [Ext] (F : IoFutexImpl Tgt) (hFt : F.TimedWord Io_Timeout TEnds)
  (V : Io_Clock → Int → Prop) (R : FAssn) (io : EventReuse.Io)

/-- The wait with a timeout is its contract's operation. -/
theorem timed_eq : Io_Event_waitTimeout = (ioEventTimed F hFt V R).waitTimeout := rfl

omit [Ext] in
/-- `inv_of_box_part` for a `main` that starts with `K` and the plain mode. -/
theorem inv_of_box_timed [StructSite] {taskOf : Tgt → Option Ptr} {K : FAssn} {m : Mem} {r rG : Res}
    {A : Nat} {bs : Array Byte} (hEv : Backdrop StructSite.env rG)
    (ho : FOwned (upd (fun _ => rnil) 0 r) rG m)
    (hF : ((up (bytesAt sPtr A 12 .stack bs) ⋆ bext StructSite.b 12 .stack) ⋆ (K ⋆ plain)) r)
    (hs : bs.size = 12) (hM : bs.extract 0 4 = Enc.encode (0 : BitVec 32))
    (hE : bs.extract 4 8 = Enc.encode (0 : BitVec 32))
    (hN : bs.extract 8 12 = Enc.encode (0 : BitVec 32)) (hA : A % 4 = 0)
    (hth : m.threads = #[{ spawner := 0, joined := true }]) (hat : m.atomics = #[])
    (hq : m.waiters = #[]) :
    ∃ rM, timed K rM ∧ (proto taskOf).inv (upd G0 0 (gO rM { ph := .pre })) m :=
  let ⟨rM, hp, hi⟩ := inv_of_box_part hEv ho hF hs hM hE hN hA hth hat hq
  ⟨rM, sep_mono_right (fun _ h => Res.plain_of h) hp, hi⟩

/-- `F` is ready for a wait of `main` that a request can end, with the clock's state and the plain mode
as `main`'s part, at every state of the protocol (`IoFutexImpl.Ready`). -/
def ReadyMain [StructSite] : Prop := ∀ r, timed (clock V R io) r → F.ReadyAt L (P io) 0 r

section Walks

variable [StructSite] (hT : (P io).Gives (timedEnv F hFt io)) (hrdy : ReadyMain F V R io)

include hT hrdy

/-- **`nextTimed`** in a round: `main` waits for the round's task, with the timeout and, if that wait
ends with an error, again without one, and reads the value. -/
theorem nextTimed_wp {q₀ q₁ : Ph} (hq : Waits q₀ q₁) {to : Io_Timeout} (hto : TOk V to) {rM : Res}
    (hK : timed (clock V R io) rM) {G : ThreadId → Gh} {m : Mem} {d : Nat}
    (hi : (P io).inv (upd G 0 (gO rM { ph := q₀ })) m) :
    (P io).WP 0 (nextTimed sPtr io to) (fun r G' m' _ => r = BitVec.ofNat 32 q₁.val ∧
      m'.current = 0 ∧ ∃ rM', timed (clock V R io) rM' ∧
        (P io).inv (upd G' 0 (gO rM' { ph := q₁ })) m') G m d := by
  have hF : (P io).Gives (F.Env slots io) := hT.left
  have ha : AfterWait q₁ := hq.imp (·.2) (·.2)
  have hl : q₁ ≠ .hl := by rcases ha with rfl | rfl <;> decide
  unfold nextTimed debug_assert
  simp only [ops_eq F, timed_eq F hFt V R]
  fsym [WP.liftMem_pure (projI (taskOf := taskOf io) _ _) rfl,
    wp_ewaitTimeout (taskOf := taskOf io) (ioEventTimed F hFt V R) io hT rfl hq hto
      (hrdy := fun G₁ m₁ r h => hrdy r h G₁ m₁),
    wp_ewait (taskOf := taskOf io) (ioEvent F) io hF rfl hq,
    wp_isSetT (taskOf := taskOf io) (ioEvent F) rfl ha,
    wp_lockM (taskOf := taskOf io) (ioMutex F) rfl rfl io hF ha,
    wp_unlock (taskOf := taskOf io) (ioMutex F) rfl rfl io hF hl,
    (fitsL (taskOf := taskOf io)).wp_hold
      (g' := (fun rM r => gH rM r { ph := q₁ }) _), U_hold,
    timed_plain]

set_option maxHeartbeats 800000 in
/-- **`main`**, from the start memory of a translation with the globals `gs`, which hold the
vtable and the clock's state. -/
theorem twiceTimed_wp {σ₀ : Placement} {gs : List (Array Byte × Nat × BlockKind)}
    (hfit : Mem.GlobalsFit gs) (hgs : gs.length = StructSite.b)
    (hE : (Mem.ofGlobals σ₀ gs).Knows StructSite.env)
    (hK : (Mem.ofGlobals σ₀ gs).Has (clock V R io)) {m₀ : Mem} (hm₀ : m₀ = Mem.ofGlobals σ₀ gs)
    {to : Io_Timeout} (hto : TOk V to) (d : Nat) :
    (P io).WP 0 (twiceTimed io to) QM G0 { m₀ with current := 0 } d := by
  have hF : (P io).Gives (F.Env slots io) := hT.left
  obtain ⟨rK, rG, hrK, hG, ho, hth, hat, hq, hb⟩ := FOwned.start_globals_own hfit hE hK hm₀
  have hpl : (clock V R io ⋆ plain) (upd (fun _ => rnil) 0 ⟨rK.heap, rK.know, rK.gh.add Ghost.plain⟩
      0) := by rw [upd_self]; exact sep_plain_intro hrK
  rw [hgs] at hb
  clear hm₀ hE hK
  have hzB : (Enc.encode box).size = 12 := by decide +kernel
  obtain ⟨hs, hM, hE, hN⟩ := bs0_facts
  have hsw : taskOf io (.add (sPtr, io)) = some sPtr := by simp only [taskOf, ↓reduceIte]
  unfold twiceTimed debug_assert
  simp only [ops_eq F]
  fsym [inv_of_box_timed (taskOf := taskOf io) (K := clock V R io) hG (hs := hs) (hM := hM)
      (hE := hE) (hN := hN),
    inv_spawn1 (taskOf := taskOf io), inv_spawn2 (taskOf := taskOf io),
    WP.liftMem_pure (projI (taskOf := taskOf io) _ _) rfl,
    nextTimed_wp F hFt V R io hT hrdy (.inl ⟨rfl, rfl⟩) hto,
    nextTimed_wp F hFt V R io hT hrdy (.inr ⟨rfl, rfl⟩) hto, Ph.val,
    wp_reset (taskOf := taskOf io) (ioEvent F) rfl, wp_isSetF (taskOf := taskOf io) (ioEvent F) rfl,
    wp_join1 (taskOf := taskOf io), wp_join2 (taskOf := taskOf io),
    StructLo.BlkOk.freeable_races (S := st) (b := StructSite.b) (hb := rfl), joinedAll_of_threads,
    timed_plain, plain_intro, hsw, hb]

end Walks

/-! ## The results, for every `Io` and every clock -/

section Results

variable {F hFt V R} (env : Env) (henv : env.spawn = .available) {σ₀ : Placement} {fuel : Nat}
  {o : Nat → Nat} {gs : List (Array Byte × Nat × BlockKind)} (hfit : Mem.GlobalsFit gs)
  {io} (hE : (Mem.ofGlobals σ₀ gs).Knows (timedEnv F hFt io))
  (hK : (Mem.ofGlobals σ₀ gs).Has (clock V R io))
  (hrdy : letI : StructSite := ⟨gs.length, timedEnv F hFt io⟩; ReadyMain F V R io)
  {to : Io_Timeout} (hto : TOk V to)

include henv hfit hE hK hrdy hto

/-- **`twiceTimed` gives 36 under every schedule**, whether or not its waits time out or are
canceled. -/
theorem twiceTimed_spec {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env dispatch fuel o (twiceTimed io to) (Mem.ofGlobals σ₀ gs)).run =
      some (.ok (v, m))) : v = .ok 36 := by
  letI : StructSite := ⟨gs.length, timedEnv F hFt io⟩
  obtain ⟨_, _, hv, -⟩ := (P io).run_sound env (Proto.of_available henv)
    dispatch G0 (dispatch_wp F io gives.left) (fun _ _ _ _ _ hq => hq.2)
    (by rw [Mem.ofGlobals_threads]; rfl)
    (twiceTimed_wp F hFt V R io gives hrdy hfit rfl hE hK rfl hto) h
  exact hv

/-- **No run of `twiceTimed` gives an error**: no data race, no deadlock, no failed assertion, no
overflow. -/
theorem twiceTimed_safe {e : Error} (he : e ≠ .stackOverflow) :
    (Sched.run env dispatch fuel o (twiceTimed io to) (Mem.ofGlobals σ₀ gs)).run ≠
      some (.error e) :=
  letI : StructSite := ⟨gs.length, timedEnv F hFt io⟩
  (P io).run_safe env (Proto.of_available henv) dispatch G0 rfl
    (dispatch_wp F io gives.left) (fun _ _ _ _ hq => hq.2) (by rw [Mem.ofGlobals_threads]; rfl)
    (twiceTimed_wp F hFt V R io gives hrdy hfit rfl hE hK rfl hto) he

end Results

end EventReuse.Client
