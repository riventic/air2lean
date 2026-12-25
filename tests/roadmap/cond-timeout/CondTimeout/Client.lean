import CondTimeout.Spec
import Proofs.Shared.Handoff.ThreadCode

/-!
# A client of std's `Io.Condition.waitTimeout`, for every `std.Io` and every timeout

`handoff` of `cond_timeout.zig`: `main` spawns a producer and receives its value. `receive` waits with
std's `waitTimeout` and returns `error.Timeout` or `error.Canceled` when that wait did; `main` then
receives again without a timeout. `receive_wp`: what `receive` returns, and that `error.Timeout` comes
only when the clock was at or past the deadline (`TExpired`). `handoff_spec`: the result is 7 under
every schedule. `handoff_safe`: no schedule gives an error (no race, no deadlock, no illegal call, no
panic, no overflow in std's clock arithmetic).

They hold for **every implementation `F` of the futex contract** with the wait with a timeout
next to a lock (`IoFutexImpl.TimedWord`, at the deadlines of `WaitOk`) that is ready for `main`'s
waits (`ReadyMain`), **every clock** with a range `V` and a state `R` of its own, every `Io` whose
vtable meets both, and every timeout with `TOk V`. The clock's state is a resource of the program's
globals (`Mem.Has`); `main` owns it from its start to its end, also while it is registered at the
condition, so only `main` can wait with a timeout. Which implementations are ready today: `docs/interfaces.md`.

The proof uses the contracts of the sync objects only (`Spec.lean`). The protocol and its steps are the
hand-off's (`Proofs/Shared/Handoff/`): `main` stays at `run` from its spawn to its last unlock,
through a wait that timed out and the second registration.
-/

namespace CondTimeout.Client

open Zig Zig.Conc Zig.Conc.Proto Zig.FAssn Zig.Handoff CondTimeout CondTimeout.Spec

variable [Ext] (F : IoFutexImpl Tgt) (hFc : F.CancelWord) {OkW : Io_Timeout → Prop}
  {V : IoClocks Io_Clock} {R : FAssn}
  (hFt : ∀ v, F.TimedWord Io_Timeout (fun to => to ≠ .none) OkW (clock V R v))
  (hokW : WaitOk V OkW) (io : CondTimeout.Io) (b : BlockId)

/-- The translation's `bool`, of `ready`. -/
abbrev eb : BoolEnc := ⟨inferInstance, rfl⟩

/-- The `Box`'s layout (that of the `std.Thread` hand-off, with `Io.Mutex`'s contended value 2). -/
abbrev lo : Layout := threadLo b (timedEnv F hFt io) 2 (.inr (.inl rfl)) eb

open Classical in
/-- The producer's argument, for a target that captured `main`'s `io`. -/
noncomputable def prodOf : Tgt → Option Ptr
  | .producer (p, v, _) => if v = io then some p else none

/-- The client's protocol. -/
noncomputable abbrev P : Proto Tgt Gh := proto (lo F hFt io b) (prodOf io)

theorem gives_env : (P F hFt io b).Gives (F.Env slots io) := (gives (Lo := lo F hFt io b)).left

theorem gives_timed : (P F hFt io b).Gives (timedEnv F hFt io) := gives (Lo := lo F hFt io b)

/-- `F` is ready for a wait of `main` that a request can end, with the clock's state and the plain mode
as `main`'s part, at every state of the protocol (`IoFutexImpl.Ready`). -/
def ReadyMain : Prop :=
  ∀ r, timed (clock V R io) r → F.ReadyAt (L (lo F hFt io b)) (P F hFt io b) 0 r

/-- The sync functions that the client calls are their contracts' operations. -/
theorem ops_eq :
    Io_Mutex_lockUncancelable = (ioMutex F).lock ∧ Io_Mutex_unlock = (ioMutex F).unlock ∧
    Io_Condition_waitTimeout = (ioCond F hFc hFt hokW).waitTimeout ∧
    Io_Condition_waitUncancelable = (ioCondU F).wait ∧
    Io_Condition_signal = (ioCondU F).signal ∧ Io_Condition_broadcast = (ioCondU F).broadcast ∧
    Io_Event_set = (ioEvent F).set ∧ Io_Event_waitUncancelable = (ioEvent F).wait :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## The producer -/

include hFc hokW in
/-- **The producer**: from its start at `lk` to its end. -/
theorem producer_wp (all : Bool) (G : ThreadId → Gh) (m : Mem) (d : Nat) {rp : Res} (hp : rp.Plain)
    (hi : (P F hFt io b).inv (upd G 1 (gO rp { ph := .lk })) m) (_ : m.current = 1) :
    (P F hFt io b).WP 1 (producer (lo F hFt io b).st.ptr io all) (fun _ G' m' _ => m'.current = 1 ∧
      (P F hFt io b).inv (upd G' 1 (⟨.gone, rp, rnil⟩, { ph := .fin })) m') G m d := by
  unfold producer
  simp only [ops_eq F hFc hFt hokW]
  fsym [WP.liftMem_pure (projI (Lo := lo F hFt io b) (prodOf := prodOf io) _ _) rfl,
    wp_lockP (Lo := lo F hFt io b) (prodOf := prodOf io) (ioMutex F) rfl rfl io (gives_env F hFt io b) hp,
    wp_unlockP (Lo := lo F hFt io b) (prodOf := prodOf io) (ioMutex F) rfl rfl io (gives_env F hFt io b) hp,
    wp_signal (Lo := lo F hFt io b) (prodOf := prodOf io) (ioCondU F) rfl io (gives_env F hFt io b) hp,
    wp_broadcast (Lo := lo F hFt io b) (prodOf := prodOf io) (ioCondU F) rfl io (gives_env F hFt io b) hp,
    wp_set (Lo := lo F hFt io b) (prodOf := prodOf io) (ioEvent F) rfl io (gives_env F hFt io b) hp,
    (fitsL (Lo := lo F hFt io b) (prodOf := prodOf io)).wp_hold (g' := fun r => gH rp r { ph := .v7 }),
    (fitsL (Lo := lo F hFt io b) (prodOf := prodOf io)).wp_hold (g' := fun r => gH rp r { ph := .rdy }),
    U_storeHeld (Lo := lo F hFt io b), vOf, Ph.hasV, Ph.hasR]

include hFc hokW in
/-- **The spawn targets**: a target the protocol admits is the producer's on the `Box`. -/
theorem dispatch_wp (tgt : Tgt) (g : Gh) (hg : (P F hFt io b).init tgt g) (u : ThreadId)
    (G : ThreadId → Gh) (m : Mem) (d : Nat) (hu : 0 < u) (hgu : G u = g)
    (hi : (P F hFt io b).inv G m) :
    (P F hFt io b).WP u (dispatch tgt) ((P F hFt io b).QKid u) G { m with current := u } d := by
  obtain ⟨hp, rp, hpP, rfl⟩ := hg
  have hu1 : u = 1 := by
    obtain ⟨rX, -, hU⟩ := id hi
    exact hU.shape.one (u := u) (by show (G u).2.ph.isProd = true; rw [hgu]; rfl)
  subst hu1
  obtain ⟨p, v, all⟩ := tgt
  obtain ⟨rfl, rfl⟩ : v = io ∧ p = (lo F hFt io b).st.ptr := by
    simp only [prodOf] at hp; split at hp <;> simp_all
  show (P F hFt v b).WP 1 ((fun _ => ()) <$> producer (lo F hFt v b).st.ptr v all) _ _ _ _
  refine WP.map (WP.mono ?_ (producer_wp F hFc hFt hokW v b all G _ d (Res.plain_of hpP)
    (by rw [show gO rp { ph := .lk } = G 1 from hgu.symm, upd_same]
        exact fitsL.inv_cur 1 hi (by rw [hgu]; nofun)) rfl))
  rintro _ G' m' _ ⟨-, hi'⟩
  exact qkid hi'

/-! ## The receivers -/

/-- Both receivers' loop invariant: `main` holds the mutex at `run`, and the clock's state. -/
def loopInv {σ : Type} (_ : σ) (G : ThreadId → Gh) (m : Mem) (_ : Nat) : Prop :=
  m.current = 0 ∧ ∃ rM rL, timed (clock V R io) rM ∧
    (P F hFt io b).inv (upd G 0 (gH rM rL { ph := .run })) m

/-- `main` holds the mutex and read `ready = true`. -/
def Ready (G : ThreadId → Gh) (m : Mem) : Prop :=
  m.current = 0 ∧ ∃ rM rL, timed (clock V R io) rM ∧
    (P F hFt io b).inv (upd G 0 (gH rM rL { ph := .run })) m ∧ (G 1).2.ph.hasR = true

/-- `main` is out of the mutex, at `run`. -/
def Out (G : ThreadId → Gh) (m : Mem) : Prop :=
  m.current = 0 ∧ ∃ rM, timed (clock V R io) rM ∧
    (P F hFt io b).inv (upd G 0 (gO rM { ph := .run })) m

/-- `receive`'s loop ends with `ready`, or with the wait's error and out of the mutex. -/
def loopPost (to : Io_Timeout) (r : receiveExit × receiveLocals) (G : ThreadId → Gh) (m : Mem)
    (_ : Nat) : Prop :=
  r.1 = .br5 ∧ Ready F hFt io b G m ∨ r.1 = .ret (.error "Canceled") ∧ Out F hFt io b G m ∨
    r.1 = .ret (.error "Timeout") ∧ TExpired V to ∧ Out F hFt io b G m

/-- `receiveUncancelable`'s loop ends with `ready`. -/
def loopPostU (r : receiveUncancelableExit × receiveUncancelableLocals)
    (G : ThreadId → Gh) (m : Mem) (_ : Nat) : Prop :=
  r.1 = .br4 ∧ Ready F hFt io b G m

include hFc hokW in
theorem receive_body {to : Io_Timeout} (hto : TOk V to) (hrdy : ReadyMain F hFt io b)
    (s : receiveLocals) (G : ThreadId → Gh) (m : Mem) (d : Nat) (h : loopInv F hFt io b s G m d) :
    (P F hFt io b).WP 0 ((receive.loop6 (lo F hFt io b).st.ptr io to).run s) (fun r G' m' d' =>
      if receive.again6 r.1 then loopInv F hFt io b r.2 G' m' d' ∧
        (d' < d ∨ d' = d ∧ (fun _ => 0) r.2 < (fun (_ : receiveLocals) => 0) s)
      else loopPost F hFt io b to r G' m' d') G m d := by
  obtain ⟨hc, rM, rL, hK, hi⟩ := h
  unfold receive.loop6
  simp only [ops_eq F hFc hFt hokW]
  fsym [WP.liftMem_pure (projI (Lo := lo F hFt io b) (prodOf := prodOf io) _ _) rfl,
    (fitsL (Lo := lo F hFt io b) (prodOf := prodOf io)).wp_tick_plain,
    wp_holdRun (Lo := lo F hFt io b) (prodOf := prodOf io),
    wp_cwaitTimeout (Lo := lo F hFt io b) (prodOf := prodOf io) (ioCond F hFc hFt hokW) rfl rfl rfl io
      (gives_timed F hFt io b) hto (hrdy := fun G₁ m₁ r h => hrdy r h G₁ m₁),
    wp_unlockRun (Lo := lo F hFt io b) (prodOf := prodOf io) (ioMutex F) rfl rfl io
      (gives_env F hFt io b),
    timed_plain, receive.again6, loopInv, loopPost, Ready, Out]

include hFc hokW in
theorem receiveU_body (s : receiveUncancelableLocals)
    (G : ThreadId → Gh) (m : Mem) (d : Nat) (h : loopInv F hFt io b s G m d) :
    (P F hFt io b).WP 0 ((receiveUncancelable.loop5 (lo F hFt io b).st.ptr io).run s)
      (fun r G' m' d' =>
      if receiveUncancelable.again5 r.1 then loopInv F hFt io b r.2 G' m' d' ∧
        (d' < d ∨ d' = d ∧ (fun _ => 0) r.2 < (fun (_ : receiveUncancelableLocals) => 0) s)
      else loopPostU F hFt io b r G' m' d') G m d := by
  obtain ⟨hc, rM, rL, hK, hi⟩ := h
  unfold receiveUncancelable.loop5
  simp only [ops_eq F hFc hFt hokW]
  fsym [WP.liftMem_pure (projI (Lo := lo F hFt io b) (prodOf := prodOf io) _ _) rfl,
    (fitsL (Lo := lo F hFt io b) (prodOf := prodOf io)).wp_tick_plain,
    wp_holdRun (Lo := lo F hFt io b) (prodOf := prodOf io),
    wp_cwait (Lo := lo F hFt io b) (prodOf := prodOf io) (ioCondU F) rfl rfl rfl io
      (gives_env F hFt io b) (timed_plain hK),
    timed_plain, receiveUncancelable.again5, loopInv, loopPostU, Ready]

include hFc hokW in
/-- **`receive`** with the timeout `to`: the producer's 7, `error.Canceled`, or `error.Timeout` when the
clock was at or past the deadline. `main` is out of the mutex and of the condition, so it can wait
again. -/
theorem receive_wp {p : Ptr} (hp : p = (lo F hFt io b).st.ptr) {to : Io_Timeout} (hto : TOk V to)
    (hrdy : ReadyMain F hFt io b) {rM : Res} (hK : timed (clock V R io) rM)
    {G : ThreadId → Gh} {m : Mem} {d : Nat}
    (hi : (P F hFt io b).inv (upd G 0 (gO rM { ph := .run })) m) :
    (P F hFt io b).WP 0 (receive p io to) (fun r G' m' _ =>
      (r = .ok 7 ∨ r = .error "Canceled" ∨ r = .error "Timeout" ∧ TExpired V to) ∧
       Out F hFt io b G' m') G m d := by
  subst hp
  unfold receive
  simp only [ops_eq F hFc hFt hokW]
  fsym [WP.liftMem_pure (projI (Lo := lo F hFt io b) (prodOf := prodOf io) _ _) rfl,
    wp_lockM (Lo := lo F hFt io b) (prodOf := prodOf io) (ioMutex F) rfl rfl io
      (gives_env F hFt io b) (timed_plain hK),
    WP.loop _ _ (loopInv F hFt io b) (fun _ => 0) (loopPost F hFt io b to)
      (receive_body F hFc hFt hokW io b hto hrdy),
    wp_holdRun (Lo := lo F hFt io b) (prodOf := prodOf io), vOf_ready,
    wp_unlockRun (Lo := lo F hFt io b) (prodOf := prodOf io) (ioMutex F) rfl rfl io
      (gives_env F hFt io b), timed_plain,
    loopInv, loopPost, Ready, Out]

include hFc hokW in
/-- **`receiveUncancelable`**: the producer's 7. -/
theorem receiveU_wp {p : Ptr} (hp : p = (lo F hFt io b).st.ptr)
    {rM : Res} (hK : timed (clock V R io) rM) {G : ThreadId → Gh} {m : Mem} {d : Nat}
    (hi : (P F hFt io b).inv (upd G 0 (gO rM { ph := .run })) m) :
    (P F hFt io b).WP 0 (receiveUncancelable p io) (fun r G' m' _ =>
      r = 7 ∧ Out F hFt io b G' m') G m d := by
  subst hp
  unfold receiveUncancelable
  simp only [ops_eq F hFc hFt hokW]
  fsym [WP.liftMem_pure (projI (Lo := lo F hFt io b) (prodOf := prodOf io) _ _) rfl,
    wp_lockM (Lo := lo F hFt io b) (prodOf := prodOf io) (ioMutex F) rfl rfl io
      (gives_env F hFt io b) (timed_plain hK),
    WP.loop _ _ (loopInv F hFt io b) (fun _ => 0) (loopPostU F hFt io b)
      (receiveU_body F hFc hFt hokW io b),
    wp_holdRun (Lo := lo F hFt io b) (prodOf := prodOf io), vOf_ready,
    wp_unlockRun (Lo := lo F hFt io b) (prodOf := prodOf io) (ioMutex F) rfl rfl io
      (gives_env F hFt io b), timed_plain,
    loopInv, loopPostU, Ready, Out]

/-! ## `main` -/

/-- The `Box`'s start value, which `main` stores. -/
abbrev box : Box :=
  { m := { state := { raw := .unlocked } },
    c := { state := { raw := Packed.ofBits 0#32 }, epoch := { raw := 0#32 } },
    done := .unset, v := 0#32, ready := false }

omit [Ext] in
theorem box_bytes : Enc.encode box = ThreadHandoffCode.box0 eb := by decide +kernel

include hFc hokW in
/-- **`main`**, from the start memory of a translation with the globals `gs`, which hold the
vtable and the clock's state. -/
theorem main_wp {σ₀ : Placement} {gs : List (Array Byte × Nat × BlockKind)}
    (hfit : Mem.GlobalsFit gs) (hgs : gs.length = b)
    (hE : (Mem.ofGlobals σ₀ gs).Knows (timedEnv F hFt io))
    (hK : (Mem.ofGlobals σ₀ gs).Has (clock V R io)) {m₀ : Mem} (hm₀ : m₀ = Mem.ofGlobals σ₀ gs)
    (hrdy : ReadyMain F hFt io b) (all : Bool) {to : Io_Timeout} (hto : TOk V to) (d : Nat) :
    (P F hFt io b).WP 0 (handoff io all to) QM G0 { m₀ with current := 0 } d := by
  obtain ⟨rK, rG, hrK, hG, ho, hth, hat, hq, hb⟩ := FOwned.start_globals_own hfit hE hK hm₀
  have hpl : (clock V R io ⋆ plain) (upd (fun _ => rnil) 0 ⟨rK.heap, rK.know, rK.gh.add Ghost.plain⟩
      0) := by rw [upd_self]; exact sep_plain_intro hrK
  rw [hgs] at hb
  clear hm₀ hE hK
  have hzB : (Enc.encode box).size = 24 := by rw [box_bytes]; exact ThreadHandoffCode.box0_size eb
  obtain ⟨hs, hW, hC, hV', hV, hR⟩ := ThreadHandoffCode.bs0_facts eb
  have hsw : prodOf io (.producer ((lo F hFt io b).st.ptr, io, all)) =
      some (lo F hFt io b).st.ptr := by simp only [prodOf, ↓reduceIte]
  unfold handoff
  simp only [ops_eq F hFc hFt hokW]
  fsym [inv_of_box_part (Lo := lo F hFt io b) (prodOf := prodOf io) (Q := clock V R io ⋆ plain)
      hG (hs := hs)
      (hc := ⟨rfl, rfl, rfl, rfl⟩) (hW := hW) (hC := hC) (hV' := hV') (hV := hV) (hR := hR)
      (hIo := fun h => absurd h (by show ¬ (0 = 16); decide)),
    inv_spawn (Lo := lo F hFt io b) (prodOf := prodOf io),
    WP.liftMem_pure (projI (Lo := lo F hFt io b) (prodOf := prodOf io) _ _) rfl,
    receive_wp F hFc hFt hokW io b rfl hto hrdy, receiveU_wp F hFc hFt hokW io b rfl,
    wp_ewaitRun (Lo := lo F hFt io b) (prodOf := prodOf io) (ioEvent F) rfl io
      (gives_env F hFt io b), timed_plain, timed_start, plain_intro,
    wp_join (Lo := lo F hFt io b) (prodOf := prodOf io), StructLo.BlkOk.freeable,
    StructLo.BlkOk.of_blocks, joinedAll_of_threads, hsw, box_bytes, Out, hb]

/-! ## The results, for every `Io` -/

section Results

variable {F hFt} (env : Env) (henv : env.spawn = .available) {σ₀ : Placement} {fuel : Nat}
  {o : Nat → Nat} {gs : List (Array Byte × Nat × BlockKind)} (hfit : Mem.GlobalsFit gs)
  {io} (hE : (Mem.ofGlobals σ₀ gs).Knows (timedEnv F hFt io))
  (hK : (Mem.ofGlobals σ₀ gs).Has (clock V R io)) (hrdy : ReadyMain F hFt io gs.length)
  (all : Bool) {to : Io_Timeout} (hto : TOk V to)

include hFc hokW henv hfit hE hK hrdy hto

/-- **`handoff` gives 7 under every schedule**, whether or not `main`'s wait times out or is
canceled. -/
theorem handoff_spec {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env dispatch fuel o (handoff io all to) (Mem.ofGlobals σ₀ gs)).run =
      some (.ok (v, m))) : v = .ok 7 := by
  obtain ⟨_, _, hv, -⟩ := (P F hFt io gs.length).run_sound env (Proto.of_available henv)
    dispatch G0 (dispatch_wp F hFc hFt hokW io _) (fun _ _ _ _ _ hq => hq.2)
    (by rw [Mem.ofGlobals_threads]; rfl) (main_wp F hFc hFt hokW io _ hfit rfl hE hK rfl hrdy all hto) h
  exact hv

/-- **No run of `handoff` gives an error**: no data race, no deadlock, no illegal call, no
overflow. -/
theorem handoff_safe {e : Error} (he : e ≠ .stackOverflow) :
    (Sched.run env dispatch fuel o (handoff io all to) (Mem.ofGlobals σ₀ gs)).run ≠
      some (.error e) :=
  (P F hFt io gs.length).run_safe env (Proto.of_available henv) dispatch G0 rfl
    (dispatch_wp F hFc hFt hokW io _) (fun _ _ _ _ hq => hq.2) (by rw [Mem.ofGlobals_threads]; rfl)
    (main_wp F hFc hFt hokW io _ hfit rfl hE hK rfl hrdy all hto) he

end Results

end CondTimeout.Client
