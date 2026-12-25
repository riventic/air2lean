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

The proof is `TwiceCode`'s (`Proofs/Shared/EventRounds`), with the wait `waitRetry`. The tasks and
the start value are `Client.lean`'s.
-/

namespace EventReuse.Client

open Zig Zig.Conc Zig.FAssn Zig.EventRounds Zig.EventRounds.TwiceCode EventReuse.Spec
open Zig.Handoff (timed)

variable [Ext] (F : IoFutexImpl Tgt) (hFt : F.TimedWord Io_Timeout TEnds)
  (V : Io_Clock → Int → Prop) (R : FAssn) (io : EventReuse.Io)

/-- The wait with a timeout is its contract's operation. -/
theorem timed_eq : Io_Event_waitTimeout = (ioEventTimed F hFt V R).waitTimeout := rfl

/-- `twiceTimed`'s generated code (`TwiceCode`) for the timeout `to`: `twice` with the wait with that
timeout first in each round. -/
def timedCode (to : Io_Timeout) : TwiceCode Tgt EventReuse.Io := { twiceCode F with
  env := timedEnv F hFt
  env_M := fun _ _ h => h.left
  env_Ev := fun _ _ h => h.left
  wait := waitRetry (ioEvent F) fun p io => Io_Event_waitTimeout p io to
  next := fun p io => nextTimed p io to
  next_eq := ⟨nextTimedLocals, nextTimedExit, inferInstance, .ret, _, fun _ _ => by
    simp only [nextTimed, nextOf, waitRetry, bind_assoc, pure_bind, Norm.ite_bind]
    rfl, fun _ => rfl⟩
  main := fun io => twiceTimed io to
  main_eq := ⟨twiceTimedLocals, twiceTimedExit, .ret, .br19,
    fun p io x t e => match e with
      | .br19 u => tailOf (fun p io => nextTimed p io to) .ret p io x t u
      | e => pure e,
    fun e => match e with
      | .ret v => pure v
      | _ => throw .panic,
    fun p => { (default : twiceTimedLocals) with b := p }, twiceTimedLocals.b,
    fun _ => by simp only [twiceTimed, mainOf, tailOf, pure_bind]; rfl,
    fun _ _ _ _ _ => rfl, fun _ => rfl, fun _ => rfl⟩ }

/-- The site of a run from the globals `gs`: the program has no `threadlocal` global. -/
abbrev timedSite (gs : List (Array Byte × Nat × BlockKind)) : TlsSite :=
  { b := gs.length, env := timedEnv F hFt io, tls := Mem.mainIds [] }

/-- `F` is ready for a wait of `main` that a request can end, with the clock's state and the plain mode
as `main`'s part, at every state of the protocol (`IoFutexImpl.Ready`). -/
def ReadyMain [TlsSite] : Prop :=
  ∀ r, timed (clock V R io) r → F.ReadyAt L ((twiceCode F).P io) 0 r

variable {F hFt V R io} in
/-- The wait of a round, for an implementation that is ready. -/
theorem wait_ok {gs : List (Array Byte × Nat × BlockKind)}
    (hrdy : letI := timedSite F hFt io gs; ReadyMain F V R io) {to : Io_Timeout} (hto : TOk V to) :
    letI := timedSite F hFt io gs
    (timedCode F hFt to).WaitOk io (timedCode F hFt to).wait (clock V R io) :=
  letI := timedSite F hFt io gs
  (timedCode F hFt to).waitRetry_ok io gives (ioEventTimed F hFt V R) gives hto
    fun G m r h => hrdy r h G m

/-! ## The results, for every `Io` and every clock -/

section Results

variable {F hFt V R} (env : Env) (henv : env.spawn = .available) {σ₀ : Placement} {fuel : Nat}
  {o : Nat → Nat} {gs : List (Array Byte × Nat × BlockKind)} (hfit : Mem.GlobalsFit gs)
  {io} (hE : (Mem.ofGlobals σ₀ gs).Knows (timedEnv F hFt io))
  (hK : (Mem.ofGlobals σ₀ gs).Has (clock V R io))
  (hrdy : letI := timedSite F hFt io gs; ReadyMain F V R io) {to : Io_Timeout} (hto : TOk V to)

include henv hfit hE hK hrdy hto

/-- **`twiceTimed` gives 36 under every schedule**, whether or not its waits time out or are
canceled. -/
theorem twiceTimed_spec {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env dispatch fuel o (twiceTimed io to) (Mem.ofGlobals σ₀ gs)).run =
      some (.ok (v, m))) : v = .ok 36 :=
  (timedCode F hFt to).run_spec io hfit hE hK (wait_ok hrdy hto) env henv h

/-- **No run of `twiceTimed` gives an error**: no data race, no deadlock, no failed assertion, no
overflow. -/
theorem twiceTimed_safe {e : Error} (he : e ≠ .stackOverflow) :
    (Sched.run env dispatch fuel o (twiceTimed io to) (Mem.ofGlobals σ₀ gs)).run ≠
      some (.error e) :=
  (timedCode F hFt to).run_safe io hfit hE hK (wait_ok hrdy hto) env henv he

end Results

end EventReuse.Client
