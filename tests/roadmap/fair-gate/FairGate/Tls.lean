import FairGate.Unroll
import Proofs.Sync.Mutex

/-!
# The mutex counter ends in a program with `threadlocal` globals

`IoMutexCounterCode.run_returns` holds for every list of `threadlocal` globals: the spawned thread
makes its instances and frees them without a stop, so they cost no turn
(`FLock.Fits.wp_withTls_turns`). The program of `examples/sync` has none. Here its code runs in a
program that has the globals `tls`, as the translator's dispatcher runs a thread there
(`ConcM.tlsThread`), and ends under every weakly fair schedule (SCH-01).
-/

namespace Zig.FairGate
open Zig Zig.Conc Zig.Sched Sync

variable (tls : List (BlockId × Array Byte × Nat))

/-- The dispatcher of `mutexCounter`'s program with the `threadlocal` globals `tls`. -/
def tlsDispatch : Tgt → ConcM Tgt Unit
  | .work p => ConcM.withTls tls ((fun _ => ()) <$> work p)
  | tgt => dispatch tgt

/-- `mutexCounter`'s code in that program. -/
def tlsCode (h : ∀ x ∈ tls, 0 < x.2.2 ∧ 0 < x.2.1.size) : MutexCounter.IoMutexCounterCode Tgt :=
  { Sync.MutexCounter.code with
    tls := tls
    tls_ok := h
    dispatch := tlsDispatch tls
    dispatch_eq := fun tgt p hp => by cases tgt <;> cases hp; rfl }

/-- **The counter ends, whatever the `threadlocal` globals**: under every weakly fair schedule every
large fuel gives 4 or a stack overflow (premise STK-01). -/
theorem tls_returns (h : ∀ x ∈ tls, 0 < x.2.2 ∧ 0 < x.2.1.size) {σ : Placement} (io : Io) :
    ∀ o, WeakFair env (tlsDispatch tls) (mutexCounter io) (Mem.ofGlobalsTls σ [] tls) o →
      ∃ bound, ∀ fuel, bound ≤ fuel →
        ∃ r, (run env (tlsDispatch tls) fuel o (mutexCounter io) (Mem.ofGlobalsTls σ [] tls)).run =
            some r ∧ ((∃ m, r = .ok (.ok 4, m)) ∨ r = .error .stackOverflow) :=
  (tlsCode tls h).run_returns env rfl (gs := []) (by decide) io .emp ioMutex_turns

end Zig.FairGate
