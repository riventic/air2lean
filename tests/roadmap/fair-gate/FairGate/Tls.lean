import FairGate.Unroll
import Proofs.Sync.Mutex

/-!
# The mutex counter ends in a program with `threadlocal` globals

`IoMutexCounterCode.run_returns` holds for every list of `threadlocal` globals: the spawned thread
makes its instances and frees them without a stop, so they cost no turn
(`FLock.Fits.wp_withTls_turns`). The program of `examples/sync` has none. Here its code runs in a
program that has the globals `gs`, those of `tls` among them, as the translator's dispatcher runs a
thread there (`ConcM.tlsThread`), and ends under every weakly fair schedule (SCH-01). `tls_one` is a
program as the translator writes it: the key of a `threadlocal` global is its index in `gs`.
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

/-- **The counter ends, whatever the globals**: under every weakly fair schedule every large fuel gives
4 or a stack overflow (premise STK-01). -/
theorem tls_returns {gs : List (Array Byte × Nat × BlockKind)} (hfit : Mem.GlobalsFit gs)
    (h : ∀ x ∈ tls, 0 < x.2.2 ∧ 0 < x.2.1.size) {σ : Placement} (io : Io) :
    ∀ o, WeakFair env (tlsDispatch tls) (mutexCounter io) (Mem.ofGlobalsTls σ gs tls) o →
      ∃ bound, ∀ fuel, bound ≤ fuel →
        ∃ r, (run env (tlsDispatch tls) fuel o (mutexCounter io) (Mem.ofGlobalsTls σ gs tls)).run =
            some r ∧ ((∃ m, r = .ok (.ok 4, m)) ∨ r = .error .stackOverflow) :=
  (tlsCode tls h).run_returns env rfl hfit io .emp ioMutex_turns

/-- The globals of a program with `var g: u64 = 0; threadlocal var seed: u32 = 7;`. -/
def oneGlobals : List (Array Byte × Nat × BlockKind) :=
  [(Enc.encode (0 : BitVec 64), 8, .global), (Enc.encode (7 : BitVec 32), 4, .global)]

/-- Its `threadlocal` global: the second of `oneGlobals`. -/
def oneTls : List (BlockId × Array Byte × Nat) := [(1, Enc.encode (7 : BitVec 32), 4)]

/-- The counter ends in that program, from the memory of the translator's `mem0`. -/
theorem tls_one {σ : Placement} (io : Io) :
    ∀ o, WeakFair env (tlsDispatch oneTls) (mutexCounter io) ((Mem.ofGlobals σ oneGlobals).mainTls #[1]) o →
      ∃ bound, ∀ fuel, bound ≤ fuel →
        ∃ r, (run env (tlsDispatch oneTls) fuel o (mutexCounter io)
            ((Mem.ofGlobals σ oneGlobals).mainTls #[1])).run = some r ∧
          ((∃ m, r = .ok (.ok 4, m)) ∨ r = .error .stackOverflow) :=
  tls_returns oneTls (gs := oneGlobals)
    (by simp [Mem.GlobalsFit, oneGlobals, LawfulEnc.size_encode_u32, LawfulEnc.size_encode, Enc.size,
      intSize, intAlign, alignUp])
    (by simp [oneTls, LawfulEnc.size_encode_u32]) io

end Zig.FairGate
