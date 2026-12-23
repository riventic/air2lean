import Proofs.Threadsync.MutexCases

/-! Negative control for the macOS translation: Lean must reject this file. It uses the Linux
contended value (3) with the 0.15.2 aarch64-macos golden case, whose `mutex.c` is 1. -/
-- expect-error: Application type mismatch

namespace CrossTarget

open Zig Zig.Conc Zig.Conc.Proto
open Threadsync.Gen.V0_15_2.H_64617277696e Threadsync.CaseContracts.V0_15_2.H_64617277696e

variable {γ : Type} {L : FLock γ} {K : FPrim γ}
  {P : Proto Threadsync.Gen.V0_15_2.H_64617277696e.Tgt γ}
  {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop}

theorem lock_keeps_current_linux_constant (hP : L.Fits K P U ok) (hc : L.c = 3) {p : Ptr}
    (hp : p = L.ptr) (t : ThreadId) (g : γ) (hg : L.ph g = .out) (hok : ok g)
    (hen : K.enter (K.pl.ph g)) (hpl : (L.part g).Plain) (io : Io)
    (G : ThreadId → γ) (m : Mem) (d : Nat) (hi : P.inv (upd G t g) m) (hcost : P.cost = none) :
    P.WP t (Thread_Mutex_lock p) (fun _ _ m' _ => m'.current = t) G m d :=
  WP.mono (fun _ _ _ _ h => h.2.1) (mutex.lock_wp hP hcost hp hc t g hg hok hen hpl io
    (EnvFree.gives (h := .emp) io) G m d hi)

end CrossTarget
