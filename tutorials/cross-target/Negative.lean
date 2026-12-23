import Proofs.Threadsync.ThreadMutex

/-! Negative control: Lean must reject this file. It uses the macOS contended value (1) with the
Linux translation, whose `Threadsync.mutexC` is 3: a lock proof does not transfer between targets
by changing the constant. -/
-- expect-error: Application type mismatch

namespace CrossTarget

open Zig Zig.Conc Zig.Conc.Proto

variable {γ : Type} {L : FLock γ} {K : FPrim γ} {P : Proto Threadsync.Tgt γ}
  {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop}

theorem lock_keeps_current_macos_constant (hP : L.Fits K P U ok) (hc : L.c = 1) {p : Ptr}
    (hp : p = L.ptr) (t : ThreadId) (g : γ) (hg : L.ph g = .out) (hok : ok g)
    (hen : K.enter (K.pl.ph g)) (hpl : (L.part g).Plain) (io : Io)
    (G : ThreadId → γ) (m : Mem) (d : Nat) (hi : P.inv (upd G t g) m) (hcost : P.cost = none) :
    P.WP t (Threadsync.Thread_Mutex_lock p) (fun _ _ m' _ => m'.current = t) G m d :=
  WP.mono (fun _ _ _ _ h => h.2.1)
    (Threadsync.threadMutex.lock_wp hP hcost hp hc t g hg hok hen hpl io
      (EnvFree.gives (h := .emp) io) G m d hi)

end CrossTarget
