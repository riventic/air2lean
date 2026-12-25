import Proofs.Threadsync.ThreadMutex
import Proofs.Threadsync.MutexCases

/-! Exercise solution: `unlock` by the holder also leaves the unlocking thread running, for every
mutex implementation, so for both targets' `Thread.Mutex`. -/

namespace CrossTarget

open Zig Zig.Conc Zig.Conc.Proto

variable {Tgt γ : Type} {L : FLock γ} {K : FPrim γ}
  {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop}

theorem unlock_keeps_current (M : MutexImpl Tgt) {P : Proto Tgt γ} (hP : L.Fits K P U ok)
    (hc : L.c = M.c) {p : Ptr} (hp : p = L.ptr) (t : ThreadId) (g : γ) (hg : L.ph g = .holds)
    (hok : ok g) (hu : M.unlock_pre t (L.part g)) (io : Io) (hgv : P.Gives (M.env io))
    (G : ThreadId → γ) (m : Mem) (d : Nat)
    (hi : P.inv (upd G t g) m) (hcur : m.current = t) (hcost : P.cost = none) :
    P.WP t (M.unlock p io) (fun _ _ m' _ => m'.current = t) G m d :=
  WP.mono (fun _ _ _ _ h => h.2.1) (M.unlock_wp hP hcost hp hc t g hg hok hu io hgv G m d hi hcur)

/-- Linux: the public translation's `Thread_Mutex_unlock`. -/
theorem unlock_keeps_current_linux {P : Proto Threadsync.Tgt γ} (hP : L.Fits K P U ok)
    (hc : L.c = Threadsync.mutexC) {p : Ptr} (hp : p = L.ptr) (t : ThreadId) (g : γ)
    (hg : L.ph g = .holds) (hok : ok g) (io : Io) (G : ThreadId → γ) (m : Mem) (d : Nat)
    (hi : P.inv (upd G t g) m) (hcur : m.current = t) (hcost : P.cost = none) :
    P.WP t (Threadsync.Thread_Mutex_unlock p) (fun _ _ m' _ => m'.current = t) G m d :=
  unlock_keeps_current Threadsync.threadMutex hP hc hp t g hg hok trivial io
    Gives.emp G m d hi hcur hcost

open Threadsync.Gen.V0_15_2.H_64617277696e Threadsync.CaseContracts.V0_15_2.H_64617277696e in
/-- macOS: the 0.15.2 aarch64-macos golden case's `Thread_Mutex_unlock`. -/
theorem unlock_keeps_current_macos {P : Proto Threadsync.Gen.V0_15_2.H_64617277696e.Tgt γ}
    (hP : L.Fits K P U ok) (hc : L.c = mutex.c) {p : Ptr} (hp : p = L.ptr) (t : ThreadId) (g : γ)
    (hg : L.ph g = .holds) (hok : ok g) (io : Io) (G : ThreadId → γ) (m : Mem) (d : Nat)
    (hi : P.inv (upd G t g) m) (hcur : m.current = t) (hcost : P.cost = none) :
    P.WP t (Thread_Mutex_unlock p) (fun _ _ m' _ => m'.current = t) G m d :=
  unlock_keeps_current mutex hP hc hp t g hg hok trivial io Gives.emp G m d hi hcur hcost

end CrossTarget
