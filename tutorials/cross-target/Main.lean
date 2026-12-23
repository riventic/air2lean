import Proofs.Threadsync.ThreadMutex
import Proofs.Threadsync.MutexCases

/-!
Cross-target verification: `Thread.Mutex.lock` of Zig 0.15.2 is a different function on Linux
(`FutexImpl`) and on macOS (`os_unfair_lock`). Each translation meets the mutex contract
`MutexImpl` (rules `lock_wp` and `unlock_wp`): the Linux one as `Threadsync.threadMutex`, the
macOS golden case as `Threadsync.CaseContracts.V0_15_2.H_64617277696e.mutex`. The contract's only
target-specific input is the contended value `M.c` (3 on Linux, 1 on macOS). A client theorem
proved once over the contract, for every implementation `M`, holds for both targets: each is
one instance.

From the repository root:
  lake build Proofs.Threadsync.ThreadMutex Proofs.Threadsync.MutexCases
  lake env lean tutorials/cross-target/Main.lean

See tutorials/cross-target/README.md for the two targets, the exercise and the negative control.
-/

namespace CrossTarget

open Zig Zig.Conc Zig.Conc.Proto

variable {Tgt γ : Type} {L : FLock γ} {K : FPrim γ}
  {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop}

/-- After `lock` of any mutex `M` (`MutexImpl`), the locking thread is the running one. The
hypothesis `hc` names the implementation's contended value `M.c`, so the proof holds for every
target's implementation. The protocol counts no turns (`hcost`): a futex wait has no turn charge.
`ok` marks the threads that may run the lock's code (`FLock.Fits`), `hpl` gives the thread's part
the plain mode that a blocking lock needs (the contract's caller resource: no stack token, and an
unmetered fragment that pays a retry loop's ticks), and `io`
is the `Io` argument of the contract's `lock`, which `Thread.Mutex.lock` ignores. `hgv` says that
the protocol's memory holds what the implementation reads with that `Io` (its vtable, say); both
targets' `Thread.Mutex` asks for nothing. -/
theorem lock_keeps_current (M : MutexImpl Tgt) {P : Proto Tgt γ} (hP : L.Fits K P U ok)
    (hc : L.c = M.c) {p : Ptr} (hp : p = L.ptr) (t : ThreadId) (g : γ) (hg : L.ph g = .out)
    (hok : ok g) (hen : K.enter (K.pl.ph g)) (hpl : (L.part g).Plain) (io : Io)
    (hgv : P.Gives (M.env io)) (G : ThreadId → γ) (m : Mem) (d : Nat) (hi : P.inv (upd G t g) m)
    (hcost : P.cost = none) :
    P.WP t (M.lock p io) (fun _ _ m' _ => m'.current = t) G m d :=
  WP.mono (fun _ _ _ _ h => h.2.1) (M.lock_wp hP hcost hp hc t g hg hok hen hpl io hgv G m d hi)

/-- The Linux instance: the public x86_64-linux translation's `Thread_Mutex_lock`
(`FutexImpl`, contended value `Threadsync.mutexC = 3`). -/
theorem lock_keeps_current_linux {P : Proto Threadsync.Tgt γ} (hP : L.Fits K P U ok)
    (hc : L.c = Threadsync.mutexC) {p : Ptr} (hp : p = L.ptr) (t : ThreadId) (g : γ)
    (hg : L.ph g = .out) (hok : ok g) (hen : K.enter (K.pl.ph g))
    (hpl : (L.part g).Plain) (io : Io) (G : ThreadId → γ) (m : Mem) (d : Nat)
    (hi : P.inv (upd G t g) m) (hcost : P.cost = none) :
    P.WP t (Threadsync.Thread_Mutex_lock p) (fun _ _ m' _ => m'.current = t) G m d :=
  lock_keeps_current Threadsync.threadMutex hP hc hp t g hg hok hen hpl io
    (EnvFree.gives (h := .emp) io) G m d hi hcost

open Threadsync.Gen.V0_15_2.H_64617277696e Threadsync.CaseContracts.V0_15_2.H_64617277696e in
/-- The macOS instance: the 0.15.2 aarch64-macos golden case's `Thread_Mutex_lock`
(`os_unfair_lock`, contended value `mutex.c = 1`). -/
theorem lock_keeps_current_macos {P : Proto Threadsync.Gen.V0_15_2.H_64617277696e.Tgt γ}
    (hP : L.Fits K P U ok) (hc : L.c = mutex.c) {p : Ptr} (hp : p = L.ptr) (t : ThreadId) (g : γ) (hg : L.ph g = .out) (hok : ok g)
    (hen : K.enter (K.pl.ph g)) (hpl : (L.part g).Plain) (io : Io)
    (G : ThreadId → γ) (m : Mem) (d : Nat) (hi : P.inv (upd G t g) m) (hcost : P.cost = none) :
    P.WP t (Thread_Mutex_lock p) (fun _ _ m' _ => m'.current = t) G m d :=
  lock_keeps_current mutex hP hc hp t g hg hok hen hpl io (EnvFree.gives (h := .emp) io) G m d hi
    hcost

end CrossTarget
