import ZigLean.Sep.Sync.LockRules
import ZigLean.Sep.Sync.LockTurns

/-!
# The mutex contract, over full-state resources

What a client of a mutex may assume, for every implementation proved against it (CLAUDE.md "Build
generic, prove individual items against it"): `MutexImpl Tgt` is a mutex's code in a program's
generated code (its `lock` and `unlock`, translated from the std code of the Zig version and
target) with the two rules that a client uses:

- `lock_wp`: a thread out of the lock's code, at an entry place of the primitive next to the lock
  (`FPrim.enter`: where the client's code calls `lock`), that runs `lock` holds the lock
  afterwards, with a resource `rL` in its part (`FLock.Inv.res`: `rL` has the lock's resource `R`);
- `unlock_wp`: the holder that runs `unlock` is out of the lock's code afterwards; the resource is
  back in the protocol's rest. The holder is the running thread (`m.current = t`): an unlock
  from a thread that does not hold the mutex is illegal in Zig, and `Thread.Mutex`'s `unlock`
  checks it (`Thread.mutexOwnerCheck`, which reads the current thread). So the premise is the
  contract of every Zig mutex, not a restriction of this one.

Both hold for **every protocol that has the lock** (`FLock.Fits`, with any primitive `K` next to
the lock) and counts no turns
(`P.cost = none`, as `Proofs/Sync`'s `MutexContract`: a futex wait has no turn charge): its invariant is
`FLock.Inv` and a rest `U` that every step of the lock's code (`LockWord.Step`, a futex-word lock's
step: only the word's bytes, atomic accesses to them, the futex queue) keeps. The places of a
thread inside the lock's code (`spin`, `wait`, `wake`) are the implementation's; a client sees
`out` and `holds` (and `gone`, `away`, `holdsAway`), and the protocol's `U` must be stable under
every lock step of a thread in the lock's code along the code's place transitions (`LPh.next`,
entering from `out` at the primitive's entry places: `FLock.Fits.stable`),
so a client proof holds for each implementation of the family. A client takes the implementation
of its program (`Io.Mutex` of 0.16.0: `IoMutexCode.impl`, `ZigLean/Sep/Std/IoMutex.lean`, once for
every program, instantiated by `Proofs/Iogroup/Lock.lean` and `Proofs/Sync/IoMutex.lean`;
`Thread.Mutex` of 0.15.2: `Proofs/Threadsync/ThreadMutex.lean`) and uses only these two rules.

The primary resource contract exposes the actual caller-resource pre/post assertions. Each
implementation proves payment only at its actual tick sites: an unticked native operation
needs none, while an unbounded emitted retry needs a real invariant that supplies each tick.
`lock` is a blocking operation: std's translated Linux `Thread.Mutex.lock` (`FutexImpl.lockSlow`)
reaches `Thread.Futex.LinuxImpl.wait`, which pushes its `timespec` on the stack on every call, so
it needs the plain mode (`Res.Plain`: no stack token and an unmetered fragment), as every other
blocking operation of the family (`CondImpl.wait`, `EventImpl.wait`, `SemImpl.wait`). Every
implementation admits a Plain caller part and returns it exactly (`lock_plain_pre`,
`lock_plain_post`), so `lock_wp` is the exact-part rule for such a caller. `unlock` does not block,
but its wake may be a loop that ticks: the translated macOS wake of `std.Io.Threaded` repeats
`__ulock_wake` on `EINTR`. So it needs a positive unmetered fragment (`unlock_pre`,
`unlock_unmetered_pre`), as `CondImpl.signal` and `EventImpl.set` do. Counting no turns
provides no resource mode, and this interface claims no numerical tick or retry bound.

**The environment** (`LockRules`, "The environment of an implementation"). `env io` is what the
memory must hold for the implementation's code to run with the `Io` value `io`, as persistent
knowledge: for std's `Io.Mutex` over a `std.Io` vtable, the vtable's futex slots
(`IoMutexCode.implOf`); for an implementation that reads no such memory, `emp` (the default), which
every memory knows. The rules take that the protocol's invariant gives it (`Proto.Gives`), so a
client over every `MutexImpl` carries `env io` in its invariant and never learns what it is. `ι` is
the type of the program's `Io` values: the model handle `Io`, or the translated struct
(`--io-model translated`).
-/

namespace Zig

open Conc Proto

/-- A mutex implementation in generated code with the contended value `c`, for the `Io` values of
type `ι` (module doc). -/
structure MutexImpl (Tgt : Type) (ι : Type := Io) where
  /-- `lock(p, io)`. -/
  lock : Ptr → ι → ConcM Tgt Unit
  /-- `unlock(p, io)`. -/
  unlock : Ptr → ι → ConcM Tgt Unit
  /-- The word's value while a thread can wait (`LockWord.c`). -/
  c : Nat
  /-- What the memory must hold for this code to run with an `Io` value (module doc). -/
  env : ι → FAssn := fun _ => FAssn.emp
  env_persistent : ∀ io, Persistent (env io) := by intro _; exact Persistent.emp
  /-- The caller part that admits `lock` in this implementation's actual code
  (`LockRules`, "Caller parts of composite operations"). -/
  lock_pre : ThreadId → FAssn
  /-- The caller part `lock` returns, from the one it was called with. -/
  lock_post : ThreadId → Res → FAssn
  /-- A Plain caller part admits `lock` (the minimal resource of a blocking operation: a futex
  wait that pushes a stack block, and an emitted retry loop that ticks; module doc). -/
  lock_plain_pre : ∀ (t : ThreadId) (r : Res), r.Plain → lock_pre t r
  /-- `lock` returns such a caller part exactly. -/
  lock_plain_post : ∀ (t : ThreadId) (r r' : Res), r.Plain → lock_post t r r' → r' = r
  lock_wp_resource : ∀ {γ : Type} {L : FLock γ} {P : Proto Tgt γ} {U : (ThreadId → γ) → Res → Mem → Prop}
    {ok : γ → Prop} {K : FPrim γ}, L.Fits K P U ok → P.cost = none → ∀ {p : Ptr}, p = L.ptr → L.c = c →
    ∀ (t : ThreadId) (g : γ), L.ph g = .out → ok g → K.enter (K.pl.ph g) → lock_pre t (L.part g) →
    ∀ (io : ι), P.Gives (env io) → ∀ (G : ThreadId → γ) (m : Mem)
    (d : Nat), P.inv (upd G t g) m →
    P.WP t (lock p io) (fun _ G' m' d' => d' < d ∧ m'.current = t ∧
      ∃ r rL, lock_post t (L.part g) r ∧
        P.inv (upd G' t (L.set (L.setPart g r) .holds rL)) m') G m d
  /-- The caller part that admits `unlock`, which returns it exactly. -/
  unlock_pre : ThreadId → FAssn
  /-- A caller part with a positive unmetered fragment admits `unlock` (the minimal resource of a
  wake loop that ticks; module doc). -/
  unlock_unmetered_pre : ∀ (t : ThreadId) (r : Res), 0 < r.gh.ac.frag .unmetered → unlock_pre t r
  unlock_wp : ∀ {γ : Type} {L : FLock γ} {P : Proto Tgt γ} {U : (ThreadId → γ) → Res → Mem → Prop}
    {ok : γ → Prop} {K : FPrim γ}, L.Fits K P U ok → P.cost = none → ∀ {p : Ptr}, p = L.ptr → L.c = c →
    ∀ (t : ThreadId) (g : γ), L.ph g = .holds → ok g → unlock_pre t (L.part g) →
    ∀ (io : ι), P.Gives (env io) → ∀ (G : ThreadId → γ) (m : Mem) (d : Nat),
    P.inv (upd G t g) m → m.current = t →
    P.WP t (unlock p io) (fun _ G' m' d' => d' ≤ d ∧ m'.current = t ∧
      P.inv (upd G' t (L.set g .out rnil)) m') G m d

/-- **What a mutex costs** in a protocol that counts turns (`FLock.Counts`): `lock` takes `a` turns
from the caller's part and `unlock` takes `b`, however often the code retries, sleeps or returns
without a wake. `r` is the part without the turns, `n` the turns that stay. The caller has given up no
turn since its last stop (`(L.part g).turns ≤ (L.part (G t)).turns`), and the same holds of the
result, so that a turn given up next pays for the caller's next stop (`Proto.Covered.pay`). An
optional part of the contract: the rules of `MutexImpl` hold for every implementation, this one for
an implementation that proves it (`IoMutexCode.turns`). -/
structure MutexImpl.Turns {Tgt ι : Type} (C : MutexImpl Tgt ι) (a b : Nat) : Prop where
  lock_wp : ∀ {γ : Type} {L : FLock γ} {P : Proto Tgt γ} {U : (ThreadId → γ) → Res → Mem → Prop}
    {ok : γ → Prop} {K : FPrim γ} {B : Nat}, L.Fits K P U ok → L.Counts P B →
    ∀ {p : Ptr}, p = L.ptr → L.c = C.c → ∀ (t : ThreadId) (g : γ), L.ph g = .out → ok g →
    K.enter (K.pl.ph g) → ∀ (r : Res) (n : Nat), L.part g = r.addTurns (n + a) → r.Plain →
    ∀ (io : ι), P.Gives (C.env io) → ∀ (G : ThreadId → γ) (m : Mem) (d : Nat),
    P.inv (upd G t g) m → m.current = t → (L.part g).turns ≤ (L.part (G t)).turns →
    P.WP t (C.lock p io) (fun _ G' m' d' => d' < d ∧ m'.current = t ∧
      (r.addTurns n).turns ≤ (L.part (G' t)).turns ∧
      ∃ rL, P.inv (upd G' t (L.set (L.setPart g (r.addTurns n)) .holds rL)) m') G m d
  unlock_wp : ∀ {γ : Type} {L : FLock γ} {P : Proto Tgt γ} {U : (ThreadId → γ) → Res → Mem → Prop}
    {ok : γ → Prop} {K : FPrim γ} {B : Nat}, L.Fits K P U ok → L.Counts P B →
    ∀ {p : Ptr}, p = L.ptr → L.c = C.c → ∀ (t : ThreadId) (g : γ), L.ph g = .holds → ok g →
    ∀ (r : Res) (n : Nat), L.part g = r.addTurns (n + b) → r.Plain →
    ∀ (io : ι), P.Gives (C.env io) → ∀ (G : ThreadId → γ) (m : Mem) (d : Nat),
    P.inv (upd G t g) m → m.current = t → (L.part g).turns ≤ (L.part (G t)).turns →
    P.WP t (C.unlock p io) (fun _ G' m' d' => d' ≤ d ∧ m'.current = t ∧
      (r.addTurns n).turns ≤ (L.part (G' t)).turns ∧
      P.inv (upd G' t (L.set (L.setPart g (r.addTurns n)) .out rnil)) m') G m d

namespace MutexImpl

/-- The exact-part rule for a Plain caller part, derived from the implementation's actual
resource contract and its verified compatibility entailments. -/
theorem lock_wp (C : MutexImpl Tgt ι) {γ : Type} {L : FLock γ} {P : Proto Tgt γ}
    {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop} {K : FPrim γ}
    (hP : L.Fits K P U ok) (hcost : P.cost = none) {p : Ptr} (hp : p = L.ptr)
    (hS : L.c = C.c) (t : ThreadId) (g : γ) (hg : L.ph g = .out) (hok : ok g)
    (hen : K.enter (K.pl.ph g))
    (hplain : (L.part g).Plain) (io : ι) (hgv : P.Gives (C.env io)) (G : ThreadId → γ) (m : Mem)
    (d : Nat) (hi : P.inv (upd G t g) m) :
    P.WP t (C.lock p io) (fun _ G' m' d' => d' < d ∧ m'.current = t ∧
      ∃ rL, P.inv (upd G' t (L.set g .holds rL)) m') G m d := by
  refine WP.mono ?_ (C.lock_wp_resource hP hcost hp hS t g hg hok hen
    (C.lock_plain_pre t (L.part g) hplain) io hgv G m d hi)
  rintro _ G' m' d' ⟨hd, hc, r, rL, hr, hi'⟩
  have he := C.lock_plain_post t (L.part g) r hplain hr
  subst r
  exact ⟨hd, hc, rL, by simpa only [L.setPart_self] using hi'⟩

/-- **The holder's `unlock`** by the mutex's contract, back to its ghost value `g` out of the
mutex's code with no held resource. -/
theorem unlock_wp_to (mi : MutexImpl Tgt ι) {γ : Type} {L : FLock γ} {P : Proto Tgt γ}
    {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop} {K : FPrim γ}
    (hF : L.Fits K P U ok)
    (hcost : P.cost = none) {p : Ptr} (hp : p = L.ptr) (hLc : L.c = mi.c) (t : ThreadId) (g : γ)
    (rh : Res) (hgo : L.ph g = .out) (hgh : L.held g = rnil) (hok : ok g)
    (hu : mi.unlock_pre t (L.part g)) (io : ι) (hgv : P.Gives (mi.env io)) (G : ThreadId → γ)
    (m : Mem) (d : Nat)
    (hi : P.inv (upd G t (L.set g .holds rh)) m)
    (hc : m.current = t) :
    P.WP t (mi.unlock p io) (fun _ G' m' d' => d' ≤ d ∧ m'.current = t ∧ P.inv (upd G' t g) m')
      G m d := by
  have hg : L.set (L.set g .holds rh) .out rnil = g := by
    rw [L.set_set, ← hgo, ← hgh, L.set_self]
  refine WP.mono (fun _ G' m' d' ⟨hd, hc', hi'⟩ => ⟨hd, hc', ?_⟩)
    (mi.unlock_wp hF hcost hp hLc t _ (L.ph_set _ _ _) ((hF.ok_set _ _ _).mpr hok)
      (by rw [L.part_set]; exact hu) io hgv G m d hi hc)
  rwa [hg] at hi'

/-- **`lock` for a client that is proved once with and without a turn cost**: `a` and `b` are the
mutex's turns (`Turns`), or `0` in a protocol that counts none. -/
theorem lock_wp_priced (C : MutexImpl Tgt ι) {a b : Nat} {γ : Type} {L : FLock γ} {P : Proto Tgt γ}
    {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop} {K : FPrim γ} {B : Nat}
    (hP : L.Fits K P U ok)
    (hT : P.cost = none ∧ a = 0 ∧ b = 0 ∨ L.Counts P B ∧ C.Turns a b) {p : Ptr} (hp : p = L.ptr)
    (hS : L.c = C.c) (t : ThreadId) (g : γ) (hg : L.ph g = .out) (hok : ok g)
    (hen : K.enter (K.pl.ph g)) (r : Res) (n : Nat) (hr : L.part g = r.addTurns (n + a))
    (hpl : r.Plain) (io : ι) (hgv : P.Gives (C.env io)) (G : ThreadId → γ) (m : Mem) (d : Nat)
    (hi : P.inv (upd G t g) m) (hc : m.current = t)
    (ht : P.cost = none ∨ (L.part g).turns ≤ (L.part (G t)).turns) :
    P.WP t (C.lock p io) (fun _ G' m' d' => d' < d ∧ m'.current = t ∧
      (P.cost = none ∨ (r.addTurns n).turns ≤ (L.part (G' t)).turns) ∧
      ∃ rL, P.inv (upd G' t (L.set (L.setPart g (r.addTurns n)) .holds rL)) m') G m d := by
  rcases hT with ⟨hcost, rfl, -⟩ | ⟨hC, hT⟩
  · have hr : L.part g = r.addTurns n := hr
    refine WP.mono ?_ (C.lock_wp hP hcost hp hS t g hg hok hen
      (by rw [hr]; exact Res.addTurns_plain.mpr hpl) io hgv G m d hi)
    rintro _ G' m' d' ⟨hd, hc, rL, hi⟩
    exact ⟨hd, hc, .inl hcost, rL, by rwa [← hr, L.setPart_self]⟩
  · refine WP.mono ?_ (hT.lock_wp hP hC hp hS t g hg hok hen r n hr hpl io hgv G m d hi hc
      (ht.resolve_left fun h => nomatch h.symm.trans hC.cost))
    exact fun _ _ _ _ h => ⟨h.1, h.2.1, .inr h.2.2.1, h.2.2.2⟩

/-- **`unlock` for a client that is proved once with and without a turn cost** (`lock_wp_priced`). -/
theorem unlock_wp_priced (C : MutexImpl Tgt ι) {a b : Nat} {γ : Type} {L : FLock γ}
    {P : Proto Tgt γ} {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop} {K : FPrim γ} {B : Nat}
    (hP : L.Fits K P U ok)
    (hT : P.cost = none ∧ a = 0 ∧ b = 0 ∨ L.Counts P B ∧ C.Turns a b) {p : Ptr} (hp : p = L.ptr)
    (hS : L.c = C.c) (t : ThreadId) (g : γ) (hg : L.ph g = .holds) (hok : ok g)
    (r : Res) (n : Nat) (hr : L.part g = r.addTurns (n + b))
    (hpl : r.Plain) (io : ι) (hgv : P.Gives (C.env io)) (G : ThreadId → γ) (m : Mem) (d : Nat)
    (hi : P.inv (upd G t g) m) (hc : m.current = t)
    (ht : P.cost = none ∨ (L.part g).turns ≤ (L.part (G t)).turns) :
    P.WP t (C.unlock p io) (fun _ G' m' d' => d' ≤ d ∧ m'.current = t ∧
      (P.cost = none ∨ (r.addTurns n).turns ≤ (L.part (G' t)).turns) ∧
      P.inv (upd G' t (L.set (L.setPart g (r.addTurns n)) .out rnil)) m') G m d := by
  rcases hT with ⟨hcost, -, rfl⟩ | ⟨hC, hT⟩
  · have hr : L.part g = r.addTurns n := hr
    refine WP.mono ?_ (C.unlock_wp hP hcost hp hS t g hg hok
      (C.unlock_unmetered_pre t _ (by rw [hr, Res.addTurns_unmetered]; exact hpl.2)) io hgv G m d hi hc)
    rintro _ G' m' d' ⟨hd, hc, hi⟩
    exact ⟨hd, hc, .inl hcost, by rwa [← hr, L.setPart_self]⟩
  · refine WP.mono ?_ (hT.unlock_wp hP hC hp hS t g hg hok r n hr hpl io hgv G m d hi hc
      (ht.resolve_left fun h => nomatch h.symm.trans hC.cost))
    exact fun _ _ _ _ h => ⟨h.1, h.2.1, .inr h.2.2.1, h.2.2.2⟩

end MutexImpl

end Zig
