import ZigLean.Sep.Sync.Event
import ZigLean.Sep.Fsym.AutoWP
import ZigLean.Sep.Sync.LockSteps

/-!
# `Io.Event` as an event (`EventImpl`), once for every program

`Io.Event`'s `waitUncancelable` and `set` (Zig 0.16.0's std code; 0.17.1 translates to the same
code) are the same code in every program that uses them: only the names differ (each program's
`Gen` defines its own `Io_Event`, exits and locals). `IoEventCode Tgt O` is that code passed as
parameters: the functions of a program's `Gen` with their unfolding equations, stated over the
code's normal form (`setOf`, `bodyOf`, `waitOf`). The generated code's matches on the event's
value and on its own exits are continuations that are fields (`kX`, `kS`, `sfin`, `kB`, `kP`,
`kL`, `fin`) with their equations at the values the code takes, so `fsym` walks the shape with
the rules of the futex event (`ZigLean/Sep/Sync/Event.lean`). The futex calls are the operations
`O : IoFutexOps Tgt ι`, as in `IoMutexCode` (`ZigLean/Sep/Std/IoMutex.lean`): those of an
implementation `F : IoFutexImpl Tgt` of `std.Io`'s futex slots, or std's wrappers over a vtable
that holds them. The walks use only the contract, in every memory of the protocol in which the
operations are the implementation's (`IoFutexOps.AgreesAt`).
`IoEventCode.implOf` proves the event contract (`EventImpl`) once, with the environment that makes
the operations the implementation's (`impl`: over an implementation itself, none); a program
instantiates the structure with its names, its `Io`'s futex operations and `rfl`/`simp` proofs of
the equations (`Proofs/Sync/Event.lean`, `Proofs/Sync/EventCases.lean`, `tests/roadmap/io-open`).

The wait's walk pays each loop tick from a positive unmetered caller fragment and each futex wait
from `F.waitPre`, while preserving the complete caller part. The unticked setter needs no payment
admission.
-/

namespace Zig

open Conc Proto

namespace IoEventCode

variable {Tgt ι ε σ E : Type} [Packed ε 32] (O : IoFutexOps Tgt ι)

/-- `set` in normal form: the release `xchg(is_set)`, then the generated match on the old value
(`kX`: a futex wake of every waiter for `waiting`, nothing else), on its exit (`kS`) and on the
function's exit (`fin`). -/
def setOf [Inhabited σ] (isSet : ε) (kX : Ptr → ι → ε → CM Tgt σ E) (kS : E → CM Tgt σ E)
    (fin : E → ConcM Tgt Unit) (p : Ptr) (io : ι) : ConcM Tgt Unit := do
  let e ← StateT.run' ((do
      let v ← atomicRmwAsC .xchg .release 4 p isSet
      let y ← kX p io v
      kS y) : CM Tgt σ E) default
  fin e

/-- `waitUncancelable`'s loop body in normal form: the loop-entry tick, the futex wait at
`waiting`, an acquire load, and the generated matches on the value read (`kB`: a repeat for
`waiting`, the return for `is_set`). -/
def bodyOf (waiting : ε) (kB : ε → CM Tgt σ E) (p : Ptr) (io : ι) : CM Tgt σ E := do
  callMC tick
  O.waitC io p waiting
  let v ← atomicLoadAsC ε .acquire 4 p
  kB v

/-- `waitUncancelable` in normal form: `cmpxchg(unset → waiting)`; if it fails, the generated
match on the value read (`kP`: the return for `is_set`, the loop's entry for `waiting`); then the
generated match on that exit (`kL`: the loop at the loop's entry) and on the function's exit
(`fin`). `waitTimeout` starts in the same way (`IoEventTimedCode`), so the result is any `α`. -/
def waitOf [Inhabited σ] {α : Type} (unset waiting : ε) (kP : ε → CM Tgt σ E) (mid : E)
    (kL : Ptr → ι → E → CM Tgt σ E) (fin : E → ConcM Tgt α) (p : Ptr) (io : ι) :
    ConcM Tgt α := do
  let e ← StateT.run' ((do
      let x ← cmpxchgAsC .acquire .acquire 4 p unset waiting
      let y ← (if x.isSome then do
          let v ← optPayload x
          kP v
        else pure mid : CM Tgt σ E)
      kL p io y) : CM Tgt σ E) default
  fin e

/-- `reset` in normal form: a relaxed store of `unset`. -/
def resetOf [Inhabited σ] (unset : ε) (ret : E) (fin : E → ConcM Tgt Unit) (p : Ptr) :
    ConcM Tgt Unit := do
  let e ← StateT.run' ((do
      let _ ← atomicStoreAsC .relaxed 4 p unset
      pure ret) : CM Tgt σ E) default
  fin e

/-- `isSet` in normal form: an acquire load and the generated match on the value read (`k`). -/
def peekOf [Inhabited σ] (k : ε → CM Tgt σ E) (fin : E → ConcM Tgt Bool) (p : Ptr) :
    ConcM Tgt Bool := do
  let e ← StateT.run' ((do
      let v ← atomicLoadAsC ε .acquire 4 p
      k v) : CM Tgt σ E) default
  fin e

end IoEventCode

/-- `Io.Event`'s code in a program's generated code, over the futex operations `O` of its `Io`
(module doc). -/
structure IoEventCode (Tgt : Type) {ι : Type} (O : IoFutexOps Tgt ι) where
  /-- `Io.Event`. -/
  ε : Type
  [pk : Packed ε 32]
  /-- Its values `unset`, `waiting`, `is_set`, with their bits 0, 1, 2. -/
  unset : ε
  waiting : ε
  isSet : ε
  bits0 : Packed.toBits unset = (0 : BitVec 32) := by rfl
  bits1 : Packed.toBits waiting = (1 : BitVec 32) := by rfl
  bits2 : Packed.toBits isSet = (2 : BitVec 32) := by rfl
  dec0 : (Packed.ofBits? (α := ε) 0#32).run = some (.ok unset) := by rfl
  dec1 : (Packed.ofBits? (α := ε) 1#32).run = some (.ok waiting) := by rfl
  dec2 : (Packed.ofBits? (α := ε) 2#32).run = some (.ok isSet) := by rfl
  /-- `set`'s locals and exits: the end of the match on the old value, the return. -/
  μ : Type
  [sinh : Inhabited μ]
  ν : Type
  smid : ν
  sret : ν
  /-- `set`'s generated matches: on the old value, on that exit, on the function's exit. -/
  kX : Ptr → ι → ε → CM Tgt μ ν
  kX_unset : ∀ p io, kX p io unset = pure smid := by intros; rfl
  kX_waiting : ∀ p io, kX p io waiting =
    (do O.wakeC io p (4294967295 : BitVec 32); pure smid) := by intros; rfl
  kX_isSet : ∀ p io, kX p io isSet = pure smid := by intros; rfl
  kS : ν → CM Tgt μ ν
  kS_mid : kS smid = pure sret := by rfl
  sfin : ν → ConcM Tgt Unit
  sfin_ret : sfin sret = pure () := by rfl
  /-- `set`. -/
  set : Ptr → ι → ConcM Tgt Unit
  set_eq : ∀ p io, set p io = IoEventCode.setOf isSet kX kS sfin p io
  /-- `waitUncancelable`'s locals and exits: the return, the loop's entry, the loop's repeat. -/
  σ : Type
  [inh : Inhabited σ]
  E : Type
  ret : E
  mid : E
  rep : E
  again : E → Bool
  again_rep : again rep = true := by rfl
  again_ret : again ret = false := by rfl
  /-- The loop body and its generated matches on the value read. -/
  kB : ε → CM Tgt σ E
  kB_waiting : kB waiting = pure rep := by rfl
  kB_isSet : kB isSet = pure ret := by rfl
  body : Ptr → ι → CM Tgt σ E
  body_eq : ∀ p io, body p io = IoEventCode.bodyOf O waiting kB p io
  /-- `waitUncancelable`'s generated matches: on the value its `cmpxchg` read, on that exit (the
  loop at its entry), on the function's exit. -/
  kP : ε → CM Tgt σ E
  kP_waiting : kP waiting = pure mid := by rfl
  kP_isSet : kP isSet = pure ret := by rfl
  kL : Ptr → ι → E → CM Tgt σ E
  kL_mid : ∀ p io, kL p io mid = loop (body p io) again := by intros; rfl
  kL_ret : ∀ p io, kL p io ret = pure ret := by intros; rfl
  fin : E → ConcM Tgt Unit
  fin_ret : fin ret = pure () := by rfl
  /-- `waitUncancelable`. -/
  wait : Ptr → ι → ConcM Tgt Unit
  wait_eq : ∀ p io, wait p io = IoEventCode.waitOf unset waiting kP mid kL fin p io
  /-- `reset`, with its return and the generated match on its exit. A program that never calls it
  has none in its generated code: its instance takes the normal form (the default), and so for
  `isSet` (`peek`). -/
  reset : Ptr → ConcM Tgt Unit := IoEventCode.resetOf (σ := Unit) unset () pure
  reset_eq : ∃ (σ E : Type) (_ : Inhabited σ) (r : E) (fin : E → ConcM Tgt Unit),
    (∀ p, reset p = IoEventCode.resetOf (σ := σ) unset r fin p) ∧ fin r = pure () := by
    exact ⟨Unit, Unit, inferInstance, (), pure, fun _ => rfl, rfl⟩
  /-- `isSet`, with its return and the generated matches on the value read and on its exit. -/
  peek : Ptr → ConcM Tgt Bool := IoEventCode.peekOf (σ := Unit)
    (fun v : ε => pure (Packed.toBits v == (2 : BitVec 32))) pure
  peek_eq : ∃ (σ E : Type) (_ : Inhabited σ) (r : Bool → E) (k : ε → CM Tgt σ E)
      (fin : E → ConcM Tgt Bool),
    (∀ p, peek p = IoEventCode.peekOf k fin p) ∧ k unset = pure (r false) ∧
      k waiting = pure (r false) ∧ k isSet = pure (r true) ∧ ∀ b, fin (r b) = pure b := by
    exact ⟨Unit, Bool, inferInstance, id, _, pure, fun _ => rfl, rfl, rfl, rfl, fun _ => rfl⟩

namespace IoEventCode

attribute [instance] IoEventCode.pk IoEventCode.sinh IoEventCode.inh

variable {Tgt ι : Type} {O : IoFutexOps Tgt ι} {F : IoFutexImpl Tgt} (K : IoEventCode Tgt O)

/-- A value of the event's word decodes. -/
theorem dec : ∀ b : BitVec 32, (b = 0 ∨ b = 1 ∨ b = 2) →
    ∃ r, (Packed.ofBits? (α := K.ε) b).run = some (.ok r) := by
  rintro b (rfl | rfl | rfl)
  · exact ⟨_, K.dec0⟩
  · exact ⟨_, K.dec1⟩
  · exact ⟨_, K.dec2⟩

theorem of0 {r : K.ε} (h : (Packed.ofBits? (α := K.ε) 0).run = some (.ok r)) : r = K.unset := by
  simp only [BitVec.ofNat_eq_ofNat] at h
  rw [K.dec0] at h; cases h; rfl

theorem of1 {r : K.ε} (h : (Packed.ofBits? (α := K.ε) 1).run = some (.ok r)) :
    r = K.waiting := by
  simp only [BitVec.ofNat_eq_ofNat] at h
  rw [K.dec1] at h; cases h; rfl

theorem of2 {r : K.ε} (h : (Packed.ofBits? (α := K.ε) 2).run = some (.ok r)) : r = K.isSet := by
  simp only [BitVec.ofNat_eq_ofNat] at h
  rw [K.dec2] at h; cases h; rfl

variable {γ : Type} {L : FLock γ} {E : FEvent γ} {P : Proto Tgt γ}
  {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop}

/-! ## The event's rules at this code's values

The rules of the futex event (`FEvent.wp_xchgAs`, `wp_loadAs`, `wp_casAs`) return the bits read
and a value that decodes from them; here the value is the code's own (`unset`, `waiting`,
`isSet`), so a walk reaches the code's continuation at a value whose equation is a field. -/

section Rules

variable {σ : Type} {s : σ} {t : ThreadId} {G : ThreadId → γ} {m : Mem} {n : Nat} {g : γ}

/-- The setter's release `xchg(is_set)` (`FEvent.wp_xchgAs`): it read `waiting` and owes the wake
(`sw`), or it read `unset` or `is_set` and is done (`sd`). -/
theorem wp_xchg (hE : L.Fits (E.prim L) P U ok) {ord : AtomicOrder}
    (hg : E.ph g = .out) (hgo : L.ph g = .out ∨ L.ph g = .gone) (hsx : E.sx g)
    (hrel : ord.isRel = true) (hi : P.inv (upd G t g) m)
    {Q : K.ε × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∀ G₁ m', m'.current = t → E.IsSet m' →
      (P.inv (upd G₁ t (E.set g .sw)) m' → Q (K.waiting, s) G₁ m' k) ∧
      (P.inv (upd G₁ t (E.set g .sd)) m' → Q (K.unset, s) G₁ m' k) ∧
      (P.inv (upd G₁ t (E.set g .sd)) m' → Q (K.isSet, s) G₁ m' k))
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((atomicRmwAsC .xchg ord 4 E.W.ptr K.isSet : CM Tgt σ K.ε).run s) Q G m n :=
  FEvent.wp_xchgAs hE K.bits2 K.dec hg hgo hsx hrel hi fun k hk G₁ m' o r hc ho hd hs hcase => by
    obtain ⟨h1, h0, h2⟩ := h k hk G₁ m' hc hs
    rcases ho with rfl | rfl | rfl
    · obtain rfl := K.of0 hd
      exact h0 (hcase.elim (fun h => absurd h.1 (by decide)) (·.2))
    · obtain rfl := K.of1 hd
      exact h1 (hcase.elim (·.2) (fun h => absurd rfl h.1))
    · obtain rfl := K.of2 hd
      exact h2 (hcase.elim (fun h => absurd h.1 (by decide)) (·.2))

/-- The waiter's load at `w1` (`FEvent.wp_loadAs`): it read `waiting` and stays, or `is_set` and
is out. -/
theorem wp_load (hE : L.Fits (E.prim L) P U ok) {ord : AtomicOrder}
    (hg : E.ph g = .w1) (hgo : L.ph g = .out) (hi : P.inv (upd G t g) m)
    {Q : K.ε × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∀ G₁ m', m'.current = t →
      (P.inv (upd G₁ t (E.set g .w1)) m' → Q (K.waiting, s) G₁ m' k) ∧
      (E.IsSet m' → (ord.isAcq = true → E.Synced t m') →
        P.inv (upd G₁ t (E.set g .out)) m' → Q (K.isSet, s) G₁ m' k))
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((atomicLoadAsC K.ε ord 4 E.W.ptr : CM Tgt σ K.ε).run s) Q G m n :=
  FEvent.wp_loadAs hE K.dec (.inr hg) hgo hi fun k hk G₁ m' b r hc hd hcase => by
    rcases hcase with ⟨-, h0, -⟩ | ⟨rfl, hi'⟩ | ⟨rfl, hs, hy, hi'⟩
    · rw [hg] at h0; cases h0
    · obtain rfl := K.of1 hd
      exact (h k hk G₁ m' hc).1 hi'
    · obtain rfl := K.of2 hd
      exact (h k hk G₁ m' hc).2 hs hy hi'

/-- The waiter's `cmpxchg(unset → waiting)` at `w0` (`FEvent.wp_casAs`): it is a waiter (`w1`:
the exchange, or it read `waiting`), or it read `is_set` and is out. -/
theorem wp_cas (hE : L.Fits (E.prim L) P U ok) {succ fail : AtomicOrder}
    (hg : E.ph g = .w0) (hgo : L.ph g = .out) (hi : P.inv (upd G t g) m)
    {Q : Option K.ε × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∀ G₁ m', m'.current = t →
      (P.inv (upd G₁ t (E.set g .w1)) m' → Q (none, s) G₁ m' k) ∧
      (P.inv (upd G₁ t (E.set g .w1)) m' → Q (some K.waiting, s) G₁ m' k) ∧
      (E.IsSet m' → (fail.isAcq = true → E.Synced t m') →
        P.inv (upd G₁ t (E.set g .out)) m' → Q (some K.isSet, s) G₁ m' k))
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((cmpxchgAsC succ fail 4 E.W.ptr K.unset K.waiting : CM Tgt σ (Option K.ε)).run s)
      Q G m n :=
  FEvent.wp_casAs hE K.bits0 K.bits1 K.dec hg hgo hi fun k hk G₁ m' hc =>
    ⟨(h k hk G₁ m' hc).1, fun b r hd hcase => by
      rcases hcase with ⟨rfl, hi'⟩ | ⟨rfl, hs, hy, hi'⟩
      · obtain rfl := K.of1 hd
        exact (h k hk G₁ m' hc).2.1 hi'
      · obtain rfl := K.of2 hd
        exact (h k hk G₁ m' hc).2.2 hs hy hi'⟩

end Rules

/-- `Io.Event.set` by a thread out of the event's code, out of the lock's code or gone from it: a
release `xchg(is_set)` (`wp_xchgAs`), then a wake if it read `waiting`, which its part pays (`hpre`)
and which a gone setter makes before it is joined (THR-12); it is done (`sd`). The operations are the
implementation's in every memory of the protocol (`hO`). -/
theorem set_wp (hE : L.Fits (E.prim L) P U ok) (hcost : P.cost = none)
    {p : Ptr} (hp : p = E.W.ptr) (t : ThreadId) (g : γ) (hgx : E.ph g = .out)
    (hgo : L.ph g = .out ∨ L.ph g = .gone) (hsx : E.sx g) (hj : E.GoneUnjoined L P t g)
    (hpre : F.wakePre t (L.part g)) (io : ι)
    (hO : ∀ ⦃G m⦄, P.inv G m → O.AgreesAt F io m) (G : ThreadId → γ) (m : Mem)
    (d : Nat) (hi : P.inv (upd G t g) m) :
    P.WP t (K.set p io) (fun _ G' m' d' => d' < d ∧ m'.current = t ∧
      (E.OneShot → E.IsSet m') ∧ P.inv (upd G' t (E.set g .sd)) m') G m d := by
  subst hp
  rw [K.set_eq, setOf]
  fsym [K.wp_xchg (g := g) hE, FEvent.wp_wake hO (g := E.set g .sw) hE
      (hpre := by rw [hE.lpart]; exact hpre)
      (hjoin := fun h G₁ m₁ => hj (by rwa [hE.lph] at h) G₁ m₁ .sw),
    hE.lph, E.ph_set, E.set_set,
    K.kX_unset, K.kX_waiting, K.kX_isSet, K.kS_mid, K.sfin_ret]

/-- The set's resource contract: `Io.Event.set` needs what the implementation's wake needs of its
caller part (`F.wakePre`) and returns the part exactly. -/
theorem set_wp_resource (hE : L.Fits (E.prim L) P U ok) (hcost : P.cost = none)
    {p : Ptr} (hp : p = E.W.ptr) (t : ThreadId) (g : γ) (hgx : E.ph g = .out)
    (hgo : L.ph g = .out ∨ L.ph g = .gone) (hsx : E.sx g)
    (hj : E.GoneUnjoined L P t g) (io : ι)
    (hO : ∀ ⦃G m⦄, P.inv G m → O.AgreesAt F io m) (G : ThreadId → γ) (m : Mem)
    (d : Nat) (hpre : F.wakePre t (L.part g)) (hi : P.inv (upd G t g) m) :
    P.WP t (K.set p io) (fun _ G' m' d' => d' < d ∧ m'.current = t ∧
      (E.OneShot → E.IsSet m') ∧ ∃ r', keepPart t (L.part g) r' ∧
        P.inv (upd G' t (L.setPart (E.set g .sd) r')) m') G m d := by
  refine WP.mono ?_ (K.set_wp hE hcost hp t g hgx hgo hsx hj hpre io hO G m d hi)
  rintro _ G' m' d' ⟨hd, hc, hs, hi'⟩
  exact ⟨hd, hc, hs, L.part g, rfl, by rw [FEvent.setPart_set_self hE]; exact hi'⟩

/-- `waitUncancelable`'s loop invariant: `t` is a waiter at `w1`. -/
def waitInv (P : Proto Tgt γ) (E : FEvent γ) (t : ThreadId) (g : γ) (D : Nat)
    (_ : K.σ) (G : ThreadId → γ) (m : Mem) (d : Nat) : Prop :=
  d < D ∧ m.current = t ∧ P.inv (upd G t (E.set g .w1)) m

/-- `waitUncancelable`'s loop ends when the event is set: `t` is out. -/
def waitPost (P : Proto Tgt γ) (E : FEvent γ) (t : ThreadId) (g : γ) (D : Nat)
    (r : K.E × K.σ) (G : ThreadId → γ) (m : Mem) (d : Nat) : Prop :=
  r.1 = K.ret ∧ d < D ∧ m.current = t ∧ E.IsSet m ∧ E.Synced t m ∧ P.inv (upd G t g) m

/-- One repeat of `waitUncancelable`'s loop: the futex wait, then an acquire load. -/
theorem body_wp (hE : L.Fits (E.prim L) P U ok) (hcost : P.cost = none)
    (t : ThreadId) (g : γ) (hgx : E.ph g = .out) (hgo : L.ph g = .out)
    (hu : 0 < (L.part g).gh.ac.frag .unmetered) (hpre : F.waitPre t (L.part g)) (D : Nat)
    (io : ι) (hO : ∀ ⦃G m⦄, P.inv G m → O.AgreesAt F io m)
    (hlive : E.SleepLive L P t g)
    (s : K.σ) (G : ThreadId → γ) (m : Mem) (d : Nat)
    (h : K.waitInv P E t g D s G m d) :
    P.WP t ((K.body E.W.ptr io).run s) (fun r G' m' d' =>
      if K.again r.1 then K.waitInv P E t g D r.2 G' m' d' ∧
        (d' < d ∨ d' = d ∧ (fun _ => 0) r.2 < (fun (_ : K.σ) => 0) s)
      else K.waitPost P E t g D r G' m' d') G m d := by
  rw [K.body_eq, bodyOf]
  fsym [hE.wp_tick_unmetered (g := E.set g .w1),
    FEvent.wp_wait hO (g := E.set g .w1) hE (ε := K.ε) (e := K.waiting)
      (by rw [K.bits1]; rfl) (hpre := by rw [hE.lpart]; exact hpre)
      (hlive := hlive.moved (.place .w1 .refl)),
    K.wp_load (g := E.set g .w1) hE (E.ph_set g .w1),
    hE.lpart, hE.lph, E.ph_set, E.set_set, FEvent.set_of hgx,
    K.kB_waiting, K.kB_isSet, K.again_rep, K.again_ret, waitInv, waitPost]

/-- **`Io.Event.waitUncancelable`** by a thread out of the event's and the lock's code, as the
only waiter (`hone`, `hhb`): it returns when the event is set. -/
theorem wait_wp_unmetered (hE : L.Fits (E.prim L) P U ok) (hcost : P.cost = none)
    {p : Ptr} (hp : p = E.W.ptr) (t : ThreadId) (g : γ) (hgx : E.ph g = .out)
    (hgo : L.ph g = .out) (hwx : E.wx g) (io : ι)
    (hO : ∀ ⦃G m⦄, P.inv G m → O.AgreesAt F io m) (G : ThreadId → γ) (m : Mem) (d : Nat)
    (hone : ∀ u, u ≠ t → ¬ (E.ph (G u)).Waiting)
    (hhb : ∀ j < (E.W.hist m).size, FEvent.Cur (E.W.hist m) j →
      (E.W.hist m)[j]!.Val (1 : BitVec 32) → VClock.le (E.W.hist m)[j]!.clock (m.clocks[t]!) = true)
    (hlive : E.SleepLive L P t g)
    (hu : 0 < (L.part g).gh.ac.frag .unmetered) (hpre : F.waitPre t (L.part g))
    (hi : P.inv (upd G t g) m) :
    P.WP t (K.wait p io) (fun _ G' m' d' => d' < d ∧ m'.current = t ∧
      E.IsSet m' ∧ E.Synced t m' ∧ P.inv (upd G' t g) m') G m d := by
  subst hp
  have hi0 := hE.enterWait hgx hgo hwx hone hhb hi
  rw [K.wait_eq, waitOf]
  fsym [K.wp_cas (g := E.set g .w0) hE,
    WP.loop _ _ (K.waitInv P E t g d) (fun _ => 0) (K.waitPost P E t g d)
      (K.body_wp hE hcost t g hgx hgo hu hpre d io hO hlive),
    hE.lph, E.ph_set, E.set_set, FEvent.set_of hgx,
    K.kP_waiting, K.kP_isSet, K.kL_mid, K.kL_ret, K.fin_ret,
    K.again_rep, K.again_ret, waitInv, waitPost]

/-- The wait's resource contract: the unbounded wait loop pays from the caller's positive
unmetered fragment at each entry and preserves its whole part, including stack resources. -/
theorem wait_wp_resource (hE : L.Fits (E.prim L) P U ok) (hcost : P.cost = none)
    {p : Ptr} (hp : p = E.W.ptr) (t : ThreadId) (g : γ) (hgx : E.ph g = .out)
    (hgo : L.ph g = .out) (hwx : E.wx g) (io : ι)
    (hO : ∀ ⦃G m⦄, P.inv G m → O.AgreesAt F io m) (G : ThreadId → γ) (m : Mem) (d : Nat)
    (hone : ∀ u, u ≠ t → ¬ (E.ph (G u)).Waiting)
    (hhb : ∀ j < (E.W.hist m).size, FEvent.Cur (E.W.hist m) j →
      (E.W.hist m)[j]!.Val (1 : BitVec 32) → VClock.le (E.W.hist m)[j]!.clock (m.clocks[t]!) = true)
    (hlive : E.SleepLive L P t g)
    (hu : F.tickWaitPre t (L.part g)) (hi : P.inv (upd G t g) m) :
    P.WP t (K.wait p io) (fun _ G' m' d' => d' < d ∧ m'.current = t ∧
      E.IsSet m' ∧ E.Synced t m' ∧ ∃ r', keepPart t (L.part g) r' ∧
        P.inv (upd G' t (L.setPart g r')) m') G m d := by
  refine WP.mono ?_ (K.wait_wp_unmetered hE hcost hp t g hgx hgo hwx io hO G m d
    hone hhb hlive hu.1 hu.2 hi)
  rintro _ G' m' d' ⟨hd, hc, hs, hy, hi'⟩
  exact ⟨hd, hc, hs, hy, L.part g, rfl, by simpa only [L.setPart_self] using hi'⟩

/-- `Io.Event.reset` by a thread out of the event's code that may reset it now. -/
theorem reset_wp (hE : L.Fits (E.prim L) P U ok) (hcost : P.cost = none)
    {p : Ptr} (hp : p = E.W.ptr) (t : ThreadId) (g : γ) (hgx : E.ph g = .out)
    (hgo : L.ph g = .out ∨ L.ph g = .gone) (hres : E.MayReset P t g)
    (G : ThreadId → γ) (m : Mem) (d : Nat) (hi : P.inv (upd G t g) m) :
    P.WP t (K.reset p) (fun _ G' m' d' => d' < d ∧ m'.current = t ∧ E.ResetBy t m' ∧
      P.inv (upd G' t g) m') G m d := by
  subst hp
  obtain ⟨_, _, _, r, fin, heq, hfin⟩ := K.reset_eq
  rw [heq, resetOf]
  fsym [FEvent.wp_resetAs hE K.bits0 hgx hgo hres, hfin]

/-- `Io.Event.isSet` by a thread out of the event's code that has a role. -/
theorem peek_wp (hE : L.Fits (E.prim L) P U ok) (hcost : P.cost = none)
    {p : Ptr} (hp : p = E.W.ptr) (t : ThreadId) (g : γ) (hgx : E.ph g = .out)
    (hgo : L.ph g = .out ∨ L.ph g = .gone) (hr : E.May g)
    (G : ThreadId → γ) (m : Mem) (d : Nat) (hi : P.inv (upd G t g) m) :
    P.WP t (K.peek p) (fun b G' m' d' => d' < d ∧ m'.current = t ∧
      (b = true → E.IsSet m' ∧ E.Synced t m') ∧ (b = false → E.SeenUnset P t g m') ∧
      P.inv (upd G' t g) m') G m d := by
  subst hp
  obtain ⟨σ, E', _, r, k, fin, heq, h0, h1, h2, hfin⟩ := K.peek_eq
  rw [heq, peekOf]
  refine WP.bind ?_
  rw [StateT.run'_eq]
  refine WP.map ?_
  simp only [StateT.run_bind]
  refine WP.bind (FEvent.wp_peekAs hE K.dec hgx hgo hr hi fun k' hk G₁ m₁ b v hc h3 hd hi₁ hb =>
    ?_)
  -- the value read, and the match on it
  obtain ⟨c, hkv, hcb⟩ : ∃ c, k v = pure (r c) ∧ (c = true ↔ b = 2) := by
    rcases h3 with rfl | rfl | rfl
    · obtain rfl := K.of0 hd; exact ⟨_, h0, by decide⟩
    · obtain rfl := K.of1 hd; exact ⟨_, h1, by decide⟩
    · obtain rfl := K.of2 hd; exact ⟨_, h2, by decide⟩
  rw [hkv, StateT.run_pure]
  refine WP.pure' ?_
  show P.WP t (fin (r c)) _ _ _ _
  rw [hfin]
  exact WP.pure' ⟨by omega, hc, fun h => ⟨(hb.1 (hcb.mp h)).1, (hb.1 (hcb.mp h)).2 rfl⟩,
    fun h => hb.2 fun e => (by rw [hcb.mpr e] at h; cases h), hi₁⟩

/-- **`Io.Event` is an event** (`EventImpl`), in every program whose code it is, over futex
operations that are an implementation's in every memory that knows `Ev io`: its environment. -/
def implOf (F : IoFutexImpl Tgt) (Ev : ι → FAssn) (hEv : ∀ io, Persistent (Ev io))
    (hO : ∀ io m, m.Knows (Ev io) → O.AgreesAt F io m) : EventImpl Tgt ι where
  wait := K.wait
  set := K.set
  reset := K.reset
  isSet := K.peek
  reset_wp hE hcost _ hp := K.reset_wp hE hcost hp
  isSet_wp hE hcost _ hp := K.peek_wp hE hcost hp
  env := Ev
  env_persistent := hEv
  wait_pre := F.tickWaitPre
  wait_post := keepPart
  wait_plain_pre _ _ := F.tickWaitPre_plain
  wait_plain_post _ _ _ _ hr := hr
  wait_wp_resource hE hcost _ hp t g hgx hgo hwx io hgv :=
    K.wait_wp_resource hE hcost hp t g hgx hgo hwx io fun _ _ h => hO io _ (hgv h)
  set_pre := F.wakePre
  set_post := keepPart
  set_unmetered_pre := F.wakePre_unmetered
  set_unmetered_post _ _ _ _ hr := hr
  set_wp_resource hE hcost _ hp t g hgx hgo hsx hj io hgv :=
    K.set_wp_resource hE hcost hp t g hgx hgo hsx hj io fun _ _ h => hO io _ (hgv h)

/-- `Io.Event` over every implementation of the futex slots, whose operations need nothing of the
memory. -/
def impl {F : IoFutexImpl Tgt} (K : IoEventCode Tgt F.ops) : EventImpl Tgt :=
  K.implOf F (fun _ => FAssn.emp) (fun _ => Persistent.emp) fun io m _ => F.ops_agreesAt io m

end IoEventCode

end Zig
