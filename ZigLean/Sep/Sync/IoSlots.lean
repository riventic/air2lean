import ZigLean.Sep.Sync.IoFutex
import ZigLean.Sep.Iface.Dispatch
import ZigLean.Sep.Fsym.AutoWP

/-!
# The futex slots of a `std.Io` vtable (`IoFutexSlots`, `IoCancelSlot`)

With `--io-model translated` a program's `Io` is std's `{userdata, vtable}`, and std's wrappers
`Io.futexWaitUncancelable`, `Io.futexWait` and `Io.futexWake` are translated: each reads a function
pointer from its slot of the vtable and calls it (`Table.callOr`: the program's functions of the
slots' type, then the environment, premise EXT-05). `IoFutexSlots` is that shape for one `Io` value
(`IoVtable`), and `IoFutexSlots.ops` its wait and wake as the operations of a code structure
(`IoFutexOps`). `IoCancelSlot` is the shape of the cancelable wait with no timeout; a program that
does not call it needs no contract of it.

The slots' contract is `IoFutexImpl` (`ZigLean/Sep/Sync/IoFutex.lean`), with no change of its
statement: `F.Slots S fw fk` says that a call of the function `fw` with the `Io`'s userdata is
`F.wait`, and one of `fk` is `F.wake`; `F.CancelSlot S fc` that one of `fc` with `.none` for the
timeout is `F.waitCancelable`. The contract says nothing of another timeout.

The contract starts after the slot is read. The read itself needs the vtable: `S.Known fw fk` is the
persistent knowledge (`vtR`) that the two slots hold `fw` and `fk`. A read of a `const` global
changes no memory, so it is no step of a protocol: a rule needs only that the memory at the call
has the knowledge (`Mem.Knows`), which some part of the protocol's resources has (the calling
thread's, `FLock.Fits.knows`). `Slots.wp_wait`, `Slots.wp_wake` and `CancelSlot.wp_wait` reduce the
wrappers to the contract's functions, for every protocol, so every rule of `IoFutexImpl` applies.

`Slots.waitsLock` and `wakesLock` are the lock rules of std's wrappers, for every `Io` whose slots
meet the contract. `IoMutexCode.lock_wp` and `unlock_wp_ops` take them, so std's `Io.Mutex` is
proved over every `Io` (`tests/roadmap/io-open`).
-/

namespace Zig

open Conc Proto FAssn

/-- Resource `r` has the persistent knowledge `P` (and anything else). -/
def Res.Knows (r : Res) (P : FAssn) : Prop := (P ⋆ fun _ => True) r

/-- Some resource of the memory `m` has the persistent knowledge `P`. -/
def Mem.Knows (m : Mem) (P : FAssn) : Prop := ∃ r rF, Holds m r rF ∧ r.Knows P

theorem Mem.Knows.mono {m : Mem} {P Q : FAssn} (h : m.Knows P) (hPQ : ∀ r, P r → (Q ⋆ fun _ => True) r) :
    m.Knows Q := by
  obtain ⟨r, rF, hh, hk⟩ := h
  exact ⟨r, rF, hh, sep_mono_right (fun _ _ => trivial) (sep_assoc (sep_mono_left hPQ hk))⟩

/-- **What a live thread's part knows, the memory knows**, at every state of the protocol. -/
theorem FLock.Fits.knows {Tgt γ : Type} {L : FLock γ} {K : FPrim γ} {P : Proto Tgt γ}
    {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop} (hF : L.Fits K P U ok) {t : ThreadId}
    {r : Res} {A : FAssn} (hk : r.Knows A) ⦃G : ThreadId → γ⦄ ⦃m : Mem⦄ ⦃g : γ⦄ (hr : L.part g = r)
    (hg : L.ph g ≠ .gone) (hi : P.inv (upd G t g) m) : m.Knows A := by
  obtain ⟨rX, hL, -⟩ := (hF.inv _ _).mp hi
  obtain ⟨ht, hj⟩ := hL.ht (t := t) (by rw [upd_self]; exact hg)
  obtain ⟨rL, ho, -⟩ := hL.rest
  obtain ⟨rR, -, -, hh⟩ := ho.part ht
  have hd := hL.pdisj t
  rw [L.own_live hj, upd_self] at hh
  rw [upd_self] at hd
  exact ⟨_, _, hh, sep_mono_right (fun _ _ => trivial) (sep_assoc
    (⟨_, _, hd, rfl, by rw [hr]; exact hk, trivial⟩ :
      ((A ⋆ fun _ => True) ⋆ fun _ => True) (rsum (L.part g) (L.held g))))⟩

/-- One `std.Io` value. -/
structure IoVtable where
  /-- `io.userdata`. -/
  ud : Option Ptr
  /-- `io.vtable`. -/
  vt : Ptr
  vt_nonneg : 0 ≤ vt.off

namespace IoVtable

variable {Tgt : Type} (S : IoVtable)

/-- The function pointer in the slot at the offset `o`, as generated code reads it. -/
def read (o : Nat) : ConcM Tgt Ptr := do
  let q ← ConcM.liftMem (ptrProject S.vt (·.add o))
  ConcM.liftMem (load Ptr 8 q)

/-- The slot at the offset `o` holds the function `f`. -/
def Slot (o : Nat) (f : Ptr) : FAssn := vtR (S.vt.add o) [f]

/-- **The read of a slot** that holds `f`: it returns `f` in the same memory, for every protocol. -/
theorem wp_read {γ : Type} {P : Proto Tgt γ} {t : ThreadId} {o : Nat} {f : Ptr}
    {Q : Ptr → (ThreadId → γ) → Mem → Nat → Prop} {G : ThreadId → γ} {m : Mem} {n : Nat}
    (hk : m.Knows (S.Slot o f)) (h : Q f G m n) : P.WP t (S.read o) Q G m n := by
  obtain ⟨r, rF, hh, hk⟩ := hk
  have he := (vtR_entry (vtp := S.vt.add o) (fns := [f]) (i := 0) Nat.zero_lt_one).sepL
    (R := fun _ => True)
  rw [show (S.vt.add o).add (8 * (0 : Nat)) = S.vt.add o by simp [Ptr.add]] at he
  -- a computation with a known run in the same memory
  have hrun : ∀ {α : Type} {x : MemM α} {v : α} {Q : α → (ThreadId → γ) → Mem → Nat → Prop},
      x.run m = pure (v, m) → Q v G m n → P.WP t (ConcM.liftMem x : ConcM Tgt α) Q G m n :=
    fun {α x v Q} hx hQ => WP.liftMem (fun e h => by rw [hx] at h; cases h)
      (fun a m' h => by rw [hx] at h; cases h; exact ⟨rfl, hQ⟩) fun h => by rw [hx] at h; cases h
  refine WP.bind (hrun (v := S.vt.add o) ?_ (hrun (load_const_step he (fun _ _ h => h) hh hk) h))
  obtain ⟨b, blk, bs, hqb, hblk, -, -, h0, hpos, -, hx⟩ := he m r rF hh hk
  obtain ⟨hlt, -⟩ := Array.getElem?_eq_some_iff.mp (hx (bs.size - 1) (by omega))
  have hvb : S.vt.block = some b := by simpa [Ptr.add] using hqb
  have hoff : (S.vt.add o).off = S.vt.off + o := by simp [Ptr.add]
  have := S.vt_nonneg
  exact ptrProject_add_run (inBounds_of hvb hblk S.vt_nonneg (by omega))
    (inBounds_of hqb hblk h0 (by omega))

end IoVtable

/-- The futex slots of one `Io` value (module doc). -/
structure IoFutexSlots (Tgt : Type) extends IoVtable where
  /-- The offsets of `futexWaitUncancelable` and `futexWake` in `Io.VTable`. -/
  offWait : Nat
  offWake : Nat
  /-- The program's call through a pointer of the slots' type (`userdata`, the word, the expected
  value or the greatest number of waiters). -/
  call : Ptr → Option Ptr × Ptr × BitVec 32 → ConcM Tgt Unit

/-- The slot `futexWait` of one `Io` value (module doc). -/
structure IoCancelSlot (Tgt : Type) extends IoVtable where
  /-- The offset of `futexWait` in `Io.VTable`. -/
  offWait : Nat
  /-- The program's call through a pointer of the slot's type with `.none` for the timeout
  (`userdata`, the word, the expected value). -/
  call : Ptr → Option Ptr × Ptr × BitVec 32 → ConcM Tgt (Except ErrName Unit)

namespace IoFutexSlots

variable {Tgt : Type} (S : IoFutexSlots Tgt)

/-- std's `Io.futexWaitUncancelable` and `Io.futexWake` (which returns at once for no waiter), on
the `u32` bits of the expected value. The `Io` argument is the value the slots are of. -/
def ops : IoFutexOps Tgt where
  wait _ p e := do S.call (← S.read S.offWait) (S.ud, p, e)
  wake _ p c := if c == 0 then pure () else do S.call (← S.read S.offWake) (S.ud, p, c)

/-- The two slots hold the functions `fw` and `fk`. -/
def Known (fw fk : Ptr) : FAssn := S.Slot S.offWait fw ⋆ S.Slot S.offWake fk

end IoFutexSlots

/-- std's `Io.futexWait`, on the `u32` bits of the expected value. -/
def IoCancelSlot.wait {Tgt : Type} (S : IoCancelSlot Tgt) (p : Ptr) (e : BitVec 32) :
    ConcM Tgt (Except ErrName Unit) := do S.call (← S.read S.offWait) (S.ud, p, e)

namespace IoFutexImpl

variable {Tgt : Type}

/-- **The functions `fw` and `fk` in the futex slots of `S` meet the contract `F`** (module doc). -/
structure Slots (F : IoFutexImpl Tgt) (S : IoFutexSlots Tgt) (fw fk : Ptr) : Prop where
  wait : ∀ p e, S.call fw (S.ud, p, e) = F.wait ⟨⟩ p e
  wake : ∀ p c, S.call fk (S.ud, p, c) = F.wake ⟨⟩ p c

/-- **The function `fc` in the `futexWait` slot of `S` meets the contract `F`**, called with no
timeout (module doc). -/
def CancelSlot (F : IoFutexImpl Tgt) (S : IoCancelSlot Tgt) (fc : Ptr) : Prop :=
  ∀ p e, S.call fc (S.ud, p, e) = F.waitCancelable ⟨⟩ p e

variable {F : IoFutexImpl Tgt} {γ : Type} {P : Proto Tgt γ} {t : ThreadId} {G : ThreadId → γ}
  {m : Mem} {n : Nat}

/-- **std's cancelable wait over every `Io` whose slot meets the contract** is the contract's: the
read of the slot, then the slot's function. -/
theorem CancelSlot.wp_wait {S : IoCancelSlot Tgt} {fc p : Ptr} {e : BitVec 32}
    {Q : Except ErrName Unit → (ThreadId → γ) → Mem → Nat → Prop} (hF : F.CancelSlot S fc)
    (hk : m.Knows (S.Slot S.offWait fc)) (h : P.WP t (F.waitCancelable ⟨⟩ p e) Q G m n) :
    P.WP t (S.wait p e) Q G m n :=
  WP.bind (S.wp_read hk (by rw [hF]; exact h))

namespace Slots

variable {S : IoFutexSlots Tgt} {fw fk : Ptr} {io : Io} {p : Ptr}
  {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}

/-- **std's uncancelable wait over every `Io` whose slots meet the contract** is the
contract's. -/
theorem wp_wait (hF : F.Slots S fw fk) (hk : m.Knows (S.Known fw fk)) {e : BitVec 32}
    (h : P.WP t (F.wait ⟨⟩ p e) Q G m n) : P.WP t (S.ops.wait io p e) Q G m n :=
  WP.bind (S.wp_read (hk.mono fun _ => sep_mono_right fun _ _ => trivial)
    (by rw [hF.wait]; exact h))

/-- **std's wake over every `Io` whose slots meet the contract** is the contract's, for a request
of at least one waiter. -/
theorem wp_wake (hF : F.Slots S fw fk) (hk : m.Knows (S.Known fw fk)) {c : BitVec 32}
    (hc : (c == 0) = false) (h : P.WP t (F.wake ⟨⟩ p c) Q G m n) :
    P.WP t (S.ops.wake io p c) Q G m n := by
  simp only [IoFutexSlots.ops, hc, Bool.false_eq_true, ↓reduceIte]
  exact WP.bind (S.wp_read (hk.mono fun _ h => sep_mono_right (fun _ _ => trivial) (sep_comm h))
    (by rw [hF.wake]; exact h))

variable {L : FLock γ} {K : FPrim γ} {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop}
  {r : Res}

/-- **std's wait at the lock's word, over every `Io` whose slots meet the contract**
(`IoFutexImpl.waitLock_wp`), by a thread whose part knows the slots. -/
theorem waitsLock (hF : F.Slots S fw fk) (hP : L.Fits K P U ok) (hcost : P.cost = none)
    (hc1 : L.c ≠ 1) (hpre : F.waitPre t r) (hk : r.Knows (S.Known fw fk)) :
    S.ops.WaitsLock L P ok t r :=
  fun _ _ _ _ _ _ hc hg hok hr hi h =>
    hF.wp_wait (hP.knows hk hr (by rw [hg]; decide) hi)
      (F.waitsLock hP hcost hc1 hpre _ hc hg hok hr hi h)

/-- **std's wake of one waiter at the lock's word, over every `Io` whose slots meet the
contract** (`IoFutexImpl.wakeLock_wp`), by a thread whose part knows the slots. -/
theorem wakesLock (hF : F.Slots S fw fk) (hP : L.Fits K P U ok) (hcost : P.cost = none)
    (hk : r.Knows (S.Known fw fk)) : S.ops.WakesLock L P ok t r :=
  fun _ _ _ _ _ _ hc hg hok hr hi h =>
    hF.wp_wake (hP.knows hk hr (by rw [hg]; decide) hi) rfl
      (F.wakesLock hP hcost _ hc hg hok hr hi h)

end Slots

end IoFutexImpl

end Zig
