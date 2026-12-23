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
thread's, `FLock.Fits.knows`). In such a memory the wrappers run as the contract's functions
(`Slots.agreesAt`, `CancelSlot.wp_wait`), so every rule of `IoFutexImpl` applies, for every protocol.
`IoMutexCode.lock_wp` and `unlock_wp` take the agreement, so std's `Io.Mutex` is proved over every
`Io` (`tests/roadmap/io-open`).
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

/-- **The read of a slot** that holds `f` gives `f` in the same memory: the code after it runs from
that memory. -/
theorem read_run {α : Type} {o : Nat} {f : Ptr} {k : Ptr → ConcM Tgt α} {m : Mem} {n : Nat}
    (h : m.Knows (S.Slot o f)) : (S.read o >>= k) n m = k f n m := by
  obtain ⟨r, rF, hh, hk⟩ := h
  have he := (vtR_entry (vtp := S.vt.add o) (fns := [f]) (i := 0) Nat.zero_lt_one).sepL
    (R := fun _ => True)
  rw [show (S.vt.add o).add (8 * (0 : Nat)) = S.vt.add o by simp [Ptr.add]] at he
  obtain ⟨b, blk, bs, hqb, hblk, -, -, h0, hpos, -, hx⟩ := he m r rF hh hk
  obtain ⟨hlt, -⟩ := Array.getElem?_eq_some_iff.mp (hx (bs.size - 1) (by omega))
  have hvb : S.vt.block = some b := by simpa [Ptr.add] using hqb
  have hoff : (S.vt.add o).off = S.vt.off + o := by simp [Ptr.add]
  have := S.vt_nonneg
  have h1 : (ptrProject S.vt (·.add o)).run m = pure (S.vt.add o, m) :=
    ptrProject_add_run (inBounds_of hvb hblk S.vt_nonneg (by omega))
      (inBounds_of hqb hblk h0 (by omega))
  have h2 : (load Ptr 8 (S.vt.add o)).run m = pure (f, m) :=
    load_const_step he (fun _ _ h => h) hh hk
  show (((CoN.leaf ((ptrProject S.vt (·.add o)).run m) : CoN Tgt _ n).bind _).bind _) = _
  rw [h1]
  show ((CoN.leaf ((load Ptr 8 (S.vt.add o)).run m) : CoN Tgt _ n).bind _) = _
  rw [h2]; rfl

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
    P.WP t (S.wait p e) Q G m n := by
  unfold Proto.WP at h ⊢
  rwa [show S.wait p e n m = F.waitCancelable ⟨⟩ p e n m from by
    rw [IoCancelSlot.wait, S.read_run hk, hF]]

/-- **std's wait and wake over every `Io` whose slots meet the contract are the contract's**, in
every memory that knows the slots: the read of the slot, then the slot's function. -/
theorem Slots.agreesAt {S : IoFutexSlots Tgt} {fw fk : Ptr} (hF : F.Slots S fw fk)
    (hk : m.Knows (S.Known fw fk)) : S.ops.AgreesAt F m := by
  refine ⟨fun _ p e n => ?_, fun _ p c n hc => ?_⟩
  · show ((S.read S.offWait : ConcM Tgt Ptr) >>= fun f => S.call f (S.ud, p, e)) n m = _
    rw [S.read_run (hk.mono fun _ => sep_mono_right fun _ _ => trivial), hF.wait]
  · simp only [IoFutexSlots.ops, hc, Bool.false_eq_true, ↓reduceIte]
    rw [S.read_run (hk.mono fun _ h => sep_mono_right (fun _ _ => trivial) (sep_comm h)), hF.wake]

end IoFutexImpl

end Zig
