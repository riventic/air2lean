import ZigLean.Sep.Sync.IoFutex
import ZigLean.Sep.Iface.Dispatch
import ZigLean.Sep.Fsym.AutoWP

/-!
# The futex slots of a `std.Io` vtable (`IoFutexSlots`, `IoCancelSlot`)

With `--io-model translated` a program's `Io` is std's `{userdata, vtable}`, and std's wrappers
`Io.futexWaitUncancelable`, `Io.futexWait` and `Io.futexWake` are translated: each reads a function
pointer from its slot of the vtable and calls it (`Table.callOr`: the program's functions of the
slots' type, then the environment, premise EXT-05). `IoFutexSlots` is that shape for one `Io` value
(`IoVtable`), and `IoFutexSlots.ops` the wait and wake of a program's `Io` values as the operations
of a code structure (`IoFutexOps`). `IoCancelSlot` is the shape of the cancelable wait with no
timeout; a program that does not call it needs no contract of it. `IoTimedSlot` is the same slot with
the timeout as an argument.

The slots' contract is `IoFutexImpl` (`ZigLean/Sep/Sync/IoFutex.lean`), with no change of its
statement: `F.Slots S fw fk V` says that a call of the function `fw` with the `Io`'s userdata is
`F.wait`, and one of `fk` is `F.wake`; `F.CancelSlot S fc V` that one of `fc` with `.none` for the
timeout is `F.waitCancelable`; `TimedSlot W S fc V` that one of `fc` with any timeout is the wait
`W` of `F` (`IoFutexImpl.TimedWord`), which a program that passes a timeout asks for.

Each is an equality in every memory that has the persistent knowledge `V` (`emp` for none). A slot
function may check its userdata before it waits, and then it is the wait only where that pointer is
valid: `Io.Threaded`'s casts it to `*Threaded` (`tests/roadmap/io-threaded`, `Sched.slot_ne`). `V`
is part of the environment, next to the slots.

The contract starts after the slot is read. The read itself needs the vtable: `S.Known fw fk` is the
persistent knowledge (`vtR`) that the two slots hold `fw` and `fk`. A read of a `const` global
changes no memory, so it is no step of a protocol: a rule needs only that the memory at the call
has the knowledge (`Mem.Knows`), which some part of the protocol's resources has (for one, the
calling thread's, `FLock.Fits.knows`). In such a memory the wrappers run as the contract's functions
(`Slots.agreesAt`, `CancelSlot.wp_wait`), so every rule of `IoFutexImpl` applies, for every protocol.

`F.Env S io` is that as the environment of a lock-family contract (`MutexImpl.env`): the slots of
`io` hold two functions that meet `F`. With it std's `Io.Mutex` is a `MutexImpl` over every `Io`
(`IoMutexCode.implOf` with `env_agreesAt`; `tests/roadmap/io-open`). A program has the environment
from its start when a `const` global of its holds the vtable (`IoFutexSlots.known_of_global` with
`Slots.env`; `Enc.record_field` reads a field of the vtable's struct).
-/

namespace Zig

open Conc Proto FAssn

/-- Resource `r` has the persistent knowledge `P` (and anything else). -/
def Res.Knows (r : Res) (P : FAssn) : Prop := (P ⋆ fun _ => True) r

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
  exact .of_holds hh (sep_assoc (⟨_, _, hd, rfl, by rw [hr]; exact hk, trivial⟩ :
    ((A ⋆ fun _ => True) ⋆ fun _ => True) (rsum (L.part g) (L.held g))))

/-- A step that gives `v` in the same memory: the code after it runs from that memory. -/
theorem Conc.ConcM.liftMem_run_bind {Tgt α β : Type} {x : MemM α} {v : α} {m : Mem} {n : Nat}
    (h : x.run m = pure (v, m)) (k : α → ConcM Tgt β) : (ConcM.liftMem x >>= k) n m = k v n m := by
  show ((CoN.leaf (x.run m) : CoN Tgt _ n).bind _) = _
  rw [h]; rfl

/-- One `std.Io` value. -/
structure IoVtable where
  /-- `io.userdata`. -/
  ud : Option Ptr
  /-- `io.vtable`. -/
  vt : Ptr

namespace IoVtable

variable {Tgt : Type} (S : IoVtable)

/-- The function pointer in the slot at the offset `o`, as generated code reads it. -/
def read (o : Nat) : ConcM Tgt Ptr := do
  let q ← ConcM.liftMem (ptrProject S.vt (·.add o))
  ConcM.liftMem (load Ptr 8 q)

/-- The slot at the offset `o` holds the function `f`, in the block that the vtable's pointer
points into (`0 ≤ vt.off`: the read of a slot forms the slot's address from it). -/
def Slot (o : Nat) (f : Ptr) : FAssn := ⟪0 ≤ S.vt.off⟫ ⋆ vtR (S.vt.add o) [f]

theorem slot_persistent (o : Nat) (f : Ptr) : Persistent (S.Slot o f) :=
  Persistent.lift.sep Persistent.vtR

/-- **The read of a slot** that holds `f` gives `f` in the same memory: the code after it runs from
that memory. -/
theorem read_run {α : Type} {o : Nat} {f : Ptr} {k : Ptr → ConcM Tgt α} {m : Mem} {n : Nat}
    (h : m.Knows (S.Slot o f)) : (S.read o >>= k) n m = k f n m := by
  obtain ⟨_, hv, -⟩ := h.left
  have he := Mem.Knows.const (p := S.vt.add o) (a := 8) (v := f) (by decide) h.right.left
  have h2 : (load Ptr 8 (S.vt.add o)).run m = pure (f, m) := load_const_run he
  obtain ⟨b, blk, bs, hqb, hblk, -, -, h0, hpos, -, hx⟩ := he
  obtain ⟨hlt, -⟩ := Array.getElem?_eq_some_iff.mp (hx (bs.size - 1) (by omega))
  have hvb : S.vt.block = some b := by simpa [Ptr.add] using hqb
  have hoff : (S.vt.add o).off = S.vt.off + o := by simp [Ptr.add]
  have hv := hv.1
  have h1 : (ptrProject S.vt (·.add o)).run m = pure (S.vt.add o, m) :=
    ptrProject_add_run (inBounds_of hvb hblk hv (by omega))
      (inBounds_of hqb hblk h0 (by omega))
  rw [read, bind_assoc, ConcM.liftMem_run_bind h1, ConcM.liftMem_run_bind h2]

end IoVtable

/-- The futex slots of one `Io` value (module doc). -/
structure IoFutexSlots (Tgt : Type) extends IoVtable where
  /-- The offsets of `futexWaitUncancelable` and `futexWake` in `Io.VTable`. -/
  offWait : Nat
  offWake : Nat
  /-- The program's call through a pointer of the slots' type (`userdata`, the word, the expected
  value or the greatest number of waiters). -/
  call : Ptr → Option Ptr × Ptr × BitVec 32 → ConcM Tgt Unit

/-- The slot `futexWait` of one `Io` value, called with a timeout of the type `T` (module doc). -/
structure IoTimedSlot (Tgt T : Type) extends IoVtable where
  /-- The offset of `futexWait` in `Io.VTable`. -/
  offWait : Nat
  /-- The program's call through a pointer of the slot's type (`userdata`, the word, the expected
  value, the timeout). -/
  call : Ptr → Option Ptr × Ptr × BitVec 32 × T → ConcM Tgt (Except ErrName Unit)

/-- The slot `futexWait` of one `Io` value (module doc). -/
structure IoCancelSlot (Tgt : Type) extends IoVtable where
  /-- The offset of `futexWait` in `Io.VTable`. -/
  offWait : Nat
  /-- The program's call through a pointer of the slot's type with `.none` for the timeout
  (`userdata`, the word, the expected value). -/
  call : Ptr → Option Ptr × Ptr × BitVec 32 → ConcM Tgt (Except ErrName Unit)

namespace IoFutexSlots

variable {Tgt ι : Type}

/-- std's `Io.futexWaitUncancelable` and `Io.futexWake` (which returns at once for no waiter), on
the `u32` bits of the expected value, for the slots `S io` of each `Io` value `io`. -/
def ops (S : ι → IoFutexSlots Tgt) : IoFutexOps Tgt ι where
  wait io p e := do (S io).call (← (S io).read (S io).offWait) ((S io).ud, p, e)
  wake io p c :=
    if c == 0 then pure () else do (S io).call (← (S io).read (S io).offWake) ((S io).ud, p, c)

/-- The two slots hold the functions `fw` and `fk`. -/
def Known (S : IoFutexSlots Tgt) (fw fk : Ptr) : FAssn := S.Slot S.offWait fw ⋆ S.Slot S.offWake fk

end IoFutexSlots

/-- std's `Io.futexWait`, on the `u32` bits of the expected value. -/
def IoCancelSlot.wait {Tgt : Type} (S : IoCancelSlot Tgt) (p : Ptr) (e : BitVec 32) :
    ConcM Tgt (Except ErrName Unit) := do S.call (← S.read S.offWait) (S.ud, p, e)

/-- std's `Io.futexWaitTimeout`, on the `u32` bits of the expected value. -/
def IoTimedSlot.wait {Tgt T : Type} (S : IoTimedSlot Tgt T) (to : T) (p : Ptr) (e : BitVec 32) :
    ConcM Tgt (Except ErrName Unit) := do S.call (← S.read S.offWait) (S.ud, p, e, to)

namespace IoFutexImpl

variable {Tgt : Type}

/-- **The functions `fw` and `fk` in the futex slots of `S` meet the contract `F`** in every memory
that knows `V` (module doc). -/
structure Slots (F : IoFutexImpl Tgt) (S : IoFutexSlots Tgt) (fw fk : Ptr)
    (V : FAssn := FAssn.emp) : Prop where
  wait : ∀ m, m.Knows V → ∀ p e n, S.call fw (S.ud, p, e) n m = F.wait ⟨⟩ p e n m
  wake : ∀ m, m.Knows V → ∀ p c n, S.call fk (S.ud, p, c) n m = F.wake ⟨⟩ p c n m
  persistent : Persistent V := by exact Persistent.emp

/-- **The function `fc` in the `futexWait` slot of `S` meets the contract `F`**, called with no
timeout, in every memory that knows `V` (module doc). -/
structure CancelSlot (F : IoFutexImpl Tgt) (S : IoCancelSlot Tgt) (fc : Ptr)
    (V : FAssn := FAssn.emp) : Prop where
  wait : ∀ m, m.Knows V → ∀ p e n,
    S.call fc (S.ud, p, e) n m = F.waitCancelable ⟨⟩ p e n m
  persistent : Persistent V := by exact Persistent.emp

variable {F : IoFutexImpl Tgt} {γ : Type} {P : Proto Tgt γ} {t : ThreadId} {G : ThreadId → γ}
  {m : Mem} {n : Nat} {V : FAssn}

/-- **std's cancelable wait over every `Io` whose slot meets the contract** is the contract's: the
read of the slot, then the slot's function. -/
theorem CancelSlot.wp_wait {S : IoCancelSlot Tgt} {fc p : Ptr} {e : BitVec 32}
    {Q : Except ErrName Unit → (ThreadId → γ) → Mem → Nat → Prop} (hF : F.CancelSlot S fc V)
    (hv : m.Knows V) (hk : m.Knows (S.Slot S.offWait fc))
    (h : P.WP t (F.waitCancelable ⟨⟩ p e) Q G m n) : P.WP t (S.wait p e) Q G m n := by
  unfold Proto.WP at h ⊢
  rwa [show S.wait p e n m = F.waitCancelable ⟨⟩ p e n m from by
    rw [IoCancelSlot.wait, S.read_run hk, hF.wait m hv]]

/-- **std's wait and wake over every `Io` whose slots meet the contract are the contract's**, in
every memory that knows the slots: the read of the slot, then the slot's function. -/
theorem Slots.agreesAt {ι : Type} {S : ι → IoFutexSlots Tgt} {io : ι} {fw fk : Ptr}
    (hF : F.Slots (S io) fw fk V) (hv : m.Knows V) (hk : m.Knows ((S io).Known fw fk)) :
    (IoFutexSlots.ops S).AgreesAt F io m := by
  refine ⟨fun p e n => ?_, fun p c n hc => ?_⟩
  · show (((S io).read (S io).offWait : ConcM Tgt Ptr) >>= fun f =>
      (S io).call f ((S io).ud, p, e)) n m = _
    rw [(S io).read_run hk.left, hF.wait m hv]
  · simp only [IoFutexSlots.ops, hc, Bool.false_eq_true, ↓reduceIte]
    rw [(S io).read_run hk.right, hF.wake m hv]

/-! ## The environment of code that calls through the slots -/

section Env

variable (F) {ι : Type} (S : ι → IoFutexSlots Tgt)

/-- **The slots of `io` hold two functions that meet the contract `F`** (module doc): the
environment of a lock-family contract over std's wrappers. -/
def Env (io : ι) : FAssn :=
  fun r => ∃ fw fk V, F.Slots (S io) fw fk V ∧ (V ⋆ (S io).Known fw fk) r

theorem env_persistent (io : ι) : Persistent (F.Env S io) := fun r ⟨_, _, _, hF, h⟩ =>
  (hF.persistent.sep (((S io).slot_persistent _ _).sep ((S io).slot_persistent _ _))) r h

variable {F S} {io : ι}

/-- The slots' functions, once known with what they need, are the environment. -/
theorem Slots.env {fw fk : Ptr} (hF : F.Slots (S io) fw fk V) (hv : m.Knows V)
    (hk : m.Knows ((S io).Known fw fk)) : m.Knows (F.Env S io) :=
  (Mem.Knows.sep hF.persistent hv hk).mono fun _ h => ⟨fw, fk, V, hF, h⟩

/-- In every memory that knows the environment, std's wrappers are the implementation's
operations. -/
theorem env_agreesAt (hk : m.Knows (F.Env S io)) : (IoFutexSlots.ops S).AgreesAt F io m := by
  obtain ⟨r, ⟨fw, fk, V, hF, h⟩, hr⟩ := hk
  have hk : m.Knows (V ⋆ (S io).Known fw fk) := ⟨r, h, hr⟩
  exact hF.agreesAt hk.left hk.right

variable (F) in
/-- **The `futexWait` slot of `io` holds a function that meets the contract `F`**, called with no
timeout: the environment of a cancelable wait's contract over std's wrapper. -/
def CancelEnv (Sc : ι → IoCancelSlot Tgt) (io : ι) : FAssn :=
  fun r => ∃ fc V, F.CancelSlot (Sc io) fc V ∧ (V ⋆ (Sc io).Slot (Sc io).offWait fc) r

theorem cancelEnv_persistent (Sc : ι → IoCancelSlot Tgt) (io : ι) :
    Persistent (F.CancelEnv Sc io) := fun r ⟨_, _, hF, h⟩ =>
  (hF.persistent.sep ((Sc io).slot_persistent _ _)) r h

variable {Sc : ι → IoCancelSlot Tgt}

/-- The slot's function, once known with what it needs, is the environment. -/
theorem CancelSlot.env {fc : Ptr} (hF : F.CancelSlot (Sc io) fc V) (hv : m.Knows V)
    (hk : m.Knows ((Sc io).Slot (Sc io).offWait fc)) : m.Knows (F.CancelEnv Sc io) :=
  (Mem.Knows.sep hF.persistent hv hk).mono fun _ h => ⟨fc, V, hF, h⟩

/-- In a memory that knows the environment, std's wrapper is the implementation's wait. -/
theorem cancelEnv_wait (hk : m.Knows (F.CancelEnv Sc io)) (p : Ptr) (e : BitVec 32) (n : Nat) :
    (Sc io).wait p e n m = F.waitCancelable ⟨⟩ p e n m := by
  obtain ⟨r, ⟨fc, V, hF, h⟩, hr⟩ := hk
  have hk : m.Knows (V ⋆ (Sc io).Slot (Sc io).offWait fc) := ⟨r, h, hr⟩
  rw [IoCancelSlot.wait, (Sc io).read_run hk.right, hF.wait m hk.left]

/-! ### The slot with a timeout -/

variable {T : Type} {expires Ok : T → Prop} {C : FAssn} (W : F.TimedWord T expires Ok C)

/-- **The function `fc` in the `futexWait` slot of `S` meets the contract `W`** for every timeout,
in every memory that knows `V` (module doc). -/
structure TimedSlot (S : IoTimedSlot Tgt T) (fc : Ptr) (V : FAssn := FAssn.emp) : Prop where
  wait : ∀ m, m.Knows V → ∀ to p e n, S.call fc (S.ud, p, e, to) n m = W.wait to ⟨⟩ p e n m
  persistent : Persistent V := by exact Persistent.emp

/-- **The `futexWait` slot of `io` holds a function that meets the contract `W`**: the environment
of the contract of a wait with a timeout over std's wrapper. -/
def TimedEnv (St : ι → IoTimedSlot Tgt T) (io : ι) : FAssn :=
  fun r => ∃ fc V, TimedSlot W (St io) fc V ∧ (V ⋆ (St io).Slot (St io).offWait fc) r

theorem timedEnv_persistent (St : ι → IoTimedSlot Tgt T) (io : ι) :
    Persistent (TimedEnv W St io) := fun r ⟨_, _, hF, h⟩ =>
  (hF.persistent.sep ((St io).slot_persistent _ _)) r h

variable {W} {St : ι → IoTimedSlot Tgt T}

/-- The slot's function, once known with what it needs, is the environment. -/
theorem TimedSlot.env {fc : Ptr} (hF : TimedSlot W (St io) fc V) (hv : m.Knows V)
    (hk : m.Knows ((St io).Slot (St io).offWait fc)) : m.Knows (TimedEnv W St io) :=
  (Mem.Knows.sep hF.persistent hv hk).mono fun _ h => ⟨fc, V, hF, h⟩

/-- In a memory that knows the environment, std's wrapper is the implementation's wait. -/
theorem timedEnv_wait (hk : m.Knows (TimedEnv W St io)) (to : T) (p : Ptr) (e : BitVec 32)
    (n : Nat) : (St io).wait to p e n m = W.wait to ⟨⟩ p e n m := by
  obtain ⟨r, ⟨fc, V, hF, h⟩, hr⟩ := hk
  have hk : m.Knows (V ⋆ (St io).Slot (St io).offWait fc) := ⟨r, h, hr⟩
  rw [IoTimedSlot.wait, (St io).read_run hk.right, hF.wait m hk.left]

end Env

end IoFutexImpl

/-! ## The userdata of a slot function

A slot function gets its implementation back with `@ptrCast(@alignCast(userdata))`, which checks
that the address is not 0 and is a multiple of the alignment. It loads nothing. -/

/-- The address of `p` is known: a multiple of `a`, not 0, and a machine word. -/
def ptrAligned (p : Ptr) (a : Nat) : FAssn := FAssn.ex fun (bA : BlockId × Nat) =>
  ⟪p.block = some bA.1 ∧ 0 < (bA.2 : Int) + p.off ∧ ((bA.2 : Int) + p.off) % (a : Int) = 0 ∧
    (bA.2 : Int) + p.off < 2 ^ 64⟫ ⋆ known bA.1 bA.2

theorem ptrAligned_persistent (p : Ptr) (a : Nat) : Persistent (ptrAligned p a) :=
  .ex fun _ => Persistent.lift.sep .known

/-- The address that the memory knows; the pointer is not `undefined`. -/
theorem ptrAligned.run {p : Ptr} {a : Nat} {m : Mem} (h : m.Knows (ptrAligned p a)) :
    p.isUndef = false ∧
    ∃ x : Int, 0 < x ∧ x % (a : Int) = 0 ∧ x < 2 ^ 64 ∧ (ptrAddr p).run m = pure (x, m) := by
  obtain ⟨r, ⟨⟨b, A⟩, h⟩, hk⟩ := h
  obtain ⟨⟨hb, h0, ha, hl⟩, -, hkn, -⟩ := sep_lift.mp h
  obtain ⟨blk, hblk, rfl⟩ := hk (.addr b A) (by rw [hkn]; rfl)
  obtain ⟨_, off⟩ := p
  cases hb
  exact ⟨rfl, _, h0, ha, hl, ptrAddr_run hblk off⟩

/-- **The userdata check of a slot function passes** where the memory knows the address: a
`@ptrCast(@alignCast(userdata))` to a type with the alignment 8 runs on in the same memory. -/
theorem ptrAligned.check8 {Tgt α : Type} {p : Ptr} {m : Mem} {n : Nat}
    (h : m.Knows (ptrAligned p 8)) : ∃ x : BitVec 64, (x != 0) = true ∧ (x &&& 7 == 0) = true ∧
      (∀ k : BitVec 64 → ConcM Tgt α,
        (ConcM.liftMem (do pure (BitVec.ofInt 64 (← optPtrAddr (some p)))) >>= k) n m = k x n m) ∧
      ∀ k : Unit → ConcM Tgt α, (ConcM.liftMem (checkAlign 8 p) >>= k) n m = k () n m := by
  obtain ⟨hu, x, h0, h8, hl, hr⟩ := ptrAligned.run h
  obtain ⟨y, rfl⟩ := Int.eq_ofNat_of_zero_le (Int.le_of_lt h0)
  have hy : y < 2 ^ 64 := by omega
  have ht : (BitVec.ofInt 64 (y : Int)).toNat = y := by
    rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hy]
  refine ⟨BitVec.ofInt 64 y, bne_iff_ne.mpr fun e => ?_, beq_iff_eq.mpr (BitVec.eq_of_toNat_eq ?_),
    fun k => ?_, fun k => ?_⟩
  · rw [e] at ht; simp at ht; omega
  · rw [BitVec.toNat_and, ht]
    show y &&& 2 ^ 3 - 1 = 0
    rw [Nat.and_two_pow_sub_one_eq_mod]; omega
  · have h1 : (do pure (BitVec.ofInt 64 (← optPtrAddr (some p))) : MemM (BitVec 64)).run m =
        pure (BitVec.ofInt 64 y, m) := by
      show (ptrAddr p >>= fun a => pure (BitVec.ofInt 64 a) : MemM _).run m = _
      rw [StateT.run_bind, hr]; rfl
    exact ConcM.liftMem_run_bind h1 k
  · have h1 : (checkAlign 8 p).run m = pure ((), m) := by
      simp only [checkAlign, hu, Bool.false_eq_true, ↓reduceIte]
      rw [StateT.run_bind, hr, pure_bind]
      have : ((y : Int) % (8 : Nat) != 0) = false := by simpa using h8
      simp only [this]; rfl
    exact ConcM.liftMem_run_bind h1 k

/-- The address of a program's global is known from the start. -/
theorem ptrAligned.of_global {σ : Placement} {gs : List (Array Byte × Nat × BlockKind)} {j a : Nat}
    {bs : Array Byte} {k : BlockKind} (hfit : Mem.GlobalsFit gs) (hj : gs[j]? = some (bs, a, k))
    (ha : 0 < a) : (Mem.ofGlobals σ gs).Knows (ptrAligned ⟨some j, 0⟩ a) := by
  obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.mp hj
  obtain ⟨A, h0, hA, hb⟩ := Mem.ofGlobals_block σ gs j hlt
  have hl := Mem.ofGlobals_liveBounded σ gs hfit j _ hb rfl
  rw [he] at hA
  have hA := hA ha
  have hk : (Mem.ofGlobals σ gs).Knows (known j A) :=
    ⟨⟨_, _, _⟩, ⟨rfl, rfl, rfl⟩, Know.sub_single ⟨_, hb, rfl⟩⟩
  refine hk.mono fun r h => ⟨(j, A), sep_lift.mpr ⟨⟨rfl, ?_, ?_, ?_⟩, h⟩⟩
  · simpa using h0
  · simp only [Int.add_zero]; exact_mod_cast hA
  · simp only at hl ⊢; omega

/-! ## A vtable in a `const` global -/

/-- **A struct's encoding has each field's bytes at its offset**: field `i`, of lawful fields that
fit and do not overlap, reads back its value. -/
theorem Enc.record_field {σ τ α : Type} {size align : Nat} {toFields : σ → τ} {ofFields : τ → σ}
    {ps : Enc.Parts τ} [Enc α] [LawfulEnc α] (hl : ps.Lawful)
    (hok : LayoutOk size ps.ranges = true) {v : σ} {i o : Nat} {a : α}
    (hi : (ps.parts (toFields v))[i]? = some (o, Enc.encode a)) :
    Enc.decode (((Enc.record size align toFields ofFields ps).encode v).extract o
      (o + Enc.size α)) = pure a := by
  obtain ⟨_, he⟩ := List.getElem?_eq_some_iff.mp hi
  have hL : ps.parts (toFields v) = (ps.parts (toFields v)).take i ++
      (o, Enc.encode a) :: (ps.parts (toFields v)).drop (i + 1) := by
    rw [← he, List.getElem_cons_drop, List.take_append_drop]
  have h : LayoutOk size (partSizes (ps.parts (toFields v))) = true := by
    rw [(hl.readsBack _).partSizes_parts]; exact hok
  rw [hL] at h
  rw [Enc.record_encode, hL, ← LawfulEnc.size_encode a, fields_extract h, LawfulEnc.decode_encode]

section Global

variable {σ : Placement} {gs : List (Array Byte × Nat × BlockKind)} {j v a : Nat}
  {bs : Array Byte} (hj : gs[j]? = some (bs, a, .constGlobal)) (ha0 : 0 < a) (ha : 8 ∣ a)

include hj ha0 ha

/-- A program that starts with the globals `gs` knows the slot at `o` of a vtable at the offset `v`
of the 8-aligned `const` global `j`, whose bytes there are the function `f`. -/
theorem IoVtable.slot_of_global {S : IoVtable} {o : Nat} {f : Ptr} (hvt : S.vt = ⟨some j, v⟩)
    (ho : (v + o) % 8 = 0) (hs : v + o + 8 ≤ bs.size)
    (hf : Enc.decode (bs.extract (v + o) (v + o + 8)) = pure f) :
    (Mem.ofGlobals σ gs).Knows (S.Slot o f) := by
  obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.mp hj
  obtain ⟨A, -, hA, hsub⟩ := Mem.ofGlobals_kn σ gs hlt (by rw [he])
  rw [he] at hA hsub
  have hA8 : A % 8 = 0 :=
    Nat.mod_eq_zero_of_dvd (Nat.dvd_trans ha (Nat.dvd_of_mod_eq_zero (hA ha0)))
  have hoff : (S.vt.add o).off.toNat = v + o := by rw [hvt]; simp [Ptr.add]; omega
  obtain ⟨k, hk', hv⟩ := vtR_know (b := j) (A := A) (fns := [f]) (vtp := S.vt.add o)
    (bs := bs.extract (v + o) (v + o + 8)) (by rw [hvt]; rfl)
    (by rw [hvt]; simp [Ptr.add]; omega) (by rw [hoff]; omega) (by simp; omega) (by
      intro i hi
      obtain rfl : i = 0 := by simp at hi; omega
      rw [Array.extract_extract, Nat.min_eq_left (by omega)]
      exact hf)
  refine .sep .lift ⟨rnil, ⟨by rw [hvt]; exact Int.natCast_nonneg v, rfl, rfl, rfl⟩,
    Know.sub_none _⟩ ⟨_, hv, fun fact h => hsub fact ?_⟩
  rcases hk' fact h with rfl | ⟨i, hi, rfl⟩
  · exact .inl rfl
  · simp only [Array.size_extract] at hi
    exact .inr ⟨v + o + i, by simp only; omega, by rw [hoff]; simp [Array.getElem_extract]⟩

/-- **A vtable in a `const` global whose futex slots hold `fw` and `fk`** (`slot_of_global`). With
functions that meet a contract this is the environment (`IoFutexImpl.Slots.env`). -/
theorem IoFutexSlots.known_of_global {Tgt : Type} {S : IoFutexSlots Tgt} {fw fk : Ptr}
    (hvt : S.vt = ⟨some j, v⟩) (how : (v + S.offWait) % 8 = 0) (hok : (v + S.offWake) % 8 = 0)
    (hsw : v + S.offWait + 8 ≤ bs.size) (hsk : v + S.offWake + 8 ≤ bs.size)
    (hw : Enc.decode (bs.extract (v + S.offWait) (v + S.offWait + 8)) = pure fw)
    (hk : Enc.decode (bs.extract (v + S.offWake) (v + S.offWake + 8)) = pure fk) :
    (Mem.ofGlobals σ gs).Knows (S.Known fw fk) :=
  .sep (S.slot_persistent _ _) (IoVtable.slot_of_global hj ha0 ha hvt how hsw hw)
    (IoVtable.slot_of_global hj ha0 ha hvt hok hsk hk)

end Global

end Zig
