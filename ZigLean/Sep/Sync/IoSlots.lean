import ZigLean.Sep.Sync.IoFutex
import ZigLean.Sep.Sync.LockSteps
import ZigLean.Sep.Iface.Dispatch
import ZigLean.Sep.Fsym.AutoWP

/-!
# The futex slots of a `std.Io` vtable (`IoFutexSlots`)

With `--io-model translated` a program's `Io` is std's `{userdata, vtable}`, and std's wrappers
`Io.futexWaitUncancelable` and `Io.futexWake` are translated: each reads a function pointer from
its slot of the vtable and calls it (`Table.callOr`: the program's functions of the slots' type,
then the environment, premise EXT-05). `IoFutexSlots` is that shape for one `Io` value, and
`IoFutexSlots.ops` its wait and wake as the operations of a code structure (`IoFutexOps`).

The slots' contract is `IoFutexImpl` (`ZigLean/Sep/Sync/IoFutex.lean`), with no change of its
statement: `F.Slots S fw fk` says that a call of the function `fw` with the `Io`'s userdata is
`F.wait`, and one of `fk` is `F.wake` (`F.CancelSlot S fc` the same for `futexWait` with no timeout).
The contract starts after the slot is read. The read itself needs the vtable: `S.Known fw fk` is the
persistent knowledge (`vtR`) that the two slots hold `fw` and `fk`, which the calling thread has in
its part of the protocol. A read of a `const` global changes no memory, so it is no step of the
protocol (`FLock.Fits.wp_constRead`).

`IoFutexSlots.waitsLock` and `wakesLock` are the lock rules of std's wrappers, for every `Io` whose
slots meet the contract. `IoMutexCode.lock_wp` and `unlock_wp_ops` take them, so std's `Io.Mutex` is
proved over every `Io` (`tests/roadmap/io-open`).
-/

namespace Zig

open Conc Proto FAssn

/-- The futex slots of one `Io` value (module doc). -/
structure IoFutexSlots (Tgt : Type) where
  /-- `io.userdata`. -/
  ud : Option Ptr
  /-- `io.vtable`. -/
  vt : Ptr
  vt_nonneg : 0 ≤ vt.off
  /-- The offsets of `futexWaitUncancelable` and `futexWake` in `Io.VTable`. -/
  offWait : Nat
  offWake : Nat
  /-- The program's call through a pointer of the slots' type (`userdata`, the word, the expected
  value or the greatest number of waiters). -/
  call : Ptr → Option Ptr × Ptr × BitVec 32 → ConcM Tgt Unit

namespace IoFutexSlots

variable {Tgt : Type} (S : IoFutexSlots Tgt)

/-- The function pointer in the slot at the offset `o`, as generated code reads it. -/
def read (o : Nat) : ConcM Tgt Ptr := do
  let q ← ConcM.liftMem (ptrProject S.vt (·.add o))
  ConcM.liftMem (load Ptr 8 q)

/-- std's `Io.futexWaitUncancelable` and `Io.futexWake` (which returns at once for no waiter), on
the `u32` bits of the expected value. The `Io` argument is the value the slots are of. -/
def ops : IoFutexOps Tgt where
  wait _ p e := do S.call (← S.read S.offWait) (S.ud, p, e)
  wake _ p c := if c == 0 then pure () else do S.call (← S.read S.offWake) (S.ud, p, c)

/-- The two slots hold the functions `fw` and `fk`. -/
def Known (fw fk : Ptr) : FAssn := vtR (S.vt.add S.offWait) [fw] ⋆ vtR (S.vt.add S.offWake) [fk]

end IoFutexSlots

/-- **The functions `fw` and `fk` in the futex slots of `S` meet the contract `F`** (module doc). -/
structure IoFutexImpl.Slots {Tgt : Type} (F : IoFutexImpl Tgt) (S : IoFutexSlots Tgt)
    (fw fk : Ptr) : Prop where
  wait : ∀ p e, S.call fw (S.ud, p, e) = F.wait ⟨⟩ p e
  wake : ∀ p c, S.call fk (S.ud, p, c) = F.wake ⟨⟩ p c

/-- Resource `r` has the persistent knowledge `P` (and anything else). -/
def Res.Knows (r : Res) (P : FAssn) : Prop := (P ⋆ fun _ => True) r

section Read

variable {Tgt γ : Type} {L : FLock γ} {K : FPrim γ} {P : Proto Tgt γ}
  {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop} {t : ThreadId}

/-- **A read of a `const` global by a live thread keeps the protocol** and the thread's ghost
value: a computation that returns `v` and leaves the memory as it is, from what the thread's part
knows. -/
theorem FLock.Fits.wp_constRead (hF : L.Fits K P U ok) {α : Type} {x : MemM α} {v : α}
    {Q : α → (ThreadId → γ) → Mem → Nat → Prop} {G : ThreadId → γ} {g : γ} {m : Mem} {d : Nat}
    (hi : P.inv (upd G t g) m) (hc : m.current = t) (hg : L.ph g ≠ .gone)
    (hx : ∀ m₁ rF, Holds m₁ (L.part g) rF → x.run m₁ = pure (v, m₁))
    (h : ∀ m', m'.current = t → P.inv (upd G t g) m' → Q v G m' d) :
    P.WP t (ConcM.liftMem x : ConcM Tgt α) Q G m d := by
  have ht : FTTotalTriple (· = L.part g) x (fun a => ⟪a = v⟫ ⋆ (· = L.part g)) :=
    FTTotalTriple.of_read fun m₁ r rF hh hr _ => hx m₁ rF (hr ▸ hh)
  refine hF.wp_liftPartLive hi hc hg ht.1 rfl (fun a m' r' _ hq hc' hi' => ?_) (.inr ht.2)
  obtain ⟨rfl, rfl⟩ := sep_lift.mp hq
  exact h m' hc' (by rwa [L.setPart_self] at hi')

/-- **The read of a slot** that holds `f`, by a live thread whose part knows it. -/
theorem IoFutexSlots.wp_read (S : IoFutexSlots Tgt) (hF : L.Fits K P U ok) {o : Nat} {f : Ptr}
    {Q : Ptr → (ThreadId → γ) → Mem → Nat → Prop} {G : ThreadId → γ} {g : γ} {m : Mem} {d : Nat}
    (hi : P.inv (upd G t g) m) (hc : m.current = t) (hg : L.ph g ≠ .gone)
    (hk : (L.part g).Knows (vtR (S.vt.add o) [f]))
    (h : ∀ m', m'.current = t → P.inv (upd G t g) m' → Q f G m' d) :
    P.WP t (S.read o) Q G m d := by
  have he := (vtR_entry (vtp := S.vt.add o) (fns := [f]) (i := 0) Nat.zero_lt_one).sepL
    (R := fun _ => True)
  rw [show (S.vt.add o).add (8 * (0 : Nat)) = S.vt.add o by simp [Ptr.add]] at he
  refine WP.bind (hF.wp_constRead hi hc hg (v := S.vt.add o) (fun m₁ rF hh => ?_)
    fun m₁ hc₁ hi₁ => hF.wp_constRead hi₁ hc₁ hg
      (fun m₂ rF hh => load_const_step he (fun _ _ h => h) hh hk) h)
  obtain ⟨b, blk, bs, hqb, hblk, -, -, h0, hpos, -, hx⟩ := he m₁ _ rF hh hk
  obtain ⟨hlt, -⟩ := Array.getElem?_eq_some_iff.mp (hx (bs.size - 1) (by omega))
  have hvb : S.vt.block = some b := by simpa [Ptr.add] using hqb
  have hoff : (S.vt.add o).off = S.vt.off + o := by simp [Ptr.add]
  have := S.vt_nonneg
  exact ptrProject_add_run (inBounds_of hvb hblk S.vt_nonneg (by omega))
    (inBounds_of hqb hblk h0 (by omega))

end Read

namespace IoFutexSlots

variable {Tgt : Type} {S : IoFutexSlots Tgt} {F : IoFutexImpl Tgt} {fw fk : Ptr} {γ : Type}
  {L : FLock γ} {K : FPrim γ} {P : Proto Tgt γ} {U : (ThreadId → γ) → Res → Mem → Prop}
  {ok : γ → Prop} {t : ThreadId} {r : Res}

theorem Known.wait (h : r.Knows (S.Known fw fk)) : r.Knows (vtR (S.vt.add S.offWait) [fw]) :=
  sep_mono_right (fun _ _ => trivial) (sep_assoc h)

theorem Known.wake (h : r.Knows (S.Known fw fk)) : r.Knows (vtR (S.vt.add S.offWake) [fk]) :=
  sep_mono_right (fun _ _ => trivial) (sep_assoc (sep_mono_left (fun _ => sep_comm) h))

/-- **std's wait at the lock's word, over every `Io` whose slots meet the contract**
(`IoFutexImpl.waitLock_wp`): the read of the slot, then the slot's function. -/
theorem waitsLock (hF : F.Slots S fw fk) (hP : L.Fits K P U ok) (hcost : P.cost = none)
    (hc1 : L.c ≠ 1) (hpre : F.waitPre t r) (hk : r.Knows (S.Known fw fk)) :
    S.ops.WaitsLock L P ok t r := by
  intro G m n g Q io hc hg hok hr hi h
  subst hr
  refine WP.bind (S.wp_read hP hi hc (by rw [hg]; decide) (Known.wait hk) fun m₁ hc₁ hi₁ => ?_)
  rw [hF.wait]
  exact F.waitLock_wp _ hP hcost hc1 rfl hc₁ hg hok hpre hi₁ h

/-- **std's wake of one waiter at the lock's word, over every `Io` whose slots meet the
contract** (`IoFutexImpl.wakeLock_wp`). -/
theorem wakesLock (hF : F.Slots S fw fk) (hP : L.Fits K P U ok) (hcost : P.cost = none)
    (hk : r.Knows (S.Known fw fk)) : S.ops.WakesLock L P ok t r := by
  intro G m n g Q io hc hg hok hr hi h
  subst hr
  show P.WP t (do S.call (← S.read S.offWake) (S.ud, L.ptr, 1)) Q G m n
  refine WP.bind (S.wp_read hP hi hc (by rw [hg]; decide) (Known.wake hk) fun m₁ hc₁ hi₁ => ?_)
  rw [hF.wake]
  exact F.wakeLock_wp _ hP hcost (by decide) hc₁ hg hok hi₁ h

end IoFutexSlots

end Zig
