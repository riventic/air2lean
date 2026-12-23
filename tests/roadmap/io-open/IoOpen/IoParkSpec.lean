import IoOpen.IoPark
import ZigLean.Conc.RunInv
import ZigLean.Sep.Sync.IoSlots
import ZigLean.Sep.Sync.IoFutexHand

/-!
# The cancelable futex wait of every `std.Io` (docs/interfaces.md, "std.Io")

`park` of `iopark.zig` under `--io-model translated`: std's `Io.futexWait` calls the `Io`'s
`futexWait` slot with `.none` for the timeout. `park_spec` proves it for every protocol that does
not read the scheduler's futex state and for **every `Io` whose slot meets the contract**
(`F.CancelSlot`): it returns `void` or `error.Canceled`, the latter only when a request was pending.

`hand_slot` is an environment that meets the contract. `wrong_error_no_slot` is one that does not:
its wait returns an error that is not `Canceled`.
-/

namespace IoOpen.IoParkSpec

open Zig Zig.Conc Zig.Conc.Proto IoOpen.IoPark

section Every

variable [Ext]

/-- The slot `futexWait` (at 96) of the `Io` value `v`, called with no timeout. -/
def slot (v : IoPark.Io) (hv : 0 ≤ v.vtable.off) : IoCancelSlot Tgt where
  toIoVtable := ⟨v.userdata, v.vtable, hv⟩
  offWait := 96
  call f a := extCall (Ext.call0 f a.1 a.2.1 a.2.2 .none)

variable (v : IoPark.Io) (hv : 0 ≤ v.vtable.off)

/-- `park`, through std's translated `Io.futexWait` and `Io.futexWaitTimeout`, is the slot's
wait. -/
theorem park_eq (p : Ptr) (e : BitVec 32) : park v p e = (slot v hv).wait p e := by
  simp only [park, Io_futexWait__anon_3817be9445db, Io_futexWaitTimeout__anon_e7b2900e549d, slot,
    IoCancelSlot.wait, IoVtable.read, StateT.run'_eq, StateT.run_bind, StateT.run_pure,
    CNorm.run_callMC, CNorm.run_callC, CNorm.run_liftM, bind_assoc, pure_bind, map_bind, map_pure,
    bind_pure, extCall]
  rfl

/-- **`park` for every `Io`** whose `futexWait` slot meets the contract: the rule
`IoFutexImpl.waitCancelableSched_wp`, in a memory that knows the slot. -/
theorem park_spec {F : IoFutexImpl Tgt} {fc : Ptr} (hF : F.CancelSlot (slot v hv) fc) {γ : Type}
    {P : Proto Tgt γ} {p : Ptr} {e : BitVec 32} {t : ThreadId} {G : ThreadId → γ} {m : Mem} {n : Nat}
    {g : γ} (hk : m.Knows ((slot v hv).Slot 96 fc))
    (hcost : P.cost = none) (hns : P.strict = false) (hc : m.current = t) (hi : P.inv (upd G t g) m)
    (hkeep : ∀ G₁ m₁ m₂, G₁ t = g → P.inv G₁ m₁ → m₁.SchedOnly m₂ → P.inv G₁ m₂)
    (hadm : ∀ G₁ m₁ m₂, G₁ t = g → P.inv G₁ m₁ → F.Admin t m₁ m₂ → P.inv G₁ m₂)
    (hbytes : ∀ G₁ m₁, G₁ t = g → P.inv G₁ m₁ →
      ∃ w : BitVec 32, ∀ b, p.block = some b → curBytes m₁ b p.off.toNat 4 = Enc.encode w)
    (hread : ∀ G₁ m₁ m₂ bid blk o, G₁ t = g → P.inv G₁ m₁ → m₁.current = t →
      m₁.access p 4 4 = pure (bid, blk, o) →
      ((recordAccess bid o 4 .atomicRead).run m₁).run = some (.ok ((), m₂)) → P.inv G₁ m₂) :
    P.WP t (park v p e) (fun r G₁ m' d => d ≤ n ∧ m'.current = t ∧ P.inv (upd G₁ t g) m' ∧
      (r = .ok () ∨ r = .error "Canceled" ∧ ∃ G₀ m₀, P.inv (upd G₀ t g) m₀ ∧ F.Pending t m₀))
      G m n := by
  rw [park_eq v hv]
  exact hF.wp_wait hk (F.waitCancelableSched_wp ⟨⟩ hcost hns hc hi hkeep hadm hbytes hread
    fun _ hd _ _ _ hc' hi' hr => ⟨hd, hc', hi', hr⟩)

end Every

/-- The environment whose function at `fc` is the hand model's cancelable wait with no timeout
(`IoFutexImpl.hand`, transitional). -/
@[reducible] def handExt (fc : Ptr) : Ext where
  call0 f _ p e
    | .none => if f == fc then IoFutexImpl.hand.waitCancelable ⟨⟩ p e else throw .illegal
    | _ => throw .illegal

theorem hand_slot (fc : Ptr) (v : IoPark.Io) (hv : 0 ≤ v.vtable.off) :
    letI := handExt fc
    IoFutexImpl.hand.CancelSlot (slot v hv) fc := fun p e => by
  show extCall (if fc == fc then _ else _) = _
  rw [ite_eq_left (beq_self_eq_true _)]; rfl

/-- **No contract covers a wait that returns an error other than `Canceled`**: at the protocol
without an invariant and a word at no block, the contract's rule bounds what the wait returns. -/
theorem wrong_error_no_slot (F : IoFutexImpl Tgt) (S : IoCancelSlot Tgt) (fc : Ptr)
    (h : ∀ p e, S.call fc (S.ud, p, e) = pure (.error "Timeout")) : ¬ F.CancelSlot S fc := fun hF => by
  have hw := F.waitCancelableSched_wp (γ := Unit)
    (P := { inv := fun _ _ => True, init := fun _ _ => True, fin := fun _ => True })
    (p := ⟨none, 0⟩) (e := 0) (t := 0) (G := fun _ => ()) (m := { (mem0 .fresh) with current := 0 })
    (n := 0) (g := ()) (Q := fun r _ _ _ => r = .ok () ∨ r = .error "Canceled") ⟨⟩ rfl rfl rfl trivial
    (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ => ⟨0, fun b hb => by cases hb⟩) (fun _ _ _ _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ hr => hr.imp id And.left)
  rw [← hF, h] at hw
  rcases WP.pure_inv hw with h | h <;> simp at h

end IoOpen.IoParkSpec
