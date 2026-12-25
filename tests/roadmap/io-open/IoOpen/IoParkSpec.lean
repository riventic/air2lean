import IoOpen.IoPark
import ZigLean.Conc.RunInv
import ZigLean.Sep.Sync.IoSlots
import ZigLean.Sep.Sync.IoFutexHand
import ZigLean.Sep.Sync.IoFutexOwned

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
open scoped Zig.FAssn

section Every

variable [Ext]

/-- The slot `futexWait` (at 96) of the `Io` value `v`, called with no timeout. -/
def slot (v : IoPark.Io) : IoCancelSlot Tgt where
  toIoVtable := ⟨v.userdata, v.vtable⟩
  offWait := 96
  call f a := extCall (Ext.call0 f a.1 a.2.1 a.2.2 .none)

variable (v : IoPark.Io)

/-- `park`, through std's translated `Io.futexWait` and `Io.futexWaitTimeout`, is the slot's
wait. -/
theorem park_eq (p : Ptr) (e : BitVec 32) : park v p e = (slot v).wait p e := by
  simp only [park, Io_futexWait__anon_3817be9445db, Io_futexWaitTimeout__anon_e7b2900e549d, slot,
    IoCancelSlot.wait, IoVtable.read, StateT.run'_eq, StateT.run_bind, StateT.run_pure,
    CNorm.run_callMC, CNorm.run_callC, CNorm.run_liftM, bind_assoc, pure_bind, map_bind, map_pure,
    bind_pure, extCall]
  rfl

/-- **`park` for every `Io`** whose `futexWait` slot meets the contract: the rule
`IoFutexImpl.waitCancelableSched_wp`, in a memory that knows the slot and what the slot's function
needs (`V`). -/
theorem park_spec {F : IoFutexImpl Tgt} {fc : Ptr} {V : FAssn} (hF : F.CancelSlot (slot v) fc V)
    {γ : Type} {P : Proto Tgt γ} {p : Ptr} {e : BitVec 32} {t : ThreadId} {G : ThreadId → γ}
    {m : Mem} {n : Nat} {put : Res → γ} {r₀ : Res} (hv : m.Knows V)
    (hk : m.Knows ((slot v).Slot 96 fc)) (hcost : P.cost = none) (hns : P.strict = false)
    (hc : m.current = t) (hpre : F.waitPre t r₀) (hrdy : F.Ready t r₀ m)
    (hi : P.inv (upd G t (put r₀)) m)
    (hstep : ∀ {α : Type} {x : MemM α} {Pa : FAssn} {Qa : α → FAssn} {r : Res} {G₁ : ThreadId → γ}
      {m₁ : Mem} {d : Nat} {Q₁ : α → (ThreadId → γ) → Mem → Nat → Prop},
      FTTriple (Pa ⋆ Zig.cur t) x (fun a => Qa a ⋆ Zig.cur t) → m₁.current = t → Pa r →
      P.inv (upd G₁ t (put r)) m₁ →
      (∀ a m' r', (x.run m₁).run = some (.ok (a, m')) → Qa a r' → m'.current = t →
        P.inv (upd G₁ t (put r')) m' → Q₁ a G₁ m' d) →
      P.WP t (ConcM.liftMem x : ConcM Tgt α) Q₁ G₁ m₁ d)
    (hkeep : ∀ r G₁ m₁ m₂, G₁ t = put r → P.inv G₁ m₁ → m₁.SchedOnly m₂ → P.inv G₁ m₂)
    (hbytes : ∀ r G₁ m₁, G₁ t = put r → P.inv G₁ m₁ →
      ∃ w : BitVec 32, ∀ b, p.block = some b → curBytes m₁ b p.off.toNat 4 = Enc.encode w)
    (hread : ∀ r G₁ m₁ m₂ bid blk o, G₁ t = put r → P.inv G₁ m₁ → m₁.current = t →
      m₁.access p 4 4 = pure (bid, blk, o) →
      ((recordAccess bid o 4 .atomicRead).run m₁).run = some (.ok ((), m₂)) → P.inv G₁ m₂)
    (hcmp : ∀ r, FutexCompare P t (put r) p) :
    P.WP t (park v p e) (fun r G₁ m' d => d ≤ n ∧ m'.current = t ∧ P.inv (upd G₁ t (put r₀)) m' ∧
      (r = .ok () ∨ r = .error "Canceled" ∧ ∃ G₀ m₀, P.inv (upd G₀ t (put r₀)) m₀ ∧ F.Pending t m₀))
      G m n := by
  rw [park_eq v]
  exact hF.wp_wait hv hk (F.waitCancelableSched_wp ⟨⟩ hcost hns hc hpre hrdy hi hstep hkeep hbytes
    hread hcmp fun _ hd _ _ _ hc' hi' hr => ⟨hd, hc', hi', hr⟩)

end Every

/-- The environment whose function at `fc` is the hand model's cancelable wait with no timeout
(`IoFutexImpl.hand`, transitional). -/
@[reducible] def handExt (fc : Ptr) : Ext where
  call0 f _ p e
    | .none => if f == fc then IoFutexImpl.hand.waitCancelable ⟨⟩ p e else throw .illegal
    | _ => throw .illegal

theorem hand_slot (fc : Ptr) (v : IoPark.Io) :
    letI := handExt fc
    IoFutexImpl.hand.CancelSlot (slot v) fc := by
  have h : ∀ (p : Ptr) (e : BitVec 32), letI := handExt fc
      (slot v).call fc ((slot v).ud, p, e) = IoFutexImpl.hand.waitCancelable ⟨⟩ p e := fun p e => by
    show extCall (if fc == fc then _ else _) = _
    rw [ite_eq_left (beq_self_eq_true _)]; rfl
  exact { wait := fun m _ p e n => congrFun (congrFun (h p e) n) m }

/-- **No contract covers a wait that returns an error other than `Canceled`**: where a thread may
call the wait at all (a state of a protocol at which it owns the word, `OwnedWait`, and at which
the implementation is ready), the contract's rule bounds what the wait returns. -/
theorem wrong_error_no_slot (F : IoFutexImpl Tgt) (S : IoCancelSlot Tgt) (fc : Ptr)
    (h : ∀ p e, S.call fc (S.ud, p, e) = pure (.error "Timeout")) {γ : Type} {P : Proto Tgt γ}
    {t : ThreadId} {put : Res → γ} {p : Ptr} {own : (ThreadId → γ) → Mem → ThreadId → Res}
    {rO : (ThreadId → γ) → Res} {c r₀ : Res} {G : ThreadId → γ} {m : Mem} (hw : OwnedWait P t put p own rO c)
    (hcost : P.cost = none) (hns : P.strict = false) (hc : m.current = t) (hpre : F.waitPre t r₀)
    (hrdy : F.Ready t r₀ m) (hi : P.inv (upd G t (put r₀)) m) : ¬ F.CancelSlot S fc := fun hF => by
  have hr := hw.waitCancelable_wp F (e := 0) (n := 0)
    (Q := fun r _ _ _ => r = .ok () ∨ r = .error "Canceled") ⟨⟩ hcost hns hc hpre hrdy hi
    fun _ _ _ _ _ _ _ hr => hr.imp id And.left
  have hr' : P.WP t (pure (.error "Timeout") : ConcM Tgt (Except ErrName Unit))
      (fun r _ _ _ => r = .ok () ∨ r = .error "Canceled") G m 0 := by
    unfold Proto.WP at hr ⊢
    rwa [← hF.wait m .emp, h] at hr
  rcases WP.pure_inv hr' with h | h <;> simp at h

end IoOpen.IoParkSpec
