import ZigLean.Sep.Full.Auto

/-!
# Zero-size loads and stores (`docs/sep-full-state.md` §Zero-size accesses)

A load or store of a zero-size value owns no byte; the model checks it as any access
(`Mem.access q 0 al`). `fsym` walks it by `FTotalTriple.store_zeroSize`/`load_zeroSize` from the
block's extent authority (`bauth`, any fraction) and its address (`known`):

* `unit_at_end`: a store and a load of `Unit` at any offset up to the block's end (one past the
  last byte included), as the task of a `void` future writes its result (`Future.complete`);
* `store_past_end_illegal`, `load_past_end_illegal`, `store_dead_illegal`, `load_dead_illegal`:
  the model throws `.illegal` when a conjunct of the check fails (the offset past the block's end;
  a dead block), so the rules' hypotheses are needed; natively nothing is accessed, so the model
  is stricter than native code there (a fail-closed over-approximation).

Kernel-checked; the expected axioms are `propext`, `Classical.choice`, `Quot.sound` at most.
-/

namespace SepAuto.ZeroSize

open Zig Zig.Full Zig.Full.FAssn

/-- **A store and a load of `Unit`** at an offset up to the block's end, walked by `fsym`. -/
theorem unit_at_end (p : Ptr) (b : BlockId) (A S : Nat) (f : Frac) (hb : p.block = some b)
    (h0 : 0 ≤ p.off) (hS : p.off.toNat ≤ S) :
    FTotalTriple (bauth b S .heap f ⋆ known b A) (Zig.store 1 p () >>= fun _ => Zig.load Unit 1 p)
      (fun _ => bauth b S .heap f ⋆ known b A) := by
  fsym

/-- The rules applied by hand: the hypotheses are the conjuncts of the model's check. -/
example (p : Ptr) (b : BlockId) (A S : Nat) (f : Frac) (hb : p.block = some b)
    (h0 : 0 ≤ p.off) (hS : p.off.toNat ≤ S) :
    FTotalTriple (bauth b S .heap f ⋆ known b A) (Zig.store 1 p ())
      (fun _ => bauth b S .heap f ⋆ known b A) :=
  FTotalTriple.store_zeroSize () rfl hb h0 hS (Nat.mod_one _) (Nat.zero_le _) (by decide)

/-! ## The model: each failed conjunct is `.illegal` -/

/-- A live heap block of 8 bytes at 4096, and the same block dead. -/
def blk (live : Bool) : Block :=
  { bytes := Array.replicate 8 .undef, align := 8, kind := .heap, live, addr := 4096 }

def zmem (live : Bool) : Mem := { blocks := #[blk live] }

/-- One past the end (offset 8 of 8 bytes) passes the check. -/
theorem access_end : (zmem true).access ⟨some 0, 8⟩ 0 1 = pure (0, blk true, 8) := by
  simp [Mem.access, zmem, blk]

/-- Offset 9 of 8 bytes (`off ≤ size` fails) is `.illegal`. -/
theorem access_past_end : (zmem true).access ⟨some 0, 9⟩ 0 1 = throw .illegal := by
  simp [Mem.access, zmem, blk]

/-- A dead block (liveness fails) is `.illegal`. -/
theorem access_dead : (zmem false).access ⟨some 0, 0⟩ 0 1 = throw .illegal := by
  simp [Mem.access, zmem, blk]

theorem store_past_end_illegal :
    ((Zig.store 1 ⟨some 0, 9⟩ ()).run (zmem true)).run = some (.error .illegal) := by
  simp [Zig.store, storeBytes, Mem.accessW, access_past_end, Enc.encode, StateT.run, bind,
    StateT.bind, get, getThe, MonadStateOf.get, StateT.get, throw, throwThe, MonadExceptOf.throw,
    liftM, monadLift, MonadLift.monadLift, StateT.lift, ExceptT.mk, ExceptT.run, ExceptT.bind,
    ExceptT.bindCont, pure, ExceptT.pure, Option.bind]

theorem store_dead_illegal :
    ((Zig.store 1 ⟨some 0, 0⟩ ()).run (zmem false)).run = some (.error .illegal) := by
  simp [Zig.store, storeBytes, Mem.accessW, access_dead, Enc.encode, StateT.run, bind,
    StateT.bind, get, getThe, MonadStateOf.get, StateT.get, throw, throwThe, MonadExceptOf.throw,
    liftM, monadLift, MonadLift.monadLift, StateT.lift, ExceptT.mk, ExceptT.run, ExceptT.bind,
    ExceptT.bindCont, pure, ExceptT.pure, Option.bind]

theorem load_past_end_illegal :
    ((Zig.load Unit 1 ⟨some 0, 9⟩).run (zmem true)).run = some (.error .illegal) := by
  simp [Zig.load, loadBytes, access_past_end, Enc.size, StateT.run, bind, StateT.bind, get,
    getThe, MonadStateOf.get, StateT.get, throw, throwThe, MonadExceptOf.throw, liftM, monadLift,
    MonadLift.monadLift, StateT.lift, ExceptT.mk, ExceptT.run, ExceptT.bind, ExceptT.bindCont,
    pure, ExceptT.pure, Option.bind]

theorem load_dead_illegal :
    ((Zig.load Unit 1 ⟨some 0, 0⟩).run (zmem false)).run = some (.error .illegal) := by
  simp [Zig.load, loadBytes, access_dead, Enc.size, StateT.run, bind, StateT.bind, get,
    getThe, MonadStateOf.get, StateT.get, throw, throwThe, MonadExceptOf.throw, liftM, monadLift,
    MonadLift.monadLift, StateT.lift, ExceptT.mk, ExceptT.run, ExceptT.bind, ExceptT.bindCont,
    pure, ExceptT.pure, Option.bind]

end SepAuto.ZeroSize

#print axioms SepAuto.ZeroSize.unit_at_end
#print axioms SepAuto.ZeroSize.store_past_end_illegal
#print axioms SepAuto.ZeroSize.load_dead_illegal
