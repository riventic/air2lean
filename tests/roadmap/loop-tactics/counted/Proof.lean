import Counts.Inv
import ZigLean.Sep.Inv.Protocol

/-!
# The counted loops by their generated invariants

A thread in `work` with no increment does two, under the mutex: the place that it starts at and the one that it ends at
are the theorems' own; where it is between them is what `Counts/Inv.lean` says.
-/

namespace Counts

open Zig Zig.Conc Zig.Conc.Proto Zig.MutexCounter

variable {Tgt : Type} (K : Counts Tgt) (b : BlockId) {workOf : Tgt → Option Ptr}

/-- The counter's layout in the block `b`. -/
abbrev lo : Layout where
  size := 8
  align := 4
  io := 0
  mo := 0
  b := b
  env := K.M.env ⟨⟩
  c := K.M.c
  c_ok := K.c_ok
  ok := by decide

/-- **`run`**: two iterations, which `i` counts. -/
theorem run_wp {rp : Res} (hp : rp.Plain) {t : ThreadId} {G : ThreadId → Gh} {m : Mem} {d : Nat}
    (hi : (proto (lo K b) workOf).inv (upd G t (gOut #[] rp 0)) m) (hc : m.current = t) :
    (proto (lo K b) workOf).WP t (K.run (lo K b).st.ptr) (fun _ G' m' _ => m'.current = t ∧
      (proto (lo K b) workOf).inv (upd G' t (gOut #[] rp 2)) m') G m d := by
  rw [K.run_eq, runOf]
  fsym [(fits (Lo := lo K b) (workOf := workOf)).wp_tick_plain,
    WP.liftMem_pure (projI (Lo := lo K b) (workOf := workOf) _ _) rfl,
    wp_lock (Lo := lo K b) (workOf := workOf) K.M rfl rfl rfl ⟨⟩ gives hp,
    wp_unlock (Lo := lo K b) (workOf := workOf) K.M rfl rfl rfl ⟨⟩ gives hp,
    WP.loop_on _ _ (Counts.count.inv K (lo K b) workOf #[] t rp), inv_count (g := gOut #[] rp),
    (fits (Lo := lo K b) (workOf := workOf)).wp_hold (g' := gHold #[] rp (K.i _).toNat),
    (fits (Lo := lo K b) (workOf := workOf)).wp_hold (g' := gHold #[] rp ((K.i _).toNat + 1)),
    U_hold (Lo := lo K b), shape_next, sum_le4, sum_next, set_out, set_hold, ph_out, ph_hold,
    K.count_eq, countOf, addOf, K.i_setI, K.again_rep, K.again_stop, Counts.count.inv]

/-- **`runPair`**: the sum of `j` does not overflow, since `j` counts together with `i`. -/
theorem runPair_wp {rp : Res} (hp : rp.Plain) {t : ThreadId} {G : ThreadId → Gh} {m : Mem} {d : Nat}
    (hi : (proto (lo K b) workOf).inv (upd G t (gOut #[] rp 0)) m) (hc : m.current = t) :
    (proto (lo K b) workOf).WP t (K.runPair (lo K b).st.ptr) (fun _ G' m' _ => m'.current = t ∧
      (proto (lo K b) workOf).inv (upd G' t (gOut #[] rp 2)) m') G m d := by
  rw [K.runPair_eq, runOf]
  fsym [(fits (Lo := lo K b) (workOf := workOf)).wp_tick_plain,
    WP.liftMem_pure (projI (Lo := lo K b) (workOf := workOf) _ _) rfl,
    wp_lock (Lo := lo K b) (workOf := workOf) K.M rfl rfl rfl ⟨⟩ gives hp,
    wp_unlock (Lo := lo K b) (workOf := workOf) K.M rfl rfl rfl ⟨⟩ gives hp,
    WP.loop_on _ _ (Counts.pair.inv K (lo K b) workOf #[] t rp), inv_count (g := gOut #[] rp),
    (fits (Lo := lo K b) (workOf := workOf)).wp_hold (g' := gHold #[] rp (K.i _).toNat),
    (fits (Lo := lo K b) (workOf := workOf)).wp_hold (g' := gHold #[] rp ((K.i _).toNat + 1)),
    U_hold (Lo := lo K b), shape_next, sum_le4, sum_next, set_out, set_hold, ph_out, ph_hold,
    K.pair_eq, pairOf, addOf, K.i_setI, K.i_setJ, K.j_setI, K.j_setJ, K.again_rep, K.again_stop, Counts.pair.inv]

end Counts
