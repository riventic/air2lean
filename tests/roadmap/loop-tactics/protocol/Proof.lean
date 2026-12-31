import Waits.Inv
import Proofs.Shared.Handoff.ThreadForms
import ZigLean.Sep.Inv.Protocol

/-!
# `recv` and `runAsk` by the generated invariants of their loops

`main` takes the mutex, waits until it reads `ready = true` and releases the mutex: it ends out of the mutex, at the
place `run` where it started. The invariant is `Waits/Inv.lean`'s; nothing here says what the loop keeps.
-/

namespace Waits

open Zig Zig.Conc Zig.Conc.Proto Zig.Handoff

variable {Tgt : Type} (K : Waits Tgt) (b : BlockId) (V : FAssn) {prodOf : Tgt → Option Ptr}

/-- The `Box`'s layout in the block `b`, for sync objects with the environment `V`. -/
abbrev lo : Layout := threadLo b V K.M.c K.c_ok K.eb

theorem recv_wp (hM : (proto (lo K b V) prodOf).Gives (K.M.env ⟨⟩))
    (hC : (proto (lo K b V) prodOf).Gives (K.C.env ⟨⟩))
    {rM : Res} (hpl : rM.Plain) {G : ThreadId → Gh} {m : Mem} {d : Nat}
    (hi : (proto (lo K b V) prodOf).inv (upd G 0 (gO rM { ph := .run })) m) :
    (proto (lo K b V) prodOf).WP 0 (K.recv (lo K b V).st.ptr) (fun _ G' m' _ => m'.current = 0 ∧
      (proto (lo K b V) prodOf).inv (upd G' 0 (gO rM { ph := .run })) m') G m d := by
  rw [K.recv_eq, lockedOf]
  fsym [WP.liftMem_pure (projI (Lo := lo K b V) (prodOf := prodOf) _ _) rfl,
    (fitsL (Lo := lo K b V) (prodOf := prodOf)).wp_tick_plain,
    wp_lockM (Lo := lo K b V) (prodOf := prodOf) K.M rfl rfl ⟨⟩ hM hpl,
    WP.loop_on _ _ (Waits.yield.inv (lo K b V) prodOf rM),
    wp_holdRun (Lo := lo K b V) (prodOf := prodOf),
    wp_cwait (Lo := lo K b V) (prodOf := prodOf) K.C K.hC rfl rfl ⟨⟩ hC hpl,
    wp_unlockRun (Lo := lo K b V) (prodOf := prodOf) K.M rfl rfl ⟨⟩ hM hpl,
    K.yield_eq, yieldOf, readyOf, waitOf, K.again_rep, K.again_stop, Waits.yield.inv]

/-- **`runAsk`, for every wait that leads `main` from its place to its place** (`hw`): `main` keeps a part in `T` through all the waits. -/
theorem ask_wp {ω : Type} {M : MutexImpl Tgt} {wait : Ptr → Io → Ptr → ConcM Tgt ω} (A : Asks M wait)
    (hM : (proto (threadLo b V M.c A.c_ok A.eb) prodOf).Gives (M.env ⟨⟩))
    {T : FAssn} (hpl : ∀ r, T r → r.Plain) {W : ω → Prop}
    (hw : ∀ {G : ThreadId → Gh} {m : Mem} {d : Nat} {rM rL : Res}, T rM →
      (proto (threadLo b V M.c A.c_ok A.eb) prodOf).inv (upd G 0 (gH rM rL { ph := .run })) m →
      m.current = 0 → (G 1).2.ph.hasR = false →
      (proto (threadLo b V M.c A.c_ok A.eb) prodOf).WP 0 (wait ((threadLo b V M.c A.c_ok A.eb).st.ptr.add 4) ⟨⟩
        (threadLo b V M.c A.c_ok A.eb).st.ptr) (fun x G' m' d' => d' < d ∧ m'.current = 0 ∧ W x ∧ ∃ rM' rL',
          T rM' ∧ (proto (threadLo b V M.c A.c_ok A.eb) prodOf).inv (upd G' 0 (gH rM' rL' { ph := .run })) m')
        G m d)
    {rM : Res} (hT : T rM) {G : ThreadId → Gh} {m : Mem} {d : Nat}
    (hi : (proto (threadLo b V M.c A.c_ok A.eb) prodOf).inv (upd G 0 (gO rM { ph := .run })) m) :
    (proto (threadLo b V M.c A.c_ok A.eb) prodOf).WP 0 (A.runAsk (threadLo b V M.c A.c_ok A.eb).st.ptr)
      (fun _ G' m' _ => m'.current = 0 ∧ ∃ rM', T rM' ∧
        (proto (threadLo b V M.c A.c_ok A.eb) prodOf).inv (upd G' 0 (gO rM' { ph := .run })) m') G m d := by
  rw [A.runAsk_eq, lockedOf]
  fsym [WP.liftMem_pure (projI (Lo := threadLo b V M.c A.c_ok A.eb) (prodOf := prodOf) _ _) rfl,
    (fitsL (Lo := threadLo b V M.c A.c_ok A.eb) (prodOf := prodOf)).wp_tick_plain,
    wp_lockM (Lo := threadLo b V M.c A.c_ok A.eb) (prodOf := prodOf) M rfl rfl ⟨⟩ hM,
    WP.loop_on _ _ (Asks.ask.inv (threadLo b V M.c A.c_ok A.eb) prodOf T),
    wp_holdRun (Lo := threadLo b V M.c A.c_ok A.eb) (prodOf := prodOf), hw,
    wp_unlockRun (Lo := threadLo b V M.c A.c_ok A.eb) (prodOf := prodOf) M rfl rfl ⟨⟩ hM, hpl,
    A.ask_eq, waitsOf, readyOf, waitOf, A.again_rep, A.again_stop, Asks.ask.inv]

end Waits
