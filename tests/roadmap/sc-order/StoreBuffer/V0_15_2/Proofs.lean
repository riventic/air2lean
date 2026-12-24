import StoreBuffer.Ops
import StoreBuffer.V0_15_2.Gen
import ZigLean.Conc.RunResult
import ZigLean.Sep.Fsym.AutoAll

/-!
# `storeBuffer` of store_buffer.zig over all schedules

The walks of the translated functions through the client's rules (`StoreBuffer/Ops.lean`), and the
results: **no run gives 0** (`storeBuffer_ne_zero`; not both threads read 0) and **no run gives an
error** (`storeBuffer_safe`). This file is the 0.17.1 instance; the other versions' are its copies with
the version renamed (`scripts/fixtures.py instance`, check.sh).
-/

open Zig Zig.Conc Zig.Conc.Proto Zig.StoreBufferClient FAssn

namespace StoreBuffer.V0_15_2

/-- The child's argument. -/
def wOf : Tgt → Option Ptr
  | .left p => some p

/-- The program's protocol. -/
abbrev P : Proto Tgt Gh := proto wOf

variable {G : ThreadId → Gh} {m : Mem} {r : Res} {d : Nat}

/-- **`left`** (the child): 1 to `x`, then `y` to `r1`. -/
theorem left_wp (hr : Slot 8 0 r) (hi : P.inv (upd G 1 (r, .go)) m) (hc : m.current = 1) :
    P.WP 1 (left sPtr) (fun _ G' m' _ => ∃ v r', Slot 8 v r' ∧
      P.inv (upd G' 1 (r', .got v)) m') G m d := by
  unfold left
  fsym [WP.liftMem_pure (projI (wOf := wOf) _ _) rfl, wp_storeX (wOf := wOf), wp_loadY (wOf := wOf),
    wp_result (wOf := wOf) (p := sPtr.add 8) (o := 8) rfl]

/-- **`right`** (`main`): 1 to `y`, then `x` to `r2`. -/
theorem right_wp (hr : Slot 12 0 r) (hi : P.inv (upd G 0 (r, .go)) m) (hc : m.current = 0) :
    P.WP 0 (right sPtr) (fun _ G' m' _ => m'.current = 0 ∧ ∃ v r', Slot 12 v r' ∧
      P.inv (upd G' 0 (r', .got v)) m') G m d := by
  unfold right
  fsym [WP.liftMem_pure (projI (wOf := wOf) _ _) rfl, wp_storeY (wOf := wOf), wp_loadX (wOf := wOf),
    wp_result (wOf := wOf) (p := sPtr.add 12) (o := 12) rfl]

/-- **The spawn targets**: a target the protocol admits runs `left`, then the child's end. -/
theorem dispatch_wp (tgt : Tgt) (g : Gh) (hg : P.init tgt g) (u : ThreadId)
    (G : ThreadId → Gh) (m : Mem) (d : Nat) (hu : 0 < u) (hgu : G u = g) (hi : P.inv G m) :
    P.WP u (dispatch tgt) (P.QKid u) G { m with current := u } d := by
  cases tgt with
  | left p =>
    obtain ⟨hp, hs, hgo⟩ := hg
    cases hp
    obtain rfl : u = 1 := kid_id hi hu (by rw [hgu]; exact hgo)
    obtain ⟨r, x⟩ := g
    cases hgo
    show P.WP 1 (discard (left sPtr)) _ _ _ _
    refine WP.map (WP.mono ?_ (left_wp (G := G) hs (by
      rw [← hgu, upd_same]; exact inv_stop hi 1) rfl))
    rintro _ G' m' _ ⟨v, r', hr, hi'⟩
    exact kid_end hi' hr

/-- A load of the whole `Shared`, whose four words the bytes hold (0.14.1 and 0.15.2 read each result
from such a copy). -/
theorem load_shared {p : Ptr} {b : BlockId} {Al : Nat} {bs : Array Byte} {x y r₁ r₂ : BitVec 32}
    (hb : p.block = some b) (hal : (Al + p.off.toNat) % 4 = 0) (hs : bs.size = 16)
    (h0 : Enc.decode (bs.extract 0 4) = pure x) (h1 : Enc.decode (bs.extract 4 8) = pure y)
    (h2 : Enc.decode (bs.extract 8 12) = pure r₁) (h3 : Enc.decode (bs.extract 12 16) = pure r₂) :
    FTotalTriple (up (bytesAt p Al 16 .stack bs) ⋆ bext b 16 .stack) (load Shared 4 p)
      (fun v => ⟪v = ⟨⟨x⟩, ⟨y⟩, r₁, r₂⟩⟫ ⋆ (up (bytesAt p Al 16 .stack bs) ⋆ bext b 16 .stack)) := by
  refine .loadBlock hb (by decide) (by rw [hs]; decide) ?_ hal
  rw [show bs.extract 0 (Enc.size Shared) = bs from Array.extract_eq_self_of_le (by rw [hs]; decide)]
  have e0 : Enc.decode (α := atomic_Value_u32) (bs.extract 0 4) = pure ⟨x⟩ := by
    show (Enc.decode ((bs.extract 0 4).extract 0 4) >>= fun t => pure (atomic_Value_u32.mk t)) = _
    rw [Array.extract_eq_self_of_le (by simp; omega), h0]; rfl
  have e1 : Enc.decode (α := atomic_Value_u32) (bs.extract 4 8) = pure ⟨y⟩ := by
    show (Enc.decode ((bs.extract 4 8).extract 0 4) >>= fun t => pure (atomic_Value_u32.mk t)) = _
    rw [Array.extract_eq_self_of_le (by simp; omega), h1]; rfl
  show (Enc.decode (bs.extract 0 4) >>= fun a => Enc.decode (bs.extract 4 8) >>= fun b =>
    Enc.decode (bs.extract 8 12) >>= fun c => Enc.decode (bs.extract 12 16) >>= fun d =>
    pure (Shared.mk a b c d)) = _
  rw [e0, e1, h2, h3]; rfl

/-- `main`'s post: not 0, with every thread joined. -/
def QM (v : Except ErrName (BitVec 32)) (_ : ThreadId → Gh) (m : Mem) (_ : Nat) : Prop :=
  v ≠ .ok 0 ∧ (∀ e, v ≠ .error e) ∧ allConsumed m

/-- **`storeBuffer`**, from the start memory. -/
theorem main_wp {σ₀ : Placement} {m₀ : Mem} (hm₀ : m₀ = Mem.ofGlobals σ₀ []) (d : Nat) :
    P.WP 0 storeBuffer QM G0 { m₀ with current := 0 } d := by
  obtain ⟨ho, hpl, hth, hat, hq, hb⟩ := FOwned.start0_facts hm₀
  have hon : ({ m₀ with current := 0 } : Mem).AllOnSc := by
    rw [hm₀]; exact (Mem.AllOnSc.start σ₀ []).of_eq rfl rfl rfl
  clear hm₀
  unfold storeBuffer
  fsym [FTriple.allocStack', inv_start (wOf := wOf), p_init (wOf := wOf),
    inv_spawn (wOf := wOf), right_wp,
    wp_join (wOf := wOf), load_shared, Mem.Freeable.of_fowned, allConsumed_of_threads, QM, hb]

/-! ## The results -/

variable (env : Env) (henv : env.spawn = .available) (σ : Placement) (fuel : Nat) (o : Nat → Nat)

include henv

/-- **Not both threads read 0**: every completed run of `storeBuffer`, under every schedule (every
oracle `o`, every `fuel`), gives a value that is not 0. -/
theorem storeBuffer_ne_zero {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env dispatch fuel o storeBuffer (mem0 σ)).run = some (.ok (v, m))) :
    ∃ w, v = .ok w ∧ w ≠ 0 := by
  obtain ⟨_, _, h0, he, -⟩ := P.run_sound env (Proto.of_available henv) dispatch G0 dispatch_wp
    (fun _ _ _ _ _ hq => hq.2.2) rfl (main_wp rfl) h
  match v with
  | .ok w => exact ⟨w, rfl, fun hw => h0 (by rw [hw])⟩
  | .error e => exact absurd rfl (he e)

/-- **No run of `storeBuffer` gives an error**: no data race, no panic, no deadlock, under every
schedule. -/
theorem storeBuffer_safe {e : Error} : e ≠ .stackOverflow →
    (Sched.run env dispatch fuel o storeBuffer (mem0 σ)).run ≠ some (.error e) :=
  P.run_safe env (Proto.of_available henv) dispatch G0 rfl dispatch_wp
    (fun _ _ _ _ hq => hq.2.2) rfl (main_wp rfl)

omit henv

/-- One schedule completes (so `storeBuffer_ne_zero` is not empty): `main` runs first and reads 0,
the child reads 1. -/
theorem storeBuffer_completes :
    ∃ σ, Witness.okVal (Sched.run ⟨.any, .available⟩ dispatch 1000 (fun _ => 0) storeBuffer
      (mem0 σ)) = some 1 := by
  refine ⟨.fresh, ?_⟩
  simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run]
  decide +kernel

end StoreBuffer.V0_15_2
