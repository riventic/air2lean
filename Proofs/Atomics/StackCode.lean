import Proofs.Atomics.StackLoopInv
import ZigLean.Sep.Inv.Protocol

/-!
# The lock-free stack of `examples/atomics`, once for every translation

`stackPush` as a code structure (`StackCode`): the program's generated functions with their
unfolding equations over a normal form (`bodyOf`, `pusherOf`, `mainOf`, and `main`'s end, which
reads `next` through item pointers, `tailPtrOf`, or from the loaded `Stack`, `tailValOf`: Zig
0.15.2). The walks (`loop_body`, `push_wp`, `main_wp`, and of `main`'s end `tailPtrOf_wp` and
`tailValOf_wp`) and the results (`run_spec`, `run_safe`) are stated once, for every instance:
`fsym` walks the normal form with the protocol's step rules (`Proofs/Atomics/StackInv.lean`,
`wp_…`). An instance supplies a translation's names (its spawn target, locals, exits, the head's
start value with its bytes) and the code equations (for `main`'s end, which of the two normal
forms it is, `tail_eq`, with the decoding of its `Stack` type for the second); it proves nothing
about the protocol.
-/

namespace Atomics
namespace Stack

open Zig Zig.Conc Zig.Conc.Proto

namespace StackCode

attribute [instance] StackCode.inhp StackCode.encAV

variable {Tgt : Type} (K : StackCode Tgt)

variable {σ E : Type} in
/-- After `main`'s end: its result is 210 or 120, and `main` is at its frees with its three
blocks (`End`, `end_of_ld`). -/
def tailPost (pushOf : Tgt → Option Ptr) (ret : Except ErrName (BitVec 32) → E) (r : E × σ)
    (G : ThreadId → Gh) (m : Mem) (_ : Nat) : Prop :=
  (r.1 = ret (.ok 210) ∨ r.1 = ret (.ok 120)) ∧ m.current = 0 ∧
    (proto pushOf).inv (upd G 0 .ld) m ∧ End (2 + 1) m

/-! ## A pusher -/

/-- The loop's invariant: pusher `u` at the start of a repeat, not ended. -/
def loopInv (u : ThreadId) (_ : K.σp) (G : ThreadId → Gh) (m : Mem) (_ : Nat) : Prop :=
  m.current = u ∧ ∃ g, (proto K.pushOf).inv (upd G u g) m ∧ g.pushing u = true

/-- The loop ends when the pusher's `cmpxchg` succeeded. -/
def loopPost (u : ThreadId) (r : K.Ep × K.σp) (G : ThreadId → Gh) (m : Mem) (_ : Nat) : Prop :=
  r.1 = K.pstop ∧ m.current = u ∧ (proto K.pushOf).inv (upd G u .done) m

/-- **A repeat of a pusher's loop**: from the invariant to the next repeat (a failed `cmpxchg`,
with fewer steps left) or to the loop's end (its node on the stack). The statement is the step
of `WP.loop` for the measure 0: every repeat passes a stop (the `cmpxchg`), so the steps left
decrease and no measure is needed. -/
theorem loop_body (u : ThreadId) (s : K.σp) (G : ThreadId → Gh) (m : Mem) (d : Nat)
    (h : K.loopInv u s G m d) :
    (proto K.pushOf).WP u ((K.pbody (cPtr u)).run s) (fun r G' m' d' =>
      if K.pagain r.1 then K.loopInv u r.2 G' m' d' ∧
        (d' < d ∨ d' = d ∧ (fun _ => 0) r.2 < (fun (_ : K.σp) => 0) s)
      else K.loopPost u r G' m' d') G m d := by
  obtain ⟨hc, g, hi, hg⟩ := h
  rw [K.pbody_eq, bodyOf]
  -- the pusher is thread 1 or 2 (the invariant): the walk is of each, with its literal pointers
  have hu := (pusher_facts hi hg hc).1
  fsym [wp_tick (pushOf := K.pushOf), wp_proj (pushOf := K.pushOf), wp_ctxS (pushOf := K.pushOf),
    wp_ctxN (pushOf := K.pushOf), wp_next (pushOf := K.pushOf), wp_cas (pushOf := K.pushOf),
    K.pagain_rep, K.pagain_stop, loopInv, loopPost, Gh.pushing]

/-- **A pusher**: from its start to its end, its node on the stack. -/
theorem push_wp {u : ThreadId} (G : ThreadId → Gh) (m : Mem) (d : Nat)
    (hi : (proto K.pushOf).inv (upd G u (.start u)) m) (hc : m.current = u) :
    (proto K.pushOf).WP u (K.push (cPtr u)) (fun _ G' m' _ => m'.current = u ∧
      (proto K.pushOf).inv (upd G' u .done) m') G m d := by
  rw [K.push_eq, pusherOf]
  fsym [wp_ctxS (pushOf := K.pushOf), wp_rload (pushOf := K.pushOf),
    WP.loop _ _ (K.loopInv u) (fun _ => 0) (K.loopPost u) (K.loop_body u),
    K.pk_stop, K.pfin_ret, loopInv, loopPost, Gh.pushing]

/-- **The spawn targets**: a target the protocol admits is a pusher's on its `PushCtx`, so
`dispatch` runs the pusher, then its end (`qkid`). -/
theorem dispatch_wp (tgt : Tgt) (g : Gh) (hg : (proto K.pushOf).init tgt g) (u : ThreadId)
    (G : ThreadId → Gh) (m : Mem) (d : Nat) (hu : 0 < u) (hgu : G u = g)
    (hi : (proto K.pushOf).inv G m) :
    (proto K.pushOf).WP u (K.dispatch tgt) ((proto K.pushOf).QKid u) G
      { m with current := u } d := by
  obtain ⟨hp, hi'⟩ := init_kid hg hgu hi
  rw [K.dispatch_eq tgt _ hp]
  refine WP.map (WP.mono ?_ (K.push_wp G _ d hi' rfl))
  rintro _ G' m' _ ⟨-, hi'⟩
  exact qkid hu hi'

/-! ## `main` -/

section Tail

variable {σ E : Type} {pushOf : Tgt → Option Ptr} {ret : Except ErrName (BitVec 32) → E} {s : σ}
  {G : ThreadId → Gh} {m : Mem} {d : Nat} {v : BitVec 32}

/-- **`main`'s end through item pointers** (`tailPtrOf`): the reads of `next` after the load of
the head (`v`: the top node), then `main` at its frees. -/
theorem tailPtrOf_wp (hi : (proto pushOf).inv (upd G 0 .ld) m) (hc : m.current = 0)
    (hv : (v = 2 ∧ Nexts m 0 1) ∨ (v = 1 ∧ Nexts m 2 0)) :
    (proto pushOf).WP 0 ((tailPtrOf ret sPtr v).run s) (tailPost pushOf ret) G m d := by
  rw [tailPtrOf]
  fsym [wp_proj (pushOf := pushOf), wp_rd (pushOf := pushOf), end_of_ld (pushOf := pushOf),
    tailPost]

/-- **`main`'s end from the loaded `Stack`** (`tailValOf`), for a type that decodes as a `Stack`
(`StackDec`). -/
theorem tailValOf_wp {Stk : Type} [Enc Stk] {nextOf : Stk → Vector (BitVec 32) 3}
    (hD : StackDec Stk nextOf) (hi : (proto pushOf).inv (upd G 0 .ld) m) (hc : m.current = 0)
    (hv : (v = 2 ∧ Nexts m 0 1) ∨ (v = 1 ∧ Nexts m 2 0)) :
    (proto pushOf).WP 0 ((tailValOf nextOf ret sPtr v).run s) (tailPost pushOf ret) G m d := by
  rw [tailValOf]
  fsym [wp_whole (pushOf := pushOf) hD, end_of_ld (pushOf := pushOf), tailPost]

end Tail

/-- **`main`'s end**, of either form (`tail_eq`). -/
theorem tail_wp {s : K.σ} {G : ThreadId → Gh} {m : Mem} {d : Nat} {v : BitVec 32}
    (hi : (proto K.pushOf).inv (upd G 0 .ld) m) (hc : m.current = 0)
    (hv : (v = 2 ∧ Nexts m 0 1) ∨ (v = 1 ∧ Nexts m 2 0)) :
    (proto K.pushOf).WP 0 ((K.tail sPtr v).run s) (tailPost K.pushOf K.ret) G m d := by
  obtain ht | ⟨Stk, _, nextOf, hD, ht⟩ := K.tail_eq
  · rw [ht]; exact tailPtrOf_wp hi hc hv
  · rw [ht]; exact tailValOf_wp hD hi hc hv

/-- **`main`**, from the start memory of a translation with no globals: its three blocks and
their fields (the library's `Solo.Start` over `stackL`), the protocol's start (`start_inv`) and
the spawns, the joins, the acquire load of the head, the reads of `next`, the frees. -/
theorem main_wp (σ₀ : Placement) (d : Nat) :
    (proto K.pushOf).WP 0 K.main QM G0 { Mem.ofGlobals σ₀ [] with current := 0 } d := by
  have hs := Solo.Start.init stackL σ₀
  rw [K.main_eq, mainOf]
  fsym [stackL, start_inv (pushOf := K.pushOf),
    wp_spawn (pushOf := K.pushOf), wp_join1 (pushOf := K.pushOf), wp_join2 (pushOf := K.pushOf),
    wp_top (pushOf := K.pushOf), K.tail_wp, End.freeable, End.free,
    K.hsw, K.s_init, K.c1_init, K.c2_init, K.avInit_zero, K.av0_bytes, K.fin_ret, QM,
    Gh.before, Gh.after, tailPost]

/-! ## The results, for every instance -/

section Results

variable (env : Env) (henv : env.spawn = .available) {σ₀ : Placement} {fuel : Nat}
  {o : Nat → Nat}

include henv

/-- **`stackPush` gives 120 or 210 under every schedule** (every oracle `o`, every `fuel`). -/
theorem run_spec {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env K.dispatch fuel o K.main (Mem.ofGlobals σ₀ [])).run =
      some (.ok (v, m))) : v = .ok 120 ∨ v = .ok 210 := by
  obtain ⟨_, _, hv, -⟩ := (proto K.pushOf).run_sound env (Proto.of_available henv)
    K.dispatch G0 K.dispatch_wp (fun _ _ _ _ _ hq => hq.2) rfl (K.main_wp σ₀) h
  exact hv

/-- **No run of `stackPush` gives an error**: no data race on `next`, no out-of-bounds index,
no overflow, under every schedule. -/
theorem run_safe {e : Error} : e ≠ .stackOverflow →
    (Sched.run env K.dispatch fuel o K.main (Mem.ofGlobals σ₀ [])).run ≠ some (.error e) :=
  (proto K.pushOf).run_safe env (Proto.of_available henv) K.dispatch G0 rfl K.dispatch_wp
    (fun _ _ _ _ hq => hq.2) rfl (K.main_wp σ₀)

end Results

end StackCode

end Stack
end Atomics
