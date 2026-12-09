import Proofs.Atomics.StackInv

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

variable {Tgt σ E AV : Type}

/-- A pusher's loop body in normal form: the loop-entry tick; `&s.next[node]` (the item pointer,
with its bounds check) and the plain write `next[node] := h` of the head it read (`hOf`, a
local); the `cmpxchg` of the head from `h` to `node`. On failure the local is the value read
(`setH`) and the loop repeats (`rep`), else it ends (`stop`). -/
def bodyOf (hOf : σ → BitVec 32) (setH : BitVec 32 → σ → σ) (rep stop : E) (p : Ptr) :
    CM Tgt σ E := do
  callMC tick
  let q ← Zig.load Ptr 8 p
  let nx ← callMC (ptrProject q (·.add 4))
  let pn ← callMC (ptrProject p (·.add 8))
  let node ← Zig.load (BitVec 32) 4 pn
  let i ← Zig.intCast false false 64 node (safe := false)
  if Zig.lt false i (3 : BitVec 64) then do
    let pk ← callMC (checkIndex (3 : BitVec 64) i) >>= fun _ => callMC (ptrProject nx (·.elem 4 i))
    let s ← get
    Zig.store (α := BitVec 32) 4 pk (hOf s)
    let q' ← Zig.load Ptr 8 p
    let s' ← get
    let pn' ← callMC (ptrProject p (·.add 8))
    let node' ← Zig.load (BitVec 32) 4 pn'
    let r ← Zig.cmpxchgWeakC AtomicOrder.release AtomicOrder.relaxed 4 q' (hOf s') node'
    if r.isSome then do
      let v ← Zig.optPayload r
      modify (setH v)
      pure rep
    else pure stop
  else throw .outOfBounds

/-- A pusher in normal form: the `Stack`'s pointer from its `PushCtx`, the relaxed load of the
head into the local (`setH`), the loop, then `k`, the generated match after the loop, and `fin`,
the match on the function's exit. -/
def pusherOf [Inhabited σ] (setH : BitVec 32 → σ → σ) (body : Ptr → CM Tgt σ E) (again : E → Bool)
    (k : E → CM Tgt σ E) (fin : E → ConcM Tgt Unit) (p : Ptr) : ConcM Tgt Unit := do
  let e ← StateT.run' ((do
      let q ← Zig.load Ptr 8 p
      let v ← Zig.atomicLoadC (n := 32) AtomicOrder.relaxed 4 q
      modify (setH v)
      let y ← Zig.loop (body p) again
      k y) : CM Tgt σ E) default
  fin e

/-- `main`'s end in normal form, reading `next` through item pointers into the `Stack`
(`&s.next[i]`, each with its bounds check): `100 * top + 10 * next[top] + next[next[top]]`. -/
def tailPtrOf (ret : Except ErrName (BitVec 32) → E) (s : Ptr) (top : BitVec 32) : CM Tgt σ E := do
  let a ← Zig.mul false (100 : BitVec 32) top
  let pn ← callMC (ptrProject s (·.add 4))
  let i ← Zig.intCast false false 64 top (safe := false)
  if Zig.lt false i (3 : BitVec 64) then do
    let x ← callMC (checkIndex (3 : BitVec 64) i >>= fun _ => load (BitVec 32) 4 (pn.elem 4 i))
    let b ← Zig.mul false (10 : BitVec 32) x
    let c ← Zig.add false a b
    let pn1 ← callMC (ptrProject s (·.add 4))
    let pn2 ← callMC (ptrProject s (·.add 4))
    let i' ← Zig.intCast false false 64 top (safe := false)
    if Zig.lt false i' (3 : BitVec 64) then do
      let y ← callMC (checkIndex (3 : BitVec 64) i' >>= fun _ => load (BitVec 32) 4 (pn2.elem 4 i'))
      let j ← Zig.intCast false false 64 y (safe := false)
      if Zig.lt false j (3 : BitVec 64) then do
        let z ← callMC (checkIndex (3 : BitVec 64) j >>= fun _ => load (BitVec 32) 4 (pn1.elem 4 j))
        let r ← Zig.add false c z
        pure (ret (.ok r))
      else throw .outOfBounds
    else throw .outOfBounds
  else throw .outOfBounds

/-- `main`'s end in normal form, reading `next` from the loaded `Stack` (`nextOf`: the field of
the value of each load, indexed with its bounds check). -/
def tailValOf {Stk : Type} [Enc Stk] (nextOf : Stk → Vector (BitVec 32) 3)
    (ret : Except ErrName (BitVec 32) → E) (s : Ptr) (top : BitVec 32) : CM Tgt σ E := do
  let a ← Zig.mul false (100 : BitVec 32) top
  let st ← Zig.load Stk 4 s
  let i ← Zig.intCast false false 64 top (safe := false)
  if Zig.lt false i (3 : BitVec 64) then do
    let x ← callRC (vindex (nextOf st) i)
    let b ← Zig.mul false (10 : BitVec 32) x
    let c ← Zig.add false a b
    let st1 ← Zig.load Stk 4 s
    let st2 ← Zig.load Stk 4 s
    let i' ← Zig.intCast false false 64 top (safe := false)
    if Zig.lt false i' (3 : BitVec 64) then do
      let y ← callRC (vindex (nextOf st2) i')
      let j ← Zig.intCast false false 64 y (safe := false)
      if Zig.lt false j (3 : BitVec 64) then do
        let z ← callRC (vindex (nextOf st1) j)
        let r ← Zig.add false c z
        pure (ret (.ok r))
      else throw .outOfBounds
    else throw .outOfBounds
  else throw .outOfBounds

/-- After `main`'s end: its result is 210 or 120, and `main` is at its frees with its three
blocks (`End`, `end_of_ld`). -/
def tailPost (pushOf : Tgt → Option Ptr) (ret : Except ErrName (BitVec 32) → E) (r : E × σ)
    (G : ThreadId → Gh) (m : Mem) (_ : Nat) : Prop :=
  (r.1 = ret (.ok 210) ∨ r.1 = ret (.ok 120)) ∧ m.current = 0 ∧
    (proto pushOf).inv (upd G 0 .ld) m ∧ End (2 + 1) m

/-- `main` in normal form: the three blocks (the `Stack`, the two `PushCtx`; the locals `init`
hold their pointers, `sOf`, `c1Of`, `c2Of`), the stores of their fields (`avInit 0`: the head's
start value), the two spawns (`sw`; a failure is the result), the two joins, the acquire load of
the head, then `tail`, the reads of `next`; the frees, and `fin`, the match on the function's
exit. -/
def mainOf [Enc AV] (sw : Ptr → Tgt) (avInit : BitVec 32 → Result AV)
    (ret : Except ErrName (BitVec 32) → E) (tail : Ptr → BitVec 32 → CM Tgt σ E)
    (fin : E → ConcM Tgt (Except ErrName (BitVec 32))) (init : Ptr → Ptr → Ptr → σ)
    (sOf c1Of c2Of : σ → Ptr) : ConcM Tgt (Except ErrName (BitVec 32)) := do
  let s0 ← Zig.allocStack 16 4
  let s1 ← Zig.allocStack 16 8
  let s2 ← Zig.allocStack 16 8
  let e ← StateT.run' ((do
      let l ← get
      let a ← callRC (avInit (0 : BitVec 32))
      Zig.store (α := AV) 4 (sOf l) a
      let pn ← callMC (ptrProject (sOf l) (·.add 4))
      Zig.store (α := BitVec 32) 4 pn (0 : BitVec 32)
      let p1 ← callMC (ptrProject pn (·.elem 4 (1 : BitVec 64)))
      Zig.store (α := BitVec 32) 4 p1 (0 : BitVec 32)
      let p2 ← callMC (ptrProject pn (·.elem 4 (2 : BitVec 64)))
      Zig.store (α := BitVec 32) 4 p2 (0 : BitVec 32)
      let l1 ← get
      Zig.store (α := Ptr) 8 (c1Of l1) (sOf l)
      let q1 ← callMC (ptrProject (c1Of l1) (·.add 8))
      Zig.store (α := BitVec 32) 4 q1 (1 : BitVec 32)
      let l2 ← get
      Zig.store (α := Ptr) 8 (c2Of l2) (sOf l)
      let q2 ← callMC (ptrProject (c2Of l2) (·.add 8))
      Zig.store (α := BitVec 32) 4 q2 (2 : BitVec 32)
      let t1 ← spawnC (sw (c1Of l1))
      match t1 with
      | .error _ => do
        let n ← callRC (unwrapErr t1)
        pure (ret (.error n))
      | .ok tid1 => do
        let t2 ← spawnC (sw (c2Of l2))
        match t2 with
        | .error _ => do
          let n ← callRC (unwrapErr t2)
          let _ ← joinC tid1
          pure (ret (.error n))
        | .ok tid2 => do
          let _ ← joinC tid1
          let _ ← joinC tid2
          let top ← Zig.atomicLoadC (n := 32) AtomicOrder.acquire 4 (sOf l)
          tail (sOf l) top) : CM Tgt σ E) (init s0 s1 s2)
  Zig.free s2
  Zig.free s1
  Zig.free s0
  fin e

end StackCode

/-- The lock-free stack's code in a program's generated code (module doc). -/
structure StackCode (Tgt : Type) where
  /-- A pusher's spawn target and its reader. -/
  sw : Ptr → Tgt
  pushOf : Tgt → Option Ptr
  hsw : ∀ p, pushOf (sw p) = some p := by intros; rfl
  /-- A pusher: its locals (the head it read) and exits (the return, the loop's end, its
  repeat). -/
  σp : Type
  [inhp : Inhabited σp]
  hOf : σp → BitVec 32
  setH : BitVec 32 → σp → σp
  Ep : Type
  pret : Ep
  pstop : Ep
  prep : Ep
  pagain : Ep → Bool
  pagain_rep : pagain prep = true := by rfl
  pagain_stop : pagain pstop = false := by rfl
  /-- The loop's body. -/
  pbody : Ptr → CM Tgt σp Ep
  pbody_eq : ∀ p, pbody p = StackCode.bodyOf hOf setH prep pstop p
  /-- The generated match after the loop: at the loop's end, the return. -/
  pk : Ep → CM Tgt σp Ep
  pk_stop : pk pstop = pure pret := by rfl
  /-- The generated match on a pusher's exit. -/
  pfin : Ep → ConcM Tgt Unit
  pfin_ret : pfin pret = pure () := by rfl
  push : Ptr → ConcM Tgt Unit
  push_eq : ∀ p, push p = StackCode.pusherOf setH pbody pagain pk pfin p
  /-- The spawn targets: a pusher's target runs the pusher. -/
  dispatch : Tgt → ConcM Tgt Unit
  dispatch_eq : ∀ tgt p, pushOf tgt = some p → dispatch tgt = (fun _ => ()) <$> push p
  /-- The head's type (`atomic.Value(u32)`) and its start value, whose bytes are those of 0. -/
  AV : Type
  [encAV : Enc AV]
  avInit : BitVec 32 → Result AV
  av0 : AV
  avInit_zero : avInit 0#32 = pure av0
  av0_bytes : Enc.encode av0 = Enc.encode (0 : BitVec 32)
  /-- `main`: its locals (with the three blocks' pointers) and its return. -/
  σ : Type
  init : Ptr → Ptr → Ptr → σ
  sOf : σ → Ptr
  c1Of : σ → Ptr
  c2Of : σ → Ptr
  s_init : ∀ a b c, sOf (init a b c) = a := by intros; rfl
  c1_init : ∀ a b c, c1Of (init a b c) = b := by intros; rfl
  c2_init : ∀ a b c, c2Of (init a b c) = c := by intros; rfl
  E : Type
  ret : Except ErrName (BitVec 32) → E
  /-- `main`'s end, after the load of the head: the reads of `next`, through item pointers, or
  from the loaded `Stack` of a type `Stk` that decodes as one (`StackDec`). -/
  tail : Ptr → BitVec 32 → CM Tgt σ E
  tail_eq : tail = StackCode.tailPtrOf ret ∨
    ∃ (Stk : Type) (_ : Enc Stk) (nextOf : Stk → Vector (BitVec 32) 3),
      StackDec Stk nextOf ∧ tail = StackCode.tailValOf nextOf ret
  /-- The generated match on `main`'s exit. -/
  fin : E → ConcM Tgt (Except ErrName (BitVec 32))
  fin_ret : ∀ v, fin (ret v) = pure v := by intros; rfl
  main : ConcM Tgt (Except ErrName (BitVec 32))
  main_eq : main = StackCode.mainOf sw avInit ret tail fin init sOf c1Of c2Of

namespace StackCode

attribute [instance] StackCode.inhp StackCode.encAV

-- Unification must not unfold `WP` into the program (as in `Proofs/Handoff/IoCode.lean`).
attribute [local irreducible] Proto.WP

variable {Tgt : Type} (K : StackCode Tgt)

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
  -- (split here: the walk's entry does not split a fact after `hc`, ledger #wp-entry-renamed-hyp)
  obtain rfl | rfl := (pusher_facts hi hg hc).1 <;>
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
their fields (`Start`), the protocol's start (`start_inv`) and the spawns, the joins, the
acquire load of the head, the reads of `next`, the frees. -/
theorem main_wp (σ₀ : Placement) (d : Nat) :
    (proto K.pushOf).WP 0 K.main QM G0 { Mem.ofGlobals σ₀ [] with current := 0 } d := by
  have hs := Start.init σ₀
  rw [K.main_eq, mainOf]
  fsym [wp_salloc (pushOf := K.pushOf), wp_sproj (pushOf := K.pushOf),
    wp_sstore (pushOf := K.pushOf) (α := K.AV), wp_sstore (pushOf := K.pushOf) (α := BitVec 32),
    wp_sstore (pushOf := K.pushOf) (α := Ptr), start_inv (pushOf := K.pushOf),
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
