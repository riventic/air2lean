import ZigLean.Sep.Core.StackDepth

/-!
# The memory's authority over the counter cell (`docs/sep-full-state.md` §Authoritative counters)

`Ghost.ac` is one authoritative counter cell (`ZigLean/Sep/Core/ACell.lean`) with the keys
`AKey`. `MemAuth m c` is what the memory `m` demands of the whole cell `c` (a resource and its
frame together); it is the last conjunct of `GOk`, so every judgment keeps it against every
frame:

* `stack`: the stack tokens (`StackAuth`, `ZigLean/Sep/Core/StackDepth.lean`).
* `tick`: **the step meter** (`TickAuth`, §Step ticks): the credits (`cred`) are a frame-authority
  key, and the memory meters the authority `●L`: the credits held plus the steps run so far
  (`Mem.ticks`) are at most `L`. The receipts (`spent`) are at most the steps run. Plain mode
  (`unmetered`) and a meter exclude each other. So no judgment that ticks without paying a
  credit can keep `TickAuth` against a frame that holds `●L` with every credit out.
* `noStack`: the plain-mode fact `noStack` (no thread has a stack budget) is true.
* `onlyAuth`: only the authority keys (`AKey.hasAuth`: `cred` and `turn`) have a frame authority, so
  a step that adds a fragment of another key (a receipt, `noStack`, `unmetered`, a `duty`) stays
  valid.
* `cur`: the token `cur t` (`curCell`, the one exclusive fragment of the key `cur`) names the
  running thread (`m.current = t`). At most one exists, so a thread holds it only while it runs:
  the thread rules hand it to a thread's step and take it back (`docs/sep-full-state.md` §Stack
  depth, the current thread).

`MemAuth m c d` also reads **the environment cell** `d` (`Ghost.env`, `EnvCell`;
`docs/sep-full-state.md` §Environment fragments; maintainer decisions 2026-11-25 for the device
state and 2026-12-17, option (B) of PR #1135, for the family): one exclusive fragment per
environment component (`EnvKey`: the device state `Mem.dev`, the installed host `Mem.host`, the
clock-read count `Mem.os.clockReads`; `Mem.env`). `env`: every fragment the cell holds names the
memory's value of its component, at most once. So two fragments of one component never compose,
and a resource with the fragment `⟨k, v⟩` knows that component `k` is `v`: the component's own
primitive (a device step, a host request, a clock read) changes it together with the fragment
(`MemAuth.putEnv`), and no other step changes either. Exclusivity, the step, the drop and the
adequacy add are proved once for every component; `devOwn`, `hostOwn` and `clockOwn`
(`ZigLean/Sep/Core/Ghost.lean`) are the instances.

`MemAuth.Keep m m'` is the per-primitive obligation: a step from `m` to `m'` keeps every stack
authority, leaves `Mem.ticks` and the whole environment `Mem.env` (one equation for every
component), keeps `noStack` and the current thread. Every primitive but `Zig.tick`, the stack
pushes and pops and the environment components' own primitives proves it once
(`MemAuth.Keep.of_blocks`, `MemAuth.Keep.shape`, the `alloc` and `free` instances); the rules that
re-establish `GOk` take it. A scheduler stop changes the current thread: it keeps `MemAuth` only
where no `cur` token is held (`MemAuth.stop`).

The ghost parts that hold exclusive stack tokens are linear: `StackAuth` demands each of them.
Every other part of the cell can be dropped (`MemAuth.drop`), and so can an environment fragment
(`MemAuth.dropEnv`).
-/

namespace Zig

/-- No thread has a stack budget (`Mem.stacks`, MM-18): every generated `mem0`, and every memory
without `Mem.withStack`. No primitive gives a thread a budget. -/
def Mem.NoStack (m : Mem) : Prop := ∀ t, (m.stackOf t).budget = none

theorem Mem.noStack_of_stacks {m : Mem} (h : m.stacks = #[]) : m.NoStack := fun t => by
  simp [Mem.stackOf, h]; rfl
section

/-- **The step meter** (module doc): the credits held plus the steps run are at most a frame
authority `●L`; the receipts are at most the steps run; plain mode excludes a meter. -/
structure TickAuth (m : Mem) (c : KCell) : Prop where
  meter : ∀ L, 0 < c.auth .cred L → c.frag .cred + m.ticks ≤ L
  spent : c.frag .spent ≤ m.ticks
  plain : 0 < c.frag .unmetered → ∀ L, c.auth .cred L = 0

/-- **A fragment of the environment** (module doc): a component and its value. -/
abbrev EnvFrag := (k : EnvKey) × k.Val

/-- **The environment cell** (`docs/sep-full-state.md` §Environment fragments): how many exclusive
fragments hold each component's value. Composition adds the counts; the memory admits at most one
fragment per component, of its own value (`MemAuth.env`). -/
abbrev EnvCell := EnvFrag → Nat

/-- The empty environment cell. -/
def EnvCell.unit : EnvCell := fun _ => 0

@[simp] theorem EnvCell.unit_apply (f : EnvFrag) : EnvCell.unit f = 0 := rfl

open Classical in
/-- The cell of one fragment `f` (`envOwn`). -/
noncomputable def EnvCell.one (f : EnvFrag) : EnvCell := fun f' => if f' = f then 1 else 0

@[simp] theorem EnvCell.one_self (f : EnvFrag) : EnvCell.one f f = 1 := by simp [EnvCell.one]

theorem EnvCell.one_ne {f x : EnvFrag} (h : x ≠ f) : EnvCell.one f x = 0 := by simp [EnvCell.one, h]

/-- The single fragment of `f` is authorized where its component has its value (`MemAuth.env`). -/
theorem EnvCell.one_auth {m : Mem} (f : EnvFrag) (hf : m.env f.1 = f.2) :
    ∀ x : EnvFrag, 0 < EnvCell.one f x → EnvCell.one f x = 1 ∧ m.env x.1 = x.2 := fun x hx => by
  by_cases hxf : x = f
  · subst hxf; exact ⟨EnvCell.one_self x, hf⟩
  · rw [EnvCell.one_ne hxf] at hx; exact absurd hx (Nat.lt_irrefl 0)

/-- **The memory's authority over the counter cell and the environment cell** (module doc). -/
structure MemAuth (m : Mem) (c : KCell) (d : EnvCell) : Prop where
  stack : StackAuth m c
  tick : TickAuth m c
  noStack : 0 < c.frag .noStack → m.NoStack
  onlyAuth : ∀ k L, k.hasAuth = false → c.auth k L = 0
  cur : ∀ v, 0 < c.ex .cur v → v.1 = m.current
  /-- The environment fragments: each at most once, of its component's value in the memory. -/
  env : ∀ f : EnvFrag, 0 < d f → d f = 1 ∧ m.env f.1 = f.2

/-- **A step keeps the memory's authority** (module doc): the per-primitive obligation. -/
structure MemAuth.Keep (m m' : Mem) : Prop where
  stack : ∀ c, StackAuth m c → StackAuth m' c
  ticks : m'.ticks = m.ticks
  noStack : m.NoStack → m'.NoStack
  current : m'.current = m.current
  /-- Every environment component stays (one equation for all of them, `Mem.env_eq_iff`). -/
  env : m'.env = m.env

namespace MemAuth

variable {m m' m'' : Mem} {c : KCell} {d : EnvCell}

theorem keep (h : MemAuth m c d) (hk : Keep m m') : MemAuth m' c d :=
  ⟨hk.stack c h.stack, ⟨fun L hL => by rw [hk.ticks]; exact h.tick.meter L hL,
    by rw [hk.ticks]; exact h.tick.spent, h.tick.plain⟩, fun hp => hk.noStack (h.noStack hp),
    h.onlyAuth, fun v hv => by rw [hk.current]; exact h.cur v hv,
    fun f hf => by rw [hk.env]; exact h.env f hf⟩

/-- **Another environment cell** that the memory authorizes (`env`), beside the same counter
cell. -/
theorem withEnv {d' : EnvCell} (h : MemAuth m c d)
    (hd : ∀ f : EnvFrag, 0 < d' f → d' f = 1 ∧ m.env f.1 = f.2) : MemAuth m c d' :=
  ⟨h.stack, h.tick, h.noStack, h.onlyAuth, h.cur, hd⟩

/-- **An environment fragment can be dropped**: fewer fragments are still each at most once, of
the memory's values. -/
theorem dropEnv {d' : EnvCell} (h : MemAuth m c d) (hle : ∀ f, d' f ≤ d f) : MemAuth m c d' :=
  h.withEnv fun f hf => by
    obtain ⟨h1, h2⟩ := h.env f (Nat.lt_of_lt_of_le hf (hle f))
    exact ⟨by have := hle f; omega, h2⟩

/-- The empty environment cell is authorized in every memory. -/
theorem env_unit (m : Mem) : ∀ f : EnvFrag, 0 < EnvCell.unit f → EnvCell.unit f = 1 ∧ m.env f.1 = f.2 :=
  fun _ h => absurd h (Nat.lt_irrefl 0)

/-- **A fragment is the only one of its component**: next to the fragment `⟨k, v⟩`, the rest `e`
of an authorized cell holds no fragment of `k`, and `v` is the memory's value of `k`. -/
theorem env_only {d e : EnvCell} {k : EnvKey} {v : k.Val} (h : MemAuth m c d)
    (hd : ∀ x, d x = EnvCell.one ⟨k, v⟩ x + e x) : m.env k = v ∧ ∀ v' : k.Val, e ⟨k, v'⟩ = 0 := by
  have hv := h.env ⟨k, v⟩ (by rw [hd, EnvCell.one_self]; omega)
  refine ⟨hv.2, fun v' => ?_⟩
  by_cases hx : v' = v
  · subst hx; have := hv.1; rw [hd, EnvCell.one_self] at this; omega
  · refine Nat.eq_zero_of_not_pos fun hp => hx ?_
    exact (h.env ⟨k, v'⟩ (by rw [hd]; omega)).2.symm.trans hv.2

/-- **Another value of one component**: the memory with `k` set to `v'` authorizes the same
counter cell and every environment cell whose fragments name its values. -/
theorem withSetEnv {d' : EnvCell} (k : EnvKey) (v' : k.Val) (h : MemAuth m c d)
    (hd : ∀ f : EnvFrag, 0 < d' f → d' f = 1 ∧ (m.putEnv k v').env f.1 = f.2) :
    MemAuth (m.putEnv k v') c d' :=
  ⟨h.stack.keep_shape (by simp) (by simp) (by simp) fun _ blk' hb' =>
      ⟨blk', by simpa using hb', rfl, rfl, rfl, rfl⟩,
    ⟨by simpa using h.tick.meter, by simpa using h.tick.spent, h.tick.plain⟩,
    fun hp t => by simpa [Mem.stackOf] using h.noStack hp t, h.onlyAuth,
    fun v hv => by simpa using h.cur v hv, hd⟩

/-- **A component nobody owns may change**: next to a cell without a fragment of `k`, the memory
with `k` set to any `v'` authorizes the same cells. -/
theorem putEnv_free (k : EnvKey) (v' : k.Val) (h : MemAuth m c d) (h0 : ∀ v : k.Val, d ⟨k, v⟩ = 0) :
    MemAuth (m.putEnv k v') c d :=
  h.withSetEnv k v' fun ⟨k', w⟩ hx => by
    by_cases hkk : k' = k
    · subst hkk; exact absurd hx (by rw [h0 w]; exact Nat.lt_irrefl 0)
    · have := h.env ⟨k', w⟩ hx
      exact ⟨this.1, (Mem.env_putEnv_ne m v' hkk).trans this.2⟩

/-- **A component's own step** (a device step, a host request, a clock read): the memory with `k`
set to `v'` in place of `v` authorizes the cell with the fragment `⟨k, v'⟩` in place of
`⟨k, v⟩`; every other component's fragment stays authorized. -/
theorem putEnv {d d' e : EnvCell} {k : EnvKey} {v : k.Val} (v' : k.Val) (h : MemAuth m c d)
    (hd : ∀ x, d x = EnvCell.one ⟨k, v⟩ x + e x) (hd' : ∀ x, d' x = EnvCell.one ⟨k, v'⟩ x + e x) :
    MemAuth (m.putEnv k v') c d' := by
  have hk := (h.env_only hd).2
  refine h.withSetEnv k v' fun ⟨k', w⟩ hx => ?_
  by_cases hkk : k' = k
  · subst hkk
    have he : e ⟨k', w⟩ = 0 := hk w
    rw [hd', he, Nat.add_zero] at hx ⊢
    exact EnvCell.one_auth ⟨k', v'⟩ (Mem.env_putEnv_self m k' v') ⟨k', w⟩ hx
  · have h1 : EnvCell.one ⟨k, v'⟩ ⟨k', w⟩ = 0 := EnvCell.one_ne fun he => hkk (congrArg Sigma.fst he)
    have h0 : EnvCell.one ⟨k, v⟩ ⟨k', w⟩ = 0 := EnvCell.one_ne fun he => hkk (congrArg Sigma.fst he)
    rw [hd', h1, Nat.zero_add] at hx ⊢
    have := h.env ⟨k', w⟩ (by rw [hd, h0, Nat.zero_add]; exact hx)
    rw [hd, h0, Nat.zero_add] at this
    exact ⟨this.1, (Mem.env_putEnv_ne m v' hkk).trans this.2⟩

/-- **The fragment of the memory's value of `k` can be added** next to a cell without a fragment
of `k`. -/
theorem addEnv {d d' : EnvCell} (k : EnvKey) (h : MemAuth m c d) (h0 : ∀ v : k.Val, d ⟨k, v⟩ = 0)
    (hd' : ∀ x, d' x = EnvCell.one ⟨k, m.env k⟩ x + d x) : MemAuth m c d' :=
  h.withEnv fun ⟨k', w⟩ hx => by
    by_cases hkk : k' = k
    · subst hkk
      rw [hd', h0 w, Nat.add_zero] at hx ⊢
      exact EnvCell.one_auth ⟨k', m.env k'⟩ rfl ⟨k', w⟩ hx
    · have h1 : EnvCell.one ⟨k, m.env k⟩ ⟨k', w⟩ = 0 :=
        EnvCell.one_ne fun he => hkk (congrArg Sigma.fst he)
      rw [hd', h1, Nat.zero_add] at hx ⊢
      exact h.env _ hx

theorem Keep.refl (m : Mem) : Keep m m := ⟨fun _ h => h, rfl, id, rfl, rfl⟩

theorem Keep.trans (h₁ : Keep m m') (h₂ : Keep m' m'') : Keep m m'' :=
  ⟨fun c h => h₂.stack c (h₁.stack c h), h₂.ticks.trans h₁.ticks, fun h => h₂.noStack (h₁.noStack h),
    h₂.current.trans h₁.current, h₂.env.trans h₁.env⟩

/-- A step that keeps the stack states, the blocks, the address space, the step count, the
current thread and the environment. -/
theorem Keep.of_blocks (hb : m'.blocks = m.blocks) (hst : m'.stacks = m.stacks)
    (hlim : m'.place.addrLimit = m.place.addrLimit) (ht : m'.ticks = m.ticks)
    (hc : m'.current = m.current := by first | rfl | assumption | simp)
    (hd : m'.env = m.env := by first | rfl | assumption | simp) : Keep m m' :=
  ⟨fun _ h => h.keep_shape hst hlim (by rw [hb]) fun b blk' hb' =>
      ⟨blk', by rw [← hb]; exact hb', rfl, rfl, rfl, rfl⟩,
    ht, fun h t => by simp only [Mem.stackOf, hst]; exact h t, hc, hd⟩

theorem Keep.of_aux (hb : m'.blocks = m.blocks) (h : m.Aux m')
    (hc : m'.current = m.current := by first | rfl | assumption | simp) : Keep m m' :=
  Keep.of_blocks hb h.1 (by rw [h.2.1]) h.ticks hc h.env

/-- A step that keeps the stack states, the address space, the step count, and every block's
liveness, address, size and kind (stores, loads, recorded accesses). -/
theorem Keep.shape (hst : m'.stacks = m.stacks) (hlim : m'.place.addrLimit = m.place.addrLimit)
    (hsz : m'.blocks.size = m.blocks.size)
    (hb : ∀ (b : Nat) (blk' : Block), m'.blocks[b]? = some blk' → ∃ blk, m.blocks[b]? = some blk ∧
      blk'.live = blk.live ∧ blk'.addr = blk.addr ∧ blk'.bytes.size = blk.bytes.size ∧
        blk'.kind = blk.kind)
    (ht : m'.ticks = m.ticks) (hc : m'.current = m.current := by first | rfl | assumption | simp)
    (hd : m'.env = m.env := by first | rfl | assumption | simp) : Keep m m' :=
  ⟨fun _ h => h.keep_shape hst hlim hsz hb, ht, fun h t => by simp only [Mem.stackOf, hst]; exact h t,
    hc, hd⟩

/-- Replacing block `b` by one with the same liveness, address, size and kind (a store). -/
theorem Keep.set {b : BlockId} {blk nb : Block} (hb : m.blocks[b]? = some blk)
    (h : m'.blocks = m.blocks.set! b nb) (hl : nb.live = blk.live) (ha : nb.addr = blk.addr)
    (hs : nb.bytes.size = blk.bytes.size) (hk : nb.kind = blk.kind) (hst : m'.stacks = m.stacks)
    (hlim : m'.place.addrLimit = m.place.addrLimit) (ht : m'.ticks = m.ticks)
    (hc : m'.current = m.current := by first | rfl | assumption | simp)
    (hd : m'.env = m.env := by first | rfl | assumption | simp) : Keep m m' := by
  have hlt : b < m.blocks.size := (Array.getElem?_eq_some_iff.mp hb).1
  refine Keep.shape hst hlim (by rw [h]; simp [Array.set!_eq_setIfInBounds]) (fun b' blk' hb' => ?_) ht hc hd
  rw [h, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at hb'
  by_cases e : b = b'
  · subst e
    simp only [hlt, ↓reduceIte, Option.some.injEq] at hb'
    subst hb'
    exact ⟨blk, hb, hl, ha, hs, hk⟩
  · simp only [e, ↓reduceIte] at hb'
    exact ⟨blk', hb', rfl, rfl, rfl, rfl⟩

/-- A step that keeps the stack states and the step count, and changes blocks only within
`StackAuth.keep`'s premises (a new or moved block is clear of every reserve, an old one keeps its
place or is clear). -/
theorem Keep.of_stackKeep (hst : m'.stacks = m.stacks)
    (hlim : m.place.addrLimit ≤ m'.place.addrLimit) (hsz : m.blocks.size ≤ m'.blocks.size)
    (hold : ∀ (b : Nat) (blk' : Block), m'.blocks[b]? = some blk' → blk'.live = true →
      b < m.blocks.size → ∃ blk, m.blocks[b]? = some blk ∧ blk.live = true ∧
        ((∀ t S, (m.stackOf t).budget = some S → blk'.clearOf (m.stackOf t).base S = true) ∨
          (blk.addr = blk'.addr ∧ blk'.bytes.size ≤ blk.bytes.size ∧
            blk.kind.mappedLo ≤ blk'.kind.mappedLo)))
    (hnew : ∀ (b : Nat) (blk' : Block), m'.blocks[b]? = some blk' → m.blocks.size ≤ b →
      ∀ t S, (m.stackOf t).budget = some S → blk'.clearOf (m.stackOf t).base S = true)
    (ht : m'.ticks = m.ticks) (hcur : m'.current = m.current := by first | rfl | assumption | simp)
    (hd : m'.env = m.env := by first | rfl | assumption | simp) : Keep m m' :=
  ⟨fun _ h => h.keep hst hlim hsz hold hnew, ht, fun h t => by simp only [Mem.stackOf, hst]; exact h t,
    hcur, hd⟩

/-- Pushing a block clear of every reserve (a new mapping, a moved one). -/
theorem Keep.push {nb : Block} (h : m'.blocks = m.blocks.push nb) (hst : m'.stacks = m.stacks)
    (hlim : m'.place.addrLimit = m.place.addrLimit) (ht : m'.ticks = m.ticks)
    (hc : ∀ t S, (m.stackOf t).budget = some S → nb.clearOf (m.stackOf t).base S = true)
    (hcur : m'.current = m.current := by first | rfl | assumption | simp)
    (hd : m'.env = m.env := by first | rfl | assumption | simp) : Keep m m' := by
  refine Keep.of_stackKeep hst (by omega) (by rw [h]; simp) (fun b blk' hb' hl hbs => ?_)
    (fun b blk' hb' hbs t S hS => ?_) ht hcur hd
  · rw [h, Array.getElem?_push, if_neg (Nat.ne_of_lt hbs)] at hb'
    exact ⟨blk', hb', hl, .inr ⟨rfl, Nat.le_refl _, Nat.le_refl _⟩⟩
  · have hlt := (Array.getElem?_eq_some_iff.mp hb').1
    rw [h, Array.size_push] at hlt
    obtain rfl : b = m.blocks.size := by omega
    rw [h, Array.getElem?_push_size] at hb'
    cases hb'
    exact hc t S hS

/-- **A block at `Mem.newAddr` is clear of every reserve** (the placement's address avoids them,
`Mem.placeOk`; the fallback lies above `Mem.top`). -/
theorem _root_.Zig.Mem.newAddr_reservesClear {nb : Block} {N align : Nat} (ha : nb.addr = m.newAddr N align)
    (hN : nb.bytes.size ≤ N) :
    ∀ t S, (m.stackOf t).budget = some S → nb.clearOf (m.stackOf t).base S = true := fun t S hS => by
  have := allocAddr_apart_none (m := m) (kind := .heap) (size := N) (align := align) rfl t S hS
  rw [Mem.allocAddr_heap] at this
  exact clearOf_of_apart (by rw [ha]; omega)

/-- In a memory without stack budgets, a step that keeps the step count and gives no thread a
budget keeps the authority: there are no stack tokens to keep. -/
theorem Keep.of_noStack (hm : m.NoStack) (hm' : m'.NoStack) (ht : m'.ticks = m.ticks)
    (hc : m'.current = m.current := by first | rfl | assumption | simp)
    (hd : m'.env = m.env := by first | rfl | assumption | simp) : Keep m m' :=
  ⟨fun c h => by
    refine ⟨fun t => ?_, fun t _ S _ _ h' => by rw [hm' t] at h'; cases h'⟩
    have := h.thread t
    unfold ThreadOk at this ⊢
    rw [hm t] at this; rw [hm' t]; exact this, ht, fun _ => hm', hc, hd⟩

/-- `alloc` of a block that no stack budget charges. -/
theorem Keep.allocOther {kind : BlockKind} {size align : Nat} (hk : m.stackBudget? kind = none) :
    Keep m (m.afterAlloc kind size align) :=
  ⟨fun _ h => h.allocOther hk, rfl, fun h t => by
    have hst : (m.afterAlloc kind size align).stacks = m.stacks := by
      simp [Mem.afterAlloc, Mem.stacksAfterAlloc, hk]
    simp only [Mem.stackOf, hst]; exact h t, rfl, rfl⟩

/-- A live block replaced in place by one that is clear of every reserve or occupies no more
than it did (`StackAuth.keep`'s condition on an old block). -/
theorem Keep.setLive {b : BlockId} {blk nb : Block} (hb : m.blocks[b]? = some blk)
    (hl : blk.live = true) (h : m'.blocks = m.blocks.set! b nb)
    (hn : (∀ t S, (m.stackOf t).budget = some S → nb.clearOf (m.stackOf t).base S = true) ∨
      (blk.addr = nb.addr ∧ nb.bytes.size ≤ blk.bytes.size ∧ blk.kind.mappedLo ≤ nb.kind.mappedLo))
    (hax : m.Aux m') (hc : m'.current = m.current := by first | rfl | assumption | simp) :
    Keep m m' := by
  have hlt : b < m.blocks.size := (Array.getElem?_eq_some_iff.mp hb).1
  refine Keep.of_stackKeep hax.1 (by rw [hax.2.1]; exact Nat.le_refl _) (by rw [h]; simp)
    (fun b' blk' hb' hl' _ => ?_)
    (fun b' blk' hb' hbs => absurd (Array.getElem?_eq_some_iff.mp hb').1 (by rw [h]; simp; omega))
    hax.ticks hc hax.env
  rw [h, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at hb'
  by_cases e : b = b'
  · subst e
    simp only [hlt, ↓reduceIte, Option.some.injEq] at hb'
    subst hb'
    exact ⟨blk, hb, hl, hn⟩
  · simp only [e, ↓reduceIte] at hb'
    exact ⟨blk', hb', hl', .inr ⟨rfl, Nat.le_refl _, Nat.le_refl _⟩⟩

/-- A block replaced in place by one that occupies less (same address, at most as many bytes, a
mapping start at least as high: a trim or a prefix `munmap`, an `mremap` shrink). -/
theorem Keep.shrink {b : BlockId} {blk nb : Block} (hb : m.blocks[b]? = some blk)
    (hl : blk.live = true) (h : m'.blocks = m.blocks.set! b nb) (ha : nb.addr = blk.addr)
    (hs : nb.bytes.size ≤ blk.bytes.size) (hlo : blk.kind.mappedLo ≤ nb.kind.mappedLo)
    (hax : m.Aux m') (hc : m'.current = m.current := by first | rfl | assumption | simp) :
    Keep m m' :=
  Keep.setLive hb hl h (.inr ⟨ha.symm, hs, hlo⟩) hax hc

/-- A block whose live bytes are clear of every reserve may grow in place (an `mremap` growth:
`Mem.mappingRoom` checks the reserves). -/
theorem Keep.growClear {b : BlockId} {blk nb : Block} (hb : m.blocks[b]? = some blk)
    (hl : blk.live = true) (h : m'.blocks = m.blocks.set! b nb)
    (hc : ∀ t S, (m.stackOf t).budget = some S → nb.clearOf (m.stackOf t).base S = true)
    (hax : m.Aux m') (hcur : m'.current = m.current := by first | rfl | assumption | simp) :
    Keep m m' :=
  Keep.setLive hb hl h (.inl hc) hax hcur

/-- A block whose live bytes lie apart from a reserve is clear of it. -/
theorem _root_.Zig.Block.clearOf_of_liveApart {blk : Block} {base S : Nat}
    (h : blk.bytes.size ≤ blk.kind.mappedLo ∨ S = 0 ∨ blk.addr + blk.bytes.size ≤ base ∨
      base + S ≤ blk.addr + blk.kind.mappedLo) :
    blk.clearOf base S = true := by
  cases hc : blk.clearOf base S
  · obtain ⟨-, h2, h3, h4, h5⟩ := Block.clearOf_false_iff.mp hc
    omega
  · rfl

/-- `Mem.reservesFree` as a statement about each reserve. -/
theorem _root_.Zig.Mem.reservesFree_apart {A n : Nat} (h : m.reservesFree A n = true) (t S : Nat)
    (hS : (m.stackOf t).budget = some S) :
    n = 0 ∨ S = 0 ∨ A + n ≤ (m.stackOf t).base ∨ (m.stackOf t).base + S ≤ A :=
  reserveClear_budget (all_getD h rfl t) hS

/-- A block ends (a dead block holds no reserve). -/
theorem Keep.kill {b : BlockId} {blk : Block} (hb : m.blocks[b]? = some blk)
    (h : m'.blocks = m.blocks.set! b { blk with live := false }) (hst : m'.stacks = m.stacks)
    (hlim : m'.place.addrLimit = m.place.addrLimit) (ht : m'.ticks = m.ticks)
    (hc : m'.current = m.current := by first | rfl | assumption | simp)
    (hd : m'.env = m.env := by first | rfl | assumption | simp) : Keep m m' := by
  refine Keep.of_stackKeep hst (by omega) (by rw [h]; simp) (fun b' blk' hb' hl _ => ?_)
    (fun b' blk' hb' hbs => absurd (Array.getElem?_eq_some_iff.mp hb').1 (by rw [h]; simp; omega)) ht hc
    hd
  rw [h] at hb'
  rcases getElem?_set!_dead hb hb' with ⟨-, hd⟩ | ⟨-, hb''⟩
  · rw [hd] at hl; cases hl
  · exact ⟨blk', hb'', hl, .inr ⟨rfl, Nat.le_refl _, Nat.le_refl _⟩⟩

/-- `free`. -/
theorem Keep.free {p : Ptr} {x : Unit} (hrun : ((Zig.free p).run m).run = some (.ok (x, m'))) :
    Keep m m' := by
  obtain ⟨b, blk, -, -, -, rfl⟩ := free_ok_live hrun
  exact ⟨fun _ h => h.free hrun, rfl, id, rfl, rfl⟩

/-- **`StackAuth` reads only the exclusive fragments of the threads' keys** (`sp`, `blk`, `frm`). -/
theorem _root_.Zig.StackAuth.congrTid {c c' : KCell} (h : StackAuth m c)
    (he : ∀ k v t, k.tid = some t → c'.ex k v = c.ex k v) : StackAuth m c' :=
  ⟨fun t => (h.thread t).transfer rfl (Nat.le_refl _) (Nat.le_refl _)
    (fun _ blk' hb' hl _ => ⟨blk', hb', hl, .inr ⟨rfl, Nat.le_refl _, Nat.le_refl _⟩⟩)
    (fun _ _ hb' hbs => absurd (Array.getElem?_eq_some_iff.mp hb').1 (by omega))
    (fun k v hk => he k v t hk), h.apart⟩

/-- **`StackAuth` reads only the exclusive fragments.** -/
theorem _root_.Zig.StackAuth.congr {c c' : KCell} (h : StackAuth m c)
    (he : ∀ k v, c'.ex k v = c.ex k v) : StackAuth m c' :=
  h.congrTid fun k v _ _ => he k v

/-- **The memory reads only the keys of `AKey.memRead`**: a cell with the same exclusive fragments
and the same counts at those keys is authorized too, whatever turns, duties and turn authorities it
holds. The memory `m` is arbitrary, so no memory step has a say in them. -/
theorem congrRead {c' : KCell} (h : MemAuth m c d) (hx : ∀ k v, c'.ex k v = c.ex k v)
    (hf : ∀ k, k.memRead = true → c'.frag k = c.frag k)
    (ha : ∀ k L, k.memRead = true → c'.auth k L = c.auth k L)
    (hn : ∀ k L, k.memRead = false → k.hasAuth = false → c'.auth k L = 0) : MemAuth m c' d := by
  refine ⟨h.stack.congr hx, ⟨fun L hL => ?_, ?_, fun hp L => ?_⟩, fun hp => ?_, fun k L hk => ?_,
    fun v hv => h.cur v (by rwa [← hx]), h.env⟩
  · rw [ha _ _ rfl] at hL; rw [hf _ rfl]; exact h.tick.meter L hL
  · rw [hf _ rfl]; exact h.tick.spent
  · rw [hf _ rfl] at hp; rw [ha _ _ rfl]; exact h.tick.plain hp L
  · rw [hf _ rfl] at hp; exact h.noStack hp
  · cases hr : k.memRead
    · exact hn k L hr hk
    · rw [ha k L hr]; exact h.onlyAuth k L hk

/-- **The memory does not read the authority of an authority key outside `AKey.memRead`** (`turn`):
two cells that differ only in it are authorized in the same memories. -/
theorem auth_congr {k : AKey} (hr : k.memRead = false) (hk : k.hasAuth = true) {c' : KCell}
    (hx : ∀ k v, c'.ex k v = c.ex k v) (hf : ∀ k, c'.frag k = c.frag k)
    (ha : ∀ k' L, k' ≠ k → c'.auth k' L = c.auth k' L) : MemAuth m c' d ↔ MemAuth m c d := by
  have h1 : ∀ k' : AKey, k'.memRead = true → k' ≠ k := by
    rintro _ h rfl; rw [hr] at h; cases h
  have h2 : ∀ k' : AKey, k'.hasAuth = false → k' ≠ k := by
    rintro _ h rfl; rw [hk] at h; cases h
  exact ⟨fun h => h.congrRead (fun k v => (hx k v).symm) (fun k _ => (hf k).symm)
      (fun k' L h' => (ha k' L (h1 k' h')).symm)
      fun k' L _ h' => (ha k' L (h2 k' h')).symm.trans (h.onlyAuth k' L h'),
    fun h => h.congrRead hx (fun k _ => hf k) (fun k' L h' => ha k' L (h1 k' h'))
      fun k' L _ h' => (ha k' L (h2 k' h')).trans (h.onlyAuth k' L h')⟩

/-- **No memory step changes the authority of `turn`**: every memory authorizes a cell with `●N` of
such a key exactly when it authorizes the cell without it. So whatever a step does to the memory
and to the rest of the cell, `●N` stays next to it with the same value. (`cred` is read, and a step
ends its authority: `tests/roadmap/sep-full/TicksCX.lean`, `meter_cx`.) -/
theorem auth_iff {k : AKey} (hr : k.memRead = false) (hk : k.hasAuth = true) (N : Nat) :
    MemAuth m ((ACell.authAt k N).add c) d ↔ MemAuth m c d :=
  auth_congr hr hk (by simp) (by simp) fun k' L h => by simp [h]

/-- **The memory does not read turns and duties**: `n` counted fragments of a key that it does not
read, next to an authorized cell, are authorized. -/
theorem addFrag (h : MemAuth m c d) {k : AKey} (hr : k.memRead = false) (n : Nat) :
    MemAuth m ((ACell.fragAt k n).add c) d :=
  h.congrRead (by simp)
    (fun k' h' => by
      have : k' ≠ k := by rintro rfl; rw [hr] at h'; cases h'
      simp [this])
    (by simp) fun k' L _ h' => by simpa using h.onlyAuth k' L h'

/-- **Dropping a part without exclusive fragments keeps the authority** (credits, receipts,
the plain-mode facts, turns, duties, an authority: everything but the stack tokens and `cur`). -/
theorem drop {a b : KCell} (h : MemAuth m (a.add b) d) (hb : ∀ k v, b.ex k v = 0) :
    MemAuth m a d := by
  obtain ⟨hs, ⟨h1, h2, h3⟩, h4, h5, h6, h7⟩ := h
  refine ⟨hs.congr fun k v => by simp [hb], ⟨fun L hL => ?_, ?_, fun hp L => ?_⟩, fun hp => h4 ?_,
    fun k L hk => ?_, fun v hv => h6 v (by simp; omega), h7⟩
  · have := h1 L (by simp; omega); simp at this; omega
  · have := h2; simp at this; omega
  · have := h3 (by simp; omega) L; simp at this; omega
  · simp; omega
  · have := h5 k L hk; simp at this; omega

/-- **The running thread's token**: next to a cell without a `cur` token, the memory authorizes
`cur m.current`. -/
theorem addCur (h : MemAuth m c d) : MemAuth m ((curCell m.current).add c) d := by
  obtain ⟨hs, ⟨h1, h2, h3⟩, h4, h5, h6, h7⟩ := h
  refine ⟨hs.congrTid fun k v t hk => ?_, ⟨fun L hL => ?_, by simpa [curCell] using h2,
    fun hp L => ?_⟩, fun hp => h4 (by simpa [curCell] using hp), fun k L hk => by simp [curCell, h5 k L hk],
    fun v hv => ?_, h7⟩
  · have : k ≠ .cur := by rintro rfl; cases hk
    simp [curCell, this]
  · have := h1 L (by simpa [curCell] using hL); simpa [curCell] using this
  · simpa [curCell] using h3 (by simpa [curCell] using hp) L
  · by_cases e : v = (m.current, 0)
    · rw [e]
    · exact h6 v (by simpa [curCell, e] using hv)

/-- **A `cur` token can be dropped**: the memory demands none. -/
theorem dropCur {t : ThreadId} (h : MemAuth m ((curCell t).add c) d) : MemAuth m c d := by
  obtain ⟨hs, ⟨h1, h2, h3⟩, h4, h5, h6, h7⟩ := h
  refine ⟨hs.congrTid fun k v t' hk => ?_, ⟨fun L hL => ?_, by simpa [curCell] using h2,
    fun hp L => ?_⟩, fun hp => h4 (by simpa [curCell] using hp), fun k L hk => by
      simpa [curCell] using h5 k L hk, fun v hv => h6 v (by simp; omega), h7⟩
  · have : k ≠ .cur := by rintro rfl; cases hk
    simp [curCell, this]
  · have := h1 L (by simpa [curCell] using hL); simpa [curCell] using this
  · simpa [curCell] using h3 (by simpa [curCell] using hp) L

/-- **Only the stack tokens change** (a stack push or pop): a cell with the same counted
fragments, authorities and `cur` token, whose stack tokens the new memory authorizes, in a
memory with the same step count and current thread. -/
theorem restack {c' : KCell} (h : MemAuth m c d) (hs : StackAuth m' c') (ht : m'.ticks = m.ticks)
    (hc : m'.current = m.current) (hns : m.NoStack → m'.NoStack) (hf : ∀ k, c'.frag k = c.frag k)
    (ha : ∀ k n, c'.auth k n = c.auth k n) (hx : ∀ v, c'.ex .cur v = c.ex .cur v)
    (hd : m'.env = m.env := by first | rfl | assumption | simp) : MemAuth m' c' d :=
  ⟨hs, ⟨fun L hL => by rw [ht, hf]; exact h.tick.meter L (by rw [← ha]; exact hL),
    by rw [ht, hf]; exact h.tick.spent, fun hp L => by
      rw [ha]; exact h.tick.plain (by rw [← hf]; exact hp) L⟩,
    fun hp => hns (h.noStack (by rw [← hf]; exact hp)), fun k L hk => by rw [ha]; exact h.onlyAuth k L hk,
    fun v hv => by rw [hc]; exact h.cur v (by rw [← hx]; exact hv),
    fun f hf => by rw [hd]; exact h.env f hf⟩

/-- **A scheduler stop**: a memory with another current thread authorizes a cell without a `cur`
token (a thread holds `cur` only while it runs). -/
theorem stop (h : MemAuth m c d) (hc : ∀ v, c.ex .cur v = 0) (t : ThreadId) :
    MemAuth { m with current := t } c d :=
  ⟨h.stack.keep_shape rfl rfl rfl fun _ blk' hb' => ⟨blk', hb', rfl, rfl, rfl, rfl⟩,
    ⟨h.tick.meter, h.tick.spent, h.tick.plain⟩, h.noStack, h.onlyAuth,
    fun v hv => absurd (hc v) (by omega), h.env⟩

/-- **The start**: in a memory without stack budgets the empty cells are authorized. -/
theorem unit (hm : m.NoStack) : MemAuth m ACell.unit EnvCell.unit :=
  ⟨StackAuth.of_noBudget hm fun _ _ _ => rfl, ⟨fun _ h => absurd h (by simp), by simp,
    fun h => absurd h (by simp)⟩, fun h => absurd h (by simp), fun _ _ _ => rfl,
    fun _ h => absurd h (by simp), env_unit m⟩

end MemAuth

end
end Zig
