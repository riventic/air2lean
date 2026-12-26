import Publish.Ops
import Publish.V0_17_1.Gen
import ZigLean.Conc.RunResult

/-!
# `publishRead` of publish.zig, for every allocator and every schedule

The walks of the translated functions through the client's rules (`Publish/Ops.lean`), and the
results. The allocator is the environment's (premise EXT-05), any one that meets `CAllocSpec`, with
any invariant `I`, fee `φ` and context; the program starts in any memory with one thread that owns the
allocator (`Start`).

* `publishRead_spec`: every run that returns gives 0 or 42, and `main` has the allocator with all its
  memory back.
* `publishRead_safe`: no run gives an error: no data race, no use after free, no invalid free, no
  deadlock, no panic.

This file is the 0.17.1 instance; the other versions' are its copies with the version renamed
(`scripts/fixtures.py instance`, check-publish.sh).
-/

open Zig Zig.Conc Zig.Conc.Proto Zig.PublishClient FAssn

namespace Publish.V0_17_1

/-- The producer's arguments: the allocator's context and vtable, and the slot. -/
def wOf : Tgt → Option (Ptr × Ptr × Ptr)
  | .producer (a, p) => some (a.ptr, a.vtable, p)

/-- The alignment argument of the generated entries, from its log2. -/
def al (k : Nat) : mem_Alignment := ⟨BitVec.ofNat 6 k⟩

variable [Ext]

/-- The environment's allocator entries: `Ext.call0` (`alloc`) and `Ext.call1` (`free`); `e`'s
`resize` and `remap`, which the program never calls. -/
def env (e : AllocEnv Tgt) : AllocEnv Tgt :=
  { e with
    alloc := fun f a => Ext.call0 f a.1 a.2.1 (al a.2.2.1) a.2.2.2
    free := fun f a => Ext.call1 f a.1 a.2.1 (al a.2.2.1) a.2.2.2 }

variable {ctx vtp : Ptr} {fns : VTableFns} {I : FAllocInv} {e : AllocEnv Tgt} {φ : Frac}

set_option maxRecDepth 20000 in
/-- `create(u32)`: a grant of 4 bytes, or `error.OutOfMemory`. -/
theorem create_spec (hfit : I.fits (4 : BitVec 64).toNat 2)
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList) ⋆ plain)
      (mem_Allocator_create__anon_8f6a81b88324 ⟨ctx, vtp⟩)
      (fun r => I.own ⋆ (I.allocResult 2 4 φ r ⋆ vtR vtp fns.toList) ⋆ plain) := by
  fsym [CAllocSpec.alloc h]

set_option maxRecDepth 20000 in
/-- `destroy` of the allocation: its grant goes back for its fee. -/
theorem destroy_spec (p : Ptr) (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (Alloc I φ vtp fns (some p) ⋆ Grant I φ p)
      (mem_Allocator_destroy__anon_7fa4accb9a56 ⟨ctx, vtp⟩ p)
      (fun _ => I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList) ⋆ plain) := by
  unfold mem_Allocator_destroy__anon_7fa4accb9a56 Alloc Grant
  fsym [CAllocSpec.free' h]

variable {b : BlockId} {G : ThreadId → Gh} {m : Mem} {r : Res} {d : Nat}

/-- The program's protocol: the slot is in block `b`. -/
abbrev P (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv) (φ : Frac) (b : BlockId) : Proto Tgt Gh :=
  proto I φ vtp fns wOf ctx b

variable (hfit : I.fits (4 : BitVec 64).toNat 2) (h : CAllocSpec (CVTable.env (env e) fns) ctx I)
include hfit h

/-- `create(u32)` in the producer. -/
theorem create_wp (hr : (I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList) ⋆ plain) r)
    (hi : (P ctx vtp fns I φ b).inv (upd G 1 (r, .go)) m) (hc : m.current = 1)
    {Q' : Except ErrName Ptr → (ThreadId → Gh) → Mem → Nat → Prop}
    (h₀ : ∀ G₁ m₁ r' d₁, Alloc I φ vtp fns none r' → m₁.current = 1 →
      (P ctx vtp fns I φ b).inv (upd G₁ 1 (r', .go)) m₁ → Q' (.error "OutOfMemory") G₁ m₁ d₁)
    (h₁ : ∀ p G₁ m₁ r' d₁, (I.own ⋆ (I.allocResult 2 4 φ (.ok p) ⋆ vtR vtp fns.toList) ⋆ plain) r' →
      m₁.current = 1 → (P ctx vtp fns I φ b).inv (upd G₁ 1 (r', .go)) m₁ → Q' (.ok p) G₁ m₁ d₁) :
    (P ctx vtp fns I φ b).WP 1 (mem_Allocator_create__anon_8f6a81b88324 ⟨ctx, vtp⟩) Q' G m d :=
  wp_call (create_spec hfit h) ⟨_, _, rfl⟩ hi hc hr fun a G₁ m₁ r' d₁ _ hr' hc' hi' => by
    match a with
    | .ok p => exact h₁ p G₁ m₁ r' d₁ hr' hc' hi'
    | .error e =>
      rw [show I.allocResult 2 4 φ (.error e) = (⟪e = "OutOfMemory"⟫ ⋆ I.fee φ) from rfl,
        show ∀ a b c d e : FAssn, (a ⋆ ((b ⋆ c) ⋆ d) ⋆ e) = (b ⋆ (a ⋆ (c ⋆ d) ⋆ e)) by
          intros; ac_rfl] at hr'
      obtain ⟨rfl, hr₁⟩ := sep_lift.mp hr'
      exact h₀ G₁ m₁ r' d₁ hr₁ hc' hi'

/-- **`producer`**: it ends with the allocator, without the fee if it published an allocation. -/
theorem producer_wp (hr : Alloc I φ vtp fns none r)
    (hi : (P ctx vtp fns I φ b).inv (upd G 1 (r, .go)) m) (hc : m.current = 1) :
    (P ctx vtp fns I φ b).WP 1 (producer ⟨ctx, vtp⟩ ⟨some b, 0⟩)
      (fun _ G' m' _ => ∃ x r', (x = .go ∨ ∃ c, x = .sent c) ∧ Alloc I φ vtp fns x.out r' ∧
        (P ctx vtp fns I φ b).inv (upd G' 1 (r', x)) m') G m d := by
  unfold producer
  fsym [create_wp hfit h, wp_fill, wp_publish]

omit hfit in
/-- `destroy` in `main`, at its end. -/
theorem destroy_wp {p : Ptr} {a : Option Ptr} (hr : (Alloc I φ vtp fns (some p) ⋆ Grant I φ p) r)
    (hi : (P ctx vtp fns I φ b).inv (upd G 0 (r, .done a a)) m) (hc : m.current = 0)
    {Q' : Unit → (ThreadId → Gh) → Mem → Nat → Prop}
    (hq : ∀ G₁ m₁ r' d₁, (I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList) ⋆ plain) r' → m₁.current = 0 →
      (P ctx vtp fns I φ b).inv (upd G₁ 0 (r', .done a a)) m₁ → Q' () G₁ m₁ d₁) :
    (P ctx vtp fns I φ b).WP 0 (mem_Allocator_destroy__anon_7fa4accb9a56 ⟨ctx, vtp⟩ p) Q' G m d :=
  wp_call (destroy_spec p h) ⟨_, _, rfl⟩ hi hc hr fun _ G₁ m₁ r' d₁ _ => hq G₁ m₁ r' d₁

/-- **The spawn targets**: a target the protocol admits runs `producer`, then the child's end. -/
theorem dispatch_wp (tgt : Tgt) (g : Gh) (hg : (P ctx vtp fns I φ b).init tgt g) (u : ThreadId)
    (G : ThreadId → Gh) (m : Mem) (d : Nat) (hu : 0 < u) (hgu : G u = g)
    (hi : (P ctx vtp fns I φ b).inv G m) :
    (P ctx vtp fns I φ b).WP u (dispatch tgt) ((P ctx vtp fns I φ b).QKid u) G
      { m with current := u } d := by
  cases tgt with
  | producer a =>
    obtain ⟨⟨c, v⟩, p⟩ := a
    obtain ⟨hp, hs, hgo⟩ := hg
    cases hp
    obtain rfl : u = 1 := kid_id hi hu (by rw [hgu]; exact hgo)
    obtain ⟨r, x⟩ := g
    cases hgo
    have hw := producer_wp hfit h (G := G) (m := { m with current := 1 }) (d := d) hs
      (by rw [← hgu, upd_same]; exact inv_stop hi 1) rfl
    rw [show dispatch (.producer (⟨c, v⟩, ⟨some b, 0⟩)) = discard (producer ⟨c, v⟩ ⟨some b, 0⟩) from rfl,
      discard_concM]
    exact WP.map (WP.mono (fun _ _ _ _ ⟨_, _, hx, hr, hi'⟩ => kid_end hx hi' hr) hw)

omit h hfit in
/-- **The program's start**: any memory with one thread, `main`, which owns the allocator (its state,
the fee of an allocation, the vtable) and the plain mode; no atomic location is in a block that does not
exist yet. -/
structure Start (I : FAllocInv) (φ : Frac) (vtp : Ptr) (fns : VTableFns) (r₀ : Res) (m₀ : Mem) :
    Prop where
  own : FOwned (upd (fun _ => rnil) 0 r₀) rnil { m₀ with current := 0 }
  part : (I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList) ⋆ plain) r₀
  one : m₀.threads = #[{ spawner := 0, joined := true }]
  atomics : ∀ l ∈ m₀.atomics, l.block ≠ m₀.blocks.size

omit h hfit in
/-- `main`'s post: 0 or 42, every thread joined, and the allocator with all its memory is all that
is left. -/
def QM (I : FAllocInv) (φ : Frac) (vtp : Ptr) (fns : VTableFns) (v : BitVec 32) (_ : ThreadId → Gh)
    (m : Mem) (_ : Nat) : Prop :=
  (v = 0 ∨ v = 42) ∧ allConsumed m ∧ ∃ r, FOwned (upd (fun _ => rnil) 0 r) rnil m ∧
    (I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList) ⋆ plain) r

omit h hfit [Ext] in
/-- The slot's first value is computed without a step of the memory. -/
theorem init_atomics {m m' : Mem} {v : atomic_Value___u32}
    (h : ((atomic_Value___u32_init none).run m).run = some (.ok (v, m'))) : m'.atomics = m.atomics := by
  cases h; rfl

omit hfit in
/-- **`publishRead`**, from any start. -/
theorem main_wp {m₀ : Mem} {r₀ : Res} (hs : Start I φ vtp fns r₀ m₀) (d : Nat) :
    (P ctx vtp fns I φ m₀.blocks.size).WP 0 (publishRead ⟨ctx, vtp⟩) (QM I φ vtp fns) G0
      { m₀ with current := 0 } d := by
  obtain ⟨ho, hp, hth, hat⟩ := hs
  unfold publishRead
  fsym [FTriple.allocStack', init_atomics, WP.liftMem_ptrObserve, inv_start (wOf := wOf) (ctx := ctx), p_init (wOf := wOf) (ctx := ctx),
    inv_spawn (wOf := wOf) (ctx := ctx), wp_load1, wp_read, wp_join, wp_load2, destroy_wp h, wp_end, QM]

/-! ## The results -/

variable {m₀ : Mem} {r₀ : Res} (hs : Start I φ vtp fns r₀ m₀) (sys : Env)
  (hsys : sys.spawn = .available) {fuel : Nat} {o : Nat → Nat}
include hs hsys

/-- **Visibility, for every allocator**: a run of `publishRead` that returns gives 0 or 42, under every
schedule (every oracle `o`, every `fuel`), and all that is left is the allocator, with the fee of an
allocation: the memory is back. -/
theorem publishRead_spec {v : BitVec 32} {m : Mem}
    (hr : (Sched.run sys dispatch fuel o (publishRead ⟨ctx, vtp⟩) m₀).run = some (.ok (v, m))) :
    (v = 0 ∨ v = 42) ∧ ∃ r, FOwned (upd (fun _ => rnil) 0 r) rnil m ∧
      (I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList) ⋆ plain) r := by
  obtain ⟨_, _, hv, -, hm⟩ := (P ctx vtp fns I φ m₀.blocks.size).run_sound sys
    (Proto.of_available hsys) dispatch G0 (dispatch_wp hfit h) (fun _ _ _ _ _ hq => hq.2.1)
    (by rw [hs.one]; rfl) (main_wp h hs) hr
  exact ⟨hv, hm⟩

/-- **Lifetime, for every allocator**: no run of `publishRead` gives an error other than a stack
overflow, under any schedule: no data race, no access to a freed allocation, no invalid or double
free, no deadlock, no panic. -/
theorem publishRead_safe {err : Error} : err ≠ .stackOverflow →
    (Sched.run sys dispatch fuel o (publishRead ⟨ctx, vtp⟩) m₀).run ≠ some (.error err) :=
  (P ctx vtp fns I φ m₀.blocks.size).run_safe sys (Proto.of_available hsys) dispatch G0 rfl
    (dispatch_wp hfit h) (fun _ _ _ _ hq => hq.2.1) (by rw [hs.one]; rfl) (main_wp h hs)

end Publish.V0_17_1
