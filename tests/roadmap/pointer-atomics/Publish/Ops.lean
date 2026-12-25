import Publish.Protocol
import ZigLean.Sep.Fsym.AutoAll

/-!
# The steps of `publishRead`

The client's steps as rules of its protocol (`Publish/Protocol.lean`), each an instance of a rule of
`ViewWords`: a call of the allocator and a thread's own code on its part, the producer's release store,
`main`'s two loads (each takes the allocation if it reads the pointer and `main` does not have it
yet), the start, the spawn, the producer's end, the join, and the end of the slot, after which `main`
has the allocator back.
-/

namespace Zig
namespace PublishClient

open Conc Conc.Proto Zig Zig.FAssn

variable {Tgt σ α : Type} {I : FAllocInv} {φ : Frac} {vtp ctx : Ptr} {fns : VTableFns}
  {wOf : Tgt → Option (Ptr × Ptr × Ptr)} {b : BlockId} {s : σ} {G : ThreadId → Gh} {m m' : Mem}
  {r : Res} {n : Nat} {t : ThreadId} {x : Ph}

local notation "Pr" => proto I φ vtp fns wOf ctx b

/-! ## A thread's own code -/

/-- A pointer that is not `undefined` is observed without a step (its null test). -/
theorem wp_observe {p : Ptr} {Q' : Unit → (ThreadId → Gh) → Mem → Nat → Prop}
    (hu : p.isUndef = false) (h : Q' () G m n) :
    (Pr).WP t (ConcM.liftMem (StateT.lift (ptrObserve p)) : ConcM Tgt Unit) Q' G m n :=
  WP.liftMem_pure (by simp [ptrObserve, hu]) rfl h

/-- **A call by a running thread** on its part (an entry of the allocator, by `CAllocSpec`). -/
theorem wp_call {f : ConcM Tgt α} {Pa : FAssn} {Qa : α → FAssn} (hx : CTriple Pa f Qa)
    (hl : (S b).live x) (hi : (Pr).inv (upd G t (r, x)) m) (hc : m.current = t) (hpa : Pa r)
    {Q' : α → (ThreadId → Gh) → Mem → Nat → Prop}
    (h : ∀ a G₁ m₁ r' d, d ≤ n → Qa a r' → m₁.current = t → (Pr).inv (upd G₁ t (r', x)) m₁ →
      Q' a G₁ m₁ d) : (Pr).WP t f Q' G m n :=
  ViewWords.call_wp rfl rfl hx hl hi hc hpa h

/-- **The producer's write of 42** to its allocation. -/
theorem wp_fill {p : Ptr} (hi : (Pr).inv (upd G 1 (r, .go)) m) (hc : m.current = 1)
    (hpa : (I.own ⋆ (I.allocResult 2 4 φ (.ok p) ⋆ vtR vtp fns.toList) ⋆ plain) r)
    {Q' : Unit → (ThreadId → Gh) → Mem → Nat → Prop}
    (h : ∀ m' r', m'.current = 1 → (Alloc I φ vtp fns (some p) ⋆ Grant I φ p) r' →
      (Pr).inv (upd G 1 (r', .go)) m' → Q' () G m' n) :
    (Pr).WP 1 (ConcM.liftMem (store 4 p (42 : BitVec 32)) : ConcM Tgt Unit) Q' G m n := by
  refine ViewWords.step_wp (S := S b) rfl rfl ⟨_, _, rfl⟩ hi hc (Pa := _) (Qa := fun _ =>
    Alloc I φ vtp fns (some p) ⋆ Grant I φ p) ?_ hpa fun _ m' r' _ hq hc' _ hi' => h m' r' hc' hq hi'
  unfold Alloc Grant
  fsym
  rw [writeBytes_all (by rw [LawfulEnc.size_encode]; rfl)]
  exact LawfulEnc.decode_encode _

/-- **`main`'s read of the allocation** that it took. -/
theorem wp_read {p : Ptr} (hi : (Pr).inv (upd G 0 (r, .got (some p))) m) (hc : m.current = 0)
    (hpa : Grant I φ p r) {Q' : BitVec 32 → (ThreadId → Gh) → Mem → Nat → Prop}
    (h : ∀ m' r', m'.current = 0 → Grant I φ p r' →
      (Pr).inv (upd G 0 (r', .got (some p))) m' → Q' 42 G m' n) :
    (Pr).WP 0 (ConcM.liftMem (load (BitVec 32) 4 p) : ConcM Tgt (BitVec 32)) Q' G m n := by
  refine ViewWords.step_wp (S := S b) rfl rfl ⟨_, _, rfl⟩ hi hc (Pa := _) (Qa := fun v =>
    ⟪v = (42 : BitVec 32)⟫ ⋆ Grant I φ p) ?_ hpa fun v m' r' _ hq hc' _ hi' => ?_
  · unfold Grant
    fsym
  · obtain ⟨rfl, hq₁⟩ := sep_lift.mp hq
    exact h m' r' hc' hq₁ hi'

/-! ## The slot's loads and store -/

/-- A published pointer is defined. -/
theorem Grant.isUndef {p : Ptr} (h : Grant I φ p r) : p.isUndef = false := by
  obtain ⟨_, h⟩ := h
  obtain ⟨_, _, _, _, _, _, -, -, -, _, _, -, -, -, _, _, -, -, ⟨_, h⟩, -⟩ := (sep_lift.mp h).2
  exact Ptr.isUndef_of_block (sep_lift.mp h).1

/-- **`main`'s acquire load**: `null`, or the pointer and with it the allocation. -/
theorem wp_load1 (hi : (Pr).inv (upd G 0 (r, .run)) m) (hr : emp r)
    {Q' : Option Ptr × σ → (ThreadId → Gh) → Mem → Nat → Prop}
    (h₀ : ∀ k G₁ m' r', n = k + 1 → m'.current = 0 → emp r' →
      (Pr).inv (upd G₁ 0 (r', .got none)) m' → Q' (none, s) G₁ m' k)
    (h₁ : ∀ k G₁ m' r' p, n = k + 1 → m'.current = 0 → Grant I φ p r' → p.isUndef = false →
      (Pr).inv (upd G₁ 0 (r', .got (some p))) m' → Q' (some p, s) G₁ m' k) :
    (Pr).WP 0 ((atomicLoadPtrC (Option Ptr) .acquire 8 ⟨some b, 0⟩ : CM Tgt σ (Option Ptr)).run s)
      Q' G m n := by
  refine ViewWords.loadPtr_wp (S := S b) (x := .run) rfl rfl () rfl rfl (fun a _ => rdOf a)
    ⟨_, _, rfl⟩ hi (fun Y z T j a v h0 hR hj _ => R_main hR (by rw [h0]; nofun) (by cases a <;> nofun)
      (by rw [h0]; cases a <;> rfl) fun hv => by rw [h0] at hv; exact hv.load1 hj)
    fun k G₁ m' a _ hk hc hi' => ?_
  cases a with
  | none => exact h₀ k G₁ m' r hk hc hr hi'
  | some c =>
    obtain ⟨rA, hA, hd, hi''⟩ := ViewWords.take (S := S b) (P := Pr) (x := .rd c) rfl () 1 (some c)
      (.got (some c)) ⟨_, _, rfl⟩ hi'
      (fun Y z T h0 hR => by
        have hv := hR.2.2
        rw [h0] at hv
        have hh := hv.hist
        rw [hv.read c rfl] at hh
        obtain ⟨h1, h2⟩ := hh.pending
        obtain ⟨_, hw, hH, -⟩ := hh
        refine ⟨h1, ?_, h2⟩
        have := hv.all (.inr (.inr nofun))
        rw [hH] at this
        exact this.symm ▸ Nat.lt_succ_self 1)
      (fun Y z T h0 hR => R_main hR (by rw [h0]; nofun) nofun (by rw [h0]; rfl) fun hv => by
        rw [h0] at hv; exact hv.take1)
    have hg := sep_emp.mp (sep_comm ⟨r, rA, hd, rfl, hr, hA⟩)
    exact h₁ k G₁ m' _ c hk hc hg (Grant.isUndef hg) hi''

/-- **The producer's release store** of its pointer: it leaves the allocation with the write. -/
theorem wp_publish {p : Ptr} (hi : (Pr).inv (upd G 1 (r, .go)) m)
    (hr : (Alloc I φ vtp fns (some p) ⋆ Grant I φ p) r)
    {Q' : Unit × σ → (ThreadId → Gh) → Mem → Nat → Prop}
    (h : ∀ k G₁ m' r', n = k + 1 → m'.current = 1 → Alloc I φ vtp fns (some p) r' →
      (Pr).inv (upd G₁ 1 (r', .sent p)) m' → Q' ((), s) G₁ m' k) :
    (Pr).WP 1 ((atomicStorePtrC .release 8 ⟨some b, 0⟩ (some p) : CM Tgt σ Unit).run s) Q' G m n := by
  haveI : LawfulEnc ((S b).α ()) := inferInstanceAs (LawfulEnc (Option Ptr))
  refine ViewWords.storePtr_wp (S := S b) (x := .go) (a := some p) rfl rfl () rfl rfl
    (LawfulEnc.size_encode (α := Option Ptr) _) (.sent p) ⟨_, _, rfl⟩ hi hr (.of_imp fun _ h => h)
    (fun Y z T h1 hR => ?_) h
  have hv := hR.2.2
  rw [h1] at hv
  exact ⟨hv.kid nofun, R_kid hR (by rw [h1]; rfl) fun hv => by rw [h1] at hv; exact hv.store⟩

/-- **`main`'s load behind the join** reads what the producer stored: `main` has the allocation now, if
there is one. -/
theorem wp_load2 {t o : Option Ptr} (hi : (Pr).inv (upd G 0 (r, .jn t o)) m)
    (hr : (Alloc I φ vtp fns o ⋆ Q I φ () t) r)
    {Q' : Option Ptr × σ → (ThreadId → Gh) → Mem → Nat → Prop}
    (h₀ : ∀ k G₁ m' r', n = k + 1 → m'.current = 0 →
      (I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList) ⋆ plain) r' →
      (Pr).inv (upd G₁ 0 (r', .done none none)) m' → Q' (none, s) G₁ m' k)
    (h₁ : ∀ k G₁ m' r' p, n = k + 1 → m'.current = 0 → (Alloc I φ vtp fns (some p) ⋆ Grant I φ p) r' →
      p.isUndef = false → (Pr).inv (upd G₁ 0 (r', .done (some p) (some p))) m' →
      Q' (some p, s) G₁ m' k) :
    (Pr).WP 0 ((atomicLoadPtrC (Option Ptr) .relaxed 8 ⟨some b, 0⟩ : CM Tgt σ (Option Ptr)).run s)
      Q' G m n := by
  have h : ∀ k G₁ m' r' a, n = k + 1 → m'.current = 0 → (Alloc I φ vtp fns a ⋆ Q I φ () a) r' →
      (Pr).inv (upd G₁ 0 (r', .done a a)) m' → Q' (a, s) G₁ m' k := by
    intro k G₁ m' r' a hk hc hr hi'
    cases a with
    | none => exact h₀ k G₁ m' r' hk hc (sep_emp.mp hr) hi'
    | some p =>
      obtain ⟨_, _, -, -, -, hg⟩ := id hr
      exact h₁ k G₁ m' r' p hk hc hr (Grant.isUndef hg) hi'
  -- what `main` took is what the producer stored
  have hto : ∀ c, t = some c → o = some c := fun c e => by
    obtain ⟨z, hR⟩ := ViewWords.Inv.rel (S := S b) hi
    have hv := hR.2.2
    simp only [upd_self] at hv
    have := hv.read c e
    rwa [hv.sum o rfl] at this
  refine ViewWords.loadPtr_wp (S := S b) (x := .jn t o) rfl rfl () rfl rfl (fun a _ => lastOf o t a)
    ⟨_, _, rfl⟩ hi (fun Y z T j a v h0 hR hj hvw => R_main hR (by rw [h0]; nofun)
      (by cases t <;> cases a <;> nofun) (by rw [h0]; cases t <;> cases a <;> rfl) fun hv => by
        rw [h0] at hv; exact hv.load2 hj hvw)
    fun k G₁ m' a _ hk hc hi' => ?_
  -- what the last state says: `main` read what the producer stored
  have fin : ∀ {r' : Res} {a : Option Ptr}, (Pr).inv (upd G₁ 0 (r', .done a o)) m' → a = o :=
    fun hi' => by
      obtain ⟨z, hR⟩ := ViewWords.Inv.rel (S := S b) hi'
      exact hR.2.2.last _ _ (by simp only [upd_self])
  have own : ∀ {a : Option Ptr}, t = a → (Pr).inv (upd G₁ 0 (r, .done a o)) m' →
      Q' (a, s) G₁ m' k := fun e hi' => by
    obtain rfl := fin hi'
    subst e
    exact h k G₁ m' r _ hk hc hr hi'
  match t, a with
  | none, none => exact own rfl hi'
  | some c, a =>
    exact own ((fin hi').trans (hto c rfl)).symm hi'
  | none, some c =>
    obtain ⟨rA, hA, hd, hi''⟩ := ViewWords.take (S := S b) (P := Pr) (x := .rd2 c o) rfl () 1 (some c)
      (.done (some c) o) ⟨_, _, rfl⟩ hi'
      (fun Y z T h0 hR => by
        have hv := hR.2.2
        rw [h0] at hv
        have hh := hv.hist
        rw [hv.read c rfl] at hh
        obtain ⟨h1, h2⟩ := hh.pending
        obtain ⟨_, hw, hH, -⟩ := hh
        refine ⟨h1, ?_, h2⟩
        have := hv.all (.inr (.inr nofun))
        rw [hH] at this
        exact this.symm ▸ Nat.lt_succ_self 1)
      (fun Y z T h0 hR => R_main hR (by rw [h0]; nofun) nofun (by rw [h0]; rfl) fun hv => by
        rw [h0] at hv; exact hv.take2)
    obtain rfl := fin hi''
    refine h k G₁ m' _ _ hk hc ?_ hi''
    exact ⟨r, rA, hd, rfl, sep_emp.mp hr, hA⟩

/-! ## The start and the spawn -/

/-- No thread at the start. -/
def G0 : ThreadId → Gh := fun _ => (rnil, .none)

/-- `main`'s part before its spawn: the allocator. (A structure: the walk tells it from the part that
`main` started with.) -/
structure Pre (I : FAllocInv) (φ : Frac) (vtp : Ptr) (fns : VTableFns) (r : Res) : Prop where
  part : Alloc I φ vtp fns none r

/-- **Before the spawn**: `main` owns the slot after its store of `null` (`bs`), the slot's extent and
the allocator; the invariant holds with `main` at `pre`. No atomic location is in the slot's block, which
is new. -/
theorem inv_start {A : Nat} {bs : Array Byte} {as : Array ALoc} (ho : FOwned (upd (fun _ => rnil) 0 r) rnil m)
    (hF : ((up (bytesAt ⟨some b, 0⟩ A 8 .stack bs) ⋆ bext b 8 .stack) ⋆
      (I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList) ⋆ plain)) r)
    (hs : bs.size = 8) (h0 : bs.extract 0 8 = Enc.encode (none : Option Ptr)) (hA : A % 8 = 0)
    (hth : m.threads = #[{ spawner := 0, joined := true }]) (ha : m.atomics = as)
    (hat : ∀ l ∈ as, ¬ l.block = b) :
    ∃ rM, Pre I φ vtp fns rM ∧ (Pr).inv (upd G0 0 (rM, .pre)) m := by
  rw [Array.extract_eq_self_of_le (by rw [hs]; exact Nat.le_refl _)] at h0
  subst h0 ha
  have hF' : (Alloc I φ vtp fns none ⋆ ((up (bytesAt ⟨some b, 0⟩ A 8 .stack
      (Enc.encode (none : Option Ptr))) ⋆ emp) ⋆ bext b 8 .stack)) r := by
    rw [sep_emp_eq]; exact sep_comm hF
  obtain ⟨rM, hp, hi⟩ := ViewWords.start (S := S b) (x := .pre) (xn := .none) (A := fun _ => A) (Sz := fun _ => 8) (Q := Q I φ)
    (K := fun _ => .stack) (a := fun _ => (none : Option Ptr)) (is := [()]) ho hF'
    (fun _ => List.mem_cons_self ..) (fun _ => rfl) (fun _ => rfl) (fun _ => by simpa [S] using hA)
    (fun _ => nofun) (by rw [hth]; rfl) (fun l hl _ => hat l hl) (by
      rw [hth]
      refine ⟨?_, .inl ⟨rfl, upd_self _ _ _⟩, ?_⟩
      · rw [fj_upd]; exact FJ.Rel.start
      · rw [upd_self, upd_ne _ _ (by decide : (1 : ThreadId) ≠ 0)]
        exact ⟨⟨rfl, rfl⟩, Nat.le_refl _, Nat.le_refl _, nofun, fun _ => rfl, nofun, nofun, fun _ => rfl,
          nofun⟩)
  exact ⟨rM, ⟨hp⟩, hi⟩

/-- The producer has a start value: what `main` gives it at the fork. -/
theorem p_init {tgt : Tgt} {rM : Res} (hp : Pre I φ vtp fns rM)
    (hw : wOf tgt = some (ctx, vtp, ⟨some b, 0⟩)) : ∃ g, (Pr).init tgt g :=
  ⟨(rM, .go), hw, hp.part, rfl⟩

/-- **`main`'s spawn of the producer**, which gets all that `main` has. -/
theorem inv_spawn {k : ThreadId} {rM : Res} (hp : Pre I φ vtp fns rM) (hi : (Pr).inv G m)
    (hg : G 0 = (rM, .pre))
    (hf : (Thread.fork.run { m with current := 0 }).run = some (.ok (k, m'))) :
    k = 1 ∧ m'.current = 0 ∧ ∃ r₁ r₂, emp r₁ ∧ Alloc I φ vtp fns none r₂ ∧
      (Pr).inv (upd (upd G 1 (r₂, .go)) 0 (r₁, .run)) m' := by
  obtain ⟨z, hR⟩ := ViewWords.Inv.rel (S := S b) hi
  have h1 := (R_spawn hR (by simp only [hg])).1
  obtain ⟨rfl, hc, r₁, r₂, ha, hb, hi'⟩ := ViewWords.spawn (S := S b) (P := Pr) (x := .pre) rfl .go .run
    ⟨_, _, rfl⟩ hi hg hp.part (.of_imp fun _ h => sep_comm (sep_emp.mpr h)) hf fun Y z h0 h => (R_spawn h h0).2
  rw [h1] at hi'
  exact ⟨h1, hc, r₁, r₂, ha, hb, hi'⟩

/-! ## The producer's end and `main`'s join -/

/-- The invariant reads no current thread. -/
theorem inv_stop (hi : (Pr).inv G m) (t : ThreadId) : (Pr).inv G { m with current := t } :=
  ViewWords.Inv.stop (S := S b) hi t

/-- A spawned thread that starts is the producer. -/
theorem kid_id (hi : (Pr).inv G m) {u : ThreadId} (hu : 0 < u) (hg : (G u).2 = .go) : u = 1 := by
  obtain ⟨_, hR⟩ := ViewWords.Inv.rel (S := S b) hi
  exact R_kid_id hR hu hg

/-- **The producer's end**, with or without its store. -/
theorem kid_end (hx : x = .go ∨ ∃ c, x = .sent c) (hi : (Pr).inv (upd G 1 (r, x)) m)
    (hr : Alloc I φ vtp fns x.out r) : (Pr).QKid 1 () G m n := by
  have hj : joinedAll 1 m := by
    obtain ⟨_, hR⟩ := ViewWords.Inv.rel (S := S b) hi
    exact R_kid_joinedAll hR (by simp only [upd_self]; rcases hx with rfl | ⟨_, rfl⟩ <;> rfl)
  refine ⟨_, ViewWords.move (S := S b) rfl (.fin x.out) hi fun Y z h1 hR => ?_, ⟨_, rfl, hr⟩, fun _ => hj⟩
  subst h1; exact R_fin hR hx

/-- **`main`'s join**: it has the allocator again. -/
theorem wp_join {t : Option Ptr} (hi : (Pr).inv (upd G 0 (r, .got t)) m)
    (hr : Q I φ () t r) {Q' : Unit × σ → (ThreadId → Gh) → Mem → Nat → Prop}
    (h : ∀ k G₁ m' r' o, n = k + 1 → m'.current = 0 →
      (Alloc I φ vtp fns o ⋆ Q I φ () t) r' →
      (Pr).inv (upd G₁ 0 (r', .jn t o)) m' → Q' ((), s) G₁ m' k) :
    (Pr).WP 0 ((joinC 1 : CM Tgt σ Unit).run s) Q' G m n := by
  refine ViewWords.join_wp (S := S b) (x := .got t) rfl rfl (fun y => .jn t y.out) ⟨_, _, rfl⟩
    (by decide) (by decide) (by show (0 : Nat) < 1; decide)
    (show (Pr).joins (r, .got t) from ⟨t, rfl⟩) hi (fun Y z T hR h0 => R_child hR h0)
    (fun Y z T g ⟨o, hg, _⟩ h1 h0 hR => by rw [hg] at h1 ⊢; exact R_join hR h0 h1)
    fun k G₁ m' hk ⟨o, hg, ho⟩ _ hd hc hi' => ?_
  rw [hg] at hi'
  exact h k G₁ m' _ o hk hc (sep_comm ⟨_, _, hd, rfl, hr, ho⟩) hi'

/-! ## The end -/

/-- **The end of the slot**: `main` is the only thread left, takes the slot back as plain memory and
frees it; the allocator is all that it has. -/
theorem wp_end {a : Option Ptr} (hi : (Pr).inv (upd G 0 (r, .done a a)) m) (hc : m.current = 0)
    (hr : (I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList) ⋆ plain) r)
    {Q' : Unit → (ThreadId → Gh) → Mem → Nat → Prop}
    (h : ∀ m' r', m'.current = 0 → joinedAll 0 m' → FOwned (upd (fun _ => rnil) 0 r') rnil m' →
      (I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList) ⋆ plain) r' → Q' () G m' n) :
    (Pr).WP 0 (ConcM.liftMem (free ⟨some b, 0⟩) : ConcM Tgt Unit) Q' G m n := by
  have ht := ViewWords.Inv.live (S := S b) hi (u := 0) ⟨_, _, by simp only [upd_self]; rfl⟩
  obtain ⟨_, z, rE, hR, -, hE, ho⟩ := ViewWords.finish (S := S b) (x := .done a a) rfl (fun r hr l => by
    rw [bauth_eq hr]; simp [Res.owned, FHeap.empty, Ghost.atExt, SCell.cell_zero]) ⟨_, _, rfl⟩ hi hc
    fun Y z h0 hR => R_end hR h0
  have hj : joinedAll 0 m := R_joinedAll hR (upd_self _ _ _)
  -- the slot's bytes
  obtain ⟨rR, -, -, hh⟩ := ho.part ht.1
  rw [upd_self] at hh
  obtain ⟨blk, hb, hl, hsz, hk, -⟩ := hh.bauth (b := b) (S := 8) (K := .stack)
    (R := (fun r' => r' = r) ⋆ (fun r' => r' = cellsAt (S b).In m)) (by
      rw [show ∀ x y z : FAssn, (z ⋆ (x ⋆ y)) = (x ⋆ (y ⋆ z)) by intros; ac_rfl]; exact hE)
  have hcells := up_bytesAt_cellsAt (p := ⟨some b, 0⟩) (n := 8) rfl (Int.le_refl 0) hb hl
    (by rw [hsz]; exact Nat.le_refl 8) (by rw [hk]; exact Nat.le_refl 0)
  rw [hsz, hk] at hcells
  have hin : ∀ l : Zig.Loc, (S b).In l ↔ l.1 = b ∧ (0 : Int).toNat ≤ l.2 ∧ l.2 < (0 : Int).toNat + 8 :=
    fun l => ⟨fun ⟨_, h⟩ => h, fun h => ⟨(), h⟩⟩
  have e : cellsAt (S b).In m = cellsAt (fun l => l.1 = b ∧ (0 : Int).toNat ≤ l.2 ∧
      l.2 < (0 : Int).toNat + 8) m := by simp only [cellsAt, hin]
  have hE' : ((up (bytesAt ⟨some b, 0⟩ blk.addr 8 .stack
      (blk.bytes.extract (0 : Int).toNat ((0 : Int).toNat + 8))) ⋆ bext b 8 .stack) ⋆
        (I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList) ⋆ plain)) rE :=
    sep_comm (sep_mono_left (fun _ (e : _ = r) => by subst e; exact hr) (sep_mono_right
      (fun _ h => sep_mono_left (fun _ h => by subst h; rw [e]; exact hcells) h) hE))
  have hs8 : (blk.bytes.extract (0 : Int).toNat ((0 : Int).toNat + 8)).size = 8 := by simp [hsz]
  have htt : FTTriple ((up (bytesAt ⟨some b, 0⟩ blk.addr 8 .stack
      (blk.bytes.extract (0 : Int).toNat ((0 : Int).toNat + 8))) ⋆ bext b 8 .stack) ⋆
        (I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList) ⋆ plain)) (free ⟨some b, 0⟩)
      (fun _ => I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList) ⋆ plain) := by
    generalize blk.bytes.extract (0 : Int).toNat ((0 : Int).toNat + 8) = bs at hs8 ⊢
    fsym
  refine WP.liftMem_fownedR htt ho hc ht.1 (by rw [upd_self]; exact hE') fun _ m' r' hr' ho' hq _ => ?_
  obtain ⟨_, _, -, -, e⟩ := free_ok hr'
  exact h m' r' (by rw [e]; exact hc) (joinedAll_of_threads hj (by rw [e]))
    (by rwa [upd_upd] at ho') hq

end PublishClient
end Zig
