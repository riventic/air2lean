import ArenaSpecFixed.Retain
import ZigLean.Sep.Atomic.AtomicBits

/-!
# `ArenaSpecFixed`: `alloc`'s pure helpers and the state between its parts
-/

namespace AllocArena.ArenaSpecFixed

open Zig Zig.Region Zig.FAssn AllocArena.Core AllocArena.ArenaFixedLinux

/-- A live block's part lies below `2 ^ 63` in the address space. -/
theorem live_end {b : BlockId} {A l k₀ k : Nat} {P : FAssn} (ha : AddrOf b A P) (hl : Live b l k₀ P) (hr : Reaches b k P) :
    MemFacts P (A + k ≤ 2 ^ 63) := fun m r rF hh hp hs => by
  obtain ⟨b1, h1, rfl⟩ := ha m r rF hh hp
  obtain ⟨b2, h2, hlive, -⟩ := hl m r rF hh hp
  obtain ⟨b3, h3, hk⟩ := hr m r rF hh hp
  cases h1.symm.trans h2
  cases h1.symm.trans h3
  have := hs.2.2.2 b b1 h1 hlive
  omega

/-- The size of a node for `m` bytes: rounded down to even. -/
def SizePost (m : Nat) : Option (BitVec 64) → FAssn
  | none => ⟪2 ^ 64 ≤ m⟫
  | some r => ⟪r.toNat = m - m % 2⟫

theorem nodeSizeFor_spec (a n : BitVec 64) :
    FTotalTriple emp (StateT.lift (heap_ArenaAllocator_nodeSizeFor a n) : MemM _) (SizePost (a.toNat + n.toNat + 1)) := by
  unfold heap_ArenaAllocator_nodeSizeFor
  fsym

theorem alignedIndex_spec {P : FAssn} {b : BlockId} {A l k₀ m : Nat} (p : Ptr) (i : BitVec 64) (k : Nat) (hk : k < 64)
    (hb : p.block = some b) (h0 : 0 ≤ p.off) (ha : AddrOf b A P) (hl : Live b l k₀ P)
    (hr : Reaches b m P) (hm : p.off.toNat + i.toNat ≤ m) :
    FTTotalTriple P (heap_ArenaAllocator_alignedIndex p i ⟨BitVec.ofNat 6 k⟩)
      (fun r => ⟪i.toNat ≤ r.toNat ∧ r.toNat < i.toNat + 2 ^ k ∧ (A + p.off.toNat + r.toNat) % 2 ^ k = 0⟫ ⋆ P) := by
  refine FTTotalTriple.eupd (live_end ha hl hr).eupd (FTTotalTriple.lift fun hA => ?_)
  have h2 : 2 ^ k ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
  unfold heap_ArenaAllocator_alignedIndex
  fsym [FTTotalTriple.ptrAddr_of hb ha]

/-- `alignedIndex` in the head of the used nodes (`bumps`), whose region names the block and its end. -/
theorem alignedIndex_head {V : Type} {L : BumpLayout V} {t : STag} {v : V} {vs : List V} {γ e ei l k₀ : Nat} {P : FAssn}
    {b : BlockId} (p : Ptr) (i : BitVec 64) (k : Nat) (hw : Within (bumps L t (v :: vs) γ e ei) P) (ha : Active t P)
    (hk : k < 64) (hb : p.block = some b) (hpb : (L.buf v).ptr.block = some b) (hpo : p.off = (L.buf v).ptr.off)
    (hl : Live b l k₀ P) (h0 : 0 ≤ p.off) (hi : i.toNat ≤ (L.buf v).cap) :
    FTTotalTriple P (heap_ArenaAllocator_alignedIndex p i ⟨BitVec.ofNat 6 k⟩)
      (fun r => ⟪i.toNat ≤ r.toNat ∧ r.toNat < i.toNat + 2 ^ k ∧ ((L.buf v).A + p.off.toNat + r.toNat) % 2 ^ k = 0⟫ ⋆ P) :=
  alignedIndex_spec p i k hk hb h0 ((AddrOf.bumps hpb).of_within hw) hl (Reaches.bumps hw hpb ha) (by rw [hpo]; omega)

/-- The body of a function cut at a bind of its locals. -/
theorem cut {σ α β : Type} {P : FAssn} {x : CM Tgt σ α} {f : α → CM Tgt σ β} {s : σ} {S : β × σ → FAssn}
    (Q : α × σ → FAssn) (hx : CTriple P (x.run s) Q) (hf : ∀ r, CTriple (Q r) ((f r.1).run r.2) S) :
    CTriple P ((x >>= f).run s) S := by
  rw [StateT.run_bind]; exact CTriple.bind hx hf

section Alloc

variable (CI : ChildAlloc) (γ e : Nat) (ctx : Ptr)

/-- **The used nodes** from the head `u` with the ledger, and the caller's fee. One atom: a part that leaves the
used list alone carries it; `upper_open` and `upper_fold` open and close it. -/
@[fsym_atom] def Upper (φ : Frac) (u : Option Ptr) : FAssn :=
  FAssn.ex fun cu : Nat => node.Used CI γ e cu u ⋆ epFee γ e φ

theorem upper_fold {φ : Frac} {cu : Nat} {u : Option Ptr} :
    EUpd (node.Used CI γ e cu u ⋆ epFee γ e φ) (Upper CI γ e φ u) := EUpd.of_imp fun _ h => ⟨cu, h⟩

/-- **A whole node becomes the head and `p` is granted from it** (`node_push_alloc`), over `Upper`. -/
theorem upper_push {φ q : Frac} {u : Option Ptr} {N p : Ptr} {A Sz sz a : Nat} {K : BlockKind} {i : BitVec 64}
    {buf : Array Byte} (h0 : 0 ≤ N.off) (hal : (A + N.off.toNat) % 2 ^ 3 = 0) (hsz : sz % 2 = 0) (hb : buf.size = sz - 24)
    (hpb : p.block = N.block) (hlo : N.off + 24 ≤ p.off) (hhi : p.off.toNat < N.off.toNat + 24 + i.toNat)
    (hcap : 24 + i.toNat ≤ sz) (hpa : (A + p.off.toNat) % a = 0) :
    EUpd (Upper CI γ e φ u ⋆ (up (regionIn (N.add 16) A Sz K 8 (Enc.encode u)) ⋆ (up (regionIn (N.add (24 : Nat)) A Sz K 1 buf) ⋆
        (pshare N q (N.off.toNat + sz) CI.tag ⋆ (pclaim N N.off.toNat (N.off.toNat + sz) CI.tag ⋆
          ((wpts N (BitVec.ofNat 64 sz) ⋆ wpts (N.add 8) i) ⋆ CI.ntok N sz 3 A Sz K q))))))
      (FAssn.ex fun cu : Nat => node.Used CI γ e cu (some N) ⋆ FAssn.ex fun bs : Array Byte => FAssn.ex fun q' => FAssn.ex fun j =>
        ⟪bs.size = N.off.toNat + 24 + i.toNat - p.off.toNat⟫ ⋆ (up (regionIn p A Sz K a bs) ⋆
          (gfrag γ e j (p, bs.size, q', A, K, φ) ⋆ (pshare p q' (p.off.toNat + bs.size) (some (γ, e)) ⋆
            pclaim p p.off.toNat (p.off.toNat + bs.size) (some (γ, e)))))) :=
  EUpd.ex fun cu => ((EUpd.of_ac (by simp only [NodeLayout.words]; ac_rfl)).trans
    (node_push_alloc (Y := node) (c := cu) h0 hal hsz hb hpb hlo hhi hcap hpa)).trans (EUpd.of_imp fun _ h => ⟨_, h⟩)

/-- **`alloc`'s state at a return of a node that it has just pushed**: the node at `N` is the arena's head and `p` is
the next `n` bytes of its buffer from an aligned index, which end at its index `i`. -/
def Pushed (n k : Nat) (φ : Frac) (p : Ptr) : FAssn :=
  FAssn.ex fun N : Ptr => FAssn.ex fun A : Nat => FAssn.ex fun Sz : Nat => FAssn.ex fun K : BlockKind => FAssn.ex fun sz : Nat =>
    FAssn.ex fun q : Frac => FAssn.ex fun i : BitVec 64 => FAssn.ex fun buf : Array Byte => FAssn.ex fun u : Option Ptr =>
      FAssn.ex fun f : Option Ptr => FAssn.ex fun cf : Nat =>
        ⟪0 < n ∧ 0 ≤ N.off ∧ (A + N.off.toNat) % 2 ^ 3 = 0 ∧ sz % 2 = 0 ∧ buf.size = sz - 24 ∧ p.block = N.block ∧
          N.off + 24 ≤ p.off ∧ p.off.toNat + n = N.off.toNat + 24 + i.toNat ∧ 24 + i.toNat ≤ sz ∧
          (A + p.off.toNat) % 2 ^ k = 0⟫ ⋆
        ((mem CI ctx (some N) f ⋆ ((CI.cown ⋆ vtR CI.vtp CI.fns.toList) ⋆ (node.ChainC CI f cf ⋆ plain))) ⋆
          (Upper CI γ e φ u ⋆ (up (regionIn (N.add 16) A Sz K 8 (Enc.encode u)) ⋆ (up (regionIn (N.add (24 : Nat)) A Sz K 1 buf) ⋆
            (pshare N q (N.off.toNat + sz) CI.tag ⋆ (pclaim N N.off.toNat (N.off.toNat + sz) CI.tag ⋆
              ((wpts N (BitVec.ofNat 64 sz) ⋆ wpts (N.add 8) i) ⋆ CI.ntok N sz 3 A Sz K q)))))))

/-- The bytes at `p` are a grant of the arena (`upper_push`). -/
theorem pushed_grant {n k : Nat} {φ : Frac} {p : Ptr} :
    EUpd (Pushed CI γ e ctx n k φ p) ((inv CI γ e ctx).allocPost n k φ (some p) ⋆ plain) := by
  refine EUpd.exAll fun N => EUpd.exAll fun A => EUpd.exAll fun Sz => EUpd.exAll fun K => EUpd.exAll fun sz => EUpd.exAll fun q =>
    EUpd.exAll fun i => EUpd.exAll fun buf => EUpd.exAll fun u => EUpd.exAll fun f => EUpd.exAll fun cf =>
      EUpd.lift fun ⟨hn, h0, hal, hsz, hb, hpb, hlo, hend, hcap, hpa⟩ => ?_
  refine (EUpd.frameL (upper_push CI γ e h0 hal hsz hb hpb hlo (by omega) hcap hpa)).trans (EUpd.of_imp fun _ h => ?_)
  have h := sep_comm h
  obtain ⟨cu, h⟩ := sep_ex.mp h
  have ac : ∀ G B C D E V : FAssn, ((B ⋆ G) ⋆ (D ⋆ (E ⋆ (C ⋆ V)))) = (((D ⋆ (E ⋆ (B ⋆ C))) ⋆ G) ⋆ V) := by intros; ac_rfl
  refine sep_mono_left (fun _ h => ?_) (of_eq (ac _ _ _ _ _ _) h)
  refine sep_mono (fun _ h => ⟨cu, cf, some N, f, h⟩) (fun _ ⟨bs, q', j, h⟩ => ?_) h
  obtain ⟨hs, h⟩ := sep_lift.mp h
  have hs : bs.size = n := by omega
  refine ⟨bs, sep_lift.mpr ⟨hs, A, Sz, K, q', sep_mono_right (fun _ => sep_mono_left fun _ h => ⟨j, h⟩) h⟩⟩

/-- **`tryPushNode`** of a node at `N` whose link holds the head `u`: in one thread the head is still `u`, so it
succeeds. It reads the node's header word and the head's, which tell that they are two nodes. -/
theorem tryPush_ct (φ : Frac) (u f : Option Ptr) (N : Ptr) (v : BitVec 64) (A S : Nat) (K : BlockKind) :
    CTriple (Tgt := Tgt) (mem CI ctx u f ⋆ (Upper CI γ e φ u ⋆ (wpts N v ⋆
        up (regionIn (N.add 16) A S K 8 (Enc.encode u))))) (heap_ArenaAllocator_tryPushNode ctx N)
      (fun r => ⟪r = .success⟫ ⋆ (mem CI ctx (some N) f ⋆ (Upper CI γ e φ u ⋆ (wpts N v ⋆
        up (regionIn (N.add 16) A S K 8 (Enc.encode u)))))) := by
  unfold heap_ArenaAllocator_tryPushNode
  simp only [Upper]
  rcases u with _ | H <;> fsym

/-- What the walk of the free list leaves alone: the child, the used nodes, the caller's fee. -/
def Rest (φ : Frac) (u : Option Ptr) : FAssn :=
  (CI.cown ⋆ vtR CI.vtp CI.fns.toList) ⋆ (Upper CI γ e φ u ⋆ plain)

/-- The arena with the list heads `u` and `f`, and the caller's fee. -/
def At (φ : Frac) (u f : Option Ptr) : FAssn :=
  FAssn.ex fun cf : Nat => mem CI ctx u f ⋆ (node.ChainC CI f cf ⋆ Rest CI γ e φ u)

/-- The state at the top of `loop31`: no new node yet. -/
def Inv31 (φ : Frac) (s : heap_ArenaAllocator_allocLocals) : FAssn :=
  FAssn.ex fun f : Option Ptr => ⟪s.cur_new_node = none⟫ ⋆ At CI γ e ctx φ s.cur_first_node f

/-- The state between the parts of the body: the first node is in the locals with its capacity. -/
def Mid (φ : Frac) (s : heap_ArenaAllocator_allocLocals) : FAssn :=
  FAssn.ex fun f : Option Ptr => ⟪s.cur_new_node = none ∧ s.local34.toNat + 24 ≤ 2 ^ 63⟫ ⋆ At CI γ e ctx φ s.local33 f

/-- What a part of the body leaves: `alloc`'s result, or the state for the next part, which starts at the exit `nx`
(`none` at the end of the body). -/
def Part (nx : Option heap_ArenaAllocator_allocExit) (len k : Nat) (φ : Frac) :
    heap_ArenaAllocator_allocExit × heap_ArenaAllocator_allocLocals → FAssn
  | (.ret v, _) => (inv CI γ e ctx).allocPost len k φ v ⋆ plain
  | (x, s) => ⟪nx = some x⟫ ⋆ Mid CI γ e ctx φ s

/-- A failure leaves the arena as it was, and the fee. -/
theorem at_none {n k : Nat} {φ : Frac} {r : Res}
    (h : (FAssn.ex fun u : Option Ptr => FAssn.ex fun f : Option Ptr => At CI γ e ctx φ u f) r) :
    ((inv CI γ e ctx).allocPost n k φ none ⋆ plain) r := by
  obtain ⟨u, f, cf, h⟩ := h
  have ac : ∀ M F C U V : FAssn, (M ⋆ (F ⋆ (C ⋆ (U ⋆ V)))) = (U ⋆ (M ⋆ (F ⋆ (C ⋆ V)))) := by intros; ac_rfl
  obtain ⟨cu, h⟩ := sep_ex.mp (of_eq (ac _ _ _ _ _) h)
  have ac : ∀ M F C U E V : FAssn, ((U ⋆ E) ⋆ (M ⋆ (F ⋆ (C ⋆ V)))) = (((M ⋆ (C ⋆ (U ⋆ F))) ⋆ E) ⋆ V) := by intros; ac_rfl
  exact sep_mono_left (fun _ => sep_mono_left fun _ h => ⟨cu, cf, u, f, h⟩) (of_eq (ac _ _ _ _ _ _) h)

/-- `Part`, where a returned block is told by the node that `alloc` has just pushed, and a failure by the arena. -/
def PartP (nx : Option heap_ArenaAllocator_allocExit) (len k : Nat) (φ : Frac) :
    heap_ArenaAllocator_allocExit × heap_ArenaAllocator_allocLocals → FAssn
  | (.ret (some p), _) => Pushed CI γ e ctx len k φ p
  | (.ret none, _) => FAssn.ex fun u : Option Ptr => FAssn.ex fun f : Option Ptr => At CI γ e ctx φ u f
  | r => Part CI γ e ctx nx len k φ r

theorem partP_part {nx : Option heap_ArenaAllocator_allocExit} {len k : Nat} {φ : Frac}
    (r : heap_ArenaAllocator_allocExit × heap_ArenaAllocator_allocLocals) :
    EUpd (PartP CI γ e ctx nx len k φ r) (Part CI γ e ctx nx len k φ r) := by
  obtain ⟨x, s⟩ := r
  cases x <;> try exact EUpd.of_imp fun _ h => h
  rename_i v
  cases v <;> first | exact pushed_grant CI γ e ctx | exact EUpd.of_imp fun _ => at_none CI γ e ctx

end Alloc

end AllocArena.ArenaSpecFixed
