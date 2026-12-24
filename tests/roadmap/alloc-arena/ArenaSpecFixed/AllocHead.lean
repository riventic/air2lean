import ArenaSpecFixed.AllocInv

/-!
# `ArenaSpecFixed`: `alloc` on the first node
-/

namespace AllocArena.ArenaSpecFixed

open Zig Zig.Region Zig.FAssn AllocArena.Core AllocArena.ArenaFixedLinux NodeLayout

section Alloc

variable (CI : ChildAlloc) (h : CAllocSpec (CVTable.dispatch tables CI.fns) CI.cctx CI.toFAllocInv)
  (γ e : Nat) (ctx : Ptr)

/-- **`alloc`'s state at a return of a block of the first node**: its index word already holds the grant's end `i`,
the ledger is still at the index `ei`. -/
def Taken (n k : Nat) (φ : Frac) (p : Ptr) : FAssn :=
  FAssn.ex fun nd : ChildNode => FAssn.ex fun ns : List ChildNode => FAssn.ex fun i : BitVec 64 => FAssn.ex fun ei : Nat =>
    FAssn.ex fun f : Option Ptr => FAssn.ex fun cf : Nat =>
      ⟪0 < n ∧ nd.Facts node ∧ p.block = nd.N.block ∧ nd.N.off + 24 + ei ≤ p.off ∧ p.off.toNat + n = nd.N.off.toNat + 24 + i.toNat ∧
        24 + i.toNat ≤ nd.sz ∧ (nd.A + p.off.toNat) % 2 ^ k = 0⟫ ⋆
      ((mem CI ctx (some nd.N) f ⋆ ((CI.cown ⋆ vtR CI.vtp CI.fns.toList) ⋆ (node.ChainC CI f cf ⋆ plain))) ⋆
        ((node.own1 CI nd i ⋆ up (regionIn (nd.N.add 16) nd.A nd.S nd.K 8 (Enc.encode (ns.head?.map ChildNode.N)))) ⋆
          (bumps (node.lay CI) CI.tag (nd :: ns) γ e ei ⋆ epFee γ e φ)))

/-- The bytes at `p` are a grant of the arena (`bumps_alloc`). -/
theorem taken_grant {n k : Nat} {φ : Frac} {p : Ptr} :
    EUpd (Taken CI γ e ctx n k φ p) ((inv CI γ e ctx).allocPost n k φ (some p) ⋆ plain) := by
  refine EUpd.exAll fun nd => EUpd.exAll fun ns => EUpd.exAll fun i => EUpd.exAll fun ei => EUpd.exAll fun f => EUpd.exAll fun cf =>
    EUpd.lift fun ⟨hn, hf, hpb, hlo, hend, hcap, hpa⟩ => ?_
  have h0 := hf.off0
  have e1 : (nd.N.add (24 : Nat)).off.toNat = nd.N.off.toNat + 24 := by simp only [Ptr.add]; omega
  refine (EUpd.frameL (EUpd.frameL (bumps_alloc (L := node.lay CI) (v := nd) (p := p) (ej := i.toNat) (a := 2 ^ k) hpb
    (by simp only [lay_buf, Ptr.add]; omega) (by simp only [lay_buf]; omega) (by simp only [lay_buf]; omega)
    hpa))).trans (EUpd.of_imp fun _ h => ?_)
  have ac : ∀ G B C D E V X : FAssn, ((D ⋆ (E ⋆ (C ⋆ V))) ⋆ (X ⋆ (B ⋆ G))) = (((D ⋆ (E ⋆ ((X ⋆ B) ⋆ C))) ⋆ G) ⋆ V) := by intros; ac_rfl
  refine sep_mono_left (fun _ h => ?_) (of_eq (ac _ _ _ _ _ _ _) h)
  refine sep_mono (fun _ h => ⟨_, cf, some nd.N, f, sep_mono_right (fun _ => sep_mono_right fun _ => sep_mono_left fun _ h =>
    ⟨nd, ns, i, sep_lift.mpr ⟨⟨rfl, hf, rfl⟩, sep_assoc h⟩⟩) h⟩) (fun _ ⟨bs, q', j, h⟩ => ?_) h
  obtain ⟨hs, h⟩ := sep_lift.mp h
  have hs : bs.size = n := by simp only [lay_buf] at hs; omega
  exact ⟨bs, sep_lift.mpr ⟨hs, nd.A, nd.S, nd.K, q', sep_mono_right (fun _ => sep_mono_left fun _ h => ⟨j, h⟩) h⟩⟩

/-- `Mid` with the used nodes open. -/
def MidO (φ : Frac) (s : heap_ArenaAllocator_allocLocals) : FAssn :=
  FAssn.ex fun f : Option Ptr => ⟪s.cur_new_node = none ∧ s.local34.toNat + 24 ≤ 2 ^ 63⟫ ⋆ (FAssn.ex fun cf : Nat =>
    mem CI ctx s.local33 f ⋆ (node.ChainC CI f cf ⋆ ((CI.cown ⋆ vtR CI.vtp CI.fns.toList) ⋆
      ((FAssn.ex fun cu : Nat => node.Used CI γ e cu s.local33 ⋆ epFee γ e φ) ⋆ plain))))

/-- `Inv31` with the used nodes open. -/
def MidF (φ : Frac) (s : heap_ArenaAllocator_allocLocals) : FAssn :=
  FAssn.ex fun f : Option Ptr => ⟪s.cur_new_node = none⟫ ⋆ (FAssn.ex fun cf : Nat =>
    mem CI ctx s.cur_first_node f ⋆ (node.ChainC CI f cf ⋆ ((CI.cown ⋆ vtR CI.vtp CI.fns.toList) ⋆
      ((FAssn.ex fun cu : Nat => node.Used CI γ e cu s.cur_first_node ⋆ epFee γ e φ) ⋆ plain))))

/-- `Part` of the parts that work on the first node: they return a block of it, or go on at `nx`. -/
def PartT (nx : heap_ArenaAllocator_allocExit) (len k : Nat) (φ : Frac) :
    heap_ArenaAllocator_allocExit × heap_ArenaAllocator_allocLocals → FAssn
  | (.ret (some p), _) => Taken CI γ e ctx len k φ p
  | (.ret none, _) => ⟪False⟫
  | (x, s) => ⟪nx = x⟫ ⋆ MidO CI γ e ctx φ s

theorem partT_part {nx : heap_ArenaAllocator_allocExit} {len k : Nat} {φ : Frac}
    (r : heap_ArenaAllocator_allocExit × heap_ArenaAllocator_allocLocals) :
    EUpd (PartT CI γ e ctx nx len k φ r) (Part CI γ e ctx (some nx) len k φ r) := by
  obtain ⟨x, s⟩ := r
  cases x <;> try exact EUpd.of_imp fun _ => sep_mono_left fun _ h => ⟨congrArg some h.1, h.2⟩
  rename_i v
  cases v <;> first | exact taken_grant CI γ e ctx | exact EUpd.of_imp fun _ h => h.1.elim

/-- An exit that the next part passes on. -/
theorem pass {σ ε : Type} {x : ε} {s : σ} {Q S : ε × σ → FAssn} (hq : ∀ r, Q (x, s) r → S (x, s) r) :
    CTriple (Q (x, s)) ((pure x : CM Tgt σ ε).run s) S :=
  CTriple.pre (CTriple.ret (x, s)) hq

end Alloc

end AllocArena.ArenaSpecFixed
