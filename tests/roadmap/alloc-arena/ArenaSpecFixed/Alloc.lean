import ArenaSpecFixed.AllocFree

/-!
# `ArenaSpecFixed`: `alloc`'s walk
-/

namespace AllocArena.ArenaSpecFixed

open Zig Zig.Region Zig.FAssn AllocArena.Core AllocArena.ArenaFixedLinux

section Alloc

variable (CI : ChildAlloc) (h : CAllocSpec (CVTable.dispatch tables CI.fns) CI.cctx CI.toFAllocInv)
  (γ e : Nat) (ctx : Ptr)
/-- The chosen node in the locals: the list is off the arena's word, with the node `local360` between `l₁`
and `l₂`; `φ` says what is known of the node `nd`. -/
def Chosen (ψ : ChildNode → Prop) (φ : Frac) (s : heap_ArenaAllocator_allocLocals) : FAssn :=
  FAssn.ex fun nd : ChildNode => FAssn.ex fun l₁ : List ChildNode => FAssn.ex fun l₂ : List ChildNode =>
    FAssn.ex fun nxt : Option Ptr =>
      ⟪s.cur_new_node = none ∧ s.local34.toNat + 24 ≤ 2 ^ 63 ∧ s.local361 = NodeLayout.lastN l₁ ∧
        NodeLayout.lastN (l₁ ++ nd :: l₂) = some s.local359 ∧ ψ nd⟫ ⋆
      (mem CI ctx s.local33 none ⋆ (Found CI s.local358 s.local360 nd l₁ l₂ nxt ⋆ Rest CI γ e φ s.local33))

/-- `alloc`'s place in the chosen node: the first aligned index `a` of its buffer. -/
def Place (k a : Nat) (nd : ChildNode) : Prop := a < 2 ^ k ∧ (nd.A + nd.N.off.toNat + 24 + a) % 2 ^ k = 0

/-- What a part of the free list's branch leaves. -/
def FPart (len k : Nat) (φ : Frac) : heap_ArenaAllocator_allocExit × heap_ArenaAllocator_allocLocals → FAssn
  | (.br351 v, s) => ⟪s.cur_new_node = none ∧ s.local34.toNat + 24 ≤ 2 ^ 63⟫ ⋆ (mem CI ctx s.local33 none ⋆
      ((FAssn.ex fun ns => listSeg (node.WholeAt CI) (some v) none ns) ⋆ Rest CI γ e φ s.local33))
  | (.br362, s) => Chosen CI γ e ctx (fun _ => True) φ s
  | (.br466, s) => Chosen CI γ e ctx (fun nd => Place k s.local464.toNat nd ∧
      (s.local465 = false → 24 + s.local464.toNat + len ≤ nd.sz)) φ s
  | (.br513, s) => Chosen CI γ e ctx (fun nd => Place k s.local464.toNat nd ∧
      24 + s.local464.toNat + len ≤ nd.sz) φ s
  | r => Part CI γ e ctx len k φ r

variable (len : BitVec 64) (k : Nat) (hl : 0 < len.toNat) (hk : k < 64) (hc : len.toNat + 2 ^ k < 2 ^ 64)
  (hfit : CI.FitsUpTo (need len.toNat k) 3)

include h hl hk hc hfit in
set_option maxHeartbeats 4000000 in
set_option trace.fsym.total true in
theorem loop31_ct (φ : Frac) (s : heap_ArenaAllocator_allocLocals) :
    CTriple (Tgt := Tgt) (Inv31 CI γ e ctx φ s) ((heap_ArenaAllocator_alloc.loop31 len ⟨BitVec.ofNat 6 k⟩ ctx).run s)
      (Part CI γ e ctx len.toNat k φ) := by
  have hd := child_decode CI
  rw [heap_ArenaAllocator_alloc.loop31.eq_def]
  refine cut (fun r => ⟪r.2 = s⟫ ⋆ Inv31 CI γ e ctx φ s) (by fsym) fun r => CTriple.lift fun hr => ?_
  rw [hr]
  refine cut (Part CI γ e ctx len.toNat k φ) ?_ ?_
  · refine cut (Part CI γ e ctx len.toNat k φ) ?first fun ⟨x, s⟩ => ?_
    case first => sorry
    cases x with
    | br35 =>
      refine cut (Part CI γ e ctx len.toNat k φ) ?grow fun ⟨x, s⟩ => ?_
      case grow => sorry
      cases x with
      | br151 =>
        refine cut (Part CI γ e ctx len.toNat k φ) ?free fun ⟨x, s⟩ => ?_
        case free =>
          refine cut (FPart CI γ e ctx len.toNat k φ) ?steal fun ⟨x, s⟩ => ?_
          case steal => fsym
          cases x with
          | br351 v =>
            refine cut (FPart CI γ e ctx len.toNat k φ) ?search fun ⟨x, s⟩ => ?_
            case search => fsym [loop375_ct CI len k hk hc]
            cases x with
            | br362 =>
              refine cut (FPart CI γ e ctx len.toNat k φ) ?place fun ⟨x, s⟩ => ?_
              case place => fsym [alignedIndex_spec]
              cases x with
              | br466 =>
                refine cut (FPart CI γ e ctx len.toNat k φ) ?room fun ⟨x, s⟩ => ?_
                case room => fsym [nodeSizeFor_spec, CAllocSpec.resize_upTo h hfit, push_found CI ctx]
                cases x with
                | br513 =>
                  refine CTriple.ex fun nd => CTriple.ex fun l₁ => CTriple.ex fun l₂ => ?_
                  rcases l₁.eq_nil_or_concat with rfl | ⟨m₁, p, rfl⟩
                  · rcases l₂.eq_nil_or_concat with rfl | ⟨m₂, z, rfl⟩ <;>
                      simp only [Found, List.concat_eq_append, List.nil_append, ← List.cons_append, listSeg, listSeg_append] <;>
                      fsym [push_last CI ctx, node_push_alloc]
                  · rcases m₁ with _ | ⟨f, m₁⟩ <;> rcases l₂.eq_nil_or_concat with rfl | ⟨m₂, z, rfl⟩ <;>
                      simp only [Found, List.concat_eq_append, List.nil_append, ← List.cons_append, ← List.append_assoc,
                        listSeg, listSeg_append] <;>
                      fsym [push_last CI ctx, push_mid CI ctx, node_push_alloc]
                | _ => fsym
              | _ => fsym
            | _ => fsym
          | _ => fsym
        cases x with
        | br350 =>
          fsym [nodeSizeFor_spec, alignedIndex_spec, CAllocSpec.alloc_upTo h hfit, node_push_alloc, FTotalTriple.region_storePacked_wpts,
            FTotalTriple.region_store_wpts, FTotalTriple.region_storeAll, FTotalTriple.region_storeBytesAll]
        | _ => fsym
      | _ => fsym
    | _ => fsym
  · rintro ⟨x, s⟩
    cases x <;> fsym

end Alloc

end AllocArena.ArenaSpecFixed
