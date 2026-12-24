import ZigLean.Sep.Fsym.AutoAttr
import ZigLean.Sep.Inv.ListSeg

/-!
# The nodes that a walk has passed, with what its locals keep of them (P09)

A walk of a singly linked list often keeps nodes that it has passed in its locals: the last one, the best
one so far, that one's predecessor. `walked N R hd s₀ tl s vs` says so for every node layout `N` and every
such set of locals: the nodes `vs` (the last one first) lead from `hd` to `tl`, and the locals went from
`s₀` to `s` by one step `R C s' s` for each node `C`. The relation `R` is what one iteration does to the
locals that hold node pointers, so the generator reads it off the loop's body (`air2lean-invgen`, the
keeping-walk family, `docs/invariant-synthesis.md`).

It is defined by the cases of the node passed last, as `listSegRev`: at the start it is empty and at a
repetition the node at the cursor joins it by the constructor, so `fsym` needs no update for it.

A client reads its result off it: the whole list (`walked_seg`), the node that a local keeps, with the nodes
before and after it (`walked_kept`), and also the pointers of their last nodes (`walked_kept_prev`,
`lastSeg`), which a caller needs to take the kept node out of the list.
-/

namespace Zig
open FAssn

variable {V σ : Type} (N : Ptr → V → Option Ptr → FAssn) (R : Ptr → σ → σ → Prop)

/-- The nodes `vs` from `hd` to `tl`, the last one first, and the steps `R` that a walk's locals made at them,
from `s₀` to `s`. -/
def walked (hd : Option Ptr) (s₀ : σ) : Option Ptr → σ → List V → FAssn
  | tl, s, [] => ⟪hd = tl ∧ s = s₀⟫
  | tl, s, v :: vs => FAssn.ex fun C => FAssn.ex fun s' => ⟪R C s' s⟫ ⋆ (N C v tl ⋆ walked hd s₀ (some C) s' vs)

/-- **A segment with its last node's pointer** `l`; `l₀` for the empty one: the walk that keeps only that. -/
abbrev lastSeg (hd : Option Ptr) (l₀ : Option Ptr) (tl l : Option Ptr) (vs : List V) : FAssn :=
  walked N (fun C _ l => l = some C) hd l₀ tl l vs

variable {N R}

/-- An optional pointer that a null test may read: null, or a pointer that is not `undefined`. A walk that tests a
local that keeps a node needs it of the local, since `walked` does not say which node it is. -/
def Known : Option Ptr → Prop
  | none => True
  | some p => p.isUndef = false

@[simp, fsym_arith] theorem known_none : Known none = True := rfl

@[simp, fsym_arith] theorem known_some {p : Ptr} : Known (some p) = (p.isUndef = false) := rfl

@[fsym] theorem known_null {x : Option Ptr} (h : x = none) : Known x := h ▸ trivial

@[fsym] theorem known_of {x : Option Ptr} {p : Ptr} (h : x = some p) (hp : p.isUndef = false) : Known x := h ▸ hp

/-- **The whole list**: the nodes passed are a segment, unchanged and in the list's order. -/
theorem walked_seg {hd tl : Option Ptr} {s₀ s : σ} {vs : List V} :
    EUpd (walked N R hd s₀ tl s vs) (listSeg N hd tl vs.reverse) := EUpd.of_imp fun _ => seg
where
  /-- The same of one resource. -/
  seg {hd : Option Ptr} {s₀ : σ} : ∀ {vs : List V} {tl : Option Ptr} {s : σ} {r : Res},
      walked N R hd s₀ tl s vs r → listSeg N hd tl vs.reverse r
    | [], _, _, _, h => ⟨h.1.1, h.2⟩
    | v :: vs, _, _, _, ⟨_, _, h⟩ => by
      rw [List.reverse_cons]
      exact listSeg_snoc (sep_comm (sep_mono_right (fun _ => seg) (sep_lift.mp h).2))

/-- **The last node's pointer**: a local `t` that every step sets to the node there. -/
theorem walked_last {t : σ → Option Ptr} (hR : ∀ {C s' s}, R C s' s → t s = some C) {hd : Option Ptr} {s₀ : σ} :
    ∀ {vs : List V} {tl : Option Ptr} {s : σ} {r : Res},
      walked N R hd s₀ tl s vs r → lastSeg N hd (t s₀) tl (t s) vs r
  | [], _, _, _, h => ⟨⟨h.1.1, by rw [h.1.2]⟩, h.2⟩
  | _ :: _, _, _, _, ⟨C, s', h⟩ => by
    obtain ⟨hs, h⟩ := sep_lift.mp h
    exact ⟨C, t s', sep_lift.mpr ⟨hR hs, sep_mono_right (fun _ => walked_last hR) h⟩⟩

private theorem last_right {A U B W : FAssn} {r : Res} (h : (A ⋆ (U ⋆ (B ⋆ W))) r) : (U ⋆ (B ⋆ (W ⋆ A))) r :=
  of_eq (by ac_rfl) h

/-- **The node that a walk keeps**: a step either keeps the node there in the local `c`, or leaves `c`. Then `c` is
as at the start, or it holds the pointer of a node of the list. -/
theorem walked_kept {c : σ → Option Ptr} (hR : ∀ {C s' s}, R C s' s → c s = some C ∨ c s = c s')
    {hd : Option Ptr} {s₀ : σ} : ∀ {vs : List V} {tl : Option Ptr} {s : σ} {r : Res}, walked N R hd s₀ tl s vs r →
      (c s = c s₀ ∧ listSeg N hd tl vs.reverse r) ∨
      ∃ us v ws B q, vs.reverse = us ++ v :: ws ∧ c s = some B ∧
        (listSeg N hd (some B) us ⋆ (N B v q ⋆ listSeg N q tl ws)) r
  | [], _, _, _, h => .inl ⟨by rw [h.1.2], h.1.1, h.2⟩
  | v :: vs, tl, s, r, ⟨C, s', h⟩ => by
    have h' := h
    obtain ⟨hs, r₁, r₂, hd, rfl, h₁, h₂⟩ := sep_lift.mp h
    rw [List.reverse_cons]
    rcases hR hs with hc | hc
    · exact .inr ⟨vs.reverse, v, [], C, tl, by simp, hc, sep_mono_right (fun _ h => sep_comm (sep_lift.mpr ⟨rfl, h⟩))
        (sep_comm ⟨r₁, r₂, hd, rfl, h₁, walked_seg.seg h₂⟩)⟩
    · rcases walked_kept hR h₂ with ⟨he, h₂⟩ | ⟨us, w, ws, B, q, hv, he, h₂⟩
      · exact .inl ⟨hc.trans he, listSeg_snoc (sep_comm ⟨r₁, r₂, hd, rfl, h₁, h₂⟩)⟩
      · refine .inr ⟨us, w, ws ++ [v], B, q, by simp [hv], hc.trans he, ?_⟩
        exact sep_mono_right (fun _ => sep_mono_right fun _ => listSeg_snoc) (last_right ⟨r₁, r₂, hd, rfl, h₁, h₂⟩)

/-- **The node that a walk keeps, and its predecessor.** The local `t` holds the last node passed; a step either
keeps the node there in `c`, with the last node before it in `p`, or leaves `c` and `p`. Then `c` and `p` are as at
the start, or `c` holds the pointer of a node of the list, `p` that of the last node before it and `t` that of the
last node of all: what a caller needs to take the kept node out of the list. -/
theorem walked_kept_prev {t c p : σ → Option Ptr}
    (hR : ∀ {C s' s}, R C s' s → t s = some C ∧ (c s = some C ∧ p s = t s' ∨ c s = c s' ∧ p s = p s'))
    {hd : Option Ptr} {s₀ : σ} : ∀ {vs : List V} {tl : Option Ptr} {s : σ} {r : Res}, walked N R hd s₀ tl s vs r →
      (c s = c s₀ ∧ p s = p s₀ ∧ lastSeg N hd (t s₀) tl (t s) vs r) ∨
      ∃ us v ws B q, vs = ws ++ v :: us ∧ c s = some B ∧
        (lastSeg N hd (t s₀) (some B) (p s) us ⋆ (N B v q ⋆ lastSeg N q (some B) tl (t s) ws)) r
  | [], _, _, _, h => .inl ⟨by rw [h.1.2], by rw [h.1.2], walked_last (t := t) (fun h => (hR h).1) h⟩
  | v :: vs, tl, s, r, ⟨C, s', h⟩ => by
    obtain ⟨hs, r₁, r₂, hd, rfl, h₁, h₂⟩ := sep_lift.mp h
    obtain ⟨ht, ⟨hc, hp⟩ | ⟨hc, hp⟩⟩ := hR hs
    · refine .inr ⟨vs, v, [], C, tl, rfl, hc, ?_⟩
      rw [hp]
      exact sep_mono_right (fun _ h => sep_comm (sep_lift.mpr ⟨⟨rfl, ht⟩, h⟩))
        (sep_comm ⟨r₁, r₂, hd, rfl, h₁, walked_last (t := t) (fun h => (hR h).1) h₂⟩)
    · rw [hp, ht]
      have snoc : ∀ {hd l₀ l vs r}, (N C v tl ⋆ lastSeg N hd l₀ (some C) l vs) r →
          lastSeg N hd l₀ tl (some C) (v :: vs) r := fun h => ⟨C, _, sep_lift.mpr ⟨rfl, h⟩⟩
      rcases walked_kept_prev hR h₂ with ⟨he, hq, h₂⟩ | ⟨us, w, ws, B, q, hv, he, h₂⟩
      · exact .inl ⟨hc.trans he, hq, snoc ⟨r₁, r₂, hd, rfl, h₁, h₂⟩⟩
      · refine .inr ⟨us, w, v :: ws, B, q, by simp [hv], hc.trans he, ?_⟩
        exact sep_mono_right (fun _ => sep_mono_right fun _ h => snoc (sep_comm h)) (last_right ⟨r₁, r₂, hd, rfl, h₁, h₂⟩)

end Zig
