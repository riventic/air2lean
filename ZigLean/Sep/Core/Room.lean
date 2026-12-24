import ZigLean.Sep.Core.Stack
import ZigLean.Sep.Thread.StackPart
import ZigLean.Sep.Core.Conc
import ZigLean.Sep.Core.Loop

/-!
# Stack room: one assertion for both stack modes (`docs/sep-full-state.md` §Stack room)

A function that pushes stack blocks needs room on the running thread's stack. The framework has
two modes of a push: under a budget the thread's token `cur t ⋆ sp t S D` with `D + k ≤ S`, and
without one the fact `noStack`, and no resource exists in both. A contract that named one of them
would have its clients proved for that mode only. `room κ k` is the assertion that both modes
provide, so a contract declares its operations' stack need `k` once, for every position `κ`:

* `κ : StackPos` is a **position on the running thread's stack**: `.noBudget`, or the thread, its
  budget and its depth (`.budget t S D`). `κ.push c` is the position after a push charged `c`.
* `room κ k` is **the stack at `κ` with room for `k` bytes** (`κ.Fits k`). Exclusive under a budget.
  **`room κ 0` is `emp`** (`room_zero`): a declared need of 0 asks a client for nothing, so a
  statement with room is the statement without it at the need 0.
* `taken κ o c k` is a live stack entry (the block `o = some b`, or a frame `o = none`) charged `c`
  out of `room κ k`; the room left is `room (κ.push c) (k - c)`.

Room does not split into two parts that are used independently (`docs/sep-full-state.md` §Stack
depth, "Why not splittable `room n` credits"), but a larger room serves a smaller need:
`room_split` (`a ≤ k`: `room κ k = room κ a ⋆ F`), and so a triple stated at the declared need
holds at every larger room (`FLogic.room_mono`, `CTriple.room_mono`). A client's proof uses the
contract in that form: its call takes the room the client has, and the side goal is `need ≤ k`.

The push rules are `@[fsym]` rules in both modes: `FTriple.allocStack_room` (partial: without a
budget the address space can be full, premise STK-01), `FTotalTriple.allocStack_room` under a
budget (`StackPos.Budgeted`, an instance argument), and the total `free_room`, `enterFrame_room`,
`leaveFrame_room`. `L.Pushes κ` collects the two cases: the logic `L` pushes blocks at `κ`, that
is `L` is partial, or total and `κ` has a budget. A contract states each operation once, in every
such logic (`QueueImpl`, `Iface/Queue`), and `fsym` walks a proof over it with `L` a variable
(`FLogic.allocStack_room`; a loop by `FLogic.loop_ghost_room`).

A closed program instantiates `κ`: `FLogic.of_room` and `CTriple.of_room` exchange `room κ k` for
the mode's own resource `κ.tok`, and `FTriple.of_room_plain`,
`CTriple.of_room_plain` for the plain mode. In a protocol a thread's part holds no `cur t`:
`FTTriple.of_room_part` gives the step form that `WP.liftMem_fownedCurS` takes, over the part's
own share `κ.part` (`noStack`, or `sp t S D`), and `stackPre.of_part` the admission `stackPre`
of `Thread/StackPart`.
-/

namespace Zig

open FAssn

/-! ## Positions -/

/-- A position on the running thread's stack: no thread has a budget, or thread `t` runs with the
budget `S` at the depth `D`. -/
inductive StackPos where
  | noBudget
  | budget (t : ThreadId) (S D : Nat)

namespace StackPos

/-- The position after a push charged `c`. -/
def push : StackPos → Nat → StackPos
  | .noBudget, _ => .noBudget
  | .budget t S D, c => .budget t S (D + c)

/-- `k` bytes fit at the position: a budget bounds them. -/
def Fits : StackPos → Nat → Prop
  | .noBudget, _ => True
  | .budget _ S D, k => D + k ≤ S

/-- What the running thread holds at the position. -/
def tok : StackPos → FAssn
  | .noBudget => noStack
  | .budget t S D => cur t ⋆ sp t S D

/-- A stack entry pushed at the position with the charge `c`. -/
def entry : StackPos → Option BlockId → Nat → FAssn
  | .noBudget, _, _ => emp
  | .budget t _ D, o, c => ent t o D c

/-- The position is under a budget: a push that fits returns. -/
class Budgeted (κ : StackPos) : Prop where
  out : ∃ t S D, κ = .budget t S D

instance {t S D : Nat} : Budgeted (.budget t S D) := ⟨⟨t, S, D, rfl⟩⟩

instance {κ : StackPos} {c : Nat} [h : Budgeted κ] : Budgeted (κ.push c) := by
  obtain ⟨t, S, D, rfl⟩ := h.out
  exact ⟨⟨t, S, D + c, rfl⟩⟩

theorem Fits.mono {κ : StackPos} {a k : Nat} (h : κ.Fits k) (ha : a ≤ k) : κ.Fits a := by
  cases κ with
  | noBudget => trivial
  | budget t S D => exact Nat.le_trans (Nat.add_le_add_left ha D) h

theorem Fits.push_iff {κ : StackPos} {c k : Nat} : (κ.push c).Fits k ↔ κ.Fits (c + k) := by
  cases κ with
  | noBudget => exact Iff.rfl
  | budget t S D => simp only [StackPos.push, Fits, Nat.add_assoc]

end StackPos

/-! ## The assertions -/

/-- **Room for `k` bytes on the running thread's stack at `κ`**; nothing for `k = 0`. An `fsym`
atom: the rules below are its interface. -/
@[fsym_atom] def room (κ : StackPos) (k : Nat) : FAssn :=
  if k = 0 then emp else ⟪κ.Fits k⟫ ⋆ κ.tok

/-- **A live stack entry charged `c` out of `room κ k`**, next to the room left,
`room (κ.push c) (k - c)`. With no byte left that room is `emp`, and the entry keeps the token. -/
@[fsym_atom] def taken (κ : StackPos) (o : Option BlockId) (c k : Nat) : FAssn :=
  ⟪κ.Fits k ∧ c ≤ k ∧ 0 < c⟫ ⋆ (κ.entry o c ⋆ if k = c then (κ.push c).tok else emp)

section Laws

variable {κ : StackPos} {o : Option BlockId} {a c k : Nat}

/-- A need of 0 asks for nothing. -/
@[simp] theorem room_zero : room κ 0 = emp := ite_eq_left rfl

private theorem lift_sep_eq {φ : Prop} {P : FAssn} (h : φ) : (⟪φ⟫ ⋆ P) = P :=
  funext fun _ => propext ⟨fun hp => (sep_lift.mp hp).2, fun hp => sep_lift.mpr ⟨h, hp⟩⟩

theorem room_pos (hk : 0 < k) (h : κ.Fits k) : room κ k = κ.tok := by
  rw [room, ite_eq_right (Nat.ne_of_gt hk), lift_sep_eq h]

/-- The mode's resource is room for whatever fits. -/
theorem tok_split (h : κ.Fits k) : ∃ F, κ.tok = (room κ k ⋆ F) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨κ.tok, by rw [room_zero, sep_comm_eq]; exact funext fun _ => propext sep_emp.symm⟩
  · exact ⟨emp, by rw [room_pos hk h]; exact funext fun _ => propext sep_emp.symm⟩

/-- **A larger room serves a smaller need**: the rest `F` is the caller's frame. -/
theorem room_split (h : a ≤ k) : ∃ F, room κ k = (room κ a ⋆ F) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · exact ⟨room κ k, by rw [room_zero, sep_comm_eq]; exact funext fun _ => propext sep_emp.symm⟩
  · refine ⟨⟪κ.Fits k⟫, ?_⟩
    rw [room, room, ite_eq_right (by omega), ite_eq_right (by omega)]
    funext r
    refine propext ⟨fun hr => ?_, fun hr => ?_⟩
    · obtain ⟨hk, hr⟩ := sep_lift.mp hr
      exact sep_comm (sep_lift.mpr ⟨hk, sep_lift.mpr ⟨hk.mono h, hr⟩⟩)
    · obtain ⟨hk, hr⟩ := sep_lift.mp (sep_comm hr)
      exact sep_lift.mpr ⟨hk, (sep_lift.mp hr).2⟩

/-- **A push**: the token after it and the entry are the room left and the taken charge. -/
theorem push_eq (hc : 0 < c) (h : c ≤ k) (hk : κ.Fits k) :
    ((κ.push c).tok ⋆ κ.entry o c) = (room (κ.push c) (k - c) ⋆ taken κ o c k) := by
  rw [taken, lift_sep_eq ⟨hk, h, hc⟩]
  by_cases e : k = c
  · subst e
    rw [Nat.sub_self, room_zero, ite_eq_left rfl, sep_comm_eq emp]
    exact (sep_comm_eq _ _).trans (funext fun _ => propext sep_emp.symm)
  · rw [ite_eq_right e, room_pos (by omega) (StackPos.Fits.push_iff.mpr (by
      rwa [Nat.add_sub_cancel' h]))]
    exact congrArg _ (funext fun _ => propext sep_emp.symm)

/-- **A pop**: the taken charge next to the whole room left is the entry at the top of the stack. -/
theorem pop_imp {κ' : StackPos} {k' : Nat} {r : Res} (hκ : κ' = κ.push c) (hk : k' + c = k)
    (h : (taken κ o c k ⋆ room κ' k') r) :
    κ.Fits k ∧ 0 < k ∧ (κ.entry o c ⋆ (κ.push c).tok) r := by
  subst hκ
  obtain ⟨hf, hle, hc⟩ := (sep_lift.mp (sep_assoc h)).1
  obtain rfl : k' = k - c := by omega
  refine ⟨hf, by omega, sep_comm ?_⟩
  rw [push_eq hc hle hf]
  exact sep_comm h

end Laws

/-! ## The push rules -/

section Rules

variable {κ κ' : StackPos} {c k k' : Nat}

private theorem stackCharge_pos (size align : Nat) (h : 0 < size) : 0 < stackCharge size align := by
  rw [stackCharge_eq]; omega

/-- What a stack block's push leaves: its bytes and extent, the room left, the taken charge. -/
private theorem allocStack_post {size align : Nat} {p : Ptr} {r : Res} (hpos : 0 < size)
    (hc : stackCharge size align ≤ k) (hf : κ.Fits k)
    (h : (FAssn.ex fun A : Nat => FAssn.ex fun b : BlockId =>
      ⟪p.block = some b ∧ p.off = 0 ∧ 0 < A ∧ A % align = 0⟫ ⋆
        ((up (bytesAt p A size .stack (Array.replicate size .undef)) ⋆ bext b size .stack) ⋆
          ((κ.push (stackCharge size align)).tok ⋆ κ.entry (some b) (stackCharge size align)))) r) :
    (FAssn.ex fun A : Nat => FAssn.ex fun b : BlockId =>
      ⟪p.block = some b ∧ p.off = 0 ∧ 0 < A ∧ A % align = 0⟫ ⋆
        ((up (bytesAt p A size .stack (Array.replicate size .undef)) ⋆ bext b size .stack) ⋆
          (room (κ.push (stackCharge size align)) (k - stackCharge size align) ⋆
            taken κ (some b) (stackCharge size align) k))) r := by
  obtain ⟨A, b, h⟩ := h
  rw [push_eq (stackCharge_pos size align hpos) hc hf] at h
  exact ⟨A, b, h⟩

/-- Room that a positive need asks for is the mode's token and the fact that it fits. -/
private theorem room_imp {r : Res} (hk : 0 < k) (h : room κ k r) : κ.Fits k ∧ κ.tok r := by
  rw [room, ite_eq_right (Nat.ne_of_gt hk)] at h
  exact sep_lift.mp h

/-- **The stack block of an escaping local, from room under a budget** (total). -/
theorem FTotalTriple.allocStack_room [hb : κ.Budgeted] (size align : Nat) (ha : 0 < align)
    (hpos : 0 < size) (hc : stackCharge size align ≤ k) :
    FTotalTriple (room κ k) (Zig.allocStack size align)
      (fun p => FAssn.ex fun A : Nat => FAssn.ex fun b : BlockId =>
        ⟪p.block = some b ∧ p.off = 0 ∧ 0 < A ∧ A % align = 0⟫ ⋆
          ((up (bytesAt p A size .stack (Array.replicate size .undef)) ⋆ bext b size .stack) ⋆
            (room (κ.push (stackCharge size align)) (k - stackCharge size align) ⋆
              taken κ (some b) (stackCharge size align) k))) := by
  have hk := Nat.lt_of_lt_of_le (stackCharge_pos size align hpos) hc
  refine FTotalTriple.pre (P := ⟪κ.Fits k⟫ ⋆ κ.tok) (.lift fun hf => ?_)
    fun _ h => sep_lift.mpr (room_imp hk h)
  obtain ⟨t, S, D, rfl⟩ := hb.out
  refine (FTotalTriple.allocStack_sp size align ha hpos (hf.mono hc)).post fun p r h =>
    allocStack_post hpos hc hf ?_
  obtain ⟨A, b, h⟩ := h
  exact ⟨A, b, sep_mono_right (fun _ h => sep_mono_right (fun _ h => sep_assoc' h) h) h⟩

/-- **The stack block of an escaping local, from room** in either mode (partial: without a budget
the address space can be full, premise STK-01). -/
theorem FTriple.allocStack_room (size align : Nat) (ha : 0 < align) (hpos : 0 < size)
    (hc : stackCharge size align ≤ k) :
    FTriple (room κ k) (Zig.allocStack size align)
      (fun p => FAssn.ex fun A : Nat => FAssn.ex fun b : BlockId =>
        ⟪p.block = some b ∧ p.off = 0 ∧ 0 < A ∧ A % align = 0⟫ ⋆
          ((up (bytesAt p A size .stack (Array.replicate size .undef)) ⋆ bext b size .stack) ⋆
            (room (κ.push (stackCharge size align)) (k - stackCharge size align) ⋆
              taken κ (some b) (stackCharge size align) k))) := by
  cases κ with
  | budget t S D => exact (FTotalTriple.allocStack_room size align ha hpos hc).toPartial
  | noBudget =>
    have hk := Nat.lt_of_lt_of_le (stackCharge_pos size align hpos) hc
    refine ((FTriple.allocStack_noStack size align ha hpos).pre
      fun _ h => (room_imp (κ := .noBudget) hk h).2).post fun p r h =>
        allocStack_post hpos hc trivial ?_
    obtain ⟨A, b, h⟩ := h
    exact ⟨A, b, sep_mono_right (fun _ h => sep_mono_right (fun _ h => sep_emp.mpr h) h) h⟩

/-- **`free` of the top stack block gives its charge back** (total, in either mode): the room left
is whole, so nothing lies above the block. -/
theorem FTotalTriple.free_room {p : Ptr} {A Sz : Nat} {K : BlockKind} {bs : Array Byte}
    {b : BlockId} (hpb : p.block = some b) (hS : bs.size = Sz) (h0 : p.off = 0) (hpos : 0 < Sz)
    (hK : K ≠ .constGlobal) (hκ : κ' = κ.push c) (hk : k' + c = k) :
    FTotalTriple ((up (bytesAt p A Sz K bs) ⋆ bext b Sz K) ⋆
      (taken κ (some b) c k ⋆ room κ' k')) (Zig.free p) (fun _ => room κ k) := by
  refine FTotalTriple.pre (P := ⟪κ.Fits k ∧ 0 < k⟫ ⋆ ((up (bytesAt p A Sz K bs) ⋆ bext b Sz K) ⋆
    (κ.entry (some b) c ⋆ (κ.push c).tok))) (.lift fun ⟨hf, hk0⟩ => ?_) fun r h => ?_
  · rw [room_pos hk0 hf]
    cases κ with
    | noBudget =>
      exact ((FTotalTriple.free hpb hS h0 hpos hK).frame (R := noStack)).conseq
        (fun _ h => sep_mono_right (fun _ h => sep_emp.mp (sep_comm h)) h)
        (fun _ _ h => sep_emp.mp (sep_comm h))
    | budget t S D =>
      exact ((FTotalTriple.free_sp (A := A) (t := t) (S := S) (ℓ := D) (c := c) hpb hS h0 hpos hK
        rfl).frame (R := cur t)).conseq (fun _ h => ac_cast h (by
          simp only [StackPos.entry, StackPos.push, StackPos.tok]; ac_rfl)) (fun _ _ h => sep_comm h)
  · obtain ⟨r₁, r₂, hd, rfl, h1, h2⟩ := h
    obtain ⟨hf, hk0, h2⟩ := pop_imp hκ hk h2
    exact sep_lift.mpr ⟨⟨hf, hk0⟩, r₁, r₂, hd, rfl, h1, h2⟩

/-- `free_room` of a block held as a whole region (`free_region`: a local array). -/
theorem FTotalTriple.free_room_region {p : Ptr} {A S Sz a : Nat} {K K' : BlockKind} {bs : Array Byte}
    {b : BlockId} (hpb : p.block = some b) (hS : bs.size = Sz) (h0 : p.off = 0) (hpos : 0 < Sz)
    (hK : K' ≠ .constGlobal) (hκ : κ' = κ.push c) (hk : k' + c = k) :
    FTotalTriple ((up (regionIn p A S K a bs) ⋆ bext b Sz K') ⋆
      (taken κ (some b) c k ⋆ room κ' k')) (Zig.free p) (fun _ => room κ k) :=
  FTotalTriple.eupd (EUpd.frame (EUpd.region_extent hpb (by omega)))
    ((FTotalTriple.free_room hpb hS h0 hpos hK hκ hk).pre fun _ h =>
      sep_mono_left (fun _ hr => sep_mono_left (fun _ hb => ⟨hb.1.2.2, hb.2⟩) hr) h)

/-- **A frame of a recursive call, from room** (total, in either mode). -/
theorem FTotalTriple.enterFrame_room (hc : frameBase ≤ k) :
    FTotalTriple (room κ k) Zig.enterFrame
      (fun _ => room (κ.push frameBase) (k - frameBase) ⋆ taken κ none frameBase k) := by
  have h0 : 0 < frameBase := by decide
  refine FTotalTriple.pre (P := ⟪κ.Fits k⟫ ⋆ κ.tok) (.lift fun hf => ?_)
    fun _ h => sep_lift.mpr (room_imp (Nat.lt_of_lt_of_le h0 hc) h)
  rw [← push_eq h0 hc hf]
  cases κ with
  | noBudget => exact FTotalTriple.enterFrame_noStack.post fun _ _ h => sep_emp.mpr h
  | budget t S D => exact (FTotalTriple.enterFrame_sp (hf.mono hc)).post fun _ _ h => sep_assoc' h

/-- **Leaving a frame gives its charge back** (total, in either mode). -/
theorem FTotalTriple.leaveFrame_room (hκ : κ' = κ.push c) (hk : k' + c = k) :
    FTotalTriple (taken κ none c k ⋆ room κ' k') Zig.leaveFrame (fun _ => room κ k) := by
  refine FTotalTriple.pre (P := ⟪κ.Fits k ∧ 0 < k⟫ ⋆ (κ.entry none c ⋆ (κ.push c).tok))
    (.lift fun ⟨hf, hk0⟩ => ?_) fun r h => ?_
  · rw [room_pos hk0 hf]
    cases κ with
    | noBudget => exact FTotalTriple.leaveFrame_noStack.pre fun _ h => sep_emp.mp (sep_comm h)
    | budget t S D =>
      exact (FTotalTriple.leaveFrame_sp (t := t) (S := S) (ℓ := D) (c := c) rfl).pre
        fun _ h => ac_cast h (by simp only [StackPos.entry, StackPos.push, StackPos.tok]; ac_rfl)
  · obtain ⟨hf, hk0, h⟩ := pop_imp hκ hk h
    exact sep_lift.mpr ⟨⟨hf, hk0⟩, h⟩

end Rules

/-! ## The logics of a push

One statement covers partial correctness in both modes and total correctness under a budget: it
quantifies over the logic `L` and the position `κ` with `L.Pushes κ`. -/

/-- **A push from room is provable in `L` at `κ`**: `L` is partial correctness, or total
correctness and `κ` is under a budget. -/
class FLogic.Pushes (L : FLogic) (κ : StackPos) : Prop where
  out : L = .partial ∨ L = .total ∧ κ.Budgeted

instance {κ : StackPos} : FLogic.partial.Pushes κ := ⟨.inl rfl⟩

instance {κ : StackPos} [h : κ.Budgeted] : FLogic.total.Pushes κ := ⟨.inr ⟨rfl, h⟩⟩

instance {L : FLogic} {κ : StackPos} {c : Nat} [h : L.Pushes κ] : L.Pushes (κ.push c) :=
  ⟨h.out.imp_right fun ⟨e, _⟩ => ⟨e, inferInstance⟩⟩

/-- **The stack block of an escaping local, from room**, in every logic that pushes at `κ`. -/
theorem FLogic.allocStack_room {L : FLogic} {κ : StackPos} {k : Nat} [h : L.Pushes κ]
    (size align : Nat) (ha : 0 < align) (hpos : 0 < size) (hc : stackCharge size align ≤ k) :
    L.T (room κ k) (Zig.allocStack size align)
      (fun p => FAssn.ex fun A : Nat => FAssn.ex fun b : BlockId =>
        ⟪p.block = some b ∧ p.off = 0 ∧ 0 < A ∧ A % align = 0⟫ ⋆
          ((up (bytesAt p A size .stack (Array.replicate size .undef)) ⋆ bext b size .stack) ⋆
            (room (κ.push (stackCharge size align)) (k - stackCharge size align) ⋆
              taken κ (some b) (stackCharge size align) k))) := by
  rcases h.out with rfl | ⟨rfl, _⟩
  · exact FTriple.allocStack_room size align ha hpos hc
  · exact FTotalTriple.allocStack_room size align ha hpos hc

/-- **A loop with an invariant and a ghost measure**, in every logic that pushes at `κ`: in
partial correctness the measure bounds nothing. -/
theorem FLogic.loop_ghost_room {L : FLogic} {κ : StackPos} [h : L.Pushes κ] {σ ε : Type}
    {body : MM σ ε} {again : ε → Bool} (inv : σ → Nat → FAssn) (post : ε × σ → FAssn)
    (step : ∀ s n, L.T (inv s n) (body.run s) (floopNext again inv post n)) (s : σ) (n : Nat) :
    L.T (inv s n) ((Zig.loop body again).run s) post := by
  rcases h.out with rfl | ⟨rfl, _⟩
  · refine (FTriple.loop (fun s => FAssn.ex (inv s)) post (fun s => FTriple.ex fun n =>
      (step s n).post fun ⟨e, s'⟩ r hr => ?_) s).pre fun _ h => ⟨n, h⟩
    cases ha : again e
    · simpa only [floopNext, ha, Bool.false_eq_true, ↓reduceIte] using hr
    · simp only [floopNext, ha, ↓reduceIte] at hr ⊢
      obtain ⟨n', hr⟩ := hr
      exact ⟨n', (sep_lift.mp hr).2⟩
  · exact FTotalTriple.loop_ghost inv post step s n

attribute [fsym] FTriple.allocStack_room FTotalTriple.allocStack_room FLogic.allocStack_room
  FTotalTriple.free_room FTotalTriple.free_room_region FTotalTriple.enterFrame_room
  FTotalTriple.leaveFrame_room

/-! ## A statement at another room -/

section Mono

variable {α : Type} {P : FAssn} {Q : α → FAssn} {κ : StackPos} {a k : Nat} {L : FLogic}

/-- **A contract at its declared need holds at every larger room.** -/
theorem FLogic.room_mono {x : MemM α} (h : a ≤ k)
    (ht : L.T (P ⋆ room κ a) x (fun v => Q v ⋆ room κ a)) :
    L.T (P ⋆ room κ k) x (fun v => Q v ⋆ room κ k) := by
  obtain ⟨F, e⟩ := room_split (κ := κ) h
  rw [e]
  exact L.conseq (L.frame ht) (fun _ h => sep_assoc' h) fun _ _ h => sep_assoc h

theorem CTriple.room_mono {Tgt : Type} {x : ConcM Tgt α} (h : a ≤ k)
    (ht : CTriple (P ⋆ room κ a) x (fun v => Q v ⋆ room κ a)) :
    CTriple (P ⋆ room κ k) x (fun v => Q v ⋆ room κ k) := by
  obtain ⟨F, e⟩ := room_split (κ := κ) h
  rw [e]
  exact ht.frame.conseq (fun _ h => sep_assoc' h) fun _ _ h => sep_assoc h

/-- **A statement with room, over the mode's own resource**: `noStack`, or `cur t ⋆ sp t S D`
with `D + k ≤ S`. -/
theorem FLogic.of_room {x : MemM α} (h : κ.Fits k)
    (ht : L.T (P ⋆ room κ k) x (fun v => Q v ⋆ room κ k)) :
    L.T (P ⋆ κ.tok) x (fun v => Q v ⋆ κ.tok) := by
  obtain ⟨F, e⟩ := tok_split h
  rw [e]
  exact L.conseq (L.frame ht) (fun _ h => sep_assoc' h) fun _ _ h => sep_assoc h

theorem CTriple.of_room {Tgt : Type} {x : ConcM Tgt α} (h : κ.Fits k)
    (ht : CTriple (P ⋆ room κ k) x (fun v => Q v ⋆ room κ k)) :
    CTriple (P ⋆ κ.tok) x (fun v => Q v ⋆ κ.tok) := by
  obtain ⟨F, e⟩ := tok_split h
  rw [e]
  exact ht.frame.conseq (fun _ h => sep_assoc' h) fun _ _ h => sep_assoc h

/-- **A statement with room, in the plain mode**, whatever the need. -/
theorem FTriple.of_room_plain {x : MemM α}
    (ht : FTriple (P ⋆ room .noBudget k) x (fun v => Q v ⋆ room .noBudget k)) :
    FTriple (P ⋆ plain) x (fun v => Q v ⋆ plain) :=
  (FTriple.frame (FLogic.partial.of_room (κ := .noBudget) trivial ht)).conseq
    (fun _ h => sep_assoc' h) fun _ _ h => sep_assoc h

/-- **A statement with room where no meter runs, in the plain mode**, whatever the need. -/
theorem CTriple.of_room_unmetered {Tgt : Type} {x : ConcM Tgt α}
    (ht : CTriple (P ⋆ (room .noBudget k ⋆ unmetered)) x
      (fun v => Q v ⋆ (room .noBudget k ⋆ unmetered))) :
    CTriple (P ⋆ plain) x (fun v => Q v ⋆ plain) := by
  obtain ⟨F, e⟩ := tok_split (κ := .noBudget) (k := k) trivial
  have hp : plain = ((room .noBudget k ⋆ unmetered) ⋆ F) := by
    rw [show plain = (StackPos.noBudget.tok ⋆ unmetered) from rfl, e]
    ac_rfl
  rw [hp]
  exact ht.frame.conseq (fun _ h => sep_assoc' h) fun _ _ h => sep_assoc h

theorem CTriple.of_room_plain {Tgt : Type} {x : ConcM Tgt α}
    (ht : CTriple (P ⋆ room .noBudget k) x (fun v => Q v ⋆ room .noBudget k)) :
    CTriple (P ⋆ plain) x (fun v => Q v ⋆ plain) :=
  CTriple.of_room_unmetered (k := k)
    (ht.frame.conseq (fun _ h => sep_assoc' h) fun _ _ h => sep_assoc h)

variable {R : FAssn} {R' : α → FAssn}

/-- **An operation that pushes nothing meets its contract at every room**, next to the credits and
receipts `R`, `R'` of a contract with step counts. -/
theorem FTotalTriple.frame_room {x : MemM α}
    (h : FTotalTriple (P ⋆ R) x (fun v => Q v ⋆ R' v)) :
    FTotalTriple ((P ⋆ room κ k) ⋆ R) x (fun v => (Q v ⋆ room κ k) ⋆ R' v) :=
  (h.frame (R := room κ k)).conseq (fun _ h => ac_cast h (by ac_rfl))
    fun _ _ h => ac_cast h (by ac_rfl)

/-- **At room 0 a contract is the statement without room.** -/
theorem FTotalTriple.of_room_zero {x : MemM α}
    (h : FTotalTriple ((P ⋆ room κ 0) ⋆ R) x (fun v => (Q v ⋆ room κ 0) ⋆ R' v)) :
    FTotalTriple (P ⋆ R) x (fun v => Q v ⋆ R' v) := by
  simpa only [room_zero, sep_emp_eq] using h

end Mono

/-! ## A thread's part in a protocol

A protocol keeps `cur t` out of every part (`FOwned.noCur`) and gives it to a step
(`WP.liftMem_fownedCurS`). -/

/-- The position is on thread `t`'s stack. -/
def StackPos.On : StackPos → ThreadId → Prop
  | .noBudget, _ => True
  | .budget u _ _, t => u = t

/-- What a thread's part holds at the position: `tok` without the running thread's token. -/
def StackPos.part : StackPos → FAssn
  | .noBudget => noStack
  | .budget t S D => sp t S D

/-- **A statement with room as a step of thread `t`** on its part, in the form that
`WP.liftMem_fownedCurS` takes. -/
theorem FTTriple.of_room_part {α : Type} {P : FAssn} {Q : α → FAssn} {κ : StackPos} {k : Nat}
    {t : ThreadId} {x : MemM α} (hκ : κ.On t) (h : κ.Fits k)
    (ht : FTTriple (P ⋆ room κ k) x (fun v => Q v ⋆ room κ k)) :
    FTTriple ((P ⋆ κ.part) ⋆ cur t) x (fun v => (Q v ⋆ κ.part) ⋆ cur t) := by
  obtain ⟨F, e⟩ := tok_split h
  have h' : FTTriple (P ⋆ κ.tok) x (fun v => Q v ⋆ κ.tok) := by
    rw [e]; exact ht.frame.conseq (fun _ h => sep_assoc' h) fun _ _ h => sep_assoc h
  cases κ with
  | noBudget => exact h'.frame
  | budget u S D =>
    obtain rfl : u = t := hκ
    exact h'.conseq (fun _ h => ac_cast h (by simp only [StackPos.part, StackPos.tok]; ac_rfl))
      fun _ _ h => ac_cast h (by simp only [StackPos.part, StackPos.tok]; ac_rfl)

/-- A part with room for `c` at `κ` and an unmetered rest is admitted by the sync contracts'
stack premise (`stackPre`, `Thread/StackPart`), in either mode. -/
theorem stackPre.of_part {κ : StackPos} {c : Nat} {t : ThreadId} {r rRest : Res} (hκ : κ.On t)
    (h : κ.Fits c) (hu : 0 < rRest.gh.ac.frag .unmetered) (hp : (κ.part ⋆ (· = rRest)) r) :
    stackPre c t r := by
  cases κ with
  | noBudget =>
    obtain ⟨r₁, r₂, -, rfl, h1, rfl⟩ := hp
    exact .inl ⟨by simp [h1.2.2, Ghost.ofAC]; omega,
      by simp only [Ghost.add_ac, ACell.add_frag]; omega⟩
  | budget u S D =>
    obtain rfl : u = t := hκ
    exact .inr ⟨S, D, rRest, h, hu, hp⟩

end Zig
