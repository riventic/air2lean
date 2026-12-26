import ZigLean.Isa.Placement
import ZigLean.Isa.X86

/-!
# x86_64 blocks compute the same under every operand placement (A02, ASM-07 item 4)

The x86_64 instance of `PlacedInstrSet` (`ZigLean/Isa/Placement.lean`): each instruction's writes and
fault depend only on its declared reads, so `Block.check_placement` holds for every x86_64 block
that passes `Block.check`.
-/

namespace Zig.Isa.X86

/-- The writes of an instruction on the state it runs in, in order. Their values depend on the
state only through `Instr.reads` (`Instr.effect_place`). -/
def Instr.effect : Instr → State Reg → List (Write Reg)
  | .bin op w src dst, s => [⟨w, dst, op.eval (src.val s w) (s.get w dst)⟩]
  | .un op w dst, s => [⟨w, dst, op.eval (s.get w dst)⟩]
  | .cnt op w src dst, s => [⟨w, dst, op.eval (s.get w src)⟩]
  | .xchg w a b, s => [⟨w, a, s.get w b⟩, ⟨w, b, s.get w a⟩]
  | .div w src, s =>
    let nd := divOperands s w src
    match w with
    | .w8 => [⟨.w16, rax, BitVec.ofNat _ (nd.1 % nd.2 * 256 + nd.1 / nd.2)⟩]
    | .w16 => [⟨.w16, rax, BitVec.ofNat _ (nd.1 / nd.2)⟩, ⟨.w16, rdx, BitVec.ofNat _ (nd.1 % nd.2)⟩]
    | .w32 => [⟨.w32, rax, BitVec.ofNat _ (nd.1 / nd.2)⟩, ⟨.w32, rdx, BitVec.ofNat _ (nd.1 % nd.2)⟩]
    | .w64 => [⟨.w64, rax, BitVec.ofNat _ (nd.1 / nd.2)⟩, ⟨.w64, rdx, BitVec.ofNat _ (nd.1 % nd.2)⟩]
    -- No such instruction (`Instr.encodable`).
    | .w128 => [⟨.w128, rax, BitVec.ofNat _ (nd.1 / nd.2)⟩, ⟨.w128, rdx, BitVec.ofNat _ (nd.1 % nd.2)⟩]
  | .vec op _ src2 src1 dst, s =>
    [⟨.w128, dst, op.eval (s.get .w128 src2) (s.get .w128 src1) (s.get .w128 xmm0)⟩]

theorem Instr.step_eq_effect (i : Instr) (s : State Reg) :
    i.step s = (i.effect s).foldl State.write s := by
  cases i with
  | bin op w src dst => rfl
  | un op w dst => rfl
  | cnt op w src dst => rfl
  | xchg w a b => rfl
  | div w src => cases w <;> rfl
  | vec op vex src2 src1 dst => rfl

theorem Instr.effect_writes (i : Instr) (s : State Reg) :
    (i.effect s).map (fun e => (e.l, e.w)) = i.writes := by
  cases i with
  | bin op w src dst => rfl
  | un op w dst => rfl
  | cnt op w src dst => rfl
  | xchg w a b => rfl
  | div w src => cases w <;> rfl
  | vec op vex src2 src1 dst => rfl

def Src.place (f : Loc Reg → Loc Reg) : Src → Src
  | .loc l => .loc (f l)
  | .imm v => .imm v

/-- The instruction with its operands placed. -/
def Instr.place (f : Loc Reg → Loc Reg) : Instr → Instr
  | .bin op w src dst => .bin op w (src.place f) (f dst)
  | .un op w dst => .un op w (f dst)
  | .cnt op w src dst => .cnt op w (f src) (f dst)
  | .xchg w a b => .xchg w (f a) (f b)
  | .div w src => .div w (f src)
  | .vec op vex src2 src1 dst => .vec op vex (f src2) (f src1) (f dst)

def Src.locs : Src → List (Loc Reg)
  | .loc l => [l]
  | .imm _ => []

/-- The operands that the instruction names. -/
def Instr.locs : Instr → List (Loc Reg)
  | .bin _ _ src dst => src.locs ++ [dst]
  | .un _ _ dst => [dst]
  | .cnt _ _ src dst => [src, dst]
  | .xchg _ a b => [a, b]
  | .div _ src => [src]
  | .vec _ _ src2 src1 dst => [src2, src1, dst]

theorem divOperands_place {f : Loc Reg → Loc Reg} (hf : ∀ r, f (.reg r) = .reg r)
    {s p : State Reg} {w : Width} {src : Loc Reg}
    (h : ∀ lw ∈ (Instr.div w src).reads, p.get lw.2 (f lw.1) = s.get lw.2 lw.1) :
    divOperands p w (f src) = divOperands s w src := by
  cases w <;> simp [Instr.reads, rax, rdx, hf] at h <;> simp [divOperands, rax, rdx, h]

/-- The placed instruction writes the same values to the placed locations, when the machine
state holds what the model state holds in every location that the instruction reads. -/
theorem Instr.effect_place {f : Loc Reg → Loc Reg} (hf : ∀ r, f (.reg r) = .reg r) {i : Instr}
    {s p : State Reg} (h : ∀ lw ∈ i.reads, p.get lw.2 (f lw.1) = s.get lw.2 lw.1) :
    (i.place f).effect p = (i.effect s).map (Write.place f) := by
  cases i with
  | bin op w src dst =>
    have hsrc : (∀ lw ∈ src.reads w, p.get lw.2 (f lw.1) = s.get lw.2 lw.1) →
        (src.place f).val p w = src.val s w := by
      cases src with
      | loc l => intro h'; simpa [Src.place, Src.val, Src.reads] using h' (l, w) (by simp [Src.reads])
      | imm v => intro _; rfl
    by_cases hz : (op = .xor ∨ op = .sub) ∧ src = .loc dst
    · obtain ⟨hop, rfl⟩ := hz
      rcases hop with rfl | rfl <;>
        simp [Instr.place, Instr.effect, Write.place, Src.place, Src.val, BinOp.eval]
    · have hs := hsrc fun lw hlw => h lw (by cases op <;> simp_all [Instr.reads])
      have hdst : op ≠ .mov → p.get w (f dst) = s.get w dst := fun hop =>
        h (dst, w) (by cases op <;> simp_all [Instr.reads])
      cases op <;>
        simp_all [Instr.place, Instr.effect, Write.place, BinOp.eval]
  | un op w dst =>
    have := h (dst, w) (by simp [Instr.reads])
    simp_all [Instr.place, Instr.effect, Write.place]
  | cnt op w src dst =>
    have := h (src, w) (by simp [Instr.reads])
    simp_all [Instr.place, Instr.effect, Write.place]
  | xchg w a b =>
    have ha := h (a, w) (by simp [Instr.reads])
    have hb := h (b, w) (by simp [Instr.reads])
    simp_all [Instr.place, Instr.effect, Write.place]
  | div w src =>
    have hd := divOperands_place hf h
    cases w <;> simp [Instr.place, Instr.effect, Write.place, hd, rax, rdx, hf]
  | vec op vex src2 src1 dst =>
    have h2 := h (src2, .w128) (by simp [Instr.reads])
    have h1 := h (src1, .w128) (by simp [Instr.reads])
    have h0 : op = .sha256rnds2 → p.get .w128 xmm0 = s.get .w128 xmm0 := fun hop => by
      simpa [xmm0, hf] using h (xmm0, .w128) (by simp [Instr.reads, hop])
    cases op <;> simp_all [Instr.place, Instr.effect, Write.place, VecOp.eval]

/-- The placed instruction faults exactly when the model's does. -/
theorem Instr.fault_place {f : Loc Reg → Loc Reg} (hf : ∀ r, f (.reg r) = .reg r) {i : Instr}
    {s p : State Reg} (h : ∀ lw ∈ i.reads, p.get lw.2 (f lw.1) = s.get lw.2 lw.1) :
    (i.place f).fault p = i.fault s := by
  cases i with
  | bin op w src dst => rfl
  | un op w dst => cases op <;> cases w <;> rfl
  | cnt op w src dst =>
    have := h (src, w) (by simp [Instr.reads])
    cases op <;> simp_all [Instr.place, Instr.fault]
  | xchg w a b => rfl
  | div w src =>
    have hd := divOperands_place hf h
    simp [Instr.place, Instr.fault, hd]
  | vec op vex src2 src1 dst => rfl

theorem Instr.locs_place (f : Loc Reg → Loc Reg) (i : Instr) :
    (i.place f).locs = i.locs.map f := by
  cases i with
  | bin op w src dst => cases src <;> rfl
  | un op w dst => rfl
  | cnt op w src dst => rfl
  | xchg w a b => rfl
  | div w src => rfl
  | vec op vex src2 src1 dst => rfl

/-- Every operand that the instruction names is one that the check sees: a read or a write. -/
theorem Instr.mem_locs {i : Instr} {l : Loc Reg} (h : l ∈ i.locs) :
    (∃ w, (l, w) ∈ i.reads) ∨ ∃ w, (l, w) ∈ i.writes := by
  cases i with
  | bin op w src dst =>
    simp only [Instr.locs, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · cases src with
      | imm v => simp [Src.locs] at h
      | loc l' =>
        simp [Src.locs] at h
        subst h
        by_cases hd : l = dst
        · exact .inr ⟨w, by simp [Instr.writes, hd]⟩
        · refine .inl ⟨w, ?_⟩
          cases op <;> simp [Instr.reads, Src.reads, hd]
    · exact .inr ⟨w, by simp [Instr.writes]⟩
  | un op w dst => simp [Instr.locs] at h; exact .inr ⟨w, by simp [Instr.writes, h]⟩
  | cnt op w src dst =>
    simp [Instr.locs] at h
    rcases h with rfl | rfl
    · exact .inl ⟨w, by simp [Instr.reads]⟩
    · exact .inr ⟨w, by simp [Instr.writes]⟩
  | xchg w a b =>
    simp [Instr.locs] at h
    rcases h with rfl | rfl <;> exact .inr ⟨w, by simp [Instr.writes]⟩
  | div w src =>
    simp [Instr.locs] at h
    subst h
    cases w
    · exact .inl ⟨.w8, by simp [Instr.reads]⟩
    · exact .inl ⟨.w16, by simp [Instr.reads]⟩
    · exact .inl ⟨.w32, by simp [Instr.reads]⟩
    · exact .inl ⟨.w64, by simp [Instr.reads]⟩
    · exact .inl ⟨.w128, by simp [Instr.reads]⟩
  | vec op vex src2 src1 dst =>
    simp [Instr.locs] at h
    rcases h with rfl | rfl | rfl
    · exact .inl ⟨.w128, by simp [Instr.reads]⟩
    · exact .inl ⟨.w128, by simp [Instr.reads]⟩
    · exact .inr ⟨.w128, by simp [Instr.writes]⟩

instance : PlacedInstrSet Instr Reg where
  effect := Instr.effect
  place := Instr.place
  locs := Instr.locs
  step_eq_effect := Instr.step_eq_effect
  effect_writes := Instr.effect_writes
  effect_place := Instr.effect_place
  fault_place := Instr.fault_place
  locs_place := Instr.locs_place
  mem_locs := Instr.mem_locs

end Zig.Isa.X86
