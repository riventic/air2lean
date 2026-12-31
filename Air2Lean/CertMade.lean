import Air2Lean.Sem

/-!
# Constants carried as bytes, in certificates

A constant with an undefined part that is returned, passed or given to a block is its bytes. `Sem.carryProgram` writes
the instructions that make them (`aggregate_init`, `wrap_optional`, `wrap_errunion_payload`, `union_init` and
`struct_field_val`, of constants and of each other's bytes), and the generated code has the encoding of the constant
with undefined bytes written over it (`FCtx.rawBytes`). The bytes of such an instruction depend on no input, so both
sides are closed terms. One rule for every type, nesting, version and target: the kernel evaluates the two to the same
array (`evalPure_closed`).
-/

namespace Air2Lean.Sem.Cert

open Zig (Result)

/-- The bytes of a carried value that an instruction gives. -/
def bytes? (r : Result Value) : Option (Array Zig.Byte) :=
  match r.run with
  | some (.ok (.bytes bs)) => some bs
  | _ => none

theorem eq_of_bytes? {r : Result Value} {bs : Array Zig.Byte} (h : bytes? r = some bs) : r = pure (.bytes bs) := by
  unfold bytes? at h
  split at h
  · next hr => cases h; exact hr
  · cases h

/-- The carried values that an instruction is made of: the instruction, its type and its bytes. -/
abbrev Pieces := List (InstId × TyId × Array Zig.Byte)

/-- The environment with only the values `ps`. -/
def Pieces.env : Pieces → Env
  | [] => fun _ => none
  | (k, t, bs) :: ps => fun j => if j = k then some (t, .bytes bs) else Pieces.env ps j

/-- `env` has each of the values `ps`. -/
def Pieces.In (env : Env) : Pieces → Prop
  | [] => True
  | (k, t, bs) :: ps => env k = some (t, .bytes bs) ∧ Pieces.In env ps

/-- The operands of an instruction that makes a carried value, or reads a field of one. -/
def madeOf : Op → Option (List Val)
  | .aggregateInit es => some es.toList
  | .wrapOptional a | .wrapErrPayload a | .unionInit _ a | .structFieldVal a _ => some [a]
  | _ => none

/-- Each operand of `op` is a constant or one of `ps`. -/
def Pieces.cover (ps : Pieces) (op : Op) : Bool :=
  (madeOf op).any fun vs => vs.all fun
    | .inst k => ps.any (·.1 == k)
    | _ => true

theorem Pieces.env_eq {env : Env} {k : InstId} : {ps : Pieces} → ps.In env → ps.any (·.1 == k) = true →
    env k = ps.env k
  | (j, t, bs) :: ps, ⟨h, hs⟩, hk => by
    unfold Pieces.env
    split
    · next e => rw [e, h]
    · next e =>
      refine env_eq hs ?_
      rw [List.any_cons, Bool.or_eq_true] at hk
      exact hk.resolve_left fun hj => e (eq_of_beq hj).symm

/-- An operand reads `env` only at its instruction. -/
theorem operand_env {f : Func} {env env' : Env} {v : Val} (h : ∀ k, v = .inst k → env k = env' k) :
    operand f env v = operand f env' v ∧ operandTy env v = operandTy env' v ∧
      ∀ exact, carriedOperand f env exact v = carriedOperand f env' exact v := by
  have ho : operand f env v = operand f env' v := by
    cases v with
    | inst k => simp only [operand, h k rfl]
    | _ => rfl
  refine ⟨ho, ?_, fun exact => ?_⟩
  · cases v with
    | inst k => simp only [operandTy, h k rfl]
    | _ => rfl
  · unfold carriedOperand
    split <;> first | rfl | (rw [ho]) | exact ho

theorem mapM_env {g g' : Val → Result Value} : {vs : List Val} → (∀ v ∈ vs, g v = g' v) → vs.mapM g = vs.mapM g'
  | [], _ => rfl
  | v :: vs, h => by
    rw [List.mapM_cons, List.mapM_cons, h v (List.mem_cons_self ..),
      mapM_env fun w hw => h w (List.mem_cons_of_mem _ hw)]

/-- An instruction made of constants and of the values `ps` gives the bytes that it gives of `ps` alone. -/
theorem evalPure_closed {f : Func} {env : Env} {i : Inst} {bs : Array Zig.Byte} (ps : Pieces)
    (hc : ps.cover i.op = true) (hb : bytes? (evalPure f ps.env i) = some bs) (h : ps.In env) :
    evalPure f env i = pure (.bytes bs) := by
  rw [← eq_of_bytes? hb]
  obtain ⟨id, t, op⟩ := i
  have hv : ∀ vs, madeOf op = some vs → ∀ v ∈ vs, ∀ k, v = .inst k → env k = ps.env k := by
    intro vs hvs v hv k hk
    simp only [Pieces.cover, hvs, Option.any_some, List.all_eq_true] at hc
    have := hc v hv
    subst hk
    exact Pieces.env_eq h this
  cases op <;> first
    | (exact absurd hc (by simp only [Pieces.cover, madeOf, Option.any_none]; decide))
    | skip
  all_goals have hv := hv _ rfl
  case aggregateInit es =>
    have ho := fun v hm => operand_env (f := f) (hv v hm)
    unfold evalPure
    dsimp only
    rw [mapM_env fun v hm => (ho v hm).1, mapM_env fun v hm => (ho v hm).2.2 true]
  all_goals
    obtain ⟨h1, h2, h3⟩ := operand_env (f := f) (hv _ (List.mem_singleton.2 rfl))
    unfold evalPure
    simp only [h1, h2, h3, List.mapM_cons, List.mapM_nil]

/-- The bytes that the instruction `i` gives of the values `ps`. -/
def madeBytes (f : Func) (ps : Pieces) (i : Inst) : Array Zig.Byte := (bytes? (evalPure f ps.env i)).getD #[]

theorem bytes?_made {f : Func} {ps : Pieces} {i : Inst} (h : (bytes? (evalPure f ps.env i)).isSome = true) :
    bytes? (evalPure f ps.env i) = some (madeBytes f ps i) := by
  obtain ⟨bs, hb⟩ := Option.isSome_iff_exists.1 h
  rw [madeBytes, hb, Option.getD_some]

end Air2Lean.Sem.Cert
