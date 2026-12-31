import Air2Lean.Sem

/-!
# Constants carried as bytes, in certificates

A constant with an undefined part that is returned, passed or given to a block is its bytes. `Sem.carryProgram` writes
the instructions that make them (`aggregate_init`, `wrap_optional`, `wrap_errunion_payload`, `union_init` and
`struct_field_val`, of constants and of each other's bytes), and the generated code has the encoding of the constant
with undefined bytes written over it (`FCtx.rawBytes`). The bytes of such an instruction depend on no input, so both
sides are closed terms. One rule for every type, nesting, version and target: such an instruction reads the environment
only at its operands (`evalPure_made`), and the kernel evaluates what it gives of their bytes to the array that the
generated code writes (`made_bytes`).
-/

namespace Air2Lean.Sem.Cert

open Zig (Result)

/-- The operands of an instruction that makes a carried value, or reads a field of one. -/
def madeOf : Op → Option (List Val)
  | .aggregateInit es => some es.toList
  | .wrapOptional a | .wrapErrPayload a | .unionInit _ a | .structFieldVal a _ => some [a]
  | _ => none

/-- The entries of an environment at some instructions. -/
abbrev Entries := List (InstId × Option (TyId × Value))

/-- The environment with only the entries `es`. -/
def Entries.env : Entries → Env
  | [] => fun _ => none
  | (k, x) :: es => fun j => if j = k then x else Entries.env es j

/-- What the instruction `i` gives where the environment has the entries `es`. -/
def made (f : Func) (i : Inst) (es : Entries) : Result Value := evalPure f es.env i

/-- Each operand of `op` is a constant or one of the instructions `ks`. -/
def covers (ks : List InstId) (op : Op) : Bool :=
  (madeOf op).any fun vs => vs.all fun
    | .inst k => ks.contains k
    | _ => true

theorem Entries.env_at {env : Env} {k : InstId} : {ks : List InstId} → ks.contains k = true →
    env k = Entries.env (ks.map fun j => (j, env j)) k
  | j :: ks, h => by
    unfold Entries.env List.map
    dsimp only
    split
    · next e => rw [e]
    · next e =>
      refine env_at ?_
      rw [List.contains_cons, Bool.or_eq_true] at h
      exact h.resolve_left fun hj => e (eq_of_beq hj)

/-- An operand reads the environment only at its instruction. -/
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

/-- An instruction made of constants and of the instructions `ks` reads the environment only at these. -/
theorem evalPure_made {f : Func} {env : Env} {i : Inst} (ks : List InstId) (hc : covers ks i.op = true) :
    evalPure f env i = made f i (ks.map fun k => (k, env k)) := by
  unfold made
  obtain ⟨id, t, op⟩ := i
  have hv : ∀ vs, madeOf op = some vs → ∀ v ∈ vs, ∀ k, v = .inst k →
      env k = Entries.env (ks.map fun k => (k, env k)) k := by
    intro vs hvs v hv k hk
    simp only [covers, hvs, Option.any_some, List.all_eq_true] at hc
    have := hc v hv
    subst hk
    exact Entries.env_at this
  generalize Entries.env (ks.map fun k => (k, env k)) = env' at hv ⊢
  cases op <;> first
    | (exact absurd hc (by simp only [covers, madeOf, Option.any_none]; decide))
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

/-- The bytes of a carried value that an instruction gives. -/
def bytes? (r : Result Value) : Option (Array Zig.Byte) :=
  match r.run with
  | some (.ok (.bytes bs)) => some bs
  | _ => none

theorem made_bytes {r : Result Value} {bs : Array Zig.Byte} (h : bytes? r = some bs) : r = pure (.bytes bs) := by
  unfold bytes? at h
  split at h
  · next hr => cases h; exact hr
  · cases h

/-- The bytes of a carried value that only other constants are made of: the generated code has no term for them. -/
def bytesOf (r : Result Value) : Array Zig.Byte := (bytes? r).getD #[]

theorem made_bytesOf {r : Result Value} (h : (bytes? r).isSome = true) : r = pure (.bytes (bytesOf r)) := by
  obtain ⟨bs, hb⟩ := Option.isSome_iff_exists.1 h
  rw [bytesOf, hb, Option.getD_some]
  exact made_bytes hb

end Air2Lean.Sem.Cert
