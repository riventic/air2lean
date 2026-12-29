import Air2Lean.Program
import Air2Lean.PolicyEvalAttr

/-!
# The step policies, evaluated in the kernel

An AIR certificate states `Program.tickPolicies` of its program (`Program.lean`) by one kernel
evaluation. The analyses of `Memory.lean` are written for the compiler and for proofs. The kernel
passes arguments unevaluated and keeps every result, so on them it repeats work: a fold's
accumulator stays a chain of calls that each use walks again, `Func.allInsts` unfolds a well-founded
recursion, and an array built by `push` is walked once for each of its elements.

This module has the same functions with evaluated lists (`Eval.force`), each proved equal to the
original. `Eval.tickPolicies` is the whole table; its terms come from the originals by rewriting
(`Subtype`s), so nothing is stated twice.
-/

namespace Air2Lean.Eval

/-! ## Evaluated lists -/

/-- `k l`, with the list `l` evaluated down to its end first. -/
def force {α : Type} {γ : Type} : List α → (List α → γ) → γ
  | [], k => k []
  | x :: xs, k => force xs fun ys => k (x :: ys)

theorem force_eq {α γ : Type} : ∀ (l : List α) (k : List α → γ), force l k = k l
  | [], _ => rfl
  | x :: xs, k => force_eq xs fun ys => k (x :: ys)

/-- `k n`, with the number `n` evaluated first: the kernel keeps the result of `k n` for equal terms. -/
def forceNat {γ : Type} (n : Nat) (k : Nat → γ) : γ :=
  match n with
  | 0 => k 0
  | n + 1 => k (n + 1)

theorem forceNat_eq {γ : Type} (n : Nat) (k : Nat → γ) : forceNat n k = k n := by
  cases n <;> rfl

/-- A left fold over an array accumulator that is evaluated after each element. -/
def foldl {α β : Type} (f : Array β → α → Array β) : Array β → List α → Array β
  | acc, [] => acc
  | acc, x :: xs => force (f acc x).toList fun l => foldl f ⟨l⟩ xs

theorem foldl_eq {α β : Type} (f : Array β → α → Array β) :
    ∀ (xs : List α) (acc : Array β), foldl f acc xs = xs.foldl f acc
  | [], _ => rfl
  | x :: xs, acc => by rw [foldl, force_eq, List.foldl_cons, ← foldl_eq f xs]

theorem array_foldl {α β : Type} (f : Array β → α → Array β) (init : Array β) (xs : Array α) :
    xs.foldl f init = foldl f init xs.toList := by
  rw [foldl_eq, Array.foldl_toList]

/-! ## The instructions of a function -/

/-- The nested bodies of an op (`Op.effects`' control), `none` without one. -/
def bodies : Op → Option (List (List Inst))
  | .block b | .loop b | .try _ b | .tryPtr _ b => some [b.toList]
  | .condBr _ t e => some [t.toList, e.toList]
  | .switchBr _ cases e | .loopSwitchBr _ cases e =>
    some (cases.toList.map (fun c => c.body.toList) ++ [e.toList])
  | _ => none

theorem bodies_eq (op : Op) : (bodies op).getD [] = op.effects.control.bodies.toList.map (·.toList) := by
  cases op
  case call callee args =>
    cases callee
    case func name nr spawn => rw [Op.call_control_bodies]; rfl
    all_goals rfl
  case switchBr | loopSwitchBr =>
    simp [bodies, Op.effects, Op.effectsIn, Effects.flow, Effects.pure, Control.bodies, switchBodies]
  all_goals rfl

/-- `flattenInst` without `attach`. -/
theorem flattenInst_eq (acc : Array Inst) (i : Inst) :
    flattenInst acc i = i.op.effects.control.bodies.foldl (fun acc b => b.foldl flattenInst acc) (acc.push i) := by
  rw [flattenInst, flattenOp]
  simp only [Array.foldl_attach]
  exact Array.foldl_attach (f := fun (acc : Array Inst) (b : Array Inst) => b.foldl flattenInst acc)

/-- The instructions of `is`, then of the bodies `todo`, before the reversed `acc`; `none` without
enough `fuel`. -/
def flat : Nat → List Inst → List (List Inst) → List Inst → Option (List Inst)
  | 0, _, _, _ => none
  | _ + 1, [], [], acc => some acc
  | n + 1, [], body :: todo, acc => flat n body todo acc
  | n + 1, i :: is, todo, acc => match bodies i.op with
    | none => flat n is todo (i :: acc)
    | some nested => flat n [] (nested ++ is :: todo) (i :: acc)

theorem flat_sound : ∀ (n : Nat) (is : List Inst) (todo : List (List Inst)) (acc out : List Inst),
    flat n is todo acc = some out →
      out.reverse.toArray = todo.foldl (fun a b => b.foldl flattenInst a) (is.foldl flattenInst acc.reverse.toArray)
  | 0, _, _, _, _, h => by simp [flat] at h
  | _ + 1, [], [], acc, out, h => by simp only [flat, Option.some.injEq] at h; subst h; rfl
  | n + 1, [], body :: todo, acc, out, h => by
    rw [flat] at h
    exact flat_sound n body todo acc out h
  | n + 1, i :: is, todo, acc, out, h => by
    have hb := bodies_eq i.op
    have hi : ∀ a, flattenInst a i = ((bodies i.op).getD []).foldl (fun a b => b.foldl flattenInst a) (a.push i) := by
      intro a
      rw [hb, flattenInst_eq, List.foldl_map, ← Array.foldl_toList]
      simp only [Array.foldl_toList]
    rw [flat] at h
    rw [List.foldl_cons, hi]
    split at h
    · next hn =>
      rw [flat_sound n _ _ _ _ h, hn]
      simp
    · next nested hn =>
      rw [flat_sound n _ _ _ _ h, hn]
      simp [List.foldl_append]

/-- Enough for every program: one step for each instruction and body. The kernel reads it as a
number, so its size costs nothing. -/
def fuel : Nat := 1000000000

/-- `is.foldl flattenInst #[]`, evaluated. -/
def insts (is : List Inst) : Array Inst :=
  match flat fuel is [] [] with
  | some out => ⟨out.reverse⟩
  | none => is.foldl flattenInst #[]

theorem insts_eq (is : List Inst) : is.foldl flattenInst #[] = insts is := by
  rw [insts]
  split
  · next out h => exact (flat_sound _ _ _ _ _ h).symm
  · rfl

theorem allInsts_eq (f : Func) : f.allInsts = insts f.body.toList := by
  rw [← insts_eq, Array.foldl_toList]; rfl

theorem flattenInst_nil (i : Inst) : flattenInst #[] i = insts [i] := insts_eq [i]

/-- The instruction lists of `todo` and of each nested body, before the reversed `acc`; `none` without
enough `fuel`. -/
def lists : Nat → List (List Inst) → List (Array Inst) → Option (List (Array Inst))
  | 0, _, _ => none
  | _ + 1, [], acc => some acc
  | n + 1, body :: todo, acc =>
    lists n (body.flatMap (fun i => (bodies i.op).getD []) ++ todo) (⟨body⟩ :: acc)

/-- `bodyLists` without `attach`. -/
theorem bodyLists_eq (b : Array Inst) :
    bodyLists b = #[b] ++ b.flatMap (fun i => i.op.effects.control.bodies.flatMap bodyLists) := by
  rw [bodyLists]
  congr 1
  rw [Array.flatMap_subtype (g := fun i => i.op.effects.control.bodies.flatMap bodyLists)
    (fun x _ => by
      dsimp only
      rw [Array.flatMap_subtype (g := bodyLists) (fun _ _ => rfl), Array.unattach_attach]),
    Array.unattach_attach]

theorem lists_sound : ∀ (n : Nat) (todo : List (List Inst)) (acc out : List (Array Inst)),
    lists n todo acc = some out →
      out.reverse = acc.reverse ++ todo.flatMap (fun b => (bodyLists ⟨b⟩).toList)
  | 0, _, _, _, h => by simp [lists] at h
  | _ + 1, [], acc, out, h => by simp only [lists, Option.some.injEq] at h; subst h; simp
  | n + 1, body :: todo, acc, out, h => by
    rw [lists] at h
    rw [lists_sound n _ _ _ h, List.flatMap_cons, bodyLists_eq]
    simp only [bodies_eq, List.reverse_cons, List.flatMap_append, List.append_assoc, List.flatMap_assoc,
      List.flatMap_map, Array.toList_append, Array.toList_flatMap, List.cons_append, List.nil_append]

/-- `bodyLists`, evaluated. -/
def bodyListsK (body : Array Inst) : Array (Array Inst) :=
  match lists fuel [body.toList] [] with
  | some out => ⟨out.reverse⟩
  | none => bodyLists body

theorem bodyLists_eval (body : Array Inst) : bodyLists body = bodyListsK body := by
  rw [bodyListsK]
  split
  · next out h =>
    rw [lists_sound _ _ _ _ h]
    simp
  · rfl

/-! ## Array operations on lists

The kernel runs `Array.any` and its like by an index, each item a walk from the first one. -/

section Arrays
variable {α β : Type}

-- Each predicate gets its argument on the right, so that its definition unfolds.
theorem any_eq (a : Array α) (p : α → Bool) : a.any p = a.toList.any fun x => p x := Array.any_toList.symm
theorem option_any_eq (o : Option α) (p : α → Bool) :
    o.any p = match o with | some x => p x | none => false := by cases o <;> rfl
theorem all_eq (a : Array α) (p : α → Bool) : a.all p = a.toList.all fun x => p x := Array.all_toList.symm
theorem find_eq (a : Array α) (p : α → Bool) : a.find? p = a.toList.find? fun x => p x := by cases a; simp
theorem append_eq (a b : Array α) : a ++ b = ⟨a.toList ++ b.toList⟩ := by cases a; cases b; simp
theorem contains_eq [BEq α] (a : Array α) (x : α) : a.contains x = a.toList.contains x := by cases a; simp
theorem filter_eq (a : Array α) (p : α → Bool) : a.filter p = ⟨a.toList.filter fun x => p x⟩ := by cases a; simp
theorem map_eq (a : Array α) (f : α → β) : a.map f = ⟨a.toList.map fun x => f x⟩ := by cases a; simp
theorem filterMap_eq (a : Array α) (f : α → Option β) : a.filterMap f = ⟨a.toList.filterMap fun x => f x⟩ := by cases a; simp
theorem flatMap_eq (a : Array α) (f : α → Array β) :
    a.flatMap f = ⟨a.toList.flatMap fun x => (f x).toList⟩ := by cases a; simp
theorem zipIdx_eq (a : Array α) (n : Nat) : a.zipIdx n = ⟨a.toList.zipIdx n⟩ := by cases a; simp
theorem extract_eq (a : Array α) (i j : Nat) : a.extract i j = ⟨(a.toList.take j).drop i⟩ := by
  cases a; simp [List.extract, List.drop_take]
theorem get_eq (a : Array α) (i : Nat) : a[i]? = forceNat i fun i => a.toList[i]? := by
  rw [forceNat_eq]; cases a; simp

/-- The comparison that the kernel runs on numbers itself. -/
theorem beq_eq (a b : Nat) : (a == b) = Nat.beq a b := by
  rw [Bool.eq_iff_iff, beq_iff_eq, Nat.beq_eq]
theorem bne_eq (a b : Nat) : (a != b) = !Nat.beq a b := by rw [bne, beq_eq]
theorem beq_inst (a b : InstId) : (a == b) = Nat.beq a b := beq_eq a b

/-- The instruction `id` of `is`. -/
def findId : List Inst → InstId → Option Inst
  | [], _ => none
  | i :: is, id => match Nat.beq i.id id with
    | true => some i
    | false => findId is id

theorem findId_eq (is : List Inst) (id : InstId) :
    is.find? (fun i => Nat.beq i.id id) = forceNat id (findId is) := by
  rw [forceNat_eq]
  induction is with
  | nil => rfl
  | cons i is ih => rw [findId, List.find?_cons, ih]; rfl

/-- The type facts of a program are asked for the same types again and again. -/
theorem nullable_eq (types : Array Ty) (layouts : Array Layout) (t : TyId) :
    nullablePtrTy types layouts t = forceNat t (nullablePtrTy types layouts) := (forceNat_eq ..).symm
theorem volatile_eq (types : Array Ty) (layouts : Array Layout) (t : TyId) :
    volatilePtrTy types layouts t = forceNat t (volatilePtrTy types layouts) := (forceNat_eq ..).symm
theorem ptrValue_eq (types : Array Ty) (t : TyId) :
    ptrValueTy types t = forceNat t (ptrValueTy types) := (forceNat_eq ..).symm

end Arrays

attribute [local policy_eval ↓] any_eq all_eq option_any_eq
attribute [local policy_eval] find_eq append_eq contains_eq filter_eq map_eq filterMap_eq
  flatMap_eq zipIdx_eq extract_eq get_eq beq_eq bne_eq beq_inst findId_eq array_foldl allInsts_eq flattenInst_nil bodyLists_eval

/-! ## Strings

The kernel turns a string literal into its bytes; the comparison of two strings goes through their
characters and proofs that the bytes are valid. -/

def bytes (s : String) : List UInt8 := s.toByteArray.data.toList

/-- The bytes `a` start the bytes `b`. -/
def startsWith : List UInt8 → List UInt8 → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => match Nat.beq a.toNat b.toNat with
    | true => startsWith as bs
    | false => false

/-- A number for each list of bytes. The kernel keeps it, and compares two numbers in one step. -/
def code : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + 1 + 257 * code bs

theorem code_inj : ∀ {a b : List UInt8}, code a = code b → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by simp only [code] at h; omega
  | _ :: _, [], h => by simp only [code] at h; omega
  | a :: as, b :: bs, h => by
    have ha := a.toNat_lt
    have hb := b.toNat_lt
    simp only [code] at h
    have h₁ : a.toNat = b.toNat := by omega
    have h₂ : code as = code bs := by omega
    rw [UInt8.toNat_inj.mp h₁, code_inj h₂]

def nameCode (s : String) : Nat := code (bytes s)

def sameName (a b : String) : Bool := Nat.beq (nameCode a) (nameCode b)

theorem name_eq (a b : String) : (a == b) = sameName a b := by
  rw [Bool.eq_iff_iff, beq_iff_eq, sameName, Nat.beq_eq]
  exact ⟨fun h => h ▸ rfl, fun h => String.toByteArray_inj.mp (ByteArray.ext (Array.toList_inj.mp (code_inj h)))⟩

/-- The bytes `a` are the bytes `b`. -/
def sameBytes : List UInt8 → List UInt8 → Bool
  | [], [] => true
  | a :: as, b :: bs => match Nat.beq a.toNat b.toNat with
    | true => sameBytes as bs
    | false => false
  | _, _ => false

theorem sameBytes_iff : ∀ a b : List UInt8, sameBytes a b = true ↔ a = b
  | [], [] => by simp [sameBytes]
  | [], _ :: _ => by simp [sameBytes]
  | _ :: _, [] => by simp [sameBytes]
  | a :: as, b :: bs => by
    rw [sameBytes, List.cons.injEq]
    split
    · next h => rw [sameBytes_iff as bs, UInt8.toNat_inj.mp (Nat.eq_of_beq_eq_true h)]; simp
    · next h =>
      refine ⟨fun h => (by cases h), fun ⟨ha, _⟩ => ?_⟩
      rw [ha, Nat.beq_refl] at h; cases h

/-- `sameName` up to the first difference: the name of a type is long and compared a few times. -/
def sameText (a b : String) : Bool := sameBytes (bytes a) (bytes b)

theorem text_eq (a b : String) : (a == b) = sameText a b := by
  rw [Bool.eq_iff_iff, beq_iff_eq, sameText, sameBytes_iff]
  exact ⟨fun h => h ▸ rfl, fun h => String.toByteArray_inj.mp (ByteArray.ext (Array.toList_inj.mp h))⟩

/-- `name_eq` for the functions that take the comparison as an instance. -/
theorem name_inst : (instBEqOfDecidableEq : BEq String) = ⟨sameName⟩ := by
  exact congrArg BEq.mk (funext fun a => funext fun b => name_eq a b)

theorem names_contains (l : List String) (x : String) : l.contains x = l.any (sameName x) := by
  rw [← List.any_beq]; simp only [name_eq]
theorem nats_contains (l : List Nat) (x : Nat) : l.contains x = l.any (Nat.beq x) := by
  rw [← List.any_beq]; simp only [beq_eq]

theorem pairs_contains (l : List (String × String)) (x : String × String) :
    l.contains x = l.any fun y => sameName x.2 y.2 && sameText x.1 y.1 := by
  rw [← List.any_beq]
  congr 1; funext y
  rw [← name_eq, ← text_eq, Bool.and_comm]; rfl

attribute [local policy_eval] text_eq names_contains nats_contains pairs_contains

/-! ## The std models of the callees

`stdModel?` splits a name into characters and compares it with every row of `stdModels`. Most callees
have none, which the bytes of the name decide. -/

theorem startsWith_append : ∀ a b : List UInt8, startsWith a (a ++ b) = true
  | [], _ => rfl
  | a :: as, b => by simp [startsWith, startsWith_append as b]

theorem startsWith_bytes {a b : List Char} (h : a <+: b) :
    startsWith (bytes (String.ofList a)) (bytes (String.ofList b)) = true := by
  obtain ⟨t, rfl⟩ := h
  have : bytes (String.ofList (a ++ t)) = bytes (String.ofList a) ++ bytes (String.ofList t) := by
    simp [bytes, String.ofList_append]
  rw [this, startsWith_append]

theorem startsWith_split : ∀ {a b : List UInt8}, startsWith a b = true → ∃ t, b = a ++ t
  | [], b, _ => ⟨b, rfl⟩
  | _ :: _, [], h => by cases h
  | a :: as, b :: bs, h => by
    rw [startsWith] at h
    split at h
    · next hab =>
      obtain ⟨t, rfl⟩ := startsWith_split h
      exact ⟨t, by rw [UInt8.toNat_inj.mp (Nat.eq_of_beq_eq_true hab)]; rfl⟩
    · cases h

theorem startsWith_eq (pat s : String) : s.startsWith pat = startsWith (bytes pat) (bytes s) := by
  rw [Bool.eq_iff_iff, String.startsWith_string_iff]
  constructor
  · intro h
    have := startsWith_bytes h
    rwa [String.ofList_toList, String.ofList_toList] at this
  · intro h
    obtain ⟨t, ht⟩ := startsWith_split h
    refine List.isPrefix_of_utf8Encode_append_eq_utf8Encode ⟨⟨t⟩⟩ ?_
    have hp : pat.toList.utf8Encode = pat.toByteArray := by
      rw [← String.toByteArray_ofList, String.ofList_toList]
    have hs : s.toList.utf8Encode = s.toByteArray := by
      rw [← String.toByteArray_ofList, String.ofList_toList]
    rw [hp, hs]
    apply ByteArray.ext
    apply Array.toList_inj.mp
    simpa [bytes] using ht.symm

/-- A row of `stdModels` may be the model of `name`. -/
def mayModel (name : String) : Bool :=
  force (bytes name) fun name =>
    (stdModels.toList.any fun row => startsWith (bytes row.symbol) name) ||
      startsWith (bytes "Io.Future(") name || startsWith (bytes "Io.Select(") name

theorem stdModel?_eq (name : String) (io : IoModel) :
    stdModel? name io = if mayModel name then stdModel? name io else none := by
  split
  · rfl
  · next h =>
    simp only [mayModel, force_eq, Bool.or_eq_true, not_or, Bool.not_eq_true] at h
    obtain ⟨⟨hrow, hfuture⟩, hselect⟩ := h
    have hname : name = String.ofList name.toList := (String.ofList_toList).symm
    rcases stdModelBase_prefix name with ⟨base, hbase, hp⟩ | hp | hp
    · have : anyStdModel? name = none := by
        rw [anyStdModel?, Array.findRev?_eq_find?_reverse, Array.find?_eq_none]
        intro row hmem hrow'
        have hb := startsWith_bytes hp
        rw [← hbase, ← hname, ← eq_of_beq hrow'] at hb
        exact List.any_eq_false.mp hrow row (Array.mem_toList_iff.mpr (Array.mem_reverse.mp hmem)) hb
      rw [stdModel?, this]; rfl
    · have hb := startsWith_bytes hp
      rw [← hname, String.ofList_toList, hfuture] at hb; cases hb
    · have hb := startsWith_bytes hp
      rw [← hname, String.ofList_toList, hselect] at hb; cases hb

/-- The kind of the model of `name`. -/
def kind (name : String) (io : IoModel) : Option StdModelKind :=
  if mayModel name then (stdModel? name io).map (·.kind) else none

theorem kind_eq (name : String) (io : IoModel) : (stdModel? name io).map (·.kind) = kind name io := by
  rw [kind, stdModel?_eq]; split <;> rfl

def osFnK (name : String) : Option OsFn :=
  match kind name .std with | some (.os fn) => some fn | _ => none
def threadFnK (name : String) (io : IoModel) : Option ThreadFn :=
  match kind name io with | some (.thread fn) => some fn | _ => none
def modelledK (name : String) (io : IoModel) : Bool :=
  match kind name io with | some (.thread _) | some (.os _) => true | _ => false

theorem osFn_eq (name : String) : osFn? name = osFnK name := by rw [osFnK, ← kind_eq]; rfl
theorem threadFn_eq (name : String) (io : IoModel) : threadFn? name io = threadFnK name io := by
  rw [threadFnK, ← kind_eq]; rfl
theorem modelled_eq (name : String) (io : IoModel) : modelledStdFn name io = modelledK name io := by
  rw [modelledK, ← kind_eq]; rfl

/-! The fields of `Op.effectsIn` that ask for the model of a callee. -/

def memoryOnlyK (op : Op) (io : IoModel) : Bool :=
  match op with | .call (.func name ..) _ => modelledK name io | _ => (op.effectsIn io).memoryOnly
def syncK (op : Op) (io : IoModel) : Bool :=
  match op with
  | .call (.func name ..) _ => (threadFnK name io).isSome || (osFnK name).any (·.sync)
  | _ => (op.effectsIn io).sync
def sharedK (op : Op) : Bool :=
  match op with | .call (.func name ..) _ => (osFnK name).any (·.shared) | _ => false

theorem memoryOnly_eq (op : Op) (io : IoModel) : (op.effectsIn io).memoryOnly = memoryOnlyK op io := by
  unfold memoryOnlyK; split
  · rw [← modelled_eq]; rfl
  · rfl
theorem sync_field_eq (op : Op) (io : IoModel) : (op.effectsIn io).sync = syncK op io := by
  unfold syncK; split
  · rw [← osFn_eq, ← threadFn_eq]; rfl
  · rfl
theorem shared_field_eq (op : Op) (io : IoModel) : (op.effectsIn io).shared = sharedK op := by
  unfold sharedK; split
  · rw [← osFn_eq]; rfl
  · next h =>
    cases op
    case call callee args =>
      cases callee <;> first | rfl | exact absurd rfl (h _ _ _ _)
    all_goals rfl

attribute [local policy_eval] memoryOnly_eq sync_field_eq shared_field_eq startsWith_eq isFnTy

/-! ## Operands

`Val.pointsToMem` and `Val.hasUndefExcept` recurse on the size of a value. -/

mutual
def points : Val → Bool
  | .ptrConst .. | .ptrNull .. | .ptrOther .. | .ptrInt .. | .sliceConst .. => true
  | .agg _ elems => pointsArray elems
  | .optSome _ v | .errUnionOk _ v | .unionVal _ _ v => points v
  | _ => false
termination_by structural v => v
def pointsArray : Array Val → Bool
  | ⟨l⟩ => pointsList l
termination_by structural a => a
def pointsList : List Val → Bool
  | [] => false
  | v :: vs => points v || pointsList vs
termination_by structural l => l
end

mutual
theorem points_eq : ∀ v : Val, v.pointsToMem = points v
  | .agg t ⟨l⟩ => by
    rw [Val.pointsToMem, points, pointsArray, ← pointsList_eq l]
    rw [Array.any_subtype (g := Val.pointsToMem) (fun _ _ => rfl), Array.unattach_attach]
    rfl
  | .optSome _ v => by rw [Val.pointsToMem, points, points_eq v]
  | .errUnionOk _ v => by rw [Val.pointsToMem, points, points_eq v]
  | .unionVal _ _ v => by rw [Val.pointsToMem, points, points_eq v]
  | .inst .. | .int .. | .float .. | .bool .. | .void | .undef .. | .func .. | .optNull .. | .err .. | .errUnionErr ..
  | .enumTag .. | .ptrConst .. | .ptrNull .. | .ptrOther .. | .ptrInt .. | .sliceConst .. => by
    simp only [Val.pointsToMem, points]
theorem pointsList_eq : ∀ l : List Val, (⟨l⟩ : Array Val).any Val.pointsToMem = pointsList l
  | [] => by simp [pointsList]
  | v :: vs => by rw [pointsList, ← points_eq v, ← pointsList_eq vs]; simp
end

mutual
def undefExcept (admit : TyId → Bool) : Val → Bool
  | .undef t => !admit t
  | .agg _ elems => undefArray admit elems
  | .optSome _ v | .errUnionOk _ v | .unionVal _ _ v => undefExcept admit v
  | .sliceConst _ p l => undefExcept admit p || undefExcept admit l
  | _ => false
termination_by structural v => v
def undefArray (admit : TyId → Bool) : Array Val → Bool
  | ⟨l⟩ => undefList admit l
termination_by structural a => a
def undefList (admit : TyId → Bool) : List Val → Bool
  | [] => false
  | v :: vs => undefExcept admit v || undefList admit vs
termination_by structural l => l
end

mutual
theorem undefExcept_eq (admit : TyId → Bool) : ∀ v : Val, v.hasUndefExcept admit = undefExcept admit v
  | .agg t ⟨l⟩ => by
    rw [Val.hasUndefExcept, undefExcept, undefArray, ← undefList_eq admit l]
    rw [Array.any_subtype (g := (Val.hasUndefExcept admit ·)) (fun _ _ => rfl), Array.unattach_attach]
    rfl
  | .optSome _ v => by rw [Val.hasUndefExcept, undefExcept, undefExcept_eq admit v]
  | .errUnionOk _ v => by rw [Val.hasUndefExcept, undefExcept, undefExcept_eq admit v]
  | .unionVal _ _ v => by rw [Val.hasUndefExcept, undefExcept, undefExcept_eq admit v]
  | .sliceConst _ p l => by rw [Val.hasUndefExcept, undefExcept, undefExcept_eq admit p, undefExcept_eq admit l]
  | .inst .. | .int .. | .float .. | .bool .. | .void | .undef .. | .func .. | .optNull .. | .err .. | .errUnionErr ..
  | .enumTag .. | .ptrConst .. | .ptrNull .. | .ptrOther .. | .ptrInt .. => by
    simp only [Val.hasUndefExcept, undefExcept]
theorem undefList_eq (admit : TyId → Bool) :
    ∀ l : List Val, (⟨l⟩ : Array Val).any (Val.hasUndefExcept admit ·) = undefList admit l
  | [] => by simp [undefList]
  | v :: vs => by rw [undefList, ← undefExcept_eq admit v, ← undefList_eq admit vs]; simp
end

attribute [local policy_eval] points_eq undefExcept_eq Val.hasNestedUndef

/-! ## The analyses -/

attribute [local policy_eval] placeRoots rawFieldPtrs instPtrChild? ptrToRawUnion paddedRawField extHostSize?
  atomicPlaces usesEscapingAllocs in
/-- `usesEscapingAllocs`, evaluated. -/
def usesEscaping (f : Func) : { x // usesEscapingAllocs f = x } := ⟨_, by simp only [policy_eval]; rfl⟩

theorem usesEscaping_eq (f : Func) : usesEscapingAllocs f = (usesEscaping f).1 := (usesEscaping f).2

attribute [local policy_eval] usesEscaping_eq

attribute [local policy_eval] placeRoots placesOf Inst.leavesBody Inst.usesPlaceOf Inst.overwritesLocal placeOperands
  deadUndefStores undefAllocs in
/-- `undefAllocs`, evaluated. -/
def undefs (f : Func) : { x // undefAllocs f = x } := ⟨_, by simp only [policy_eval]; rfl⟩

theorem undefs_eq (f : Func) : undefAllocs f = (undefs f).1 := (undefs f).2

attribute [local policy_eval] undefs_eq

attribute [local policy_eval] placeRoots placesOf placeOperands instPtrChild? structFieldOffset? byteLocalUseOk
  byteLocalOk escapingAllocs in
/-- `escapingAllocs`, evaluated. -/
def escaping (f : Func) : { x // escapingAllocs f = x } := ⟨_, by simp only [policy_eval]; rfl⟩

theorem escaping_eq (f : Func) : escapingAllocs f = (escaping f).1 := (escaping f).2

attribute [local policy_eval] escaping_eq

attribute [local policy_eval] placeRoots pureParam Op.isDeviceAsm Op.isMemAsm Func.readsUndefPtr admitsUndefPtr
  Func.admitsUndefPtr ptrValue_eq Func.ptrValueAt memoryOp Func.usesMemoryAt nullable_eq in
/-- `Func.usesMemoryLocally`, evaluated. -/
def memory (f : Func) : { x // f.usesMemoryLocally = x } := ⟨_, by
  simp only [Func.usesMemoryLocally, policy_eval]; rfl⟩

theorem memory_eq (f : Func) : f.usesMemoryLocally = (memory f).1 := (memory f).2

attribute [local policy_eval] fnPtrTyName? Func.calleeFnTy? Func.calleeValFnTy? Func.hasOpenCall in
/-- `Func.hasOpenCall`, evaluated. -/
def openCall (f : Func) : { x // f.hasOpenCall = x } := ⟨_, by simp only [policy_eval]; rfl⟩

theorem openCall_eq (f : Func) : f.hasOpenCall = (openCall f).1 := (openCall f).2

attribute [local policy_eval] openCall_eq

attribute [local policy_eval] fnPtrTyName? Func.calleeFnTy? Func.calleeValFnTy? in
/-- `Func.calleeValFnTy?`, evaluated. -/
def calleeFnTy (f : Func) (c : Val) : { x // f.calleeValFnTy? c = x } := ⟨_, by simp only [policy_eval]; rfl⟩

theorem calleeFnTy_eq (f : Func) (c : Val) : f.calleeValFnTy? c = (calleeFnTy f c).1 := (calleeFnTy f c).2

attribute [local policy_eval] Func.syncLocally in
/-- `Func.syncLocally`, evaluated. -/
def sync (f : Func) : { x // f.syncLocally = x } := ⟨_, by simp only [policy_eval]; rfl⟩

theorem sync_eq (f : Func) : f.syncLocally = (sync f).1 := (sync f).2

/-- The type of an operand is found by a walk over all instructions: only for a function with a volatile type. -/
theorem volatile_any (types : Array Ty) (layouts : Array Layout) (t : Option TyId) :
    t.any (volatilePtrTy types layouts) =
      (layouts.toList.any (fun l => l.isVolatile) && match t with | some t => volatilePtrTy types layouts t | none => false) := by
  cases h : layouts.toList.any fun l => l.isVolatile with
  | true => cases t <;> rfl
  | false =>
    cases t with
    | none => rfl
    | some t =>
      rw [Option.any_some, Bool.false_and, volatilePtrTy]
      split
      · cases hl : layouts[t]? with
        | none => rfl
        | some l =>
          have := List.any_eq_false.mp h l (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hl))
          simpa using this
      · rfl

/-- The allowlist is asked for an `asm` op only. -/
theorem envRead_eq (arch : String) (op : Op) :
    op.isEnvReadAsm arch = match op with
      | .asm .. => (op.asmAllowEntry? arch).any (·.semantics == .envRead) | _ => false := by
  cases op <;> rfl

attribute [local policy_eval ↓ high] volatile_any in
attribute [local policy_eval] Func.operandTy? Op.isDeviceAsm envRead_eq volatile_eq Func.sharedStepAt in
/-- `Func.sharedLocally`, evaluated. -/
def shared (f : Func) : { x // f.sharedLocally = x } := ⟨_, by
  simp only [Func.sharedLocally, policy_eval]; rfl⟩

theorem shared_eq (f : Func) : f.sharedLocally = (shared f).1 := (shared f).2

attribute [local policy_eval] Func.tasks in
/-- `Func.tasks`, evaluated. -/
def tasks (f : Func) : { x // f.tasks = x } := ⟨_, by simp only [policy_eval]; rfl⟩

theorem tasks_eq (f : Func) : f.tasks = (tasks f).1 := (tasks f).2

/-! ### The functions whose address is taken

`fnRefs` has each pair of a type name and a function once. The name of a function type can have hundreds of
characters, and the kernel's work on the bytes of a literal grows with the square of its length. So the pairs stay as
they are found (`refs`), and only the functions of one type are compared, by their own names (`targetsIn`). -/

/-- The items of `l` that are new, after `acc`. -/
def nub {α : Type} [BEq α] : List α → List α → List α
  | acc, [] => acc
  | acc, x :: xs => if acc.contains x then nub acc xs else nub (acc ++ [x]) xs

theorem foldl_nub {α : Type} [BEq α] : ∀ (l : List α) (acc : Array α),
    l.foldl (fun acc x => if acc.contains x then acc else acc.push x) acc = ⟨nub acc.toList l⟩
  | [], _ => rfl
  | x :: xs, acc => by
    rw [List.foldl_cons, foldl_nub xs, nub]
    simp only [contains_eq, apply_ite Array.toList, Array.toList_push]
    split <;> rfl

/-- The pairs of `fnRefs`, as they are found. -/
def refs (funcs : Array Func) : List (String × String) :=
  (funcs.toList.flatMap fun f => f.globals.toList.filterMap fun g =>
    match g.init with
    | some (.func name ..) => match forceNat g.ty fun i => f.types.toList[i]? with
      | some (.other tn) => some (tn, name)
      | _ => none
    | _ => none) ++
  funcs.toList.flatMap fun f => f.abiCalls.toList.filterMap fun c =>
    match c.via with
    | some tn => some (tn, c.callee)
    | none => none

theorem refs_eq (funcs : Array Func) : fnRefs funcs = ⟨nub [] (refs funcs)⟩ := by
  rw [← foldl_nub, refs, fnRefs]
  simp only [← Array.foldl_toList, List.foldl_append, List.foldl_flatMap, List.foldl_filterMap, ← get_eq]
  congr 1
  · funext acc f; congr 1; funext acc c
    cases c.via <;> rfl
  · congr 1; funext acc f; congr 1; funext acc g
    cases g.init with
    | none => rfl
    | some v => cases v <;> try rfl
                cases f.types[g.ty]? with
                | none => rfl
                | some ty => cases ty <;> rfl

/-- The second components of `nub`, up to repetition. -/
theorem nub_any (p : String → Bool) : ∀ (l acc : List (String × String)),
    ((nub acc l).map (·.2)).any p = ((acc ++ l).map (·.2)).any p
  | [], acc => by rw [nub, List.append_nil]
  | x :: xs, acc => by
    rw [nub]
    split
    · next h =>
      rw [nub_any p xs, Bool.eq_iff_iff]
      have hx : x ∈ acc := by simpa using h
      simp only [List.any_map, List.any_append, List.any_cons, Bool.or_eq_true, List.any_eq_true]
      exact ⟨fun h => h.elim .inl fun h => .inr (.inr h), fun h => h.elim .inl fun h => h.elim (fun h => .inl ⟨x, hx, h⟩) .inr⟩
    · rw [nub_any p xs, List.append_assoc]; rfl

/-- `nub` on names. -/
def nubNames : List String → List String → List String
  | acc, [] => acc
  | acc, x :: xs => force acc fun acc => if acc.any (sameName x) then nubNames acc xs else nubNames (acc ++ [x]) xs

theorem nubNames_eq : ∀ l acc : List String, nubNames acc l = nub acc l
  | [], _ => rfl
  | x :: xs, acc => by
    rw [nubNames, force_eq, nub, names_contains, nubNames_eq xs, nubNames_eq xs]

/-- The functions with the type name `tn`. -/
def targetsIn (refs : List (String × String)) (tn : String) : List String :=
  nubNames [] (refs.filterMap fun x => if sameText x.1 tn then some x.2 else none)

theorem nub_targets (tn : String) : ∀ l acc : List (String × String),
    (nub acc l).filterMap (fun x => if sameText x.1 tn then some x.2 else none) =
      nub (acc.filterMap fun x => if sameText x.1 tn then some x.2 else none)
        (l.filterMap fun x => if sameText x.1 tn then some x.2 else none)
  | [], _ => rfl
  | x :: xs, acc => by
    rw [nub, List.filterMap_cons]
    by_cases hx : sameText x.1 tn = true
    · have hc : (acc.filterMap fun x => if sameText x.1 tn then some x.2 else none).contains x.2 = acc.contains x := by
        rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, List.mem_filterMap]
        constructor
        · rintro ⟨y, hy, h⟩
          split at h
          · next hyt =>
            rw [← text_eq, beq_iff_eq] at hx hyt
            have : y = x := Prod.ext (hyt.trans hx.symm) (Option.some.inj h)
            exact this ▸ hy
          · cases h
        · exact fun h => ⟨x, h, by rw [ite_eq_left hx]⟩
      simp only [hx, ite_true]
      rw [nub, hc]
      split
      · exact nub_targets tn xs acc
      · rw [nub_targets tn xs, List.filterMap_append]
        simp [hx]
    · simp only [hx, ite_false, Bool.false_eq_true]
      split
      · exact nub_targets tn xs acc
      · rw [nub_targets tn xs, List.filterMap_append]
        simp [hx]

/-! A certificate proves the targets of each type name in a theorem of its own, so that the kernel drops its work on
the name before the evaluation of the policies. -/

/-- Type names with their targets. -/
abbrev Targets (refs : List (String × String)) :=
  { table : List (String × List String) // ∀ x ∈ table, targetsIn refs x.1 = x.2 }

/-- `targetsIn`, from the table if it has the name. -/
def targets {refs : List (String × String)} (table : Targets refs) (tn : String) : List String :=
  match table.1.find? fun x => sameText x.1 tn with
  | some x => x.2
  | none => targetsIn refs tn

theorem targets_eq {refs : List (String × String)} (table : Targets refs) (tn : String) :
    ((⟨nub [] refs⟩ : Array (String × String)).filterMap fun (t, name) => if t == tn then some name else none) =
      ⟨targets table tn⟩ := by
  have h : targets table tn = targetsIn refs tn := by
    rw [targets]; split
    · next x hx =>
      have := List.find?_some hx
      rw [← text_eq, beq_iff_eq] at this
      rw [← table.2 x (List.mem_of_find?_eq_some hx), this]
    · rfl
  rw [h, filterMap_eq, targetsIn, nubNames_eq]
  simp only [text_eq]
  exact congrArg Array.mk (nub_targets tn refs [])

/-- The empty table. -/
def Targets.nil {refs : List (String × String)} : Targets refs := ⟨[], nofun⟩

/-- `table` with one more type name. -/
def Targets.cons {refs : List (String × String)} {tn : String} {names : List String}
    (h : targetsIn refs tn = names) (table : Targets refs) : Targets refs :=
  ⟨(tn, names) :: table.1, fun
    | _, .head _ => h
    | x, .tail _ hx => table.2 x hx⟩

def sameNames : List String → List String → Bool
  | [], [] => true
  | a :: as, b :: bs => sameName a b && sameNames as bs
  | _, _ => false

theorem sameNames_eq : ∀ {a b : List String}, sameNames a b = true → a = b
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [sameNames, ← name_eq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, sameNames_eq h.2]

/-- **The targets of a type name of a certificate**, from one evaluation in the kernel. -/
theorem targets_of {p : Program} {tn : String} {names : List String}
    (h : sameNames (targetsIn (refs p.funcs) tn) names = true) :
    targetsIn (refs p.funcs) tn = names := sameNames_eq h

attribute [local policy_eval] fnPtrTyName? Func.calleeFnTy? Func.calleeValFnTy? Func.indirectCallees Func.callees in
/-- `Func.callees`, evaluated. -/
def callees (f : Func) {refs : List (String × String)} (table : Targets refs) : { x // f.callees ⟨nub [] refs⟩ = x } :=
  ⟨_, by simp only [↓targets_eq table, policy_eval]; rfl⟩

theorem callees_eq (f : Func) {refs : List (String × String)} (table : Targets refs) :
    f.callees ⟨nub [] refs⟩ = (callees f table).1 := (callees f table).2

attribute [local policy_eval] dedupNames Graph.dedupKeys fnPtrTyName? Func.calleeFnTy? Func.calleeValFnTy?
  Func.indirectCallees calleesOf in
/-- `calleesOf`, evaluated. -/
def inner (names : Array String) {refs : List (String × String)} (table : Targets refs) (f : Func) :
    { x // calleesOf names ⟨nub [] refs⟩ f = x } := ⟨_, by simp only [↓targets_eq table, policy_eval]; rfl⟩

theorem inner_eq (names : Array String) {refs : List (String × String)} (table : Targets refs) (f : Func) :
    calleesOf names ⟨nub [] refs⟩ f = (inner names table f).1 := (inner names table f).2

/-! ## The whole program -/

/-- `mem` with `next mem` until that adds nothing, at most `n` times. -/
def closure (next : List String → List String) : Nat → List String → List String
  | 0, mem => mem
  | n + 1, mem => force mem fun mem =>
    match next mem with
    | [] => mem
    | name :: names => closure next n (mem ++ name :: names)

theorem closure_loop (next : List String → List String) (next' : Array String → Array String)
    (h : ∀ mem, next' mem = ⟨next mem.toList⟩) : ∀ (l : List Nat) (mem : Array String),
    let out : Option (Array String) × Array String := Id.run <| forIn l (none, mem) fun _ s =>
      if (next' s.2).isEmpty = true then pure (.done (some s.2, s.2)) else pure (.yield (none, s.2 ++ next' s.2))
    out.1.getD out.2 = ⟨closure next l.length mem.toList⟩
  | [], mem => rfl
  | _ :: l, mem => by
    rw [List.length_cons, closure, force_eq]
    simp only [List.forIn_cons, h]
    cases hn : next mem.toList with
    | nil => simp
    | cons name names =>
      have := closure_loop next next' h l (mem ++ ⟨name :: names⟩)
      simp only [h, Array.toList_append] at this
      simpa using this

/-- The end of a `for` loop with a `return` in it. -/
theorem early_exit {α : Type} (x : Id (Option α × α)) :
    Id.run (do let s ← x; match s.1 with | some r => pure r | none => pure s.2) = (Id.run x).1.getD (Id.run x).2 := by
  change (match (Id.run x).1 with | some r => pure r | none => pure (Id.run x).2 : Id α) = _
  cases (Id.run x).1 <;> rfl

/-- One round of `memoryFunctions`. -/
def memoryRound (funcs : List Func) {refs : List (String × String)} (table : Targets refs) (mem : List String) : List String :=
  funcs.filterMap fun f =>
    if !(mem.any (sameName f.name)) && (callees f table).1.toList.any (fun x => mem.any (sameName x))
    then some f.name else none

theorem memoryFunctions_eq (funcs : Array Func) (table : Targets (refs funcs)) (ext : Array String) :
    memoryFunctions funcs ext = ⟨closure (memoryRound funcs.toList table) funcs.size
      (ext.toList ++ (funcs.toList.filterMap fun f => if (memory f).1 then some f.name else none))⟩ := by
  have h := closure_loop (memoryRound funcs.toList table)
    (fun mem => funcs.filterMap fun f =>
      if (!mem.contains f.name && (f.callees (fnRefs funcs)).any mem.contains) = true then some f.name else none)
    (fun mem => by
      simp only [memoryRound, filterMap_eq, contains_eq, names_contains, any_eq, refs_eq, callees_eq _ table])
    (List.range' 0 funcs.size) (ext ++ funcs.filterMap fun f => if f.usesMemoryLocally = true then some f.name else none)
  rw [List.length_range', Array.toList_append, Array.toList_filterMap] at h
  simp only [memory_eq] at h
  rw [← h]
  simp only [memoryFunctions, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, memory_eq,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  exact early_exit _

/-- `Func.runs` as a list; an open call can run every function of `taken`. -/
def runs (f : Func) (taken : List String) {refs : List (String × String)} (table : Targets refs) : List String :=
  (callees f table).1.toList ++ if (openCall f).1 then taken else []

/-- `concClosure`, evaluated. -/
def concurrent (funcs : List Func) (models taken : List String) {refs : List (String × String)} (table : Targets refs) :
    Nat → List String → List String → List String
  | 0, conc, _ => conc
  | n + 1, conc, reached => force conc fun conc => force reached fun reached =>
    force (funcs.flatMap fun f =>
      if conc.any (sameName f.name) || reached.any (sameName f.name) then runs f taken table else []) fun run =>
    force (funcs.filterMap fun f =>
      if !reached.any (sameName f.name) && run.any (sameName f.name) then some f.name else none) fun nextReached =>
    force (funcs.filterMap fun f =>
      if !conc.any (sameName f.name) && ((callees f table).1.toList.any (fun x => conc.any (sameName x)) ||
          ((reached.any (sameName f.name) || nextReached.any (sameName f.name)) &&
            ((shared f).1 || (callees f table).1.toList.any (fun x => models.any (sameName x)))))
      then some f.name else none) fun nextConc =>
    if nextReached.isEmpty && nextConc.isEmpty then conc
    else concurrent funcs models taken table n (conc ++ nextConc) (reached ++ nextReached)

theorem concClosure_eq (funcs : Array Func) (models : Array String) {refs : List (String × String)}
    (table : Targets refs) (taken : List String) (h : ∀ p, ((nub [] refs).map (·.2)).any p = taken.any p) :
    ∀ (n : Nat) (conc reached : Array String), concClosure funcs models ⟨nub [] refs⟩ n conc reached =
      ⟨concurrent funcs.toList models.toList taken table n conc.toList reached.toList⟩
  | 0, _, _ => rfl
  | n + 1, conc, reached => by
    have hr (c r : List String) (q : String → Bool) :
        (funcs.toList.flatMap fun f => if (c.any (sameName f.name) || r.any (sameName f.name)) = true then
          (callees f table).1.toList ++ (if (openCall f).1 = true then (nub [] refs).map (·.2) else []) else []).any q =
        (funcs.toList.flatMap fun f => if (c.any (sameName f.name) || r.any (sameName f.name)) = true then
          (callees f table).1.toList ++ (if (openCall f).1 = true then taken else []) else []).any q := by
      rw [List.any_flatMap, List.any_flatMap]
      congr 1; funext f
      split
      · rw [List.any_append, List.any_append]
        congr 1; split
        · exact h q
        · rfl
      · rfl
    simp only [concClosure, concurrent, force_eq, concClosure_eq funcs models table taken h n, Func.runs, runs, flatMap_eq,
      filterMap_eq, contains_eq, names_contains, any_eq, map_eq, append_eq, callees_eq _ table, hr, openCall_eq, shared_eq,
      apply_ite Array.toList, List.isEmpty_toArray]
    split <;> rfl

theorem concFunctions_eq (funcs : Array Func) (table : Targets (refs funcs)) (models : Array String) : concFunctions funcs models =
    let conc := funcs.toList.filterMap fun f => if (sync f).1 then some f.name else none
    let started := funcs.toList.flatMap fun f => (tasks f).1.toList
    if conc.isEmpty && started.isEmpty then #[]
    else ⟨concurrent funcs.toList models.toList ((refs funcs).map (·.2)) table (2 * funcs.size) conc started⟩ := by
  simp only [concFunctions, concClosure_eq _ _ table _ (nub_any · _ _), List.nil_append, refs_eq, filterMap_eq, flatMap_eq, sync_eq, tasks_eq, List.isEmpty_toArray]

theorem callGroups_eq (funcs : Array Func) (table : Targets (refs funcs)) : callGroups funcs =
    @Graph.callGroupsBy _ _ ⟨sameName⟩ funcs (·.name)
      fun f => (inner (funcs.map (·.name)) table f).1 := by
  have h : calleesOf (funcs.map (·.name)) (fnRefs funcs) =
      fun f => (inner (funcs.map (·.name)) table f).1 := by
    rw [refs_eq]; exact funext (inner_eq _ table)
  rw [callGroups, h]
  exact congrArg (@Graph.callGroupsBy _ _ · funcs (·.name) _) name_inst

/-- `Program.tickPolicies`, evaluated. -/
def tickPolicies (p : Program) (table : Targets (refs p.funcs)) : { x // p.tickPolicies = x } := ⟨_, by
  simp only [Program.tickPolicies, Program.groups, Program.memFuncs, Program.concFuncs, Program.modelNames,
    memoryFunctions_eq _ table, concFunctions_eq _ table, callGroups_eq _ table, recursiveIn, map_eq, any_eq, name_eq, contains_eq, names_contains]
  rfl⟩

/-- The two tables are the same. -/
def sameTable : List (String × TickPolicy) → List (String × TickPolicy) → Bool
  | [], [] => true
  | (a, p) :: as, (b, q) :: bs => sameName a b && p == q && sameTable as bs
  | _, _ => false

theorem sameTable_eq : ∀ {a b : List (String × TickPolicy)}, sameTable a b = true → a = b
  | [], [], _ => rfl
  | (a, p) :: as, (b, q) :: bs, h => by
    simp only [sameTable, ← name_eq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1, h.1.2, sameTable_eq h.2]

/-- **The step policy table of a certificate**, from one evaluation in the kernel. -/
theorem tickPolicies_of {p : Program} {xs : Array (String × TickPolicy)} (table : Targets (refs p.funcs))
    (h : sameTable (tickPolicies p table).1.toList xs.toList = true) : p.tickPolicies = xs :=
  (tickPolicies p table).2.trans (Array.toList_inj.mp (sameTable_eq h))

end Air2Lean.Eval
