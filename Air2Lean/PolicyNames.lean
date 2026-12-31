import Lean
import Air2Lean.StdModels

/-!
# Names, evaluated in the kernel

Comparisons of names, and the question for the std model of a name, on the bytes of the name as numbers
(`Eval.nameCode`). The certificate's facts about names and `PolicyEval.lean` are built from them.

The translator reaches this module, so it holds no proof about the translator's analyses (`Memory.lean`), which it
does not import: a change of an analysis then never keeps the translator from building.
-/

namespace Air2Lean.Eval

/-! ## Evaluated lists and numbers -/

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

/-- The comparison that the kernel runs on numbers itself. -/
theorem beq_eq (a b : Nat) : (a == b) = Nat.beq a b := by
  rw [Bool.eq_iff_iff, beq_iff_eq, Nat.beq_eq]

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

theorem names_contains (l : List String) (x : String) : l.contains x = l.any (sameName x) := by
  rw [← List.any_beq]; simp only [name_eq]
theorem nats_contains (l : List Nat) (x : Nat) : l.contains x = l.any (Nat.beq x) := by
  rw [← List.any_beq]; simp only [beq_eq]

theorem pairs_contains (l : List (String × String)) (x : String × String) :
    l.contains x = l.any fun y => sameName x.2 y.2 && sameText x.1 y.1 := by
  rw [← List.any_beq]
  congr 1; funext y
  rw [← name_eq, ← text_eq, Bool.and_comm]; rfl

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

/-- `startsWith` on the numbers of the bytes. -/
theorem startsWith_code : ∀ a b : List UInt8, startsWith a b = Nat.beq (code b % 257 ^ a.length) (code a)
  | [], b => by simp only [startsWith, code, List.length_nil, Nat.pow_zero, Nat.mod_one]; rfl
  | a :: as, [] => by
    rw [startsWith, eq_comm, Bool.eq_false_iff]
    intro h
    have := Nat.eq_of_beq_eq_true h
    simp only [code, Nat.zero_mod] at this
    omega
  | a :: as, b :: bs => by
    have ha := a.toNat_lt
    have hb := b.toNat_lt
    have hm : (b.toNat + 1 + 257 * code bs) % 257 ^ (as.length + 1) = b.toNat + 1 + 257 * (code bs % 257 ^ as.length) := by
      rw [Nat.pow_succ, Nat.mul_comm _ 257, Nat.mod_mul]
      have h₁ : (b.toNat + 1 + 257 * code bs) % 257 = b.toNat + 1 := by omega
      have h₂ : (b.toNat + 1 + 257 * code bs) / 257 = code bs := by omega
      rw [h₁, h₂]
    rw [startsWith, startsWith_code as bs, Bool.eq_iff_iff, Nat.beq_eq, List.length_cons]
    simp only [code, hm]
    split
    · next h => rw [Nat.beq_eq, Nat.eq_of_beq_eq_true h]; omega
    · next h =>
      refine ⟨nofun, fun he => ?_⟩
      have : a.toNat = b.toNat := by omega
      rw [this, Nat.beq_refl] at h; cases h

/-- The starts that the name of a model has: the symbols of `stdModels`, and the futures and selects. -/
def modelStarts : List String := (stdModels.toList.map (·.symbol)) ++ ["Io.Future(", "Io.Select("]

/-- `modelStarts` as numbers, each with the number that takes as many bytes of a name: the kernel's work on the bytes of
a literal is most of what the policies cost, so these are read once, here. -/
def modelCodes : List (Nat × Nat) := by_elab do
  return Lean.toExpr (modelStarts.map fun s => (nameCode s, 257 ^ (bytes s).length))

theorem modelCodes_eq : modelCodes = modelStarts.map fun s => (nameCode s, 257 ^ (bytes s).length) := by decide +kernel

/-- A row of `stdModels` may be the model of `name`. -/
def mayModel (name : String) : Bool :=
  forceNat (nameCode name) fun c => modelCodes.any fun s => Nat.beq (c % s.2) s.1

theorem mayModel_eq (name : String) : mayModel name = modelStarts.any fun s => startsWith (bytes s) (bytes name) := by
  rw [mayModel, forceNat_eq, modelCodes_eq, List.any_map]
  congr 1; funext s
  exact (startsWith_code ..).symm

theorem stdModel?_eq (name : String) (io : IoModel) :
    stdModel? name io = if mayModel name then stdModel? name io else none := by
  split
  · rfl
  · next h =>
    simp only [mayModel_eq, modelStarts, List.any_append, List.any_map, List.any_cons, List.any_nil, Bool.or_false,
      Bool.or_eq_true, not_or, Bool.not_eq_true] at h
    obtain ⟨hrow, hfuture, hselect⟩ := h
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

theorem boundStdFn?_none {name : String} {io : IoModel}
    (h : modelledK name io = false) : boundStdFn? name io = none := by
  have : boundStdFn? name io = match kind name io with
      | some (.thread fn) => some (.thread fn) | some (.os fn) => some (.os fn) | _ => none := by rw [← kind_eq]; rfl
  rw [this]
  rw [modelledK] at h
  split at h
  · cases h
  · cases h
  · rfl

end Air2Lean.Eval
