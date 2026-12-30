import Air2Lean.PolicyEval

/-!
# The step policy table of a program, from one fact per function

`Program.tickPolicies` reads a whole program. One kernel evaluation of it holds every result until its end, and
nearly all of them are bytes of names: a comparison of two names walks them. So an AIR certificate has

* `codes`, a number for each name that matters (`Eval.nameCode`), in increasing order: from then on a name is its
  place in this list, and a set of names is one number, a bit for each place (`Members`);
* a theorem for each function (`Row`): its classifications and calls, as such places (`Fn`);
* one evaluation of the call graph over these rows (`policies`), without any name.

`tickPolicies_of` composes them. The call groups come from the walk of `Graph.sccVisit`, on trees instead of arrays
(`visit`): the kernel reads and writes an array item by a walk from the first one.
-/

namespace Air2Lean.Eval

/-! ## Names as numbers -/

theorem nameCode_inj {a b : String} (h : nameCode a = nameCode b) : a = b := by
  have : (a == b) = true := by rw [name_eq, sameName, h, Nat.beq_refl]
  exact eq_of_beq this

/-- `i` stands for the name `s`. -/
def Named (codes : List Nat) (s : String) (i : Nat) : Prop := codes[i]? = some (nameCode s)

/-- Each number is below the next one. -/
def increasing : List Nat → Bool
  | a :: b :: l => Nat.blt a b && increasing (b :: l)
  | _ => true

theorem increasing_lt : ∀ {l : List Nat} {a : Nat}, increasing (a :: l) = true → ∀ x ∈ l, a < x
  | b :: l, a, h, x, hx => by
    simp only [increasing, Bool.and_eq_true, Nat.blt_eq] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact Nat.lt_trans h.1 (increasing_lt h.2 x hx)

theorem nodup_of_increasing : ∀ {l : List Nat}, increasing l = true → l.Nodup
  | [], _ => List.nodup_nil
  | [a], _ => by simp
  | a :: b :: l, h => by
    refine List.nodup_cons.mpr ⟨fun hm => Nat.lt_irrefl _ (increasing_lt h a hm), nodup_of_increasing ?_⟩
    simp only [increasing, Bool.and_eq_true] at h
    exact h.2

theorem Named.inj {codes : List Nat} (hc : codes.Nodup) {s t : String} {i j : Nat} (hs : Named codes s i)
    (ht : Named codes t j) : (s == t) = Nat.beq i j := by
  rw [Bool.eq_iff_iff, beq_iff_eq, Nat.beq_eq]
  constructor
  · rintro rfl
    obtain ⟨h, -⟩ := List.getElem?_eq_some_iff.mp hs
    exact (hc.getElem?_inj h).mp (hs.trans ht.symm)
  · rintro rfl
    exact nameCode_inj (Option.some.inj (hs.symm.trans ht))

theorem Named.lt {codes : List Nat} {s : String} {i : Nat} (h : Named codes s i) : i < codes.length :=
  (List.getElem?_eq_some_iff.mp h).1

def NamedAll (codes : List Nat) : List String → List Nat → Prop
  | [], [] => True
  | s :: ss, i :: is => Named codes s i ∧ NamedAll codes ss is
  | _, _ => False

/-- `Named`, evaluated. -/
def named (codes : List Nat) (s : String) (i : Nat) : Bool :=
  match codes[i]? with
  | some c => Nat.beq c (nameCode s)
  | none => false

theorem named_iff {codes : List Nat} {s : String} {i : Nat} (h : named codes s i = true) : Named codes s i := by
  rw [named] at h
  split at h
  · next hc => rw [Named, hc, Nat.eq_of_beq_eq_true h]
  · cases h

/-- `NamedAll`, evaluated. -/
def namedAll (codes : List Nat) : List String → List Nat → Bool
  | [], [] => true
  | s :: ss, i :: is => named codes s i && namedAll codes ss is
  | _, _ => false

theorem namedAll_iff {codes : List Nat} : ∀ {ss : List String} {is : List Nat},
    namedAll codes ss is = true → NamedAll codes ss is
  | [], [], _ => trivial
  | s :: ss, i :: is, h => by
    simp only [namedAll, Bool.and_eq_true] at h
    exact ⟨named_iff h.1, namedAll_iff h.2⟩

theorem NamedAll.append {codes : List Nat} : ∀ {ss ts : List String} {is js : List Nat},
    NamedAll codes ss is → NamedAll codes ts js → NamedAll codes (ss ++ ts) (is ++ js)
  | [], _, [], _, _, h => h
  | _ :: _, _, _ :: _, _, h, ht => ⟨h.1, h.2.append ht⟩

/-! ## Sets of names as numbers -/

/-- The bit `i` of `m`. -/
def bit (m i : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight m i) 1) 1

theorem bit_eq (m i : Nat) : bit m i = m.testBit i := by
  have : bit m i = Nat.beq ((m >>> i) &&& 1) 1 := rfl
  rw [this, Nat.testBit_eq_decide_div_mod_eq, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Bool.eq_iff_iff,
    Nat.beq_eq, decide_eq_true_eq]

/-- `m` with the bit `i`. -/
def add (m i : Nat) : Nat := Nat.lor m (Nat.shiftLeft 1 i)

theorem bit_lor (m n i : Nat) : bit (Nat.lor m n) i = (bit m i || bit n i) := by
  rw [bit_eq, bit_eq, bit_eq]; exact Nat.testBit_or m n i

theorem bit_add (m i j : Nat) : bit (add m i) j = (bit m j || Nat.beq i j) := by
  rw [add, bit_lor, bit_eq (Nat.shiftLeft 1 i)]
  have : Nat.shiftLeft 1 i = 2 ^ i := Nat.one_shiftLeft i
  rw [this, Nat.testBit_two_pow]
  congr 1
  rw [Bool.eq_iff_iff, Nat.beq_eq, decide_eq_true_eq]

theorem bit_zero (i : Nat) : bit 0 i = false := by rw [bit_eq, Nat.zero_testBit]

theorem add_ne_zero (m i : Nat) : add m i ≠ 0 := fun h => by
  have := bit_add m i i
  rw [h, bit_zero, Nat.beq_refl, Bool.or_true] at this
  cases this

/-- The set of the numbers `is`. -/
def mask : List Nat → Nat
  | [] => 0
  | i :: is => add (mask is) i

/-- `m` has the places of the names in `S`, among all names with a place. -/
def Members (codes : List Nat) (S : List String) (m : Nat) : Prop :=
  ∀ s i, Named codes s i → S.contains s = bit m i

section
variable {codes : List Nat}

theorem Members.nil : Members codes [] 0 := fun _ i _ => (bit_zero i).symm

theorem Members.append {S T : List String} {m n : Nat} (hS : Members codes S m) (hT : Members codes T n) :
    Members codes (S ++ T) (Nat.lor m n) := fun s i h => by
  rw [bit_lor, ← hS s i h, ← hT s i h, List.contains_append]

theorem Members.cons (hc : codes.Nodup) {S : List String} {m : Nat} {s : String} {i : Nat} (hS : Members codes S m)
    (h : Named codes s i) : Members codes (s :: S) (add m i) := fun t j ht => by
  rw [bit_add, ← hS t j ht, List.contains_cons, ht.inj hc h, Bool.or_comm]
  congr 1
  rw [Bool.eq_iff_iff, Nat.beq_eq, Nat.beq_eq]; exact eq_comm

theorem Members.mask (hc : codes.Nodup) : ∀ {ss : List String} {is : List Nat}, NamedAll codes ss is →
    Members codes ss (mask is)
  | [], [], _ => .nil
  | _ :: _, _ :: _, h => (Members.mask hc h.2).cons hc h.1

theorem NamedAll.any {p : String → Bool} {q : Nat → Bool} (h : ∀ s i, Named codes s i → p s = q i) :
    ∀ {ss : List String} {is : List Nat}, NamedAll codes ss is → ss.any p = is.any q
  | [], [], _ => rfl
  | s :: _, i :: _, hs => by rw [List.any_cons, List.any_cons, h s i hs.1, NamedAll.any h hs.2]

theorem NamedAll.filter {p : String → Bool} {q : Nat → Bool} (h : ∀ s i, Named codes s i → p s = q i) :
    ∀ {ss : List String} {is : List Nat}, NamedAll codes ss is → NamedAll codes (ss.filter p) (is.filter q)
  | [], [], _ => trivial
  | s :: _, i :: _, hs => by
    rw [List.filter_cons, List.filter_cons, h s i hs.1]
    cases q i
    · exact NamedAll.filter h hs.2
    · exact ⟨hs.1, NamedAll.filter h hs.2⟩
end

/-! ## One function -/

/-- What the policies read of a function, with names as their places. -/
structure Fn where
  name : Nat
  memory : Bool
  sync : Bool
  shared : Bool
  openCall : Bool
  callees : List Nat
  tasks : List Nat
  edges : List Nat

/-- `g` is the function `f` of a program with the address-taken functions `refs`. -/
structure Row (codes : List Nat) (refs : List (String × String)) (f : Func) (g : Fn) : Prop where
  name : Named codes f.name g.name
  memory : f.usesMemoryLocally = g.memory
  sync : f.syncLocally = g.sync
  shared : f.sharedLocally = g.shared
  openCall : f.hasOpenCall = g.openCall
  callees : NamedAll codes (f.callees ⟨nub [] refs⟩).toList g.callees
  tasks : NamedAll codes f.tasks.toList g.tasks
  edges : NamedAll codes (Eval.edges f ⟨nub [] refs⟩).toList g.edges

def same : Bool → Bool → Bool
  | true, true | false, false => true
  | _, _ => false

theorem same_iff {a b : Bool} (h : same a b = true) : a = b := by cases a <;> cases b <;> first | rfl | cases h

/-- `Row`, evaluated. -/
def row (codes : List Nat) {refs : List (String × String)} (table : Targets refs) (f : Func) (g : Fn) : Bool :=
  named codes f.name g.name && same (memory f).1 g.memory && same (sync f).1 g.sync && same (shared f).1 g.shared &&
    same (openCall f).1 g.openCall && namedAll codes (callees f table).1.toList g.callees &&
    namedAll codes (tasks f).1.toList g.tasks && namedAll codes (edgesK f table).1.toList g.edges

/-- **The row of a function**, from one evaluation in the kernel. -/
theorem row_of {codes : List Nat} {refs : List (String × String)} (table : Targets refs) {f : Func} {g : Fn}
    (h : row codes table f g = true) : Row codes refs f g := by
  simp only [row, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩, h₆⟩, h₇⟩, h₈⟩ := h
  exact ⟨named_iff h₁, (memory_eq f).trans (same_iff h₂), (sync_eq f).trans (same_iff h₃),
    (shared_eq f).trans (same_iff h₄), (openCall_eq f).trans (same_iff h₅),
    callees_eq f table ▸ namedAll_iff h₆, tasks_eq f ▸ namedAll_iff h₇, (edgesK f table).2 ▸ namedAll_iff h₈⟩

/-- The rows of functions. -/
def Rows (codes : List Nat) (refs : List (String × String)) : List Func → List Fn → Prop
  | [], [] => True
  | f :: fs, g :: gs => Row codes refs f g ∧ Rows codes refs fs gs
  | _, _ => False

/-! ## The classifications -/

/-- The functions with `q`. -/
def select (q : Fn → Bool) : List Fn → Nat
  | [] => 0
  | g :: gs => match q g with
    | true => add (select q gs) g.name
    | false => select q gs

section
variable {codes : List Nat} {refs : List (String × String)}

theorem Rows.select (hc : codes.Nodup) {p : Func → Bool} {q : Fn → Bool} (hpq : ∀ f g, Row codes refs f g → p f = q g) :
    ∀ {fs : List Func} {gs : List Fn}, Rows codes refs fs gs →
      Members codes (fs.filterMap fun f => if p f = true then some f.name else none) (select q gs) ∧
      ((fs.filterMap fun f => if p f = true then some f.name else none) = [] ↔ Eval.select q gs = 0)
  | [], [], _ => ⟨.nil, by simp [Eval.select]⟩
  | f :: fs, g :: gs, h => by
    obtain ⟨hm, he⟩ := Rows.select hc hpq h.2
    rw [List.filterMap_cons, Eval.select, hpq f g h.1]
    cases q g
    · exact ⟨hm, he⟩
    · exact ⟨hm.cons hc h.1.name, by simp [add_ne_zero]⟩

/-- `m` with `next m` until that adds nothing, at most `n` times. -/
def grow (next : Nat → Nat) : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m => forceNat m fun m => forceNat (next m) fun new =>
    match Nat.beq new 0 with
    | true => m
    | false => grow next n (Nat.lor m new)

/-- `mem` with `next mem` until that adds nothing, at most `n` times. -/
def closure (next : List String → List String) : Nat → List String → List String
  | 0, mem => mem
  | n + 1, mem => match next mem with
    | [] => mem
    | name :: names => closure next n (mem ++ name :: names)

theorem closure_loop (next : List String → List String) (next' : Array String → Array String)
    (h : ∀ mem, next' mem = ⟨next mem.toList⟩) : ∀ (l : List Nat) (mem : Array String),
    let out : Option (Array String) × Array String := Id.run <| forIn l (none, mem) fun _ s =>
      if (next' s.2).isEmpty = true then pure (.done (some s.2, s.2)) else pure (.yield (none, s.2 ++ next' s.2))
    out.1.getD out.2 = ⟨closure next l.length mem.toList⟩
  | [], mem => rfl
  | _ :: l, mem => by
    rw [List.length_cons, closure]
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

theorem Members.grow {next : List String → List String} {next' : Nat → Nat}
    (h : ∀ S m, Members codes S m → Members codes (next S) (next' m) ∧ (next S = [] ↔ next' m = 0)) :
    ∀ (n : Nat) {S : List String} {m : Nat}, Members codes S m →
      Members codes (closure next n S) (grow next' n m)
  | 0, _, _, hS => hS
  | n + 1, S, m, hS => by
    obtain ⟨hm, he⟩ := h S m hS
    rw [closure, Eval.grow, forceNat_eq, forceNat_eq]
    cases hn : next S with
    | nil => rw [he.mp hn]; exact hS
    | cons s ss =>
      have : Nat.beq (next' m) 0 = false :=
        Bool.eq_false_iff.mpr fun h0 => by rw [he.mpr (Nat.eq_of_beq_eq_true h0)] at hn; cases hn
      simp only [this]
      exact Members.grow h n (hS.append (hn ▸ hm))

/-- One round of `memoryFunctions`. -/
def memoryRound (gs : List Fn) (mem : Nat) : Nat :=
  select (fun g => !bit mem g.name && g.callees.any fun i => bit mem i) gs

theorem Rows.memory (hc : codes.Nodup) {funcs : Array Func} {gs : List Fn} (hr : refs = Eval.refs funcs)
    (h : Rows codes refs funcs.toList gs) {ext : Array String} {es : List Nat} (he : NamedAll codes ext.toList es) :
    Members codes (memoryFunctions funcs ext).toList
      (Eval.grow (memoryRound gs) gs.length (Nat.lor (mask es) (Eval.select (·.memory) gs))) := by
  have hl : funcs.size = gs.length := by
    rw [← Array.length_toList]
    generalize funcs.toList = fs at h
    induction fs generalizing gs with
    | nil => cases gs with | nil => rfl | cons => exact h.elim
    | cons f fs ih => cases gs with | nil => exact h.elim | cons g gs => exact congrArg (· + 1) (ih h.2)
  let next (mem : List String) : List String := funcs.toList.filterMap fun f =>
    if (!mem.contains f.name && (f.callees ⟨nub [] refs⟩).toList.any fun x => mem.contains x) = true then some f.name else none
  have loop := closure_loop next
    (fun mem => funcs.filterMap fun f =>
      if (!mem.contains f.name && (f.callees (fnRefs funcs)).any mem.contains) = true then some f.name else none)
    (fun mem => by simp only [next, filterMap_eq, contains_eq, any_eq, refs_eq, hr])
    (List.range' 0 funcs.size) (ext ++ funcs.filterMap fun f => if f.usesMemoryLocally = true then some f.name else none)
  rw [List.length_range', Array.toList_append, Array.toList_filterMap] at loop
  have : (memoryFunctions funcs ext).toList = closure next funcs.size (ext.toList ++
      funcs.toList.filterMap fun f => if f.usesMemoryLocally = true then some f.name else none) := by
    refine congrArg Array.toList (Eq.trans ?_ loop)
    simp only [memoryFunctions, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
      Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
    exact early_exit _
  rw [this, hl]
  refine Members.grow (fun S m hS => Rows.select hc (fun f g hf => ?_) h) _
    ((Members.mask hc he).append (Rows.select hc (fun f g hf => hf.memory) h).1)
  rw [hS _ _ hf.name, NamedAll.any (fun s i hs => hS s i hs) hf.callees]

/-- The functions that a call from `conc` or `reached` can run (`Func.runs`). -/
def running (taken conc reached : Nat) : List Fn → Nat
  | [] => 0
  | g :: gs => match bit conc g.name || bit reached g.name with
    | true => Nat.lor (match g.openCall with
        | true => Nat.lor (mask g.callees) taken
        | false => mask g.callees) (running taken conc reached gs)
    | false => running taken conc reached gs

/-- `concClosure`, evaluated. -/
def concurrent (gs : List Fn) (models taken : Nat) : Nat → Nat → Nat → Nat
  | 0, conc, _ => conc
  | n + 1, conc, reached =>
    forceNat (running taken conc reached gs) fun run =>
    forceNat (select (fun g => !bit reached g.name && bit run g.name) gs) fun nextReached =>
    forceNat (select (fun g => !bit conc g.name && ((g.callees.any fun i => bit conc i) ||
      ((bit reached g.name || bit nextReached g.name) && (g.shared || g.callees.any fun i => bit models i)))) gs) fun nextConc =>
    match Nat.beq nextReached 0 && Nat.beq nextConc 0 with
    | true => conc
    | false => forceNat (Nat.lor conc nextConc) fun conc => forceNat (Nat.lor reached nextReached) fun reached =>
      concurrent gs models taken n conc reached

theorem Rows.running (hc : codes.Nodup) {T C R : List String} {t c r : Nat} (hT : Members codes T t)
    (hC : Members codes C c) (hR : Members codes R r) :
    ∀ {fs : List Func} {gs : List Fn}, Rows codes refs fs gs →
      Members codes (fs.flatMap fun f => if (C.contains f.name || R.contains f.name) = true then
        (f.callees ⟨nub [] refs⟩).toList ++ (if f.hasOpenCall = true then T else []) else []) (running t c r gs)
  | [], [], _ => .nil
  | f :: fs, g :: gs, h => by
    have ih := Rows.running hc hT hC hR h.2
    have hf := h.1
    rw [List.flatMap_cons, Eval.running, hC _ _ hf.name, hR _ _ hf.name, hf.openCall]
    cases bit c g.name || bit r g.name
    · exact ih
    · refine Members.append ?_ ih
      cases g.openCall
      · rw [ite_false_eq, List.append_nil]; exact Members.mask hc hf.callees
      · exact (Members.mask hc hf.callees).append hT
where
  ite_false_eq {α : Type} {a b : α} : (if false = true then a else b) = b := rfl

theorem Rows.concurrent (hc : codes.Nodup) {funcs : Array Func} {gs : List Fn} (h : Rows codes refs funcs.toList gs)
    {models : Array String} {ms t : Nat} (hm : Members codes models.toList ms)
    (ht : Members codes ((nub [] refs).map (·.2)) t) :
    ∀ (n : Nat) {conc reached : Array String} {c r : Nat}, Members codes conc.toList c → Members codes reached.toList r →
      Members codes (concClosure funcs models ⟨nub [] refs⟩ n conc reached).toList (Eval.concurrent gs ms t n c r)
  | 0, _, _, _, _, hC, _ => hC
  | n + 1, conc, reached, c, r, hC, hR => by
    simp only [concClosure, Eval.concurrent, forceNat_eq]
    have run := Rows.running hc ht hC hR h
    have hrun : (funcs.flatMap fun f => if (conc.contains f.name || reached.contains f.name) = true then
        f.runs ⟨nub [] refs⟩ else #[]).toList =
        funcs.toList.flatMap fun f => if (conc.toList.contains f.name || reached.toList.contains f.name) = true then
          (f.callees ⟨nub [] refs⟩).toList ++ (if f.hasOpenCall = true then (nub [] refs).map (·.2) else []) else [] := by
      simp only [Func.runs, flatMap_eq, contains_eq, append_eq, map_eq, apply_ite Array.toList]
    rw [← hrun] at run
    generalize (funcs.flatMap fun f => if (conc.contains f.name || reached.contains f.name) = true then
        f.runs ⟨nub [] refs⟩ else #[]) = ran at run ⊢
    generalize Eval.running t c r gs = u at run ⊢
    have h₁ := Rows.select hc (p := fun f => !reached.toList.contains f.name && ran.toList.contains f.name)
      (q := fun g => !bit r g.name && bit u g.name) (fun f g hf => by rw [hR _ _ hf.name, run _ _ hf.name]) h
    have e₁ : (funcs.filterMap fun f => if (!reached.contains f.name && ran.contains f.name) = true then some f.name else none) =
        ⟨funcs.toList.filterMap fun f => if (!reached.toList.contains f.name && ran.toList.contains f.name) = true
          then some f.name else none⟩ := by simp only [filterMap_eq, contains_eq]
    rw [e₁]
    generalize (funcs.toList.filterMap fun f => if (!reached.toList.contains f.name && ran.toList.contains f.name) = true
      then some f.name else none) = nextR at h₁ ⊢
    generalize Eval.select (fun g => !bit r g.name && bit u g.name) gs = nr at h₁ ⊢
    have h₂ := Rows.select hc
      (p := fun f => !conc.toList.contains f.name && (((f.callees ⟨nub [] refs⟩).toList.any fun x => conc.toList.contains x) ||
        ((reached.toList.contains f.name || nextR.contains f.name) &&
          (f.sharedLocally || (f.callees ⟨nub [] refs⟩).toList.any fun x => models.toList.contains x))))
      (q := fun g => !bit c g.name && ((g.callees.any fun i => bit c i) ||
        ((bit r g.name || bit nr g.name) && (g.shared || g.callees.any fun i => bit ms i))))
      (fun f g hf => by
        rw [hC _ _ hf.name, hR _ _ hf.name, h₁.1 _ _ hf.name, hf.shared,
          NamedAll.any (fun s i hs => hC s i hs) hf.callees, NamedAll.any (fun s i hs => hm s i hs) hf.callees]) h
    have e₂ : (funcs.filterMap fun f => if (!conc.contains f.name && ((f.callees ⟨nub [] refs⟩).any conc.contains ||
          ((reached.contains f.name || (⟨nextR⟩ : Array String).contains f.name) &&
            (f.sharedLocally || (f.callees ⟨nub [] refs⟩).any models.contains)))) = true then some f.name else none) =
        ⟨funcs.toList.filterMap fun f => if (!conc.toList.contains f.name && (((f.callees ⟨nub [] refs⟩).toList.any fun x => conc.toList.contains x) ||
          ((reached.toList.contains f.name || nextR.contains f.name) &&
            (f.sharedLocally || (f.callees ⟨nub [] refs⟩).toList.any fun x => models.toList.contains x)))) = true
          then some f.name else none⟩ := by simp only [filterMap_eq, contains_eq, any_eq]
    rw [e₂]
    generalize (funcs.toList.filterMap fun f => if (!conc.toList.contains f.name && (((f.callees ⟨nub [] refs⟩).toList.any fun x => conc.toList.contains x) ||
        ((reached.toList.contains f.name || nextR.contains f.name) &&
          (f.sharedLocally || (f.callees ⟨nub [] refs⟩).toList.any fun x => models.toList.contains x)))) = true
        then some f.name else none) = nextC at h₂ ⊢
    generalize Eval.select (fun g => !bit c g.name && ((g.callees.any fun i => bit c i) ||
      ((bit r g.name || bit nr g.name) && (g.shared || g.callees.any fun i => bit ms i)))) gs = nc at h₂ ⊢
    have ends : (nextR.isEmpty && nextC.isEmpty) = (Nat.beq nr 0 && Nat.beq nc 0) := by
      rw [Bool.eq_iff_iff, Bool.and_eq_true, Bool.and_eq_true, List.isEmpty_iff, List.isEmpty_iff, Nat.beq_eq, Nat.beq_eq,
        h₁.2, h₂.2]
    simp only [List.isEmpty_toArray, ends]
    cases Nat.beq nr 0 && Nat.beq nc 0
    · exact Rows.concurrent hc h hm ht n (by rw [Array.toList_append]; exact hC.append h₂.1)
        (by rw [Array.toList_append]; exact hR.append h₁.1)
    · exact hC

/-- No function is concurrent without one that has a sync op or starts a task. -/
theorem concClosure_nil (funcs : Array Func) (models : Array String) (refs : Array (String × String)) :
    ∀ n, concClosure funcs models refs n #[] #[] = #[]
  | 0 => rfl
  | n + 1 => by simp [concClosure]

def started : List Fn → Nat
  | [] => 0
  | g :: gs => Nat.lor (mask g.tasks) (started gs)

theorem Rows.started (hc : codes.Nodup) : ∀ {fs : List Func} {gs : List Fn}, Rows codes refs fs gs →
    Members codes (fs.flatMap fun f => f.tasks.toList) (started gs)
  | [], [], _ => .nil
  | _ :: _, _ :: _, h => by
    rw [List.flatMap_cons, Eval.started]
    exact (Members.mask hc h.1.tasks).append (Rows.started hc h.2)

theorem Rows.conc (hc : codes.Nodup) {funcs : Array Func} {gs : List Fn} (hr : refs = Eval.refs funcs)
    (h : Rows codes refs funcs.toList gs) {models : Array String} {ms t : Nat} (hm : Members codes models.toList ms)
    (ht : Members codes ((nub [] refs).map (·.2)) t) :
    Members codes (concFunctions funcs models).toList
      (Eval.concurrent gs ms t (2 * funcs.size) (Eval.select (·.sync) gs) (Eval.started gs)) := by
  have hs := (Rows.select hc (p := fun f => f.syncLocally) (q := (·.sync)) (fun f g hf => hf.sync) h).1
  have hst := Rows.started hc h
  have : concFunctions funcs models = concClosure funcs models ⟨nub [] refs⟩ (2 * funcs.size)
      ⟨funcs.toList.filterMap fun f => if f.syncLocally = true then some f.name else none⟩
      ⟨funcs.toList.flatMap fun f => f.tasks.toList⟩ := by
    rw [concFunctions, refs_eq, ← hr]
    simp only [filterMap_eq, flatMap_eq]
    split
    · next he =>
      simp only [List.isEmpty_toArray, Bool.and_eq_true, List.isEmpty_iff] at he
      rw [he.1, he.2, concClosure_nil]
    · rfl
  rw [this]
  exact Rows.concurrent hc h hm ht _ hs hst
end

/-! ## The recursive functions -/

/-- An array for the kernel: the first item is in the root, the others are on the two sides in turn. -/
inductive Tree (α : Type) where
  | leaf
  | node (l : Tree α) (x : α) (r : Tree α)

namespace Tree
variable {α : Type}

def get : Tree α → Nat → Option α
  | leaf, _ => none
  | node l x r, i => match i with
    | 0 => some x
    | i + 1 => match Nat.beq (Nat.mod i 2) 0 with
      | true => l.get (Nat.div i 2)
      | false => r.get (Nat.div i 2)

/-- No change outside the tree. -/
def set : Tree α → Nat → α → Tree α
  | leaf, _, _ => leaf
  | node l y r, i, x => match i with
    | 0 => node l x r
    | i + 1 => match Nat.beq (Nat.mod i 2) 0 with
      | true => node (l.set (Nat.div i 2) x) y r
      | false => node l y (r.set (Nat.div i 2) x)

/-- `n` items `x`, for `fuel` from `n`. -/
def fill (x : α) : Nat → Nat → Tree α
  | 0, _ => leaf
  | fuel + 1, n => match n with
    | 0 => leaf
    | n + 1 => node (fill x fuel (Nat.div (n + 1) 2)) x (fill x fuel (Nat.div n 2))

theorem get_set : ∀ (t : Tree α) (i : Nat) (x : α) (j : Nat),
    (t.set i x).get j = if i = j then (t.get j).map fun _ => x else t.get j
  | leaf, i, x, j => by simp [set, get]
  | node l y r, 0, x, j => by cases j <;> simp [set, get]
  | node l y r, i + 1, x, j => by
    have hi (a b : Nat) (ha : Nat.beq (Nat.mod a 2) 0 = Nat.beq (Nat.mod b 2) 0) : Nat.div a 2 = Nat.div b 2 ↔ a = b := by
      have h := Nat.div_add_mod a 2
      have h' := Nat.div_add_mod b 2
      have : a % 2 = 0 ↔ b % 2 = 0 := by
        rw [← Nat.beq_eq, ← Nat.beq_eq]; exact ⟨fun h => ha ▸ h, fun h => ha ▸ h⟩
      show a / 2 = b / 2 ↔ a = b
      omega
    rw [set]
    cases h : Nat.beq (Nat.mod i 2) 0 <;> cases j with
    | zero => simp [get]
    | succ j =>
      simp only [get, Nat.add_right_cancel_iff]
      cases h' : Nat.beq (Nat.mod j 2) 0 <;> simp only [get_set, hi, h, h'] <;>
        (have : i ≠ j := fun e => by rw [e, h'] at h; cases h
         simp [this])

theorem get_fill (x : α) : ∀ (fuel n : Nat), n ≤ fuel → ∀ i, (fill x fuel n).get i = if i < n then some x else none
  | 0, n, h, i => by simp [fill, get, Nat.le_zero.mp h]
  | fuel + 1, 0, _, i => by simp [fill, get]
  | fuel + 1, n + 1, h, 0 => by simp [fill, get]
  | fuel + 1, n + 1, h, i + 1 => by
    have h₁ := get_fill x fuel ((n + 1) / 2) (by omega) (i / 2)
    have h₂ := get_fill x fuel (n / 2) (by omega) (i / 2)
    simp only [fill, get]
    cases hb : Nat.beq (Nat.mod i 2) 0
    · have : i % 2 ≠ 0 := fun h => by rw [← Nat.beq_eq] at h; exact Bool.false_ne_true (hb.symm.trans h)
      refine h₂.trans ?_
      congr 1; apply propext; omega
    · have : i % 2 = 0 := Nat.eq_of_beq_eq_true hb
      refine h₁.trans ?_
      congr 1; apply propext; omega

/-- The item `i`, of a tree of numbers. -/
def at_ (t : Tree Nat) (i : Nat) : Nat := match t.get i with | some x => x | none => 0

end Tree

/-- `t` has the items of `a`. -/
def Holds {α : Type} (t : Tree α) (a : Array α) : Prop := ∀ i, t.get i = a[i]?

theorem Holds.set {α : Type} {t : Tree α} {a : Array α} (h : Holds t a) (i : Nat) (x : α) : Holds (t.set i x) (a.set! i x) :=
  fun j => by
    rw [Tree.get_set, h j, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
    by_cases hij : i = j
    · subst hij
      by_cases hs : i < a.size <;> simp [hs]
    · simp [hij]

theorem Holds.fill {α : Type} (x : α) (n : Nat) : Holds (.fill x n n) (.replicate n x) := fun i => by
  rw [Tree.get_fill x n n (Nat.le_refl n), Array.getElem?_replicate]

theorem Holds.at_ {t : Tree Nat} {a : Array Nat} (h : Holds t a) (i : Nat) : t.at_ i = a[i]! := by
  rw [Tree.at_, h i, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?]; cases a[i]? <;> rfl

def flag (t : Tree Bool) (i : Nat) : Bool := match t.get i with | some x => x | none => false

theorem Holds.flag {t : Tree Bool} {a : Array Bool} (h : Holds t a) (i : Nat) : Eval.flag t i = a[i]! := by
  rw [Eval.flag, h i, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?]; cases a[i]? <;> rfl

/-- `Graph.SccState` for the kernel: `stack`, `post` and `flags` have the newest item first; `count` flags. -/
structure Walk where
  index : Tree Nat
  low : Tree Nat
  onStack : Tree Bool
  stack : List Nat
  comp : Tree Nat
  post : List Nat
  flags : List Bool
  count : Nat
  counter : Nat

structure Walk.Is (w : Walk) (s : Graph.SccState) : Prop where
  index : Holds w.index s.index
  low : Holds w.low s.low
  onStack : Holds w.onStack s.onStack
  stack : s.stack = w.stack.reverse.toArray
  comp : Holds w.comp s.comp
  post : s.post = w.post.reverse.toArray
  flags : s.flags = w.flags.reverse.toArray
  count : w.count = s.flags.size
  counter : w.counter = s.counter

/-- `Graph.sccPop` for the kernel: the stack, `onStack` and `comp` after it, and one more than `many` if it takes one item,
at least two more if it takes others. -/
def pop (root id : Nat) : List Nat → Tree Bool → Tree Nat → Nat → List Nat × Tree Bool × Tree Nat × Nat
  | [], on, comp, k => ([], on, comp, k)
  | w :: st, on, comp, k => match Nat.beq w root with
    | true => (st, on.set w false, comp.set w id, k + 1)
    | false => pop root id st (on.set w false) (comp.set w id) (k + 1)

theorem pop_is (root id : Nat) : ∀ (st : List Nat) (fuel k : Nat) (s : Graph.SccState) (w : Walk), w.Is s → w.stack = st →
    st.length ≤ fuel →
    let r := pop root id st w.onStack w.comp k
    { w with stack := r.1, onStack := r.2.1, comp := r.2.2.1 }.Is (Graph.sccPop root id fuel s) ∧
      r.2.2.2 + r.1.length = k + st.length
  | [], 0, k, s, w, h, hs, _ => by
    simp only [pop, Graph.sccPop]
    exact ⟨hs ▸ h, trivial⟩
  | [], fuel + 1, k, s, w, h, hs, _ => by
    have : s.stack.back? = none := by rw [h.stack, hs]; rfl
    simp only [pop, Graph.sccPop, this]
    exact ⟨hs ▸ h, trivial⟩
  | v :: st, fuel + 1, k, s, w, h, hs, hf => by
    have hb : s.stack.back? = some v := by rw [h.stack, hs]; simp
    have hp : s.stack.pop = st.reverse.toArray := by rw [h.stack, hs]; simp
    have hv : (v == root) = Nat.beq v root := beq_eq v root
    simp only [pop, Graph.sccPop, hb, hv]
    have h' : ({ w with stack := st, onStack := w.onStack.set v false, comp := w.comp.set v id } : Walk).Is
        { s with stack := s.stack.pop, onStack := s.onStack.set! v false, comp := s.comp.set! v id } :=
      { h with stack := hp, onStack := h.onStack.set v false, comp := h.comp.set v id }
    cases Nat.beq v root
    · have := pop_is root id st fuel (k + 1) _ _ h' rfl (Nat.le_of_succ_le_succ hf)
      refine ⟨this.1, ?_⟩
      rw [List.length_cons]
      exact this.2.trans (by omega)
    · refine ⟨h', ?_⟩
      show k + 1 + st.length = k + (st.length + 1)
      omega

/-- The smaller number. -/
def least (a b : Nat) : Nat := match Nat.ble a b with | true => a | false => b

theorem least_eq (a b : Nat) : least a b = min a b := by
  rw [least, Nat.min_def]
  cases h : Nat.ble a b
  · rw [ite_eq_right (fun hab => by rw [Nat.ble_eq_true_of_le hab] at h; cases h)]
  · rw [ite_eq_left (Nat.le_of_ble_eq_true h)]

/-- One successor `w` of `v` (`Graph.sccVisit`); `next`: the walk from an unvisited one. -/
def step (next : Nat → Walk → Walk) (v : Nat) (s : Walk) (w : Nat) : Walk :=
  match Nat.beq (s.index.at_ w) 0 with
  | true => match next w s with
    | s => forceNat (least (s.low.at_ v) (s.low.at_ w)) fun low => { s with low := s.low.set v low }
  | false => match flag s.onStack w with
    | true => forceNat (least (s.low.at_ v) (s.index.at_ w)) fun low => { s with low := s.low.set v low }
    | false => s

/-- The end of the walk from `v`. -/
def leave (succ : List Nat) (v : Nat) (s : Walk) : Walk :=
  match Nat.beq (s.low.at_ v) (s.index.at_ v) with
  | true => match pop v s.count s.stack s.onStack s.comp 0 with
    | (stack, onStack, comp, k) => { s with
        stack, onStack, comp, post := v :: s.post, flags := (Nat.blt 1 k || succ.any (Nat.beq v)) :: s.flags
        count := s.count + 1 }
  | false => { s with post := v :: s.post }

/-- `Graph.sccVisit` for the kernel. -/
def visit (succ : List (List Nat)) : Nat → Nat → Walk → Walk
  | 0, _, s => s
  | fuel + 1, v, s => forceNat (s.counter + 1) fun c => match succ[v]?.getD [] with
    | next => leave next v (next.foldl (step (visit succ fuel) v)
        { s with index := s.index.set v c, low := s.low.set v c, counter := c, onStack := s.onStack.set v true, stack := v :: s.stack })

theorem step_is {next : Nat → Walk → Walk} {next' : Nat → Graph.SccState → Graph.SccState}
    (hn : ∀ v w s, w.Is s → (next v w).Is (next' v s)) (v : Nat) {w : Walk} {s : Graph.SccState} (h : w.Is s) (u : Nat) :
    (step next v w u).Is (if s.index[u]! == 0 then
        let s := next' u s
        let low := min s.low[v]! s.low[u]!
        { s with low := s.low.set! v low }
      else if s.onStack[u]! then
        let low := min s.low[v]! s.index[u]!
        { s with low := s.low.set! v low }
      else s) := by
  rw [step, h.index.at_, beq_eq]
  cases Nat.beq s.index[u]! 0
  · rw [h.onStack.flag]
    cases s.onStack[u]!
    · exact h
    · simp only [forceNat_eq, least_eq, h.low.at_]
      exact { h with low := h.low.set v _ }
  · have h' := hn u w s h
    simp only [forceNat_eq, least_eq, h'.low.at_]
    exact { h' with low := h'.low.set v _ }

theorem foldl_is {next : Walk → Nat → Walk} {next' : Graph.SccState → Nat → Graph.SccState}
    (hn : ∀ v w s, w.Is s → (next w v).Is (next' s v)) : ∀ (l : List Nat) {w : Walk} {s : Graph.SccState}, w.Is s →
      (l.foldl next w).Is (l.foldl next' s)
  | [], _, _, h => h
  | v :: l, _, _, h => foldl_is hn l (hn v _ _ h)

theorem leave_is (next : List Nat) (v : Nat) {w : Walk} {s : Graph.SccState} (h : w.Is s) :
    (leave next v w).Is (
      let s := { s with post := s.post.push v }
      if s.low[v]! == s.index[v]! then
        let depth := s.stack.size
        let s := Graph.sccPop v s.flags.size depth s
        { s with flags := s.flags.push (depth - s.stack.size > 1 || next.toArray.contains v) }
      else s) := by
  have hp : s.post.push v = (v :: w.post).reverse.toArray := by rw [h.post]; simp
  have h₁ : ({ w with post := v :: w.post } : Walk).Is { s with post := s.post.push v } := { h with post := hp }
  simp only [leave, h.low.at_, h.index.at_, beq_eq]
  cases Nat.beq s.low[v]! s.index[v]!
  · exact h₁
  · have hd : w.stack.length = s.stack.size := by rw [h.stack]; simp
    obtain ⟨h₂, hk⟩ := pop_is v w.count w.stack s.stack.size 0 _ _ h₁ rfl (Nat.le_of_eq hd)
    simp only [h.count, ite_true] at h₂ hk ⊢
    generalize pop v s.flags.size w.stack w.onStack w.comp 0 = r at h₂ hk ⊢
    obtain ⟨stack, onStack, comp, k⟩ := r
    have hf : (Graph.sccPop v s.flags.size s.stack.size { s with post := s.post.push v }).flags.size = s.flags.size := by
      rw [h₂.flags]; simp [h.flags]
    have hs : (Graph.sccPop v s.flags.size s.stack.size { s with post := s.post.push v }).stack.size = stack.length := by
      rw [h₂.stack]; simp
    have hb : (decide (s.stack.size - stack.length > 1) || next.toArray.contains v) =
        (Nat.blt 1 k || next.any (Nat.beq v)) := by
      rw [contains_eq, nats_contains]
      congr 1
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.blt_eq]
      simp only at hk
      omega
    exact { h₂ with
      flags := by rw [hs, hb, h₂.flags]; simp
      count := by rw [Array.size_push, hf] }

theorem visit_is (succ : List (List Nat)) : ∀ (fuel v : Nat) (w : Walk) (s : Graph.SccState), w.Is s →
    (visit succ fuel v w).Is (Graph.sccVisit (succ.map List.toArray).toArray fuel v s)
  | 0, _, _, _, h => h
  | fuel + 1, v, w, s, h => by
    have hs : (succ.map List.toArray).toArray[v]! = (succ[v]?.getD []).toArray := by
      rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map]
      cases succ[v]? <;> rfl
    rw [visit, forceNat_eq, Graph.sccVisit, hs]
    generalize succ[v]?.getD [] = next
    simp only [← Array.foldl_toList]
    refine leave_is next v (foldl_is (fun u w s h => step_is (visit_is succ fuel) v h u) next ?_)
    exact {
      index := h.counter ▸ h.index.set v _
      low := h.counter ▸ h.low.set v _
      onStack := h.onStack.set v true
      stack := by simp [h.stack]
      comp := h.comp, post := h.post, flags := h.flags, count := h.count
      counter := congrArg (· + 1) h.counter }

def fresh (size : Nat) : Walk where
  index := .fill 0 size size
  low := .fill 0 size size
  onStack := .fill false size size
  stack := []
  comp := .fill 0 size size
  post := []
  flags := []
  count := 0
  counter := 0

/-- The walk from each node, as `Graph.sccCore` has it; `starts`: its nodes that are the first with their key. -/
def walk (succ : List (List Nat)) (size : Nat) (starts : List (Bool × Nat)) : Walk :=
  starts.foldl (fun s (first, i) => match Nat.beq (s.index.at_ i) 0 && first with
      | true => visit succ (size + 1) i s
      | false => s)
    (fresh size)

/-- The first function of each name, in functions with the names `ids`, the first of which is the `k`-th. -/
def places (size : Nat) : List Nat → Nat → Tree (Option Nat)
  | [], _ => .fill none size size
  | i :: is, k => (places size is (k + 1)).set i (some k)

theorem get_places {size j : Nat} (hj : j < size) : ∀ (ids : List Nat) (k : Nat),
    (places size ids k).get j = some ((ids.findIdx? (Nat.beq · j)).map (· + k))
  | [], k => by rw [places, Tree.get_fill _ _ _ (Nat.le_refl _), ite_eq_left hj]; rfl
  | i :: is, k => by
    rw [places, Tree.get_set, get_places hj is, List.findIdx?_cons]
    by_cases hij : i = j
    · rw [ite_eq_left hij, hij, Nat.beq_refl]; simp
    · have : Nat.beq i j = false := Bool.eq_false_iff.mpr fun h => hij (Nat.eq_of_beq_eq_true h)
      rw [ite_eq_right hij, this]
      cases is.findIdx? (Nat.beq · j) <;> simp [Nat.add_comm, Nat.add_left_comm]

/-- The place of the function with the name `j`. -/
def place (t : Tree (Option Nat)) (j : Nat) : Option Nat := match t.get j with | some p => p | none => none

/-- The items of `is` that are not in `seen`, each once. -/
def nubIds : Nat → List Nat → List Nat
  | _, [] => []
  | seen, i :: is => match bit seen i with
    | true => nubIds seen is
    | false => forceNat (add seen i) fun seen => i :: nubIds seen is

/-- The successors of `g` in the call graph: the places of the functions that it calls. `all`: the names of functions. -/
def successors (all : Nat) (places : Tree (Option Nat)) (g : Fn) : List Nat :=
  (nubIds 0 (g.edges.filter fun i => bit all i)).filterMap (place places)

/-- Each function's place from `k`, with whether it is the first with its name. -/
def starts (places : Tree (Option Nat)) : List Fn → Nat → List (Bool × Nat)
  | [], _ => []
  | g :: gs, k => (match place places g.name with | some p => Nat.beq p k | none => false, k) :: starts places gs (k + 1)

/-- The names of the functions at `post` whose component has its flag. -/
def cyclic (gs : List Fn) (flags : List Bool) (comp : Tree Nat) : List Nat → Nat
  | [] => 0
  | v :: post => match flags[comp.at_ v]?.getD false, gs[v]? with
    | true, some g => add (cyclic gs flags comp post) g.name
    | _, _ => cyclic gs flags comp post

/-- The recursive functions. `size` names have a place. -/
def recursive (size : Nat) (gs : List Fn) : Nat :=
  forceNat (mask (gs.map (·.name))) fun all => match places size (gs.map (·.name)) 0 with
    | places => match walk (gs.map (successors all places)) gs.length (starts places gs 0) with
      | w => cyclic gs w.flags.reverse w.comp w.post

section
variable {codes : List Nat} {refs : List (String × String)}

theorem NamedAll.nub (hc : codes.Nodup) : ∀ {ss : List String} {is : List Nat} {acc : List String} {as : List Nat} {m : Nat},
    NamedAll codes ss is → Members codes acc m → NamedAll codes acc as → NamedAll codes (nub acc ss) (as ++ nubIds m is)
  | [], [], _, as, _, _, _, ha => by rw [nubIds, List.append_nil]; exact ha
  | s :: ss, i :: is, acc, as, m, h, hm, ha => by
    rw [Eval.nub, nubIds, hm s i h.1]
    cases bit m i
    · rw [forceNat_eq]
      have := NamedAll.nub hc h.2 (acc := acc ++ [s]) (as := as ++ [i]) (m := add m i) (fun t j ht => by
        rw [bit_add, ← hm t j ht, List.contains_append, List.contains_cons, ht.inj hc h.1, List.contains_nil, Bool.or_false]
        congr 1
        rw [Bool.eq_iff_iff, Nat.beq_eq, Nat.beq_eq]; exact eq_comm) (ha.append ⟨h.1, trivial⟩)
      simpa using this
    · exact NamedAll.nub hc h.2 hm ha

theorem Rows.names : ∀ {fs : List Func} {gs : List Fn}, Rows codes refs fs gs →
    NamedAll codes (fs.map (·.name)) (gs.map (·.name))
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => ⟨h.1.name, Rows.names h.2⟩

theorem Rows.length : ∀ {fs : List Func} {gs : List Fn}, Rows codes refs fs gs → fs.length = gs.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => congrArg (· + 1) (Rows.length h.2)

theorem Rows.map {α : Type} {p : Func → α} {q : Fn → α} (hpq : ∀ f g, Row codes refs f g → p f = q g) :
    ∀ {fs : List Func} {gs : List Fn}, Rows codes refs fs gs → fs.map p = gs.map q
  | [], [], _ => rfl
  | f :: _, g :: _, h => by rw [List.map_cons, List.map_cons, hpq f g h.1, Rows.map hpq h.2]

theorem Rows.get : ∀ {fs : List Func} {gs : List Fn}, Rows codes refs fs gs → ∀ v : Nat,
    (∃ f g, fs[v]? = some f ∧ gs[v]? = some g ∧ Row codes refs f g) ∨ fs[v]? = none ∧ gs[v]? = none
  | [], [], _, _ => .inr ⟨rfl, rfl⟩
  | f :: _, g :: _, h, 0 => .inl ⟨f, g, rfl, rfl, h.1⟩
  | _ :: _, _ :: _, h, v + 1 => by simpa using Rows.get h.2 v

theorem NamedAll.findIdx (hc : codes.Nodup) {t : String} {j : Nat} (ht : Named codes t j) :
    ∀ {ss : List String} {is : List Nat}, NamedAll codes ss is → ss.findIdx? (· == t) = is.findIdx? (Nat.beq · j)
  | [], [], _ => rfl
  | s :: _, i :: _, h => by rw [List.findIdx?_cons, List.findIdx?_cons, h.1.inj hc ht, NamedAll.findIdx hc ht h.2]

theorem NamedAll.filterMap {α : Type} {p : String → Option α} {q : Nat → Option α} (h : ∀ s i, Named codes s i → p s = q i) :
    ∀ {ss : List String} {is : List Nat}, NamedAll codes ss is → ss.filterMap p = is.filterMap q
  | [], [], _ => rfl
  | s :: _, i :: _, hs => by rw [List.filterMap_cons, List.filterMap_cons, h s i hs.1, NamedAll.filterMap h hs.2]

theorem modify_any (p : Nat → Bool) (v : Nat) : ∀ (l : List (Array Nat × Bool)) (i : Nat),
    (l.modify i fun (members, flag) => (members.push v, flag)).any (fun (members, flag) => flag && members.any p) =
      (l.any (fun (members, flag) => flag && members.any p) || ((l.map (·.2))[i]?.getD false && p v))
  | [], i => by simp
  | (members, flag) :: l, 0 => by
    simp only [List.modify_zero_cons, List.any_cons, Array.any_push, List.map_cons, List.getElem?_cons_zero, Option.getD_some]
    cases flag
    · simp
    · simp only [Bool.true_and]; rw [Bool.or_assoc, Bool.or_comm (p v), Bool.or_assoc]
  | (members, flag) :: l, i + 1 => by
    simp only [List.modify_succ_cons, List.any_cons, modify_any p v l i, List.map_cons, List.getElem?_cons_succ, Bool.or_assoc]

theorem modify_flags (v : Nat) (l : List (Array Nat × Bool)) (i : Nat) :
    (l.modify i fun (members, flag) => (members.push v, flag)).map (·.2) = l.map (·.2) := by
  induction l generalizing i with
  | nil => simp
  | cons x l ih => cases i <;> simp [ih]

theorem groups_any (p : Nat → Bool) (comp : Nat → Nat) : ∀ (post : List Nat) (l : List (Array Nat × Bool)),
    (post.foldl (fun l v => l.modify (comp v) fun (members, flag) => (members.push v, flag)) l).any
        (fun (members, flag) => flag && members.any p) =
      (l.any (fun (members, flag) => flag && members.any p) || post.any fun v => (l.map (·.2))[comp v]?.getD false && p v)
  | [], l => by simp
  | v :: post, l => by
    rw [List.foldl_cons, groups_any p comp post, modify_any, modify_flags, List.any_cons, Bool.or_assoc]

theorem Rows.cyclic (hc : codes.Nodup) {fs : List Func} {gs : List Fn} (h : Rows codes refs fs gs) {s : String} {i : Nat}
    (hs : Named codes s i) (flags : List Bool) (comp : Tree Nat) : ∀ post : List Nat,
    (post.any fun v => flags[comp.at_ v]?.getD false && (fs[v]?).any (·.name == s)) = bit (cyclic gs flags comp post) i
  | [] => (bit_zero i).symm
  | v :: post => by
    rw [List.any_cons, Rows.cyclic hc h hs flags comp post, Eval.cyclic]
    cases flags[comp.at_ v]?.getD false
    · rfl
    · rcases h.get v with ⟨f, g, hf, hg, hr⟩ | ⟨hf, hg⟩
      · rw [hf, hg, Option.any_some, Bool.true_and, hr.name.inj hc hs, bit_add, Bool.or_comm]
      · rw [hf, hg]; rfl

theorem findIdx_eq {α : Type} (a : Array α) (p : α → Bool) : a.findIdx? p = a.toList.findIdx? p := by cases a; simp

theorem Row.successors (hc : codes.Nodup) {funcs : Array Func} (hr : refs = Eval.refs funcs) {f : Func} {g : Fn}
    (h : Row codes refs f g) {names : Array String} {all : Nat} (ha : Members codes names.toList all)
    {first : String → Option Nat} {pos : Tree (Option Nat)} (hf : ∀ t j, Named codes t j → first t = place pos j) :
    (calleesOf names (fnRefs funcs) f).filterMap first = (Eval.successors all pos g).toArray := by
  rw [calleesOf_eq, refs_eq, ← hr, dedupNames, Graph.dedupKeys, ← Array.foldl_toList, foldl_nub, filterMap_eq, Eval.successors]
  refine congrArg Array.mk (NamedAll.filterMap hf ?_)
  have he := h.edges.filter (p := names.contains) (q := fun i => bit all i) fun t j ht => by rw [contains_eq]; exact ha t j ht
  rw [Array.toList_filter]
  exact NamedAll.nub hc he .nil (as := []) trivial

theorem Rows.successors (hc : codes.Nodup) {funcs : Array Func} (hr : refs = Eval.refs funcs) {gs : List Fn}
    (h : Rows codes refs funcs.toList gs) {names : Array String} {all : Nat} (ha : Members codes names.toList all)
    {first : String → Option Nat} {pos : Tree (Option Nat)} (hf : ∀ t j, Named codes t j → first t = place pos j) :
    (funcs.map (calleesOf names (fnRefs funcs))).map (·.filterMap first) =
      ((gs.map (Eval.successors all pos)).map List.toArray).toArray := by
  refine Array.toList_inj.mp ?_
  rw [Array.toList_map, Array.toList_map, List.map_map, List.map_map]
  generalize hq : List.toArray ∘ Eval.successors all pos = q
  refine Rows.map (fun f g hg => ?_) h
  rw [← hq, Function.comp_apply, Function.comp_apply]
  have := hg.successors hc hr ha hf
  rw [← this]

/-- The start of `Graph.sccCore`'s walk. -/
theorem fresh_is (size : Nat) : (fresh size).Is
    { index := .replicate size 0, low := .replicate size 0, onStack := .replicate size false, stack := #[]
      comp := .replicate size 0, post := #[], flags := #[], counter := 0 } where
  index := .fill _ _
  low := .fill _ _
  onStack := .fill _ _
  stack := rfl
  comp := .fill _ _
  post := rfl
  flags := rfl
  count := rfl
  counter := rfl

theorem NamedAll.walk {first : String → Option Nat} {pos : Tree (Option Nat)}
    (hf : ∀ t j, Named codes t j → first t = place pos j) (succ : List (List Nat)) (n : Nat) :
    ∀ {keys : List String} {gs : List Fn}, NamedAll codes keys (gs.map (·.name)) → ∀ (k : Nat) {w : Walk} {s : Graph.SccState},
      w.Is s → ((starts pos gs k).foldl (fun s (first, i) => match Nat.beq (s.index.at_ i) 0 && first with
          | true => visit succ n i s
          | false => s) w).Is
        ((keys.zipIdx k).foldl (fun s (x, i) => if (s.index[i]! == 0 && first x == some i) = true
          then Graph.sccVisit (succ.map List.toArray).toArray n i s else s) s)
  | [], [], _, _, _, _, h => h
  | x :: keys, g :: gs, hk, k, w, s, h => by
    rw [starts, List.zipIdx_cons, List.foldl_cons, List.foldl_cons]
    refine NamedAll.walk hf succ n hk.2 (k + 1) ?_
    simp only [hf x g.name hk.1, h.index.at_, beq_eq]
    cases Nat.beq s.index[k]! 0
    · exact h
    · cases place pos g.name with
      | none => exact h
      | some p =>
        have : (some p == some k) = Nat.beq p k := beq_eq p k
        simp only [this, Bool.true_and]
        cases Nat.beq p k
        · exact h
        · exact visit_is succ n k w s h

/-- `recursiveIn` on the end of `Graph.sccCore`, from the state of its walk. -/
theorem groups_recursive (funcs : Array Func) (s : String) {w : Walk} {state : Graph.SccState} (h : w.Is state) :
    recursiveIn ((state.post.foldl (init := state.flags.map fun flag => (#[], flag)) fun groups v =>
        groups.modify state.comp[v]! fun (members, flag) => (members.push v, flag)).map fun (members, recursive) =>
          (members.filterMap (funcs[·]?), recursive)) s =
      w.post.any fun v => w.flags.reverse[w.comp.at_ v]?.getD false && (funcs.toList[v]?).any (·.name == s) := by
  have start : ((w.flags.reverse.map fun flag => ((#[], flag) : Array Nat × Bool)).any fun (members, flag) =>
      flag && members.any fun v => (funcs[v]?).any (·.name == s)) = false := by
    simp [List.any_eq_false]
  have flags : (w.flags.reverse.map fun flag => ((#[], flag) : Array Nat × Bool)).map (·.2) = w.flags.reverse := by
    simp [List.map_map, Function.comp_def]
  have list : ∀ (post : List Nat) (l : List (Array Nat × Bool)),
      post.foldl (fun groups v => groups.modify state.comp[v]! fun (members, flag) => (members.push v, flag)) l.toArray =
        (post.foldl (fun l v => l.modify (w.comp.at_ v) fun (members, flag) => (members.push v, flag)) l).toArray := by
    intro post
    induction post with
    | nil => exact fun _ => rfl
    | cons v post ih => intro l; rw [List.foldl_cons, List.foldl_cons, List.modify_toArray, ih, h.comp.at_]
  have any := groups_any (fun v => (funcs[v]?).any (·.name == s)) w.comp.at_ w.post.reverse
    (w.flags.reverse.map fun flag => (#[], flag))
  rw [start, flags, Bool.false_or, List.any_reverse] at any
  rw [← Array.foldl_toList, h.post, h.flags, List.map_toArray, list, recursiveIn]
  simp only [any_eq, Array.toList_map, List.any_map, Array.getElem?_toList] at any ⊢
  rw [← any]
  congr 1; funext ⟨members, flag⟩
  simp only [Function.comp_apply, filterMap_eq, List.any_filterMap]
  congr 2

/-- **The recursive functions** of a program. -/
theorem Rows.recursive (hc : codes.Nodup) {funcs : Array Func} {gs : List Fn} (hr : refs = Eval.refs funcs)
    (h : Rows codes refs funcs.toList gs) {s : String} {i : Nat} (hs : Named codes s i) :
    recursiveIn (callGroups funcs) s = bit (Eval.recursive codes.length gs) i := by
  have hn : NamedAll codes (funcs.map (·.name)).toList (gs.map (·.name)) := by rw [Array.toList_map]; exact h.names
  have hall := Members.mask hc hn
  have hsize : (funcs.map (·.name)).size = gs.length := by rw [Array.size_map, ← Array.length_toList, h.length]
  generalize hp : places codes.length (gs.map (·.name)) 0 = pos
  have first {t : String} {j : Nat} (ht : Named codes t j) : (funcs.map (·.name)).findIdx? (· == t) = place pos j := by
    rw [← hp, place, get_places ht.lt, ← NamedAll.findIdx hc ht hn, findIdx_eq]
    cases (funcs.map (·.name)).toList.findIdx? (· == t) <;> rfl
  have hsucc := Rows.successors hc hr h hall fun t j ht => first ht
  have hw := NamedAll.walk (fun t j ht => first ht) (gs.map (Eval.successors (mask (gs.map (·.name))) pos)) (gs.length + 1) hn 0
    (fresh_is gs.length)
  rw [Eval.recursive, forceNat_eq, hp]
  simp only [callGroups, Graph.callGroupsBy, Graph.sccCore, hsucc, hsize]
  rw [← Array.foldl_toList (xs := (funcs.map (·.name)).zipIdx), Array.toList_zipIdx]
  change (Eval.walk _ gs.length (starts pos gs 0)).Is _ at hw
  generalize Eval.walk _ _ _ = w at hw ⊢
  rw [← Rows.cyclic hc h hs]
  exact groups_recursive funcs s hw
end

/-! ## The table -/

/-- The policies of the functions `gs`. `size` names have a place; `models` and `taken` are those of the registry models
and of the functions whose address is taken. -/
def policies (size : Nat) (gs : List Fn) (models taken : List Nat) : List TickPolicy :=
  forceNat (grow (memoryRound gs) gs.length (Nat.lor (mask models) (select (·.memory) gs))) fun mem =>
  forceNat (concurrent gs (mask models) (mask taken) (2 * gs.length) (select (·.sync) gs) (started gs)) fun conc =>
  forceNat (recursive size gs) fun recs =>
    gs.map fun g => .of (bit recs g.name) (bit mem g.name) (bit conc g.name)

def samePolicies : List TickPolicy → List TickPolicy → Bool
  | [], [] => true
  | p :: ps, q :: qs => same p.loop q.loop && same p.entry q.entry && same p.frame q.frame && samePolicies ps qs
  | _, _ => false

/-- The policies of a certificate's rows, from one evaluation in the kernel. -/
theorem policies_of : ∀ {ps qs : List TickPolicy}, samePolicies ps qs = true → ps = qs
  | [], [], _ => rfl
  | p :: ps, q :: qs, h => by
    simp only [samePolicies, Bool.and_eq_true] at h
    obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h⟩ := h
    rw [policies_of h, show p = q from ?_]
    cases p; cases q
    rw [TickPolicy.mk.injEq]
    exact ⟨same_iff h₁, same_iff h₂, same_iff h₃⟩

/-- **The step policy table of a certificate**: `rows`, the theorem of each function; `names`, `models` and `taken`,
the names in the table and those that `ms` and `ts` stand for; `table`, the evaluation of the call graph. -/
theorem tickPolicies_of {p : Program} {codes : List Nat} {refs : List (String × String)} {gs : List Fn} {ms ts : List Nat}
    {xs : Array (String × TickPolicy)} (order : increasing codes = true) (hr : refs = Eval.refs p.funcs)
    (rows : Rows codes refs p.funcs.toList gs) (models : namedAll codes p.modelNames.toList ms = true)
    (taken : namedAll codes (refs.map (·.2)) ts = true) (names : p.funcs.toList.map (·.name) = xs.toList.map (·.1))
    (table : policies codes.length gs ms ts = xs.toList.map (·.2)) : p.tickPolicies = xs := by
  have hc := nodup_of_increasing order
  have hm := namedAll_iff models
  have ht : Members codes ((nub [] refs).map (·.2)) (mask ts) := fun s i hs => by
    rw [← Members.mask hc (namedAll_iff taken) s i hs, names_contains, names_contains, nub_any, List.nil_append]
  have hsize : p.funcs.size = gs.length := by rw [← Array.length_toList, rows.length]
  have hmem := Rows.memory hc hr rows hm
  have hconc := Rows.conc hc hr rows (Members.mask hc hm) ht
  rw [hsize] at hconc
  refine Array.toList_inj.mp ?_
  have split : ∀ (l : List (String × TickPolicy)), l = (l.map (·.1)).zip (l.map (·.2)) := fun l => by
    induction l with
    | nil => rfl
    | cons x l ih => rw [List.map_cons, List.map_cons, List.zip_cons_cons, ← ih]
  rw [split xs.toList, ← names, ← table, split p.tickPolicies.toList]
  have h₁ : p.tickPolicies.toList.map (·.1) = p.funcs.toList.map (·.name) := by
    simp [Program.tickPolicies, List.map_map, Function.comp_def]
  have h₂ : p.tickPolicies.toList.map (·.2) = policies codes.length gs ms ts := by
    rw [Program.tickPolicies, Array.toList_map, List.map_map, policies, forceNat_eq, forceNat_eq, forceNat_eq]
    refine Rows.map (fun f g hf => ?_) rows
    show TickPolicy.of (recursiveIn (callGroups p.funcs) f.name) ((memoryFunctions p.funcs p.modelNames).contains f.name)
      ((concFunctions p.funcs p.modelNames).contains f.name) = _
    rw [Rows.recursive hc hr rows hf.name, contains_eq, contains_eq, hmem _ _ hf.name, hconc _ _ hf.name]
  rw [h₁, h₂]

/-! ## Functions by their place -/

/-- No number is in `m` or twice in the list. -/
def distinct (m : Nat) : List Nat → Bool
  | [] => true
  | i :: is => !bit m i && forceNat (add m i) fun m => distinct m is

theorem nodup_of_distinct {codes : List Nat} (hc : codes.Nodup) : ∀ {ss acc : List String} {is : List Nat} {m : Nat}, NamedAll codes ss is →
    Members codes acc m → distinct m is = true → ss.Nodup ∧ ∀ s ∈ ss, s ∉ acc
  | [], _, [], _, _, _, _ => ⟨List.nodup_nil, fun _ h => absurd h List.not_mem_nil⟩
  | s :: ss, acc, i :: is, m, h, hm, hd => by
    rw [distinct, forceNat_eq, Bool.and_eq_true, Bool.not_eq_true', ← hm s i h.1] at hd
    have ⟨hn, hs⟩ := nodup_of_distinct hc h.2 (hm.cons hc h.1) hd.2
    refine ⟨List.nodup_cons.mpr ⟨fun hx => hs s hx List.mem_cons_self, hn⟩, fun t ht => ?_⟩
    rcases List.mem_cons.mp ht with rfl | ht
    · exact fun hx => Bool.noConfusion (hd.1.symm.trans (List.contains_iff_mem.mpr hx))
    · exact fun hx => hs t ht (List.mem_cons_of_mem _ hx)

/-- A program with these rows has no two functions with one name. -/
theorem names_nodup {p : Program} {codes : List Nat} {refs : List (String × String)} {gs : List Fn} (order : increasing codes = true)
    (rows : Rows codes refs p.funcs.toList gs) (h : distinct 0 (gs.map (·.name)) = true) :
    (p.funcs.toList.map (·.name)).Nodup := by
  have named : ∀ {fs : List Func} {gs : List Fn}, Rows codes refs fs gs → NamedAll codes (fs.map (·.name)) (gs.map (·.name)) := by
    intro fs
    induction fs with
    | nil => intro gs h; cases gs with | nil => trivial | cons => exact h.elim
    | cons f fs ih => intro gs h; cases gs with | nil => exact h.elim | cons g gs => exact ⟨h.1.name, ih h.2⟩
  exact (nodup_of_distinct (nodup_of_increasing order) (named rows) .nil h).1

/-- The function at place `i`, by its name: no comparison of names. -/
theorem lookup_of_place {p : Program} (h : (p.funcs.toList.map (·.name)).Nodup) (i : Nat) {f : Func} {name : String}
    (hi : p.funcs.toList[i]? = some f) (hn : f.name = name) : p.lookup name = some f := by
  subst hn
  rw [Program.lookup, ← Array.find?_toList]
  generalize p.funcs.toList = fs at h hi
  induction fs generalizing i with
  | nil => simp at hi
  | cons g fs ih =>
    rw [List.map_cons, List.nodup_cons] at h
    cases i with
    | zero => cases hi; simp
    | succ i =>
      have hf : f ∈ fs := List.mem_of_getElem? hi
      have : (g.name == f.name) = false := beq_false_of_ne fun he => h.1 (he ▸ List.mem_map_of_mem hf)
      rw [List.find?_cons, this]
      exact ih i h.2 hi

end Air2Lean.Eval
