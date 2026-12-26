import ZigLean.Sep.Alloc.AllocSpec
import ZigLean.Sep.Os.Mmap
import ZigLean.Sep.Core.Stack

/-!
# The memory at program start in the full-state logic (`docs/proof-framework.md`, Plan A decision D1b)

A full-state triple quantifies over `Mem.FSeq` memories that hold its precondition. This module
shows that the memory at program start (`Mem.ofGlobals σ gs`, under every placement `σ`) is one
(`Mem.init_fseq`), and that it holds, with the empty frame, the resource `initRes σ gs` that owns
every global (`globals gs`): for global `j`, its initial bytes at block `j`, the knowledge of its
address (`known j A`, `A` a multiple of its alignment) and its full extent (`bext`, for a
non-empty global). `FTriple.run_init` applies a triple about the program's entry to the real run
from that memory; `FTotalTriple.run_init` gives that the run returns, and `FTriple.run_init_ok`
gives it from a partial triple and the start-memory run premise "this run ends without
`.stackOverflow`" (for programs that allocate without a stack budget, which have no room
resource). Under a budget `FTotalTriple.run_init_stack` needs no run premise: `main` holds the
stack token `sp 0 S 0`.

The general pieces are `exts_ok` and `exts_true`: full extents `E` compose with the empty ghost
state, and they are true in a memory whose blocks have them.
-/

namespace Zig

open FAssn

/-! ## Full extents -/

/-- Full extents compose with no other ghost state. -/
theorem exts_ok (E : BlockId → Option (Nat × BlockKind)) : Ghost.Ok (Ghost.exts E) Ghost.unit :=
  Ghost.ok_exts_change (E := fun _ => none)
    (by rw [Ghost.exts_none]; exact (GOk.unit (m := ({} : Mem)) (Mem.noStack_of_stacks rfl)).1)
    (fun _ _ => ECell.dormant_unit _)

/-- Full extents are true in a memory whose blocks have them (live, with a live byte). -/
theorem exts_true {m : Mem} {E : BlockId → Option (Nat × BlockKind)}
    (h : ∀ b S K, E b = some (S, K) → ∃ blk, m.blocks[b]? = some blk ∧ blk.live = true ∧
      blk.bytes.size = S ∧ blk.kind = K ∧ K.mappedLo < S) :
    ExtTrue m (Ghost.exts E) := fun b => by
  have hls : (Ghost.exts E).ls = Ghost.unit.ls := by
    funext γ e p; simp [Ghost.ls, Ghost.exts, Ghost.unit]
  show ECell.TrueIn (Ghost.exts E).ls m b ((Ghost.exts E).extent b)
  rw [hls]
  cases hE : E b with
  | none =>
    rw [show (Ghost.exts E).extent b = ECell.unit by simp [Ghost.exts, hE]]
    exact ExtTrue.unit m b
  | some SK =>
    obtain ⟨S, K⟩ := SK
    obtain ⟨blk, hb, hl, hs, hk, hlo⟩ := h b S K hE
    rw [show (Ghost.exts E).extent b = ECell.auth1 S K Frac.one by simp [Ghost.exts, hE]]
    refine ⟨fun S' K' hp => ?_, fun k hk' => ?_⟩
    · simp only [ECell.auth1] at hp
      split at hp
      · rename_i he; simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
        exact ⟨blk, hb, hl, hs, hk, hlo⟩
      · cases hp
    · have := (ECell.dormant_unit _).req_auth1 (S := S) (K := K) (q := Frac.one) (k := k)
        (by rw [ECell.add_unit]; exact hk')
      subst this; exact ⟨blk, hb, hl, Nat.zero_le _, by rw [hk, hs]; exact hlo⟩

/-- A resource without bytes or knowledge, holding full extents that are true, holds alone in a
memory without stack budgets. -/
theorem holds_exts {m : Mem} {h : FHeap} {k : Know} {E : BlockId → Option (Nat × BlockKind)}
    (hm : FMatch m h) (hk : Know.Sub k m.kn) (ht : ExtTrue m (Ghost.exts E)) (hns : m.NoStack) :
    Holds m ⟨h, k, Ghost.exts E⟩ ⟨FHeap.empty, Know.none, Ghost.unit⟩ := by
  refine ⟨FHeap.disjoint_empty _,
    SMatch.of_fmatch (by simpa using hm) fun _ => by rw [Ghost.add_unit]; exact SCell.empty_zero,
    hk, fun _ h => h.elim, ?_, ?_, ?_, ?_⟩
  · exact exts_ok E
  · show ExtTrue m ((Ghost.exts E).add Ghost.unit); rw [Ghost.add_unit]; exact ht
  · show ClFresh m ((Ghost.exts E).add Ghost.unit); rw [Ghost.add_unit]; exact fun _ _ _ => rfl
  · show MemAuth m ((Ghost.exts E).add Ghost.unit).ac ((Ghost.exts E).add Ghost.unit).env
    simpa using MemAuth.unit hns

/-! ## The memory at program start -/

/-- **The memory at program start is a `Mem.FSeq` memory**, under every placement, when the
globals fit (`Mem.GlobalsFit`, checked by the translator). -/
theorem _root_.Zig.Mem.init_fseq (σ : Placement) (gs : List (Array Byte × Nat × BlockKind))
    (h : Mem.GlobalsFit gs) : (Mem.ofGlobals σ gs).FSeq :=
  ⟨⟨⟨by simp, by simp⟩⟩, by simp [shapes, ShapesWF], Mem.ofGlobals_liveLayout σ gs h⟩

/-- The full extent of a global: `bext` for a non-empty one (an empty block has no live byte). -/
def gext (b : BlockId) (S : Nat) (K : BlockKind) : FAssn := if 0 < S then bext b S K else emp

/-- **Global `j` at program start**: its initial bytes `bs` at block `j`, at a nonzero address
`A` that is a multiple of its alignment `a`, the knowledge of `A`, and its full extent. -/
def gblock (j : BlockId) (bs : Array Byte) (a : Nat) (K : BlockKind) : FAssn :=
  FAssn.ex fun A => ⟪0 < A ∧ (0 < a → A % a = 0)⟫ ⋆
    (up (bytesAt ⟨some j, 0⟩ A bs.size K bs) ⋆ (known j A ⋆ gext j bs.size K))

/-- Every global at program start (`gblock`). -/
def globals (gs : List (Array Byte × Nat × BlockKind)) : FAssn :=
  sepN gs.length fun j => match gs[j]? with
    | some (bs, a, K) => gblock j bs a K
    | none => emp

private def emptyRes : Res := ⟨FHeap.empty, Know.none, Ghost.unit⟩

private def comb (r₁ r₂ : Res) : Res := ⟨r₁.heap ∪ r₂.heap, r₁.know.union r₂.know, r₁.gh.add r₂.gh⟩

/-- The bytes of block `j` of `m`. -/
private def heapOf (m : Mem) (j : BlockId) : FHeap := fun l => if l.1 = j then m.fheap l else none

private def gextGh (j : BlockId) (S : Nat) (K : BlockKind) : Ghost :=
  if 0 < S then Ghost.atExt j (ECell.auth1 S K Frac.one) else Ghost.unit

/-- The resource of block `j` of `m`, in the shape of `gblock`. -/
private def gpart (m : Mem) (j : BlockId) : Res :=
  match m.blocks[j]? with
  | some blk => comb emptyRes (comb ⟨heapOf m j, Know.none, Ghost.unit⟩
      (comb ⟨FHeap.empty, Know.single (.addr j blk.addr), Ghost.unit⟩
        ⟨FHeap.empty, Know.none, gextGh j blk.bytes.size blk.kind⟩))
  | none => emptyRes

/-- The resource of blocks `0, …, n - 1` of `m`. -/
private def initR (m : Mem) : Nat → Res
  | 0 => emptyRes
  | n + 1 => comb (gpart m n) (initR m n)

/-- The full extents of the non-empty blocks `0, …, n - 1` of `m`. -/
private def initE (m : Mem) (n : Nat) : BlockId → Option (Nat × BlockKind) := fun b =>
  if b < n then (m.blocks[b]?).bind fun blk =>
    if 0 < blk.bytes.size then some (blk.bytes.size, blk.kind) else none
  else none

/-- The resource that owns every global at program start (`globals`). -/
def initRes (σ : Placement) (gs : List (Array Byte × Nat × BlockKind)) : Res :=
  initR (Mem.ofGlobals σ gs) gs.length

private theorem gpart_heap (m : Mem) (j : BlockId) : (gpart m j).heap = heapOf m j := by
  unfold gpart
  cases hb : m.blocks[j]? with
  | some blk => simp [comb, emptyRes]
  | none =>
    funext l; simp only [emptyRes, heapOf, FHeap.empty]
    split
    · rename_i h; obtain ⟨b, x⟩ := l; simp only at h; subst h
      simp [Mem.fheap, Mem.heap, hb]
    · rfl

private theorem initR_heap (m : Mem) (n : Nat) :
    (initR m n).heap = fun l => if l.1 < n then m.fheap l else none := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext l
    show ((gpart m n).heap l).or ((initR m n).heap l) = _
    rw [gpart_heap, ih]; simp only [heapOf]
    by_cases h1 : l.1 = n
    · rw [ite_eq_left h1, ite_eq_right (show ¬ l.1 < n from h1 ▸ Nat.lt_irrefl n), ite_eq_left (show l.1 < n + 1 from h1 ▸ Nat.lt_succ_self n)]
      cases m.fheap l <;> rfl
    · rw [ite_eq_right h1]
      by_cases h2 : l.1 < n
      · rw [ite_eq_left h2, ite_eq_left (Nat.lt_succ_of_lt h2)]; rfl
      · rw [ite_eq_right h2, ite_eq_right (fun h3 => (Nat.lt_succ_iff_lt_or_eq.mp h3).elim h2 h1)]; rfl

private theorem initR_know (m : Mem) (n : Nat) : Know.Sub (initR m n).know m.kn := by
  induction n with
  | zero => exact fun _ h => h.elim
  | succ n ih =>
    refine Know.Sub.union ?_ ih
    unfold gpart
    cases hb : m.blocks[n]? with
    | none => exact fun _ h => h.elim
    | some blk =>
      rintro f (h | h | h | h)
      · exact h.elim
      · exact h.elim
      · subst h; exact ⟨blk, hb, rfl⟩
      · exact h.elim

private theorem gextGh_eq (j : BlockId) (S : Nat) (K : BlockKind) :
    gextGh j S K = Ghost.exts fun b => if b = j ∧ 0 < S then some (S, K) else none := by
  unfold gextGh
  ext1
  · funext γ; split <;> simp [Ghost.atExt, Ghost.exts, Ghost.unit]
  · funext b
    by_cases hb : b = j <;> by_cases hS : 0 < S <;> simp [hb, hS, Ghost.atExt, Ghost.exts, Ghost.unit]
  · funext b x; split <;> simp [Ghost.atExt, Ghost.exts, Ghost.unit]
  · split <;> simp
  · split <;> rfl
  · split <;> rfl

private theorem exts_add {E E' : BlockId → Option (Nat × BlockKind)}
    (h : ∀ b, E b = none ∨ E' b = none) :
    (Ghost.exts E).add (Ghost.exts E') = Ghost.exts fun b => (E b).or (E' b) := by
  ext1
  · funext γ; simp [Ghost.add, Ghost.exts]
  · funext b
    simp only [Ghost.add, Ghost.exts]
    rcases h b with e | e <;> rw [e] <;> split <;> simp_all
  · funext b x; simp [Ghost.add, Ghost.exts]
  · simp
  · funext l; simp [Ghost.add, Ghost.exts]
  · funext D; simp [Ghost.add, Ghost.exts]

private theorem initR_gh (m : Mem) (n : Nat) : (initR m n).gh = Ghost.exts (initE m n) := by
  induction n with
  | zero =>
    rw [show initE m 0 = fun _ => none by funext b; simp [initE], Ghost.exts_none]; rfl
  | succ n ih =>
    have hg : (gpart m n).gh = Ghost.exts fun b => if b = n then (m.blocks[b]?).bind fun blk =>
        if 0 < blk.bytes.size then some (blk.bytes.size, blk.kind) else none else none := by
      unfold gpart
      cases hb : m.blocks[n]? with
      | none =>
        rw [show (fun b => if b = n then (m.blocks[b]?).bind (fun blk : Block =>
            if 0 < blk.bytes.size then some (blk.bytes.size, blk.kind) else none) else none) =
            fun _ => none by funext b; by_cases h : b = n <;> simp [h, hb], Ghost.exts_none]; rfl
      | some blk =>
        simp only [comb, emptyRes, Ghost.unit_add, gextGh_eq]
        congr 1; funext b
        by_cases h : b = n
        · subst h; simp [hb]
        · simp [h]
    show (gpart m n).gh.add (initR m n).gh = _
    rw [hg, ih, exts_add (fun b => by by_cases h : b = n <;> simp [h, initE])]
    congr 1; funext b
    simp only [initE]
    by_cases h : b = n
    · rw [ite_eq_left h, ite_eq_right (show ¬ b < n from h ▸ Nat.lt_irrefl n), ite_eq_left (show b < n + 1 from h ▸ Nat.lt_succ_self n)]
      cases (m.blocks[b]?).bind _ <;> rfl
    · rw [ite_eq_right h]
      by_cases h' : b < n
      · rw [ite_eq_left h', ite_eq_left (Nat.lt_succ_of_lt h')]; rfl
      · rw [ite_eq_right h', ite_eq_right (fun h3 => (Nat.lt_succ_iff_lt_or_eq.mp h3).elim h' h)]; rfl

/-- **The memory at program start holds every global** (`globals gs`) with the empty frame, if
the globals' kinds have no mapping start (the translator's `.global` and `.constGlobal`). -/
theorem initRes_holds (σ : Placement) (gs : List (Array Byte × Nat × BlockKind))
    (hK : ∀ g ∈ gs, g.2.2.mappedLo = 0) :
    Holds (Mem.ofGlobals σ gs) (initRes σ gs) ⟨FHeap.empty, Know.none, Ghost.unit⟩ ∧
      globals gs (initRes σ gs) := by
  have hall := Mem.ofGlobals_block σ gs
  have hsize := Mem.ofGlobals_size σ gs
  unfold initRes
  generalize hm0 : Mem.ofGlobals σ gs = m at hall hsize ⊢
  have hblk : ∀ j blk, m.blocks[j]? = some blk → j < gs.length ∧ gs[j]? = some (blk.bytes, blk.align, blk.kind) ∧
      blk.live = true ∧ blk.kind.mappedLo = 0 := by
    intro j blk hb
    have hj : j < gs.length := by
      have := (Array.getElem?_eq_some_iff.mp hb).1; rwa [hsize] at this
    obtain ⟨A, -, -, h⟩ := hall j hj
    rw [h] at hb; cases hb
    exact ⟨hj, by simp [List.getElem?_eq_getElem hj], rfl, hK _ (List.getElem_mem hj)⟩
  constructor
  · have hfh : (initR m gs.length).heap = m.fheap := by
      rw [initR_heap]; funext l
      split
      · rfl
      · rename_i h
        have : m.blocks.size ≤ l.1 := by rw [hsize]; omega
        simp [Mem.fheap, Mem.heap, Array.getElem?_eq_none this]
    have := holds_exts (m := m) (h := (initR m gs.length).heap) (k := (initR m gs.length).know) (E := initE m gs.length)
      (by rw [hfh]; exact FMatch.fheap m) (initR_know m _) (exts_true fun b S K hE => ?_)
      (by rw [← hm0]; exact Mem.noStack_of_stacks (Mem.ofGlobals_stacks σ gs).1)
    · rw [← initR_gh] at this; exact this
    · simp only [initE] at hE
      split at hE
      · cases hb : m.blocks[b]? with
        | none => simp [hb] at hE
        | some blk =>
          simp only [hb, Option.bind_some] at hE
          split at hE
          · rename_i hS; cases hE
            obtain ⟨-, -, hl, hlo⟩ := hblk b blk hb
            exact ⟨blk, rfl, hl, rfl, rfl, by rw [hlo]; exact hS⟩
          · cases hE
      · cases hE
  · unfold globals
    suffices ∀ n, n ≤ gs.length → sepN n (fun j => match gs[j]? with
        | some (bs, a, K) => gblock j bs a K | none => emp) (initR m n) from this _ (Nat.le_refl _)
    intro n hn
    induction n with
    | zero => exact ⟨rfl, rfl, rfl⟩
    | succ n ih =>
      refine ⟨gpart m n, initR m n, fun l => ?_, rfl, ?_, ih (by omega)⟩
      · rw [gpart_heap, initR_heap]; simp only [heapOf]
        by_cases h : l.1 = n
        · exact .inr (by simp [h])
        · exact .inl (by simp [h])
      · obtain ⟨A, hA0, hA, hb⟩ := hall n (by omega)
        have hg : gs[n]? = some gs[n] := List.getElem?_eq_getElem (by omega)
        obtain ⟨-, -, -, hlo⟩ := hblk n _ hb
        simp only at hlo
        rw [hg]
        show gblock n gs[n].1 gs[n].2.1 gs[n].2.2 (gpart m n)
        have hgp : gpart m n = comb emptyRes (comb ⟨heapOf m n, Know.none, Ghost.unit⟩
            (comb ⟨FHeap.empty, Know.single (.addr n A), Ghost.unit⟩
              ⟨FHeap.empty, Know.none, gextGh n gs[n].1.size gs[n].2.2⟩)) := by
          simp only [gpart, hb]
        rw [hgp]
        refine ⟨A, emptyRes, _, (FHeap.disjoint_empty _).symm, rfl, ⟨⟨hA0, hA⟩, rfl, rfl, rfl⟩,
          ⟨heapOf m n, Know.none, Ghost.unit⟩, _, fun _ => .inr rfl, rfl, ⟨?_, rfl, rfl⟩,
          ⟨FHeap.empty, Know.single (.addr n A), Ghost.unit⟩, _, fun _ => .inl rfl, rfl,
          ⟨rfl, rfl, rfl⟩, ?_⟩
        · refine ⟨n, rfl, Int.le_refl _, fun l => ?_⟩
          obtain ⟨b, x⟩ := l
          simp only [FHeap.erase, heapOf, Mem.fheap]
          by_cases h : b = n
          · subst h
            simp only [if_true, Option.map_map, Mem.heap_of hb, true_and, Int.toNat_zero,
              Nat.zero_le, Nat.zero_add, Nat.sub_zero, hlo]
            split <;> simp_all [getElem!_pos]
          · simp [h]
        · unfold gext gextGh
          split
          · exact ⟨rfl, rfl, rfl⟩
          · exact ⟨rfl, rfl, rfl⟩

/-- **Adequacy at program start**: a triple whose precondition is the globals (`globals gs`)
applies to the run of the program from the memory at program start, under every placement. -/
theorem FTriple.run_init {α : Type} {c : MemM α} {Q : α → FAssn} (σ : Placement)
    (gs : List (Array Byte × Nat × BlockKind)) (h : Mem.GlobalsFit gs)
    (hK : ∀ g ∈ gs, g.2.2.mappedLo = 0) (ht : FTriple (globals gs) c Q) :
    match (c.run (Mem.ofGlobals σ gs)).run with
    | none => True
    | some (.error e) => e = .stackOverflow
    | some (.ok (v, m')) => ∃ r', Holds m' r' ⟨FHeap.empty, Know.none, Ghost.unit⟩ ∧ Q v r' ∧ m'.FSeq :=
  have hi := initRes_holds σ gs hK
  ht _ _ _ hi.1 hi.2 (Mem.init_fseq σ gs h)

/-- **Adequacy at program start, given the run's outcome**: a triple whose precondition is the
globals applies to a run from the memory at program start that ends without `.stackOverflow`;
the run returns, with the postcondition.

This is the start-memory run premise a statement takes that cannot be total yet: a program that
allocates throws `.stackOverflow` when the address space has no room for the block (premise
STK-01, `tests/roadmap/memory-hardening/NoRoom.lean`), and without a stack budget no assertion
states that room (under a budget the stack token does: `FTotalTriple.run_init_stack`). `hrun` is about this one run
from this one memory, so it is an explicit premise of the claim that uses it. -/
theorem FTriple.run_init_ok {α : Type} {c : MemM α} {Q : α → FAssn} (σ : Placement)
    (gs : List (Array Byte × Nat × BlockKind)) (h : Mem.GlobalsFit gs)
    (hK : ∀ g ∈ gs, g.2.2.mappedLo = 0) (ht : FTriple (globals gs) c Q)
    (hrun : ∃ x, (c.run (Mem.ofGlobals σ gs)).run = some x ∧ x ≠ .error .stackOverflow) :
    ∃ v m' r', c.run (Mem.ofGlobals σ gs) = pure (v, m') ∧
      Holds m' r' ⟨FHeap.empty, Know.none, Ghost.unit⟩ ∧ Q v r' ∧ m'.FSeq := by
  obtain ⟨x, hx, hne⟩ := hrun
  have := FTriple.run_init σ gs h hK ht
  rw [hx] at this
  rcases x with e | ⟨v, m'⟩
  · exact absurd (congrArg Except.error this) hne
  · obtain ⟨r', hh, hq, hs⟩ := this
    exact ⟨v, m', r', hx, hh, hq, hs⟩

/-- **Adequacy at program start, total**: the run of a program with a total triple whose
precondition is the globals returns from the memory at program start, with the postcondition. -/
theorem FTotalTriple.run_init {α : Type} {c : MemM α} {Q : α → FAssn} (σ : Placement)
    (gs : List (Array Byte × Nat × BlockKind)) (h : Mem.GlobalsFit gs)
    (hK : ∀ g ∈ gs, g.2.2.mappedLo = 0) (ht : FTotalTriple (globals gs) c Q) :
    ∃ v m' r', c.run (Mem.ofGlobals σ gs) = pure (v, m') ∧
      Holds m' r' ⟨FHeap.empty, Know.none, Ghost.unit⟩ ∧ Q v r' ∧ m'.FSeq := by
  have hi := initRes_holds σ gs hK
  obtain ⟨v, m', hr⟩ := ht.2 _ _ _ hi.1 hi.2 (Mem.init_fseq σ gs h)
  exact FTriple.run_init_ok σ gs h hK ht.1 ⟨.ok (v, m'), by rw [hr]; rfl, nofun⟩

/-- A pure `Result` with a total full-state contract returns a value with the contract's
postcondition: the `Result` contract `∃ v, x = pure v ∧ post v` of a pure function is the total
triple of its lifted program, which `fsym` walks (`docs/vcs.md`). Empty globals supply one
admissible memory; the computation's result is independent of that memory. -/
theorem FTotalTriple.result_spec {α : Type} {x : Result α} {post : α → Prop}
    (ht : FTotalTriple emp (StateT.lift x : MemM α) (fun w => ⟪post w⟫)) :
    ∃ v, x = pure v ∧ post v := by
  obtain ⟨a, m', r', hr, _, hq, _⟩ := ht.run_init default [] (by decide) (by simp)
  change (x >>= fun a => pure (a, Mem.ofGlobals default [])) = pure (a, m') at hr
  obtain ⟨w, hw, hpair⟩ := result_bind_eq_pure hr
  have hwa : w = a := congrArg Prod.fst (Result.pure_inj hpair)
  exact ⟨a, hwa ▸ hw, hq.1⟩

/-- A pure `Result` with an exact total full-state contract equals that result. -/
theorem FTotalTriple.result_eq {α : Type} {x : Result α} {v : α}
    (ht : FTotalTriple emp (StateT.lift x : MemM α) (fun w => ⟪w = v⟫)) :
    x = pure v := by
  obtain ⟨w, hw, rfl⟩ := ht.result_spec
  exact hw

/-! ## Adequacy in the plain mode

The memory at program start has no stack budget and no meter, so `main` also gets the plain mode
(`plain`, `Holds.addPlain`): a stack block in the plain mode (`FTriple.allocStack`), and later a step
without a credit. -/

/-- The globals hold no counter cell (no stack token, no `cur`: `FOwned.noCur`). -/
@[simp] theorem initRes_ac (σ : Placement) (gs : List (Array Byte × Nat × BlockKind)) :
    (initRes σ gs).gh.ac = ACell.unit := by
  rw [initRes, initR_gh]; rfl

/-- **The memory at program start holds every global and the plain mode.** -/
theorem initRes_holds_plain (σ : Placement) (gs : List (Array Byte × Nat × BlockKind))
    (hK : ∀ g ∈ gs, g.2.2.mappedLo = 0) :
    Holds (Mem.ofGlobals σ gs) ⟨(initRes σ gs).heap, (initRes σ gs).know,
        (initRes σ gs).gh.add Ghost.plain⟩ ⟨FHeap.empty, Know.none, Ghost.unit⟩ ∧
      (globals gs ⋆ plain) ⟨(initRes σ gs).heap, (initRes σ gs).know,
        (initRes σ gs).gh.add Ghost.plain⟩ := by
  obtain ⟨hh, hg⟩ := initRes_holds σ gs hK
  refine ⟨hh.addPlain (Mem.noStack_of_stacks (Mem.ofGlobals_stacks σ gs).1) fun L => ?_,
    ⟨initRes σ gs, _, FHeap.disjoint_empty _, ?_, hg, plain_intro⟩⟩
  · rw [initRes, initR_gh]; simp
  · simp [FHeap.union_empty, Know.union_none]

/-- **Adequacy at program start, plain mode**: `FTriple.run_init` for a triple that also takes
the plain mode. -/
theorem FTriple.run_init_plain {α : Type} {c : MemM α} {Q : α → FAssn} (σ : Placement)
    (gs : List (Array Byte × Nat × BlockKind)) (h : Mem.GlobalsFit gs)
    (hK : ∀ g ∈ gs, g.2.2.mappedLo = 0) (ht : FTriple (globals gs ⋆ plain) c Q) :
    match (c.run (Mem.ofGlobals σ gs)).run with
    | none => True
    | some (.error e) => e = .stackOverflow
    | some (.ok (v, m')) => ∃ r', Holds m' r' ⟨FHeap.empty, Know.none, Ghost.unit⟩ ∧ Q v r' ∧ m'.FSeq :=
  have hi := initRes_holds_plain σ gs hK
  ht _ _ _ hi.1 hi.2 (Mem.init_fseq σ gs h)

/-- **Adequacy at program start, total, plain mode.** -/
theorem FTotalTriple.run_init_plain {α : Type} {c : MemM α} {Q : α → FAssn} (σ : Placement)
    (gs : List (Array Byte × Nat × BlockKind)) (h : Mem.GlobalsFit gs)
    (hK : ∀ g ∈ gs, g.2.2.mappedLo = 0) (ht : FTotalTriple (globals gs ⋆ plain) c Q) :
    ∃ v m' r', c.run (Mem.ofGlobals σ gs) = pure (v, m') ∧
      Holds m' r' ⟨FHeap.empty, Know.none, Ghost.unit⟩ ∧ Q v r' ∧ m'.FSeq := by
  have hi := initRes_holds_plain σ gs hK
  obtain ⟨v, m', hr⟩ := ht.2 _ _ _ hi.1 hi.2 (Mem.init_fseq σ gs h)
  have := FTriple.run_init_plain σ gs h hK ht.1
  rw [hr] at this
  obtain ⟨r', hh, hq, hs⟩ := this
  exact ⟨v, m', r', hr, hh, hq, hs⟩

/-! ## Adequacy with a device (`docs/sep-full-state.md` §Device state)

A program with a declared device (L13, `--device-contract`) runs from the start memory with the
environment's device state `D` (its oracles, and the trace so far) in place of the silent
default of `Mem.dev` (premise DEV-01: the oracles are the environment's, and a statement
quantifies over them). `main` holds `devOwn D` (`Holds.addEnv`, `Holds.putEnv`), so the device
rules (`Mem/Device`) apply to its accesses, and `Holds.env` reads the final device state off the
postcondition's `devOwn`. -/

/-- The globals hold no environment fragment. -/
@[simp] theorem initRes_env (σ : Placement) (gs : List (Array Byte × Nat × BlockKind))
    (k : EnvKey) (p : EnvPart k.Val) : (initRes σ gs).gh.env ⟨k, p⟩ = 0 := by
  rw [initRes, initR_gh]; rfl

/-- **The memory at program start with the device state `D` holds every global and `devOwn D`.** -/
theorem initRes_holds_dev (σ : Placement) (gs : List (Array Byte × Nat × BlockKind))
    (hK : ∀ g ∈ gs, g.2.2.mappedLo = 0) (D : DevState) :
    Holds { Mem.ofGlobals σ gs with dev := D } ⟨(initRes σ gs).heap, (initRes σ gs).know,
        (Ghost.envAt .dev (.own D)).add (initRes σ gs).gh⟩ ⟨FHeap.empty, Know.none, Ghost.unit⟩ ∧
      (devOwn D ⋆ globals gs) ⟨(initRes σ gs).heap, (initRes σ gs).know,
        (Ghost.envAt .dev (.own D)).add (initRes σ gs).gh⟩ := by
  obtain ⟨hh, hg⟩ := initRes_holds σ gs hK
  exact ⟨(hh.addEnv .dev fun X => by rw [Ghost.add_unit]; exact initRes_env σ gs .dev X).putEnv (k := .dev) D,
    envOwn_sep_intro (k := .dev) hg⟩

/-- The start memory with a device state is a `Mem.FSeq` memory. -/
theorem _root_.Zig.Mem.init_fseq_dev (σ : Placement) (gs : List (Array Byte × Nat × BlockKind))
    (h : Mem.GlobalsFit gs) (D : DevState) : ({ Mem.ofGlobals σ gs with dev := D } : Mem).FSeq :=
  have hs := Mem.init_fseq σ gs h
  hs.putEnv .dev D

/-- **Adequacy at program start with a device**: `FTriple.run_init` for a triple that also takes
the device state. -/
theorem FTriple.run_init_dev {α : Type} {c : MemM α} {Q : α → FAssn} (σ : Placement)
    (gs : List (Array Byte × Nat × BlockKind)) (h : Mem.GlobalsFit gs)
    (hK : ∀ g ∈ gs, g.2.2.mappedLo = 0) (D : DevState) (ht : FTriple (devOwn D ⋆ globals gs) c Q) :
    match (c.run { Mem.ofGlobals σ gs with dev := D }).run with
    | none => True
    | some (.error e) => e = .stackOverflow
    | some (.ok (v, m')) => ∃ r', Holds m' r' ⟨FHeap.empty, Know.none, Ghost.unit⟩ ∧ Q v r' ∧ m'.FSeq :=
  have hi := initRes_holds_dev σ gs hK D
  ht _ _ _ hi.1 hi.2 (Mem.init_fseq_dev σ gs h D)

/-- **Adequacy at program start with a device, total**: the run returns, with the
postcondition. -/
theorem FTotalTriple.run_init_dev {α : Type} {c : MemM α} {Q : α → FAssn} (σ : Placement)
    (gs : List (Array Byte × Nat × BlockKind)) (h : Mem.GlobalsFit gs)
    (hK : ∀ g ∈ gs, g.2.2.mappedLo = 0) (D : DevState)
    (ht : FTotalTriple (devOwn D ⋆ globals gs) c Q) :
    ∃ v m' r', c.run { Mem.ofGlobals σ gs with dev := D } = pure (v, m') ∧
      Holds m' r' ⟨FHeap.empty, Know.none, Ghost.unit⟩ ∧ Q v r' ∧ m'.FSeq :=
  have hi := initRes_holds_dev σ gs hK D
  ht.runs hi.1 hi.2 (Mem.init_fseq_dev σ gs h D)

/-- **The memory at program start with the environment component `k` at `v`** (the installed host,
the device, the clock reads) holds `envOwn k v`, every global and the plain mode. -/
theorem initRes_holds_env_plain (σ : Placement) (gs : List (Array Byte × Nat × BlockKind))
    (hK : ∀ g ∈ gs, g.2.2.mappedLo = 0) (k : EnvKey) (v : k.Val) (hk : k.Exclusive := by trivial) :
    Holds ((Mem.ofGlobals σ gs).putEnv k v) ⟨(initRes σ gs).heap, (initRes σ gs).know,
        (Ghost.envAt k (.own v)).add ((initRes σ gs).gh.add Ghost.plain)⟩
        ⟨FHeap.empty, Know.none, Ghost.unit⟩ ∧
      (envOwn k v ⋆ globals gs ⋆ plain) ⟨(initRes σ gs).heap, (initRes σ gs).know,
        (Ghost.envAt k (.own v)).add ((initRes σ gs).gh.add Ghost.plain)⟩ := by
  obtain ⟨hh, hg⟩ := initRes_holds_plain σ gs hK
  exact ⟨(hh.addEnv k (fun X => by
    rw [Ghost.add_unit, Ghost.add_env, initRes_env]; rfl) hk).putEnv (k := k) v, envOwn_sep_intro hg⟩

/-- **Adequacy at program start with an environment component, total, plain mode**: a triple that
takes `envOwn k v` (`hostOwn H` for the installed host `H`) runs from the start memory with that
component. -/
theorem FTotalTriple.run_init_env_plain {α : Type} {c : MemM α} {Q : α → FAssn} (σ : Placement)
    (gs : List (Array Byte × Nat × BlockKind)) (h : Mem.GlobalsFit gs)
    (hK : ∀ g ∈ gs, g.2.2.mappedLo = 0) (k : EnvKey) (v : k.Val)
    (ht : FTotalTriple (envOwn k v ⋆ globals gs ⋆ plain) c Q) (hk : k.Exclusive := by trivial) :
    ∃ x m' r', c.run ((Mem.ofGlobals σ gs).putEnv k v) = pure (x, m') ∧
      Holds m' r' ⟨FHeap.empty, Know.none, Ghost.unit⟩ ∧ Q x r' ∧ m'.FSeq :=
  have hi := initRes_holds_env_plain σ gs hK k v hk
  ht.runs hi.1 hi.2 ((Mem.init_fseq σ gs h).putEnv k v)

/-! ## Adequacy with `threadlocal` globals

A program with `threadlocal` globals starts with the main thread's instances registered
(`Mem.mainTls`): the instance of each key is the key's own block, whose bytes `globals` holds. `main`
also knows the record (`tlsRec`), and a sequential run has the running thread's token, so `tlsPtr`
has a rule (`FTotalTriple.tlsPtr`, `Thread/ThreadTls`). -/

/-- **The memory at program start with the main thread's `threadlocal` instances** holds the
knowledge of them, every global and the plain mode. -/
theorem initRes_holds_tls (σ : Placement) (gs : List (Array Byte × Nat × BlockKind))
    (hK : ∀ g ∈ gs, g.2.2.mappedLo = 0) (keys : Array BlockId) :
    Holds ((Mem.ofGlobals σ gs).mainTls keys) ⟨(initRes σ gs).heap, (initRes σ gs).know,
        (Ghost.envAt (.tls 0) (.seen (keys.map fun k => (k, k)))).add ((initRes σ gs).gh.add Ghost.plain)⟩
        ⟨FHeap.empty, Know.none, Ghost.unit⟩ ∧
      (tlsRec 0 (keys.map fun k => (k, k)) ⋆ globals gs ⋆ plain) ⟨(initRes σ gs).heap, (initRes σ gs).know,
        (Ghost.envAt (.tls 0) (.seen (keys.map fun k => (k, k)))).add
          ((initRes σ gs).gh.add Ghost.plain)⟩ := by
  obtain ⟨hh, hg⟩ := initRes_holds_plain σ gs hK
  have h1 : (Mem.ofGlobals σ gs).threads.size = 1 := by simp
  have h0 : (Mem.ofGlobals σ gs).tlsOf 0 = #[] := by simp [Mem.tlsOf]
  have ht : ((Mem.ofGlobals σ gs).mainTls keys).tlsOf 0 = keys.map fun k => (k, k) := by
    rw [Mem.mainTls, Mem.tlsOf_setTls _ _ _ _ (by rw [h1]; exact Nat.one_pos), ite_eq_left rfl]
  exact ⟨(hh.setTls h0 _).see (k := .tls 0) id (.inr ht.symm), envFrag_sep_intro (k := .tls 0) hg⟩

/-- The start memory with the main thread's instances is a `Mem.FSeq` memory. -/
theorem _root_.Zig.Mem.init_fseq_tls (σ : Placement) (gs : List (Array Byte × Nat × BlockKind))
    (h : Mem.GlobalsFit gs) (keys : Array BlockId) : ((Mem.ofGlobals σ gs).mainTls keys).FSeq :=
  (Mem.init_fseq σ gs h).putEnv (.tls 0) _

/-- `initRes_holds_tls` with the running thread's token. -/
private theorem initRes_holds_tls_cur (σ : Placement) (gs : List (Array Byte × Nat × BlockKind))
    (hK : ∀ g ∈ gs, g.2.2.mappedLo = 0) (keys : Array BlockId) :
    ∃ r, Holds ((Mem.ofGlobals σ gs).mainTls keys) r ⟨FHeap.empty, Know.none, Ghost.unit⟩ ∧
      ((tlsRec 0 (keys.map fun k => (k, k)) ⋆ globals gs ⋆ plain) ⋆ cur 0) r := by
  have hi := initRes_holds_tls σ gs hK keys
  have hh := hi.1.addCur fun v => by simp [Ghost.plain, Ghost.envAt]
  rw [show ((Mem.ofGlobals σ gs).mainTls keys).current = 0 by simp [Mem.mainTls]] at hh
  exact ⟨_, hh, _, ⟨FHeap.empty, Know.none, Ghost.cur 0⟩, FHeap.disjoint_empty _,
    by simp [FHeap.union_empty, Know.union_none], hi.2, rfl, rfl, rfl⟩

/-- **Adequacy at program start with `threadlocal` globals, plain mode** (`CTriple.toSolo` gives the
triple of a concurrent program's own thread). -/
theorem FTriple.run_init_tls {α : Type} {c : MemM α} {Q : α → FAssn} (σ : Placement)
    (gs : List (Array Byte × Nat × BlockKind)) (h : Mem.GlobalsFit gs)
    (hK : ∀ g ∈ gs, g.2.2.mappedLo = 0) (keys : Array BlockId)
    (ht : FTriple ((tlsRec 0 (keys.map fun k => (k, k)) ⋆ globals gs ⋆ plain) ⋆ cur 0) c Q) :
    match (c.run ((Mem.ofGlobals σ gs).mainTls keys)).run with
    | none => True
    | some (.error e) => e = .stackOverflow
    | some (.ok (v, m')) => ∃ r', Holds m' r' ⟨FHeap.empty, Know.none, Ghost.unit⟩ ∧ Q v r' ∧ m'.FSeq :=
  let ⟨_, hh, hp⟩ := initRes_holds_tls_cur σ gs hK keys
  ht _ _ _ hh hp (Mem.init_fseq_tls σ gs h keys)

/-- **Adequacy at program start with `threadlocal` globals, total, plain mode**: `main`'s triple may
use the running thread's token and the record of its instances. -/
theorem FTotalTriple.run_init_tls {α : Type} {c : MemM α} {Q : α → FAssn} (σ : Placement)
    (gs : List (Array Byte × Nat × BlockKind)) (h : Mem.GlobalsFit gs)
    (hK : ∀ g ∈ gs, g.2.2.mappedLo = 0) (keys : Array BlockId)
    (ht : FTotalTriple ((tlsRec 0 (keys.map fun k => (k, k)) ⋆ globals gs ⋆ plain) ⋆ cur 0) c Q) :
    ∃ v m' r', c.run ((Mem.ofGlobals σ gs).mainTls keys) = pure (v, m') ∧
      Holds m' r' ⟨FHeap.empty, Know.none, Ghost.unit⟩ ∧ Q v r' ∧ m'.FSeq :=
  let ⟨_, hh, hp⟩ := initRes_holds_tls_cur σ gs hK keys
  ht.runs hh hp (Mem.init_fseq_tls σ gs h keys)

/-! ## Adequacy with a stack budget (`docs/sep-full-state.md` §Stack depth)

`Mem.withStack S` gives the main thread the stack budget `S` (MM-18): its reserve is placed in
the start memory (`Mem.reserveAt?`, premise STK-02: the reserve lies in address space that the
native run never maps; the budget itself is premise STK-01). `main` holds its stack token
`sp 0 S 0`, the running thread's token `cur 0` and plain-mode steps (`unmetered`: no meter runs),
so the total stack rules (`Core/Stack`) apply to its stack pushes. This replaces the start-memory
run premise of `FTriple.run_init_ok` for a program with a stack budget. -/

/-- `main`'s mode at a start with the stack budget `S`: it runs (`cur 0`), it has the budget `S`
at depth 0 (`sp 0 S 0`), and no meter runs (`unmetered`). -/
def stackStart (S : Nat) : FAssn := cur 0 ⋆ (sp 0 S 0 ⋆ unmetered)

/-- The ghost state of `stackStart S`. -/
def Ghost.stackStart (S : Nat) : Ghost :=
  (Ghost.cur 0).add ((Ghost.ofAC (spCell 0 S 0)).add (Ghost.ofAC (ACell.fragAt .unmetered 1)))

theorem stackStart_intro (S : Nat) : stackStart S (gres (Ghost.stackStart S)) :=
  gres_sep (cur_intro 0) (gres_sep (sp_intro 0 S 0) ⟨rfl, rfl, rfl⟩)

theorem _root_.Zig.Mem.fitFrom_congr {m m' : Mem} (hb : m'.blocks = m.blocks) (size align : Nat) :
    ∀ fuel A, m'.fitFrom size align fuel A = m.fitFrom size align fuel A
  | 0, _ => rfl
  | fuel + 1, A => by
    simp only [Mem.fitFrom, hb]
    split
    · rfl
    · exact fitFrom_congr hb size align fuel _

/-- The place of the main thread's reserve does not depend on the oracle's words. -/
theorem _root_.Zig.Mem.reserveAt?_oracle (m : Mem) (t : ThreadId) (S : Nat)
    (arbitrary : Array (BitVec 64)) :
    ({ m with arbitrary } : Mem).reserveAt? t S = m.reserveAt? t S := by
  have h : ({ m with arbitrary } : Mem).firstFit S 16 = m.firstFit S 16 :=
    Mem.fitFrom_congr (m := m) (m' := { m with arbitrary }) rfl ..
  unfold Mem.reserveAt? Mem.reserveAt?.fit
  rw [h]
  rfl

theorem _root_.Zig.Mem.withStack_oracle (m : Mem) (S : Nat) (arbitrary : Array (BitVec 64)) :
    ({ m with arbitrary } : Mem).withStack S = { m.withStack S with arbitrary } := by
  unfold Mem.withStack
  rw [Mem.reserveAt?_oracle]
  split <;> rfl

/-- A budget changes only the stack states: the memory invariant stays. -/
theorem _root_.Zig.Mem.FSeq.withStack {m : Mem} (hs : m.FSeq) (S : Nat) : (m.withStack S).FSeq := by
  unfold Mem.withStack
  split
  · exact ⟨⟨hs.1.single⟩, hs.2.1, hs.2.2⟩
  · exact hs

/-- **The memory at program start with a stack budget holds every global and `main`'s stack
mode** (`stackStart`), if the main thread's reserve can be placed (`Mem.reserveAt?`, STK-02). -/
theorem initRes_holds_stack (σ : Placement) (gs : List (Array Byte × Nat × BlockKind))
    (hK : ∀ g ∈ gs, g.2.2.mappedLo = 0) (S : Nat)
    (hr : ((Mem.ofGlobals σ gs).reserveAt? 0 S).isSome) :
    Holds ((Mem.ofGlobals σ gs).withStack S) ⟨(initRes σ gs).heap, (initRes σ gs).know,
        (initRes σ gs).gh.add (Ghost.stackStart S)⟩ ⟨FHeap.empty, Know.none, Ghost.unit⟩ ∧
      (globals gs ⋆ stackStart S) ⟨(initRes σ gs).heap, (initRes σ gs).know,
        (initRes σ gs).gh.add (Ghost.stackStart S)⟩ := by
  obtain ⟨hh, hg⟩ := initRes_holds σ gs hK
  obtain ⟨base, hb⟩ := Option.isSome_iff_exists.mp hr
  have hns : (Mem.ofGlobals σ gs).NoStack := Mem.noStack_of_stacks (Mem.ofGlobals_stacks σ gs).1
  have hws : (Mem.ofGlobals σ gs).withStack S =
      { Mem.ofGlobals σ gs with stacks := setStackAt (Mem.ofGlobals σ gs).stacks 0 { budget := some S, base } } := by
    simp only [Mem.withStack, hb]
  have hgh := initRes_ac σ gs
  let c : KCell := (spCell 0 S 0).add ((curCell 0).add (ACell.fragAt .unmetered 1))
  have ec : (((initRes σ gs).gh.add (Ghost.stackStart S)).add Ghost.unit).ac = c := by
    simp only [Ghost.add_ac, hgh, Ghost.stackStart, Ghost.cur, Ghost.ofAC_ac, c]
    ext <;> simp <;> omega
  have hvu : (ACell.fragAt AKey.unmetered 1 : KCell).Valid := fun k =>
    ⟨fun _ => by simp, fun _ _ h => by simp at h, fun _ h => by simp at h, fun _ => by simp,
      fun _ _ h => by simp at h⟩
  have hv : c.Valid :=
    ACell.Valid.add_ex _ (ACell.Valid.add_ex _ hvu fun v => by simp) fun v => by
      simp [curCell]
  refine ⟨hh.reAC (by rw [hws]) (by rw [hws]) ?_ ?_ ?_ (by rw [ec]; exact hv) ?_
    (by funext _; simp [Ghost.add, Ghost.stackStart, Ghost.cur, Ghost.ofAC, Ghost.unit]), ?_⟩
  · funext γ; simp [Ghost.add, Ghost.stackStart, Ghost.cur, Ghost.ofAC, Ghost.unit]
  · funext b; simp [Ghost.add, Ghost.stackStart, Ghost.cur, Ghost.ofAC, Ghost.unit]
  · funext b x; simp [Ghost.add, Ghost.stackStart, Ghost.cur, Ghost.ofAC, Ghost.unit]
  · rw [ec]
    have hsa := (StackAuth.withStack (c := ACell.fragAt .unmetered 1) hns (fun _ _ _ => rfl) hb).congrTid
      (c' := c) fun k v t hk => by
        have : k ≠ .cur := by rintro rfl; cases hk
        simp [c, curCell, this]
    refine ⟨hsa, ⟨fun L hL => by simp [c, spCell, curCell] at hL, by simp [c, spCell, curCell],
      fun _ L => by simp [c, spCell, curCell]⟩, fun h => by simp [c, spCell, curCell] at h,
      fun k L _ => by simp [c, spCell, curCell], fun v hv => ?_, fun _ => .free fun _ => by
        simp [Ghost.stackStart, Ghost.cur, Ghost.ofAC, initRes, initR_gh]⟩
    have : v = (0, 0) := Classical.byContradiction fun hne => by
      simp [c, spCell, curCell, hne] at hv
    subst this
    rw [hws]; simp
  · refine ⟨initRes σ gs, gres (Ghost.stackStart S), FHeap.disjoint_empty _, ?_, hg,
      stackStart_intro S⟩
    simp [FHeap.union_empty, Know.union_none]

/-- **Adequacy at program start with a stack budget**: `FTriple.run_init` for a triple whose
precondition is the globals and `main`'s stack mode (`stackStart S`), from the start memory with
the main thread's budget `S`. -/
theorem FTriple.run_init_stack {α : Type} {c : MemM α} {Q : α → FAssn} (σ : Placement)
    (gs : List (Array Byte × Nat × BlockKind)) (h : Mem.GlobalsFit gs)
    (hK : ∀ g ∈ gs, g.2.2.mappedLo = 0) (S : Nat)
    (hr : ((Mem.ofGlobals σ gs).reserveAt? 0 S).isSome) (ht : FTriple (globals gs ⋆ stackStart S) c Q) :
    match (c.run ((Mem.ofGlobals σ gs).withStack S)).run with
    | none => True
    | some (.error e) => e = .stackOverflow
    | some (.ok (v, m')) => ∃ r', Holds m' r' ⟨FHeap.empty, Know.none, Ghost.unit⟩ ∧ Q v r' ∧ m'.FSeq :=
  have hi := initRes_holds_stack σ gs hK S hr
  ht _ _ _ hi.1 hi.2 ((Mem.init_fseq σ gs h).withStack S)

/-- **Adequacy at program start with a stack budget, total**: the run returns from the start
memory with the main thread's budget `S`, with the postcondition. No run premise: the stack
pushes are paid by `sp 0 S 0`. -/
theorem FTotalTriple.run_init_stack {α : Type} {c : MemM α} {Q : α → FAssn} (σ : Placement)
    (gs : List (Array Byte × Nat × BlockKind)) (h : Mem.GlobalsFit gs)
    (hK : ∀ g ∈ gs, g.2.2.mappedLo = 0) (S : Nat)
    (hr : ((Mem.ofGlobals σ gs).reserveAt? 0 S).isSome)
    (ht : FTotalTriple (globals gs ⋆ stackStart S) c Q) :
    ∃ v m' r', c.run ((Mem.ofGlobals σ gs).withStack S) = pure (v, m') ∧
      Holds m' r' ⟨FHeap.empty, Know.none, Ghost.unit⟩ ∧ Q v r' ∧ m'.FSeq := by
  have hi := initRes_holds_stack σ gs hK S hr
  obtain ⟨v, m', hrun⟩ := ht.2 _ _ _ hi.1 hi.2 ((Mem.init_fseq σ gs h).withStack S)
  have := FTriple.run_init_stack σ gs h hK S hr ht.1
  rw [hrun] at this
  obtain ⟨r', hh, hq, hs⟩ := this
  exact ⟨v, m', r', hrun, hh, hq, hs⟩

/-! ## Runs from program start of a global's client

A client of a global proves a triple about its own resource, typically `up (pts p a v)` for the
global's typed value, not about `globals gs`. `globals_pts` gives that resource out of the
globals (`globals_pick`, `gblock_pts`), with the rest as a frame; `FTotalTriple.run_init` applies
the client's triple, framed by the rest, to the run from program start. -/

/-- Global `j` (`gs[j]? = some (bs, a, K)`) and the other globals. -/
theorem globals_pick {gs : List (Array Byte × Nat × BlockKind)} {j : Nat} {bs : Array Byte}
    {a : Nat} {K : BlockKind} (hj : gs[j]? = some (bs, a, K)) :
    globals gs = (gblock j bs a K ⋆ sepN gs.length fun i => if i = j then emp else
      match gs[i]? with | some (bs, a, K) => gblock i bs a K | none => emp) := by
  have hl : j < gs.length := (List.getElem?_eq_some_iff.mp hj).1
  unfold globals
  rw [sepN_pick hl, hj]

/-- The globals `gs` at the blocks from `n` on (`globals gs` at `0`). -/
def globalsAt (n : Nat) (gs : List (Array Byte × Nat × BlockKind)) : FAssn :=
  sepN gs.length fun j => match gs[j]? with
    | some (bs, a, K) => gblock (n + j) bs a K
    | none => emp

/-- **The globals of `gs ++ rest`**: those of `rest` at the blocks after `gs`'s, and `gs`'s. A
start proof states the globals it uses (`gs`) and frames the others, whatever their number
(the generated `globals0`). -/
theorem globals_append (gs rest : List (Array Byte × Nat × BlockKind)) :
    globals (gs ++ rest) = (globalsAt gs.length rest ⋆ globals gs) :=
  sepN_list_append (fun j (o : Option (Array Byte × Nat × BlockKind)) => match o with
    | some (bs, a, K) => gblock j bs a K
    | none => emp) gs rest

/-- What a global keeps besides its bytes: the knowledge of its nonzero address and its full
extent. -/
def gblock_rest (j : BlockId) (S : Nat) (K : BlockKind) : FAssn :=
  FAssn.ex fun A => ⟪0 < A⟫ ⋆ (known j A ⋆ gext j S K)

/-- **A global's typed value**: a global whose initial bytes `bs` decode to `v` (a non-`const`
one with a positive alignment) owns `up (pts ⟨some j, 0⟩ a v)`. -/
theorem gblock_pts {T : Type} [Enc T] {j : BlockId} {bs : Array Byte} {a : Nat} {K : BlockKind}
    {v : T} (hs : bs.size = Enc.size T) (hv : Enc.decode bs = pure v) (hK : K ≠ .constGlobal)
    (ha : 0 < a) {r : Res} (h : gblock j bs a K r) :
    (up (pts ⟨some j, 0⟩ a v) ⋆ gblock_rest j bs.size K) r := by
  obtain ⟨A, r₁, r₂, hd, rfl, ⟨hA, he⟩, hrest⟩ := h
  obtain ⟨r₃, r₄, hd', rfl, ⟨hb, hk, hg⟩, h4⟩ := hrest
  have e₁ : r₁.heap = FHeap.empty := he.1
  refine ⟨r₃, r₄, ?_, ?_, ⟨⟨A, bs.size, K, bs, by simpa using hA.2 ha, hs, hv, hb, hK⟩, hk, hg⟩, A,
    sep_lift.mpr ⟨hA.1, h4⟩⟩
  · exact hd'
  · obtain ⟨-, ek, eg⟩ := he
    cases r₁; simp only at e₁ ek eg; subst e₁ ek eg
    simp [FHeap.empty_union, Know.none_union, Ghost.unit_add]

/-- **A global's typed value at program start**: `globals_pick` and `gblock_pts`. -/
theorem globals_pts {T : Type} [Enc T] {gs : List (Array Byte × Nat × BlockKind)} {j : Nat}
    {bs : Array Byte} {a : Nat} {K : BlockKind} {v : T} (hj : gs[j]? = some (bs, a, K))
    (hs : bs.size = Enc.size T) (hv : Enc.decode bs = pure v) (hK : K ≠ .constGlobal) (ha : 0 < a)
    {r : Res} (h : globals gs r) :
    (up (pts ⟨some j, 0⟩ a v) ⋆ (gblock_rest j bs.size K ⋆ sepN gs.length fun i => if i = j then emp
      else match gs[i]? with | some (bs, a, K) => gblock i bs a K | none => emp)) r := by
  rw [globals_pick hj] at h
  exact sep_assoc (sep_mono_left (fun _ => gblock_pts hs hv hK ha) h)

end Zig
