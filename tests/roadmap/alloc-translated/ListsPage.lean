import PageThread
import Proofs.Lists.Client
import ZigLean.Sep.Core.WitnessStart

/-!
# Refuted clients of the memory-safety tutorial, over the translated `PageAllocator`

`Proofs/Lists/Client.lean` (read on the whole memory by `tutorials/memory-safety/Main.lean`)
proves, for every allocator that meets the `std.mem.Allocator` contract (`CAllocSpec`), that its
client `buildThenFree` of the generated list functions (`Proofs/Lists/Open.lean`) never throws
`.illegal` (`NoIllegal`) and leaks nothing (`NoLeak`). This file shows that the two properties,
for a client of one item, are not vacuous: three wrong clients violate them.

* `doubleFree`: `push` a node, `freeAll` it, then `destroy` it again: `.illegal`;
* `useAfterFree`: `push` a node, `freeAll` it, then `sum` the list (it reads the node): `.illegal`;
* `forgetFree`: `push` a node and never free it: the run returns with the node's page live, and
  no resource that holds the memory after it with the same frame is the precondition (the
  allocator's state, the fee and the vtable): the node is leaked.

A violation is one concrete run inside the theorems' premises:

* **the allocator** is the translated `std.heap.PageAllocator` (`AllocTranslated/PageLinux.lean`,
  Zig 0.16.0, x86_64-linux) as the environment of the open allocator parameter (`ext`: the vtable
  entries are the page allocator's functions); it meets the contract (`page_spec`, from
  `PageThread.cAllocSpec`: nothing about it is assumed), and its `free` unmaps the grant, so the
  freed node's block is dead;
* **the memory** is the program's memory at start (`mem0 σ`, the page allocator's globals) with the
  precondition held (`start`): the allocator's state (its hint word, `PageAlloc.own`), the item's
  fee and the vtable (`vtR`), in the plain mode;
* **the run** (`Sched.soloRun`, the reading of `Main.lean`'s theorems) is computed by the kernel
  (`decide +kernel`). A loop (`freeAll`, `sum`) is a `partial_fixpoint`, which the kernel does
  not compute: the `zig_run` set unfolds the generated code and each loop once per pass, more
  often than the run takes (two for a list of one node), and the kernel never reaches the loop
  left in the branch that would repeat again (`docs/proof-tools.md`).

The bugs stay bugs under address reuse (`*Reuse_unsafe`): under a placement that maps a second
`push`'s page at the freed page's address, the stale pointer still names the freed block, so the
second free and the read are `.illegal` although a live block now has that address
(`reuse_happens`). `pushThenFree`, the right client (`buildThenFree` of one item), has both
properties (`buildThenFree_noIllegal`, `buildThenFree_noLeak`) and returns in the same memory
(`pushThenFree_returns`). `controls` collects the results.

The runs need the kernel to evaluate writes into a 4 KiB mapping: `writeBytes` shares the
unchanged suffix as a list for that (`ZigLean/Mem/Basic.lean`, engine ledger #77).
-/

namespace AllocTranslated.ListsPage

open Zig Zig.FAssn Zig.Witness Lists.Open Lists.Alloc Lists.Client

/-! ## The clients -/

section Clients
variable [Ext]

/-- `const n = try push(a, null, 7); freeAll(a, n); a.destroy(n);` -/
def doubleFree (a : mem_Allocator) : ConcM Tgt Unit := do
  match ← push a none 7 with
  | .error _ => pure ()
  | .ok p => do freeAll a (some p); mem_Allocator_destroy__anon_a9add1f02861 a p

/-- `const n = try push(a, null, 7); freeAll(a, n); _ = sum(n);` -/
def useAfterFree (a : mem_Allocator) : ConcM Tgt Unit := do
  match ← push a none 7 with
  | .error _ => pure ()
  | .ok p => do freeAll a (some p); let _ ← ConcM.liftMem (sum (some p))

/-- `_ = try push(a, null, 7);`: a node that is never freed. -/
def forgetFree (a : mem_Allocator) : ConcM Tgt Unit := do
  match ← push a none 7 with
  | .error _ => pure ()
  | .ok _ => pure ()

/-- The right client: `buildThenFree` of one item (`push`, `reverse`, `freeAll`). -/
abbrev pushThenFree (a : mem_Allocator) : ConcM Tgt (Except ErrName Unit) := buildThenFree a [7]

/-- `doubleFree` with a second `push` before the second free: its node may reuse the address. -/
def doubleFreeReuse (a : mem_Allocator) : ConcM Tgt Unit := do
  match ← push a none 7 with
  | .error _ => pure ()
  | .ok p => do
    freeAll a (some p)
    match ← push a none 8 with
    | .error _ => pure ()
    | .ok _ => mem_Allocator_destroy__anon_a9add1f02861 a p

/-- `useAfterFree` with a second `push` before the read. -/
def useAfterFreeReuse (a : mem_Allocator) : ConcM Tgt Unit := do
  match ← push a none 7 with
  | .error _ => pure ()
  | .ok p => do
    freeAll a (some p)
    match ← push a none 8 with
    | .error _ => pure ()
    | .ok _ => do let _ ← ConcM.liftMem (sum (some p))

/-- The nodes of `doubleFreeReuse` before the second free. -/
def pushFreePush (a : mem_Allocator) : ConcM Tgt (Option (Ptr × Ptr)) := do
  match ← push a none 7 with
  | .error _ => pure none
  | .ok p => do
    freeAll a (some p)
    match ← push a none 8 with
    | .error _ => pure none
    | .ok q => pure (some (p, q))

end Clients

/-! ## The allocator: the translated `PageAllocator` -/

/-- The vtable's entries: the page allocator's functions (globals 2 to 5 of `PageLinux.mem0`). -/
def fns : VTableFns := ⟨⟨some 2, 0⟩, ⟨some 3, 0⟩, ⟨some 4, 0⟩, ⟨some 5, 0⟩⟩

/-- `std.heap.page_allocator`: no context, and the page allocator's vtable (global 1). -/
def ctx : Ptr := ⟨none, 0⟩
def vtp : Ptr := ⟨some 1, 0⟩

/-- The environment of the lists program: the page allocator's entries at `fns`, nothing
elsewhere. -/
instance ext : Ext where
  call0 f c n a ra := if f = fns.alloc then
    (PageLinux.heap_PageAllocator_alloc c n ⟨a.bits⟩ ra).retarget PageThread.noTgt else throw .illegal
  call1 f c s a n ra := if f = fns.remap then
    (PageLinux.heap_PageAllocator_remap c s ⟨a.bits⟩ n ra).retarget PageThread.noTgt
    else throw .illegal
  call2 f c s a ra := if f = fns.free then
    (PageLinux.heap_PageAllocator_free c s ⟨a.bits⟩ ra).retarget PageThread.noTgt else throw .illegal

/-- The environment's `resize` (the program never calls it). -/
def env0 : AllocEnv Tgt :=
  { AllocEnv.closed with
    resize := fun f a => if f = fns.resize then
      (PageConc.cvt.resize a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2).retarget PageThread.noTgt
      else throw .illegal }

/-- The environment's allocator at `fns` runs the translated `PageAllocator`, with its stops. -/
theorem env_runs : CVTable.env (env env0) fns = PageConc.cvt.retarget PageThread.noTgt := by
  simp only [CVTable.env, CVTable.retarget, env, env0, al, extCall, CVTable.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext <;> first | rfl | simp [ext, PageConc.cvt]

/-- **The translated `PageAllocator` meets the contract** that `Main.lean`'s theorems assume. -/
theorem page_spec : CAllocSpec (CVTable.env (env env0) fns) ctx PageAlloc.ainv :=
  CAllocSpec.env_retarget env_runs (PageAlloc.cvt_spec ctx)

theorem page_fits : PageAlloc.ainv.fits (16 : BitVec 64).toNat 3 := by
  show (16 : BitVec 64).toNat + 2 ^ 3 + PageSpec.P ≤ 2 ^ 64 ∧ 2 ^ 3 ≤ PageAlign.maxAlign
  decide

/-! ## The memory at program start holds the precondition -/

/-- The page allocator's hint word (`addr_hint = null`). -/
def bs0 : Array Byte := Enc.encode (none : Option Ptr)
/-- The page allocator's vtable. -/
def bs1 : Array Byte :=
  Enc.encode (⟨fns.alloc, fns.resize, fns.remap, fns.free⟩ : PageLinux.mem_Allocator_VTable)

/-- The globals the precondition uses: the hint word and the vtable, blocks 0 and 1 in every Zig
version. -/
def gs : List (Array Byte × Nat × BlockKind) := [(bs0, 8, .global), (bs1, 8, .constGlobal)]

/-- The program's globals (`PageLinux.globals0`): `gs`, then the others, whose number depends on
the Zig version. -/
def prog : List (Array Byte × Nat × BlockKind) := gs ++ PageLinux.globals0.drop gs.length

/-- The memory at program start under the placement `σ`, with the oracle's words. -/
abbrev mem0 (σ : Placement) (arbitrary : Array (BitVec 64)) : Mem := PageLinux.mem0 σ arbitrary

theorem mem0_eq (σ : Placement) (arbitrary : Array (BitVec 64)) :
    mem0 σ arbitrary = { Mem.ofGlobals σ prog with arbitrary } := by
  unfold mem0 PageLinux.mem0; rfl

theorem bs0_size : bs0.size = 8 := by decide +kernel
theorem bs1_size : bs1.size = 32 := by decide +kernel

theorem bs0_decode : Enc.decode bs0 = pure (none : Option Ptr) := result_eq _ (by decide +kernel)

theorem bs1_decode : ∀ i (hi : i < fns.toList.length),
    Enc.decode (bs1.extract (8 * i) (8 * i + 8)) = pure fns.toList[i] := by
  intro i hi
  simp only [VTableFns.toList, List.length_cons, List.length_nil] at hi
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ =>
    -- `fns.toList[i]` carries the bound proof; simp drops it so `decide` sees a closed goal.
    simp only [VTableFns.toList, List.getElem_cons_succ, List.getElem_cons_zero]
    exact result_eq _ (by decide +kernel)

theorem fit : Mem.GlobalsFit prog := by decide +kernel

theorem lo : ∀ g ∈ prog, g.2.2.mappedLo = 0 := by decide +kernel

/-- The globals' resources besides the precondition (they join the frame). -/
def rest (A0 A1 : Nat) : FAssn :=
  (known 1 A1 ⋆ bext 1 32 .constGlobal) ⋆ ((known 0 A0 ⋆ bext 0 8 .global) ⋆ emp)

/-- The precondition from the hint word (`null`: no knowledge), the vtable and the plain mode;
the page allocator's fee is `emp`. -/
theorem pre_intro {r : Res} (h : (aptsE PageAlloc.hint (none : Option Ptr) ⋆ (vtR vtp fns.toList ⋆ plain)) r) :
    pre PageAlloc.ainv Frac.one vtp fns 1 r := by
  have e : pre PageAlloc.ainv Frac.one vtp fns 1 =
      (PageAlloc.own ⋆ ((FAssn.emp ⋆ FAssn.emp) ⋆ vtR vtp fns.toList) ⋆ plain) := rfl
  rw [e, Zig.sep_emp_eq, Zig.emp_sep_eq]
  unfold PageAlloc.own
  exact sep_ex.mpr ⟨none, sep_mono_left (fun _ h => Zig.sep_lift.mpr ⟨rfl, Zig.sep_emp.mpr h⟩) h⟩

/-- **The precondition holds at program start**, under every placement and every oracle: the hint
word (`null`) as the allocator's state, the fee (the page allocator charges none) and the vtable. -/
theorem start (σ : Placement) (arbitrary : Array (BitVec 64)) :
    FAdmit.At (mem0 σ arbitrary) (pre PageAlloc.ainv Frac.one vtp fns 1) := by
  rw [mem0_eq]
  suffices h : FAdmit.At (Mem.ofGlobals σ prog) (pre PageAlloc.ainv Frac.one vtp fns 1) by
    obtain ⟨r, rF, hh, hp⟩ := h
    exact ⟨r, rF, hh.withOracle arbitrary, hp⟩
  have hs : (Mem.ofGlobals σ prog).FSeq := Mem.init_fseq σ prog fit
  have h : FAdmit.At (Mem.ofGlobals σ prog) (globals prog ⋆ plain) := by
    obtain ⟨hh, hg⟩ := initRes_holds_plain σ prog lo
    exact ⟨_, _, hh, hg⟩
  -- the program's other globals join the frame
  rw [prog, globals_append, Zig.sep_assoc_eq] at h
  have h := h.dropL
  simp only [globals, gs, List.length_cons, List.length_nil, sepN, gblock, gext,
    List.getElem?_cons_succ, List.getElem?_cons_zero, Nat.reduceAdd, bs0_size, bs1_size,
    Nat.reduceLT, ↓reduceIte, true_implies, sep_ex_eq, sep_ex_eq_right] at h
  obtain ⟨A0, h⟩ := h.ex
  obtain ⟨A1, h⟩ := h.ex
  -- the addresses' alignment
  have h := h.mono fun _ h => ac_cast h (Q := ⟪0 < A1 ∧ A1 % 8 = 0⟫ ⋆ (⟪0 < A0 ∧ A0 % 8 = 0⟫ ⋆
    (up (bytesAt ⟨some 1, 0⟩ A1 32 .constGlobal bs1) ⋆ (up (bytesAt ⟨some 0, 0⟩ A0 8 .global bs0) ⋆
      (plain ⋆ rest A0 A1))))) (by simp only [rest]; ac_rfl)
  obtain ⟨⟨-, h1⟩, h⟩ := h.lift
  obtain ⟨⟨-, h0⟩, h⟩ := h.lift
  -- the vtable: a `const` global
  have h := h.eupd hs (EUpd.frame (vtR_intro (vtp := vtp) (fns := fns.toList)
    (by simpa [vtp] using h1) (by rw [bs1_size]; rfl) (by decide) bs1_decode))
  have h := h.mono fun _ h => ac_cast h (Q := up (bytesAt ⟨some 0, 0⟩ A0 8 .global bs0) ⋆
    (vtR vtp fns.toList ⋆ (plain ⋆ (up (bytesAt vtp A1 32 .constGlobal bs1) ⋆ rest A0 A1))))
    (by ac_rfl)
  -- the hint word: an atomic
  have h := h.aptsE (v := (none : Option Ptr)) rfl (by simpa using h0) (by decide) bs0_size bs0_decode
  exact (h.mono fun _ h => sep_mono_left (fun _ h => pre_intro (Zig.sep_assoc h))
    (Zig.sep_assoc' (Zig.sep_assoc' h))).frame

/-! ## The runs, by the kernel -/

/-- The node's mapping: the block after the program's globals and `push`'s stack slot. -/
abbrev nodeBlock : BlockId := PageLinux.globals0.length + 1

/-- The second `push`'s mapping, after the first one and the second `push`'s stack slot. -/
abbrev nodeBlock' : BlockId := nodeBlock + 2

/-- `true` for a run that returns in a memory where the first byte of the node's mapping is
live. -/
def nodeLive {α : Type} : Option (Except Error (α × Mem)) → Bool
  | some (.ok (_, m)) => (m.heap (nodeBlock, 0)).isSome
  | _ => false

/-- `true` for a run in which the client returns `ok` (its `push` succeeded) in a memory where the
node's mapping is gone (its `freeAll` unmapped it). -/
def freedOk : Option (Except Error (Except ErrName Unit × Mem)) → Bool
  | some (.ok (.ok (), m)) => (m.heap (nodeBlock, 0)).isNone
  | _ => false

/-- The address of the node's mapping is the address of the second `push`'s (`nodeBlock'`): the
second mapping reuses the freed page, and only the second one is live. -/
def reused : Option (Except Error (Option (Ptr × Ptr) × Mem)) → Bool
  | some (.ok (some (p, q), m)) => match m.blocks[nodeBlock]?, m.blocks[nodeBlock']? with
    | some b, some b' => p.block == some nodeBlock && q.block == some nodeBlock' &&
        b.addr == b'.addr && !b.live && b'.live
    | _, _ => false
  | _ => false

attribute [local instance] ext

theorem doubleFree_run :
    isIllegal ((Sched.soloRun 100 (doubleFree ⟨ctx, vtp⟩)).run (mem0 .fresh #[])).run = true := by
  unfold doubleFree
  iterate 5 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

theorem useAfterFree_run :
    isIllegal ((Sched.soloRun 100 (useAfterFree ⟨ctx, vtp⟩)).run (mem0 .fresh #[])).run = true := by
  unfold useAfterFree
  iterate 5 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

theorem forgetFree_run :
    nodeLive ((Sched.soloRun 100 (forgetFree ⟨ctx, vtp⟩)).run (mem0 .fresh #[])).run = true := by
  decide +kernel

/-- A placement that maps the second `push`'s page at the address of the first. -/
def σReuse : Placement :=
  { propose := fun b => if b == nodeBlock || b == nodeBlock' then some (2 ^ 40) else none }

theorem reuse_happens :
    reused ((Sched.soloRun 100 (pushFreePush ⟨ctx, vtp⟩)).run (mem0 σReuse #[])).run = true := by
  unfold pushFreePush
  iterate 5 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

theorem doubleFreeReuse_run :
    isIllegal ((Sched.soloRun 100 (doubleFreeReuse ⟨ctx, vtp⟩)).run (mem0 σReuse #[])).run = true := by
  unfold doubleFreeReuse
  iterate 5 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

theorem useAfterFreeReuse_run :
    isIllegal ((Sched.soloRun 100 (useAfterFreeReuse ⟨ctx, vtp⟩)).run (mem0 σReuse #[])).run = true := by
  unfold useAfterFreeReuse
  iterate 5 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

/-- The right client returns `ok` from the same memory, with the node freed. -/
theorem pushThenFree_returns :
    freedOk ((Sched.soloRun 100 (pushThenFree ⟨ctx, vtp⟩)).run (mem0 .fresh #[])).run = true := by
  unfold pushThenFree buildThenFree buildThenFreeWith buildWith
  iterate 6 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

/-! ## The refutations -/

theorem fseq (σ : Placement) (arbitrary : Array (BitVec 64)) : (mem0 σ arbitrary).FSeq :=
  mem0_eq σ arbitrary ▸ (Mem.init_fseq σ prog fit).withOracle arbitrary

/-- A run of `c` from a start memory that throws `.illegal` refutes `NoIllegal 1 c`:
the page allocator and that memory meet the property's premises. -/
theorem not_noIllegal {α : Type} {c : ∀ [Ext], mem_Allocator → ConcM Tgt α} (σ : Placement)
    (arbitrary : Array (BitVec 64))
    (hrun : isIllegal ((Sched.soloRun 100 (c ⟨ctx, vtp⟩)).run (mem0 σ arbitrary)).run = true) :
    ¬ NoIllegal 1 c := fun h => by
  obtain ⟨r, rF, hh, hp⟩ := start σ arbitrary
  exact h ext ctx vtp fns _ env0 Frac.one page_fits page_spec 100 _ r rF hh hp (fseq σ arbitrary)
    (eq_of_isIllegal hrun)

/-- **Double free**: the memory-safety property `NoIllegal` is false for `doubleFree`. -/
theorem doubleFree_unsafe : ¬ NoIllegal 1 @doubleFree := not_noIllegal _ _ doubleFree_run

/-- **Use after free**: the memory-safety property `NoIllegal` is false for `useAfterFree`. -/
theorem useAfterFree_unsafe : ¬ NoIllegal 1 @useAfterFree := not_noIllegal _ _ useAfterFree_run

/-- **Under address reuse**: the second free of the stale pointer is `.illegal`, although a live
block now has its address (`reuse_happens`). -/
theorem doubleFreeReuse_unsafe : ¬ NoIllegal 1 @doubleFreeReuse := not_noIllegal _ _ doubleFreeReuse_run

/-- **Under address reuse**: the read through the stale pointer is `.illegal`. -/
theorem useAfterFreeReuse_unsafe : ¬ NoIllegal 1 @useAfterFreeReuse :=
  not_noIllegal _ _ useAfterFreeReuse_run

/-- **The precondition holds nothing of the node's mapping**, neither a byte nor a share of one:
the hint word is global 0, and the fee, the vtable and the plain mode hold no bytes and no
shares. -/
theorem pre_avoids (o : Nat) : Avoids (pre PageAlloc.ainv Frac.one vtp fns 1) (nodeBlock, o) :=
  Avoids.sep (P := PageAlloc.own)
    (Avoids.ex fun hv => Avoids.sep (Avoids.of_persistent Persistent.lift _)
      (Avoids.sep (Avoids.aptsE (by simp)) (by
        cases hv with
        | none => exact Avoids.of_persistent Persistent.emp _
        | some _ => exact Avoids.of_persistent (Persistent.ex fun _ => Persistent.ex fun _ =>
            Persistent.sep Persistent.lift Persistent.known) _)))
    (Avoids.sep (Avoids.of_persistent
      (Persistent.sep (Persistent.sep Persistent.emp Persistent.emp) Persistent.vtR) _) (Avoids.plain _))

/-- **Leak**: the no-leak property `NoLeak` is false for `forgetFree`. The run returns with the
node's mapping live; the frame held none of its bytes and no share of one at start (the block did
not exist), and the precondition holds none (`pre_avoids`), so no resource that holds the memory
after the run is the precondition with the same frame. -/
theorem forgetFree_leaks : ¬ NoLeak 1 @forgetFree := fun h => by
  obtain ⟨r, rF, hh, hp⟩ := start .fresh #[]
  have hk := forgetFree_run
  unfold nodeLive at hk
  split at hk
  · rename_i v m' hrun
    obtain ⟨r', hh', hp'⟩ := h ext ctx vtp fns _ env0 Frac.one page_fits page_spec 100 _ r rF hh hp
      (fseq _ _) v m' hrun
    -- the node's block does not exist at start, so the frame holds none of its bytes and no share
    have h0 : ((mem0 .fresh #[]).heap (nodeBlock, 0)).isNone = true := by decide +kernel
    have hF := (hh.avoids_of_none (Option.isNone_iff_eq_none.mp h0)).2
    rw [hh'.none_of_avoids (pre_avoids 0 r' hp') hF] at hk
    cases hk
  · cases hk

/-- **The controls**: each wrong client violates one of the properties, also under address reuse,
while the right client has both (`Proofs/Lists/Client.lean`) and returns in the same memory. -/
theorem controls :
    ¬ NoIllegal 1 @doubleFree ∧ ¬ NoIllegal 1 @useAfterFree ∧ ¬ NoLeak 1 @forgetFree ∧
      ¬ NoIllegal 1 @doubleFreeReuse ∧ ¬ NoIllegal 1 @useAfterFreeReuse ∧
      NoIllegal 1 @pushThenFree ∧ NoLeak 1 @pushThenFree :=
  ⟨doubleFree_unsafe, useAfterFree_unsafe, forgetFree_leaks, doubleFreeReuse_unsafe,
    useAfterFreeReuse_unsafe, buildThenFree_noIllegal [7], buildThenFree_noLeak [7]⟩

end AllocTranslated.ListsPage
