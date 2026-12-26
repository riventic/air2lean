import PageConc
import ZigLean.Sep.Alloc.Wrappers

/-!
# The translated `PageAllocator` against `FAllocSpec`, `alloc` included (P4b)

`fallocSpec`: the translated `std.heap.PageAllocator` (`AllocTranslated/PageLinux.lean`, Zig
0.16.0, x86_64-linux) satisfies `FAllocSpec FLogic.total vt c ainv`, from the generated code
and the OS mapping model only (premise OSM-01). No model of the allocator is used.

* **The allocator state** `own`: the hint word `addr_hint` as a pointer-valued atomic points-to
  (`aptsE`, O3), and for a non-null hint the knowledge of its block's address, page-aligned
  (`known`, O1). **`alloc` is proved by the invariant and `fsym`** (`alloc_total`), the general
  symbolic executor's concurrent backend (`CTriple`, `docs/proof-automation.md`): it walks the
  generated code down to the oracle's picks at the owned hint word (`CTriple.pick_unorderedE`,
  `pick_casPtr`), the atomic thread rules (`FTTotalTriple.atomicLoadUnorderedEnc`,
  `FTTotalTriple.cmpxchgPtr`) and the OS mapping rule (`FTotalTriple.mmap'`, OSM-01); `@intFromPtr`
  of the hint reads its knowledge (the block may be unmapped), `@ptrFromInt` never fails since
  the O4 fix, and the new hint's knowledge comes from owning the mapping. `resize`, `remap` and
  `free` frame `own` (`PageConc.lean`).
* **The call.** The four entries are concurrent functions: `alloc`'s hint is an atomic, and the
  others have a step on shared state (`PageConc.lean`). `cvt_spec` is the contract for a caller
  among other threads. A sequential caller
  runs an entry in its own thread, each atomic op's oracle choice `0` (`Sched.soloRun`,
  `CTriple`, `ZigLean/Sep/Core/Conc.lean`). `alloc_threadFree` and `alloc_run`: the one-thread
  scheduler run is the same tree read sequentially (`Sched.run_eq_seqRun`). The scheduler's run
  itself (`PageObstruction.vt`) is not a `FAllocSpec` entry: it starts thread `0` from any
  memory and ends it (`checkJoinedByChild`), which an `FSeq` memory with another current thread
  or an unjoined child fails, whatever the allocator does.
* **Every alignment** (`ainv = inv own`) from Zig 0.16.0 on; up to a page for 0.14.1 and 0.15.2,
  whose `realloc` ignores the alignment (`PageAlign.maxAlign`). For an
  alignment above a page, `map` asks for `2 ^ k - P` extra bytes, `std.mem.alignPointer` adds
  `2 ^ k - 1` to the mapping's address with an overflow check, and `map` unmaps the pages before
  the aligned address (`FTotalTriple.munmapPrefixR`) and behind the granted ones
  (`FTotalTriple.munmapTailR`). The OS model bounds the address space (O5, `docs/alloc-page.md`),
  so the check passes. The offsets are multiples of the page size in a symbolic `2 ^ k`, which
  the arithmetic solver reads through its facts about powers of two (`2 ^ k % P = 0` and
  `z % 2 ^ k % P = z % P` for `P ≤ 2 ^ k`). `alloc_high`, `alloc_top` and `alloc_edge`
  (`PageEdge.lean`) are kernel-checked runs of these paths.
* **Total correctness.** `alloc_total` and `cvt_total` state the entries with a deadline
  (`Zig.ConcM.deadline`): in every run, whatever the other threads do at its stops, an entry returns
  after at most five of them. `cvt_spec` drops the deadline.
* **aarch64-macos**: `PageAllocMacos.lean`, the same statements over the same state
  (`PageTok.hown`) at 16 KiB pages.
-/

namespace AllocTranslated.PageAlloc

open Zig Zig.Region AllocTranslated.PageLinux AllocTranslated.PageSpec Zig.FAssn
  AllocTranslated.PageConc

/-! ## The allocator state: the hint word -/

/-- `PageAllocator`'s hint word `addr_hint` (`PageTok.hint`: global block 0). -/
abbrev hint : Ptr := PageTok.hint

/-- The allocator state: the hint word with its atomic layout, and the knowledge of its target
(`PageTok.hown`, the state of both targets, at this target's page size). -/
def own : FAssn := PageTok.hown P

/-- The page allocator's invariant for every entry. -/
def ainv : FAllocInv := inv own

set_option maxHeartbeats 7150000 in
/-- **`alloc`** as a concurrent function: the invariant and the general symbolic executor
(`fsym`'s `CTriple` backend). It reads the hint (`FTriple.atomicLoadUnorderedEnc`), checks the
derived address (the facts: both page-aligned), maps the pages (`FTotalTriple.mmapC`, OSM-01),
aligns the mapping's start, unmaps the pages before the aligned address and behind the granted
ones (none for alignments up to a page), and publishes the mapping with a `cmpxchg` that succeeds
(`FTriple.cmpxchgPtr`); the planner gives the caller the `len` bytes at the aligned address with
the token and the hint the mapping's address (`known_of_region`). The walk has eight branches with
the mapping's prefix and tail `munmap`s in a symbolic `2 ^ k`: 5690672 (thousand) heartbeats
measured, the budget 1.25 times that (`docs/perf-budgets.md`). It returns after at most five stops:
the hint's load, `mmap`, the `munmap`s of the prefix and of the tail, and the `cmpxchg` of the hint. -/
theorem alloc_total (c : Ptr) (len : BitVec 64) (k : Nat) (ra : BitVec 64) (φ : Frac)
    (hlen : 0 < len.toNat) (hk : k < 64) (hfit : ainv.fits len.toNat k) :
    CTriple (Tgt := Tgt) (ainv.own ⋆ ainv.fee φ)
      ((heap_PageAllocator_alloc c len ⟨BitVec.ofNat 6 k⟩ ra).deadline 5)
      (ainv.allocPost len.toNat k φ) := by
  unfold heap_PageAllocator_alloc
  fsym

/-! ## The vtable -/

/-- **The translated `PageAllocator` meets the total concurrent allocator contract**
(`CAllocSpec` of the entries with a deadline), for every alignment, from the generated code and
OSM-01 only. Every entry stops before each step on shared state, and returns after at most five
stops whatever the other threads do there. -/
theorem cvt_total (c : Ptr) : CAllocSpec (cvt.deadline 5) c ainv :=
  CAllocSpec.of_ctriples
    (fun len k ra φ hlen hk hfit => alloc_total c len k ra φ hlen hk hfit)
    (fun s k n ra A S K q q' φ tl hk hn hfit hpos hq hqq =>
      (resize_total (own := own) c s k n ra A S K q q' φ tl hk hn hfit hpos hq hqq).deadline_mono
        (by decide))
    (fun s k n ra φ bs hk hn hfit hlen hpos =>
      (remap_total (own := own) c s k n ra φ bs hk hn hfit hlen hpos).deadline_mono (by decide))
    (fun s k ra φ bs _ hlen hpos =>
      (free_total (own := own) c s k ra φ bs hlen hpos).deadline_mono (by decide))

/-- The contract without the deadline. -/
theorem cvt_spec (c : Ptr) : CAllocSpec cvt c ainv := (cvt_total c).of_deadline

/-- The translated vtable, each entry called in the caller's thread (`Sched.soloRun`): the
reading of a call that no other thread interrupts. -/
def vt : RawVTable := cvt.solo 16

/-- **The translated `PageAllocator` satisfies `FAllocSpec`**, `alloc` included: every
entry returns. For every alignment `ainv` accepts, from the generated code and OSM-01 only. -/
theorem fallocSpec (c : Ptr) : FAllocSpec FLogic.total vt c ainv :=
  (cvt_total c).solo_total (by decide)

/-! ## Creation from the initialized hint word -/

/-- The context pointer is a visible contract argument. The page allocator has no fresh ghost
parameter; its state is the global hint word, independently of the context pointer. -/
def fallocSpec.creationParameters : FAllocCreationParameters := ⟨[0], []⟩

/-- The null hint initialized by the translated program establishes the allocator state, an
available positive fee and a positive accepted request. `PageLinux.mem0` initializes block 0 to
this encoded null word. The separate admission obligation must establish this exact input from
that actual memory; this triple alone makes no program-start admission claim. -/
theorem fallocSpec.creation (_c : Ptr) :
    FTotalTriple (aptsE hint (none : Option Ptr)) (pure ())
      (fun _ => ainv.creationPost) := by
  fsym [ainv.creationPost_intro Frac.one (by decide)
    (by
      refine ⟨(1 : BitVec 64), 0, by decide, by decide, ?_⟩
      change 1 + 2 ^ 0 + P ≤ 2 ^ 64 ∧ 2 ^ 0 ≤ PageAlign.maxAlign
      decide)]

/-! ## O5 regression and runs of the prefix and tail `munmap` -/

/-- `mem0` with one more (dead, empty) block that ends just below the last page under `2 ^ 64`:
the fallback address of the next mapping (`Mem.top`, the placement proposes nothing) is that
page. -/
def high : Mem :=
  { (mem0 .fresh #[]) with
    blocks := (mem0 .fresh #[]).blocks.push
      { bytes := #[], align := 1, kind := .heap, live := false, addr := 2 ^ 64 - 4097 } }

/-- **O5, fixed.** Before the OS model bounded the address space, `alloc(1, align 8192)` from
`high` mapped two pages at `2 ^ 64 - 4096`, the alignment `@intFromPtr(p) + 8191` of
`std.mem.alignPointer` overflowed and `PageAllocator.map` panicked. Now that `mmap` fails with
`ENOMEM` above `Os.Target.addrLimit` (OSM-01), `alloc` returns `null`, as natively. -/
theorem alloc_high : (((vt.alloc ⟨none, 0⟩ 1 13 0).run high).run.map fun r =>
    match r with | .ok (v, _) => decide (v = none) | _ => false) = some true := by
  decide +kernel

/-- The first mapping's block: the one after the program's globals (their number depends on the Zig
version). -/
def first : Nat := (mem0 .fresh #[]).blocks.size

/-- `mem0` under a placement that proposes the address `A` for the first mapping. -/
def placedAt (A : Nat) : Mem := mem0 { propose := fun b => if b == first then some A else none } #[]

/-- Near the end of the address space, `alloc(1, align 8192)` maps two pages at
`2 ^ 47 - 12288`, unmaps the first one (`TotalTriple.munmapPrefix`) and returns the second. -/
theorem alloc_top : (((vt.alloc ⟨none, 0⟩ 1 13 0).run (placedAt (2 ^ 47 - 12288))).run.map
    fun r =>
    match r with | .ok (some p, _) => decide (p.off = 4096) | _ => false) = some true := by
  decide +kernel

/-! ## The scheduler's reading -/

-- (`map` of 0.14.1 and 0.15.2 joins two ways to compute the mapping's length, and `fsym_norm` copies
-- the rest of the code into both: 347k heartbeats; budget 1.25 times that, `docs/perf-budgets.md`)
set_option maxHeartbeats 450000 in
/-- `map` stops only at its two atomic ops' oracle picks and before each mapping call
(`Zig.callSharedC`), which one thread answers itself. -/
theorem map_threadFree (len : BitVec 64) (a : mem_Alignment) :
    ConcM.ThreadFree (heap_PageAllocator_map len a) := by
  unfold heap_PageAllocator_map
  simp only [fsym_norm]
  set_option maxRecDepth 8192 in repeat' (first
    | apply Sched.ThreadFreeC.bind
    | apply Sched.ThreadFreeC.ite
    | apply Sched.ThreadFreeC.liftMem
    | apply Sched.ThreadFreeC.pure'
    | apply Sched.ThreadFreeC.throw
    | exact Sched.ThreadFreeC.sync rfl
    | split
    | (guard_target = ∀ _, _; intro _))

/-- `alloc` stops only where `map` does. -/
theorem alloc_threadFree (c : Ptr) (len : BitVec 64) (a : mem_Alignment) (ra : BitVec 64) :
    ConcM.ThreadFree (heap_PageAllocator_alloc c len a ra) := by
  unfold heap_PageAllocator_alloc
  simp only [fsym_norm]
  repeat' (first
    | exact map_threadFree _ _
    | apply Sched.ThreadFreeC.bind
    | apply Sched.ThreadFreeC.ite
    | apply Sched.ThreadFreeC.liftMem
    | apply Sched.ThreadFreeC.pure'
    | apply Sched.ThreadFreeC.throw
    | split
    | (guard_target = ∀ _, _; intro _))

/-- So a one-thread scheduler run of `alloc` is its sequential reading (`Sched.run_eq_seqRun`). -/
theorem alloc_run (env : Env) (c : Ptr) (len : BitVec 64) (a : mem_Alignment) (ra : BitVec 64)
    (m : Mem) :
    Sched.run env dispatch 16 (fun _ => 0) (heap_PageAllocator_alloc c len a ra) m =
      (Sched.seqRun 16 (heap_PageAllocator_alloc c len a ra)).run m :=
  Sched.run_eq_seqRun env dispatch 16 (alloc_threadFree c len a ra) m

end AllocTranslated.PageAlloc
