import ZigLean.Sep.Fsym.Auto

/-!
# `fsym` providers over the whole precondition (`docs/proof-automation.md` §Providers)

A rule's provider goal (`AddrOf`, `Reaches`, `Live`, `Active`) is proved by an atom lemma on one
of the precondition's parts, or by a lemma about the whole precondition whose hypotheses are
solved in turn: a part found by `Within` (`withinCands`), another provider, a block, arithmetic.
The cases come from the arena allocator's `free` (`tests/roadmap/alloc-arena`):

* the end of a node's buffer, formed from a node pointer whose block reaches the node's end only
  through a **tagged** share (the buffer's tail may be empty), which counts while its tag is
  active: a ledger at its epoch (`gauthP`, `Active.gauthP`) or an allocator's own state
  (`FAllocInv.own`, `Active.allocOwn`);
* pointer `==` of pointers into two live blocks that may differ (`ptrEqAddr_live`), with the
  comparison's Boolean result split into facts (`b = b'` substitutes the block); a block's first
  live offset from owned bytes and its bound from another part (a full node's end);
* two regions of one block apart by offsets (`facts_regions_block`, block premises from the
  context);
* `Within X P` goals of `fsym_entail` (the arena's former `within` tactic).

The programs are written by hand in the shape the translator generates.
-/

namespace SepAuto.Providers

open Zig Zig.FAssn Zig.Auto

/-- The end of a node's used buffer: the node's header is 24 bytes, `ei` bytes are used. -/
def bufEnd (N : Ptr) (ei : BitVec 64) : MemM Ptr := Zig.ptrProject (N.add 24) (·.elem 1 ei)

/-- The node's block reaches its end by a share tagged with a ledger's epoch; the ledger's
authority (under the root) keeps the tag active. The tail region alone does not reach the end
when it is empty. -/
theorem buf_end_ledger (N : Ptr) (b : BlockId) (ei : BitVec 64) (sz A S γ e : Nat) (K : BlockKind)
    (q : Frac) (M : GMap) (tail : Array Byte) (hb : N.block = some b) (h0 : 0 ≤ N.off)
    (hei : 24 + ei.toNat ≤ sz) :
    FTotalTriple (up (regionIn (N.add (24 + ei.toNat)) A S K 1 tail) ⋆
        bshare b q (N.off.toNat + sz) (some (γ, e)) ⋆ gauthP γ e M none) (bufEnd N ei)
      (fun _ => up (regionIn (N.add (24 + ei.toNat)) A S K 1 tail) ⋆
        bshare b q (N.off.toNat + sz) (some (γ, e)) ⋆ gauthP γ e M none) := by
  unfold bufEnd
  fsym

/-- The same with the share tagged by an allocator's invariant, active by its own state. -/
theorem buf_end_alloc (I : FAllocInv) (N : Ptr) (b : BlockId) (ei : BitVec 64) (sz : Nat) (q : Frac)
    (hb : N.block = some b) (h0 : 0 ≤ N.off) (hei : 24 + ei.toNat ≤ sz) :
    FTotalTriple (I.own ⋆ bshare b q (N.off.toNat + sz) I.tag) (bufEnd N ei)
      (fun _ => I.own ⋆ bshare b q (N.off.toNat + sz) I.tag) := by
  unfold bufEnd
  fsym

set_option linter.unusedVariables false in
/-- Rejected: without the ledger the tag may be inactive, and the share gives nothing. -/
example (N : Ptr) (b : BlockId) (ei : BitVec 64) (sz γ e : Nat) (q : Frac) (hb : N.block = some b)
    (h0 : 0 ≤ N.off) (hei : 24 + ei.toNat ≤ sz) : True := by
  fail_if_success
    have : FTotalTriple (bshare b q (N.off.toNat + sz) (some (γ, e))) (bufEnd N ei)
        (fun _ => bshare b q (N.off.toNat + sz) (some (γ, e))) := by
      unfold bufEnd
      fsym
  trivial

/-- `free`'s test whether a slice is the last allocation: the buffer's end `p + n` against the
slice's end `q + m`, in blocks that may differ; when they are equal, a second comparison in the
(then known) one block must hold. -/
def lastTest (p q : Ptr) (n m : BitVec 64) : MemM (BitVec 8) := do
  let e ← Zig.ptrProject p (·.elem 1 n)
  let f ← Zig.ptrProject q (·.elem 1 m)
  let eq ← Zig.ptrEqAddr e f
  if eq = true then do
    let d ← Zig.ptrEqAddr f e
    if d = true then pure 1 else throw .panic
  else pure 0

theorem last_test (p q : Ptr) (n m : BitVec 64) (A S A' S' : Nat) (K K' : BlockKind)
    (bs cs : Array Byte) (hn : n.toNat = bs.size) (hm : m.toNat = cs.size) (hpos : 0 < bs.size)
    (hpos' : 0 < cs.size) :
    FTotalTriple (up (regionIn p A S K 1 bs) ⋆ up (regionIn q A' S' K' 1 cs)) (lastTest p q n m)
      (fun _ => up (regionIn p A S K 1 bs) ⋆ up (regionIn q A' S' K' 1 cs)) := by
  unfold lastTest
  fsym

set_option linter.unusedVariables false in
/-- Rejected: a start against an end may be equal across two blocks (adjacent blocks), so the
comparison is not decided by the blocks and offsets. -/
example (p q : Ptr) (n : BitVec 64) (A S A' S' : Nat) (K K' : BlockKind) (bs cs : Array Byte)
    (hn : n.toNat = bs.size) (hpos : 0 < bs.size) (hpos' : 0 < cs.size) : True := by
  fail_if_success
    have : FTotalTriple (up (regionIn p A S K 1 bs) ⋆ up (regionIn q A' S' K' 1 cs))
        (do let e ← Zig.ptrProject p (·.elem 1 n); Zig.ptrEqAddr e q)
        (fun _ => up (regionIn p A S K 1 bs) ⋆ up (regionIn q A' S' K' 1 cs)) := by
      fsym
  trivial

/-- `free`'s first comparison on a full node: the buffer's end `N + 24 + ei` against a slice's end. -/
def endTest (N q : Ptr) (ei m : BitVec 64) : MemM Bool := do
  let e ← Zig.ptrProject (N.add 24) (·.elem 1 ei)
  let f ← Zig.ptrProject q (·.elem 1 m)
  Zig.ptrEqAddr e f

/-- The end of a full node (no tail bytes): live from the node's owned `next` word on, bounded by
the node's share (`Live.reach`; the first live offset and the bound come from different parts). -/
theorem end_full_node (N q : Ptr) (b : BlockId) (ei m nxt : BitVec 64) (sz A S γ e : Nat)
    (K : BlockKind) (qs : Frac) (M : GMap) (cs : Array Byte) (hb : N.block = some b) (h0 : 0 ≤ N.off)
    (hei : 24 + ei.toNat = sz) (hm : m.toNat = cs.size) (hpos : 0 < cs.size) :
    FTotalTriple (up (pts (N.add 16) 8 nxt) ⋆ bshare b qs (N.off.toNat + sz) (some (γ, e)) ⋆
        gauthP γ e M none ⋆ up (regionIn q A S K 1 cs)) (endTest N q ei m)
      (fun _ => up (pts (N.add 16) 8 nxt) ⋆ bshare b qs (N.off.toNat + sz) (some (γ, e)) ⋆
        gauthP γ e M none ⋆ up (regionIn q A S K 1 cs)) := by
  unfold endTest
  fsym

/-- An offset test that holds because two regions of one block do not overlap. -/
def apartTest (p q : Ptr) (n m : Nat) : MemM Unit :=
  if p.off.toNat + n ≤ q.off.toNat ∨ q.off.toNat + m ≤ p.off.toNat then pure () else throw .panic

theorem apart_test (p q : Ptr) (b : BlockId) (A S A' S' : Nat) (K K' : BlockKind) (bs cs : Array Byte)
    (hp : p.block = some b) (hq : q.block = some b) (hpos : 0 < bs.size) (hpos' : 0 < cs.size) :
    FTotalTriple (up (regionIn p A S K 1 bs) ⋆ up (regionIn q A' S' K' 1 cs))
      (apartTest p q bs.size cs.size)
      (fun _ => up (regionIn p A S K 1 bs) ⋆ up (regionIn q A' S' K' 1 cs)) := by
  unfold apartTest
  fsym

/-- The four fields of a Discarding writer, reached from its interior writer pointer. -/
theorem parent_fields (w vt : Ptr) (buf : Slice) (cnt used : BitVec 64) :
    FTriple (up (pts (w.add (-8)) 8 cnt) ⋆ up (pts w 8 vt) ⋆ up (pts (w.add 8) 8 buf) ⋆
        up (pts (w.add 24) 8 used)) (checkParent 40 8 (w.add (-8)))
      (fun _ => up (pts (w.add (-8)) 8 cnt) ⋆ up (pts w 8 vt) ⋆ up (pts (w.add 8) 8 buf) ⋆
        up (pts (w.add 24) 8 used)) := by
  fsym

/-- Aligned region and a raw byte tail with a symbolic extent. -/
theorem parent_bytes (p : Ptr) (A S : Nat) (K : BlockKind) (bs cs : Array Byte)
    (hbs : 0 < bs.size) (hcs : 0 < cs.size) :
    FTTotalTriple (up (regionIn p A S K 8 bs) ⋆ up (bytesAt (p.add bs.size) A S K cs))
      (checkParent (bs.size + cs.size) 8 p)
      (fun _ => up (regionIn p A S K 8 bs) ⋆ up (bytesAt (p.add bs.size) A S K cs)) := by
  fsym

set_option linter.unusedVariables false in
/-- Neither a ninth byte nor stronger alignment follows from an eight-byte field. -/
example (p : Ptr) (v : BitVec 64) : True := by
  fail_if_success
    have : FTotalTriple (up (pts p 8 v)) (checkParent 9 8 p) (fun _ => up (pts p 8 v)) := by fsym
  fail_if_success
    have : FTotalTriple (up (pts p 8 v)) (checkParent 8 16 p) (fun _ => up (pts p 8 v)) := by fsym
  trivial

set_option linter.unusedVariables false in
/-- Matching offsets alone cannot extend the parent into an unrelated allocation. -/
example (p q : Ptr) (v w : BitVec 64) (hoff : q.off = p.off + 8) : True := by
  fail_if_success
    have : FTotalTriple (up (pts p 8 v) ⋆ up (pts q 8 w)) (checkParent 16 8 p)
        (fun _ => up (pts p 8 v) ⋆ up (pts q 8 w)) := by fsym
  trivial

/-! ## A candidate whose bound the facts refute (ledger #refuted-provider-candidate-first)

A contract needs `Reaches b m P` with `n` bytes below `m`. The first part that reaches the block
is too short (the facts refute `n ≤ 8`); another one is long enough only by a fact of an atom,
`UpTo`, which the context does not have when the contract is first tried. -/

/-- An atom that tells the bound `n ≤ k`. -/
@[fsym_atom] def UpTo (n k : Nat) : FAssn := fun r => (⟪n ≤ k⟫ ⋆ emp) r

@[fsym_facts] theorem facts_upTo {n k : Nat} : AtomFacts (UpTo n k) (n ≤ k) :=
  fun _ h => (sep_lift.mp h).1

/-- A callee, which the walk unfolds when no contract applies. -/
def call {α : Type} (c : MemM α) : MemM α := c

/-- The contract of a callee that needs `n` bytes of the block at `p`. -/
def Contract {α : Type} (p : Ptr) (n : Nat) (c : MemM α) : Prop :=
  ∀ {P : FAssn} {b : BlockId} {m : Nat}, p.block = some b → Reaches b m P →
    p.off.toNat + n ≤ m → FTotalTriple P (call c) (fun _ => P)

/-- The second share's bound is undecided until the atom's fact is there. -/
theorem second_candidate (p : Ptr) (b : BlockId) (n k : Nat) (q q' : Frac) (c : MemM Unit)
    (hb : p.block = some b) (hn : 8 < n) (rule : Contract p n c) :
    FTotalTriple (bshare b q (p.off.toNat + 8) none ⋆ bshare b q' (p.off.toNat + k) none ⋆
        UpTo n k) (call c)
      (fun _ => bshare b q (p.off.toNat + 8) none ⋆ bshare b q' (p.off.toNat + k) none ⋆
        UpTo n k) := by
  unfold Contract at rule
  fsym [rule]

/-- The region is no candidate (its bytes may be none) until the atom's fact is there. -/
theorem candidate_by_fact (p : Ptr) (b : BlockId) (n A S : Nat) (K : BlockKind) (q : Frac)
    (bs : Array Byte) (c : MemM Unit) (hb : p.block = some b) (hn : 8 < n) (rule : Contract p n c) :
    FTotalTriple (bshare b q (p.off.toNat + 8) none ⋆ up (regionIn p A S K 1 bs) ⋆
        UpTo n bs.size) (call c)
      (fun _ => bshare b q (p.off.toNat + 8) none ⋆ up (regionIn p A S K 1 bs) ⋆
        UpTo n bs.size) := by
  unfold Contract at rule
  fsym [rule]

/-- No fact decides the second share's bound: the walk splits on it, with the contract in the case
where it holds and the unfolded callee in the other. -/
theorem second_candidate_split (p : Ptr) (b : BlockId) (n k : Nat) (q q' : Frac) (c : MemM Unit)
    (hb : p.block = some b) (hn : 8 < n)
    (rule : Contract p n (if n ≤ k then c else pure ())) :
    FTotalTriple (bshare b q (p.off.toNat + 8) none ⋆ bshare b q' (p.off.toNat + k) none)
      (call (if n ≤ k then c else pure ()))
      (fun _ => bshare b q (p.off.toNat + 8) none ⋆ bshare b q' (p.off.toNat + k) none) := by
  unfold Contract at rule
  fsym [rule]

set_option linter.unusedVariables false in
/-- Every candidate is refuted, the second one by the atom's fact: the contract is given up and
the callee unfolded, which tells its result. -/
theorem refuted_unfolds (p : Ptr) (b : BlockId) (n k : Nat) (q q' : Frac)
    (hb : p.block = some b) (hn : 16 < n) (rule : Contract p n (pure 1 : MemM Nat)) :
    FTotalTriple (bshare b q (p.off.toNat + 8) none ⋆ bshare b q' (p.off.toNat + k) none ⋆
        UpTo k 16) (call (pure 1 : MemM Nat))
      (fun r => ⟪r = 1⟫ ⋆ bshare b q (p.off.toNat + 8) none ⋆ bshare b q' (p.off.toNat + k) none ⋆
        UpTo k 16) := by
  unfold Contract at rule
  fsym [rule]

set_option linter.unusedVariables false in
/-- Rejected: the same with a callee that nothing else tells about. -/
example (p : Ptr) (b : BlockId) (n k : Nat) (q q' : Frac) (c : MemM Unit)
    (hb : p.block = some b) (hn : 16 < n) (rule : Contract p n c) : True := by
  unfold Contract at rule
  fail_if_success
    have : FTotalTriple (bshare b q (p.off.toNat + 8) none ⋆ bshare b q' (p.off.toNat + k) none ⋆
        UpTo k 16) (call c)
        (fun _ => bshare b q (p.off.toNat + 8) none ⋆ bshare b q' (p.off.toNat + k) none ⋆
          UpTo k 16) := by
      fsym [rule]
      done
  trivial

/-- Two words at `p`, a definition of an assertion. -/
def two (p : Ptr) (v w : BitVec 64) : FAssn := up (pts p 8 v) ⋆ up (pts (p.add 8) 8 w)

/-- A part behind a definition and `emp`. -/
theorem within_def (p : Ptr) (v w : BitVec 64) (R : FAssn) :
    Within (up (pts (p.add 8) 8 w)) (emp ⋆ two p v w ⋆ R) := by
  fsym_entail

/-- The definition itself as a part. -/
theorem within_whole (p : Ptr) (v w : BitVec 64) (R : FAssn) : Within (two p v w) (R ⋆ two p v w) := by
  fsym_entail

set_option linter.unusedVariables false in
/-- Rejected: not a part. -/
example (p : Ptr) (v w : BitVec 64) (R : FAssn) : True := by
  fail_if_success
    have : Within (up (pts (p.add 16) 8 w)) (two p v w ⋆ R) := by fsym_entail
  trivial

end SepAuto.Providers
