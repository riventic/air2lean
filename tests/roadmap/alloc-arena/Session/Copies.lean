import Session.Wrappers
import ZigLean.Sep.Alloc.ResetLedger
import ZigLean.Sep.Inv.ListSeg

/-!
# The memory of a request

The two lists of a request, over the library's `listSeg`: its fields (`fields`, bytes of any length anywhere)
and the copies that `copyAll` makes of them (`copies`, two blocks of the scope's allocator each, with the fee
paid for them). `sumBytes` and `checksum` read the copies: `fieldSum`, the sum of all bytes modulo `2 ^ 64`.
-/

namespace Session

open Zig Zig.FAssn AllocArena.ArenaFixedLinux AllocArena.ArenaSpecFixed

/-! ## The memory of a request -/

/-- A field: its node, its slice, the bytes in the slice and the memory they are in (block `b` at address
`A` of `Sz` bytes and kind `K`, aligned to `a`). -/
structure Fld where
  node : Ptr
  s : Slice
  vs : Array (BitVec 8)
  b : BlockId
  A : Nat
  Sz : Nat
  K : BlockKind
  a : Nat

/-- The bytes of a field; the slice's pointer is into an object also when it is empty. -/
def Fld.bytes (f : Fld) : FAssn :=
  ⟪f.s.ptr.block = some f.b ∧ f.s.len.toNat = f.vs.size⟫ ⋆
    (known f.b f.A ⋆ up (regionIn f.s.ptr f.A f.Sz f.K f.a (itemsBytes f.vs)))

/-- A `Field`. -/
def fieldNode (p : Ptr) (f : Fld) (q : Option Ptr) : FAssn :=
  ⟪p = f.node⟫ ⋆ (up (pts p 8 q) ⋆ (up (pts (p.add 8) 8 f.s) ⋆ f.bytes))

/-- The list of a request's fields. -/
abbrev fields (hd : Option Ptr) (fs : List Fld) : FAssn := listSeg fieldNode hd none fs

/-- A copy: its bytes, and the fee paid for each of its two blocks. -/
structure Item where
  vs : Array (BitVec 8)
  φ : Frac

variable (I : FAllocInv)

/-- A `Copy` in the scope `I`, as `copyAll` wrote it: its node and its bytes are two blocks of `I`'s
allocator. -/
def copyNode (p : Ptr) (c : Item) (q : Option Ptr) : FAssn :=
  FAssn.ex fun s : Slice => ⟪s.len.toNat = c.vs.size⟫ ⋆
    (I.granted p 3 c.φ (writeBytes (writeBytes (Array.replicate 24 .undef) 0 (Enc.encode q)) 8 (Enc.encode s)) ⋆
      I.owned 0 c.φ s.ptr (itemsBytes c.vs))

/-- The list of the copies. -/
abbrev copies (hd : Option Ptr) (cs : List Item) : FAssn := listSeg (copyNode I) hd none cs

/-- The fees paid for the copies. -/
def paid : List Item → Frac
  | [] => Frac.zero
  | c :: cs => (c.φ.add c.φ).add (paid cs)

/-! ## The sum -/

/-- The sum of the bytes `bs`, modulo `2 ^ 64`. -/
def byteSum (bs : List (BitVec 8)) : BitVec 64 := (bs.map fun b => b.setWidth 64).sum

theorem byteSum_drop {bs : Array (BitVec 8)} {i : Nat} (hi : i < bs.size) :
    byteSum (bs.toList.drop i) = bs[i].setWidth 64 + byteSum (bs.toList.drop (i + 1)) := by
  rw [List.drop_eq_getElem_cons (l := bs.toList) (by simpa using hi)]
  simp only [byteSum, List.map_cons, List.sum_cons, Array.getElem_toList]

theorem sumBytes_loop (P : FAssn) (bs : Array (BitVec 8)) (hb : bs.size < 2 ^ 64) :
    ∀ (n : Nat) (i s : BitVec 64), i.toNat + n = bs.size →
      FTTotalTriple P (StateT.lift ((Zig.loop (session_sumBytes.loop7 bs (Zig.len bs)) session_sumBytes.again7).run ⟨s, i⟩))
        (fun r => ⟪r.1 = .br6 ∧ r.2.sum = s + byteSum (bs.toList.drop i.toNat)⟫ ⋆ P)
  | 0, i, s, h => by
    have : bs.toList.drop i.toNat = [] := by simp; omega
    rw [lift_loop_run]
    conv in StateT.run (session_sumBytes.loop7 _ _) _ => rw [session_sumBytes.loop7]
    fsym [session_sumBytes.again7.eq_def]
  | n + 1, i, s, h => by
    have := byteSum_drop (bs := bs) (i := i.toNat) (by omega)
    rw [lift_loop_run]
    conv in StateT.run (session_sumBytes.loop7 _ _) _ => rw [session_sumBytes.loop7]
    fsym [session_sumBytes.again7.eq_def, sumBytes_loop P bs hb n]

theorem sumBytes_spec (P : FAssn) (bs : Array (BitVec 8)) (hb : bs.size < 2 ^ 64) :
    FTTotalTriple P (StateT.lift (session_sumBytes bs)) (fun r => ⟪r = byteSum bs.toList⟫ ⋆ P) := by
  unfold session_sumBytes
  fsym [sumBytes_loop P bs hb bs.size]

/-- The checksum of the fields `fs`. -/
def fieldSum (fs : List (Array (BitVec 8))) : BitVec 64 := (fs.map fun vs => byteSum vs.toList).sum

theorem fieldSum_cons (v : Array (BitVec 8)) (fs : List (Array (BitVec 8))) :
    fieldSum (v :: fs) = byteSum v.toList + fieldSum fs := by simp [fieldSum]

-- the first field of a grant's bytes (not a default rule, `Mem/RegionRead.lean`)
attribute [local fsym] FTotalTriple.regionLoadBelow0

/-- `checksum`'s loop, by induction on the list. -/
theorem checksum_loop :
    ∀ (cs : List Item) (it : Option Ptr) (s : BitVec 64),
      FTTotalTriple (copies I it cs ⋆ plain)
        ((Zig.loop session_checksum.loop6 session_checksum.again6).run ⟨s, it⟩)
        (fun r => ⟪r.1 = .br5 ∧ r.2.sum = s + fieldSum (cs.map (·.vs))⟫ ⋆ (copies I it cs ⋆ plain))
  | [], none, s => by
    rw [Zig.loop_run]
    conv in StateT.run session_checksum.loop6 _ => rw [session_checksum.loop6]
    have : fieldSum (([] : List Item).map (·.vs)) = 0#64 := rfl
    fsym [session_checksum.again6.eq_def]
  | c :: cs, some p, s => by
    rw [Zig.loop_run]
    conv in StateT.run session_checksum.loop6 _ => rw [session_checksum.loop6]
    have := fieldSum_cons c.vs (cs.map (·.vs))
    by_cases h0 : c.vs.size = 0
    · have hv : c.vs = #[] := Array.eq_empty_of_size_eq_zero h0
      have : byteSum c.vs.toList = byteSum (#[] : Array (BitVec 8)).toList := by rw [hv]
      fsym [session_checksum.again6.eq_def, checksum_loop cs, sumBytes_spec]
    · fsym [session_checksum.again6.eq_def, checksum_loop cs, sumBytes_spec]
  | [], some _, _ | _ :: _, none, _ => by
    rw [Zig.loop_run]
    conv in StateT.run session_checksum.loop6 _ => rw [session_checksum.loop6]
    fsym

end Session
