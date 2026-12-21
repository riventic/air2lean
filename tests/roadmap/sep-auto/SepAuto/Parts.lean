import ZigLean.Sep.Full.Auto
import ZigLean.Sep.Full.Region

/-!
# Accesses over several owned parts (`ZigLean/Sep/Full/Parts.lean`, `docs/proof-automation.md` §Parts)

A struct whose bytes several parts own: the arena's header (its child allocator's bytes as a
region, its two list heads as atomic words, which the atomic ops need), a list header as one atom
per field. A load of the whole struct reads each field from the part that owns it and builds the
struct of the fields' values (`ReadsAt`, `load_reads`); a store writes each field by the rule of
the part that owns it (`storeBytes_parts`), and each part keeps its view (the words their
atomic tag). The structs are written as the translator writes them (Zig 0.17's
`std.heap.ArenaAllocator`, `std.ArrayListUnmanaged(u32)`).
-/

namespace SepAuto.Parts

open Zig Zig.Full Zig.Full.FAssn

structure Alloc where
  ptr : Zig.Ptr
  vtable : Zig.Ptr
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Alloc :=
  Zig.Enc.record 16 8 (fun (v : Alloc) => (v.ptr, v.vtable))
    (fun t => ({ ptr := t.1, vtable := t.2 } : Alloc))
    (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.last 8 (inferInstance : Zig.Enc (Zig.Ptr))))

structure State where
  used_list : Option (Zig.Ptr)
  free_list : Option (Zig.Ptr)
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc State :=
  Zig.Enc.record 16 8 (fun (v : State) => (v.used_list, v.free_list))
    (fun t => ({ used_list := t.1, free_list := t.2 } : State))
    (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Option (Zig.Ptr))) (Zig.Enc.Parts.last 8 (inferInstance : Zig.Enc (Option (Zig.Ptr)))))

structure Arena where
  child_allocator : Alloc
  state : State
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Arena :=
  Zig.Enc.record 32 8 (fun (v : Arena) => (v.child_allocator, v.state))
    (fun t => ({ child_allocator := t.1, state := t.2 } : Arena))
    (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Alloc)) (Zig.Enc.Parts.last 16 (inferInstance : Zig.Enc (State))))

/-- The list heads, loaded as one struct from two atomic words. -/
theorem load_state (p : Ptr) (a b : Option Ptr) :
    FTotalTriple (aptsE p a ⋆ aptsE (p.add 8) b) (load State 8 p)
      (fun r => ⟪r = ⟨a, b⟩⟫ ⋆ aptsE p a ⋆ aptsE (p.add 8) b) := by
  fsym

/-- The list heads, stored as one struct into two atomic words (the arena's `reset`): each word
keeps its tag. -/
theorem store_state (p : Ptr) (a b : Option Ptr) (s : State) :
    FTotalTriple (aptsE p a ⋆ aptsE (p.add 8) b) (store 8 p s)
      (fun _ => aptsE p s.used_list ⋆ aptsE (p.add 8) s.free_list) := by
  fsym

/-- The arena's header, loaded whole: the child allocator from its region (whose bytes decode to
it), the list heads from their words, at the arena's pointer plus 16 and 24. -/
theorem load_arena (ctx : Ptr) (A S : Nat) (K : BlockKind) (bs : Array Byte) (c : Alloc)
    (a b : Option Ptr) (hs : bs.size = 16) (hc : Enc.decode bs = pure c) :
    FTotalTriple (up (regionIn ctx A S K 8 bs) ⋆ aptsE (ctx.add 16) a ⋆ aptsE (ctx.add 24) b)
      (load Arena 8 ctx)
      (fun r => ⟪r = ⟨c, ⟨a, b⟩⟩⟫ ⋆ up (regionIn ctx A S K 8 bs) ⋆ aptsE (ctx.add 16) a ⋆
        aptsE (ctx.add 24) b) := by
  fsym

/-- The arena's `reset`: its list heads (at the arena's pointer plus 16) stored empty. -/
theorem reset_state (ctx : Ptr) (A S : Nat) (K : BlockKind) (bs : Array Byte) (a b : Option Ptr) :
    FTotalTriple (up (regionIn ctx A S K 8 bs) ⋆ aptsE (ctx.add 16) a ⋆ aptsE (ctx.add 24) b)
      (store 8 (ctx.add 16) ({ used_list := none, free_list := none } : State))
      (fun _ => up (regionIn ctx A S K 8 bs) ⋆ aptsE (ctx.add 16) (none : Option Ptr) ⋆
        aptsE (ctx.add 24) (none : Option Ptr)) := by
  fsym

structure Lock where
  state : BitVec 64
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Lock :=
  Zig.Enc.record 8 8 (fun (v : Lock) => (v.state))
    (fun t => ({ state := t } : Lock))
    (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (BitVec 64)))

structure Hdr where
  items : Zig.Slice
  capacity : BitVec 64
  pointer_stability : Lock
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Hdr :=
  Zig.Enc.record 32 8 (fun (v : Hdr) => (v.items, v.capacity, v.pointer_stability))
    (fun t => ({ items := t.1, capacity := t.2.1, pointer_stability := t.2.2 } : Hdr))
    (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Zig.Slice)) (Zig.Enc.Parts.cons 16 (inferInstance : Zig.Enc (BitVec 64)) (Zig.Enc.Parts.last 24 (inferInstance : Zig.Enc (Lock)))))

/-- A list header held as one atom per field, loaded whole. -/
theorem load_hdr (p : Ptr) (s : Slice) (c : BitVec 64) (l : Lock) :
    FTotalTriple (up (pts p 8 s) ⋆ up (pts (p.add 16) 8 c) ⋆ up (pts (p.add 24) 8 l)) (load Hdr 8 p)
      (fun r => ⟪r = ⟨s, c, l⟩⟫ ⋆ up (pts p 8 s) ⋆ up (pts (p.add 16) 8 c) ⋆
        up (pts (p.add 24) 8 l)) := by
  fsym

/-! ## In a thread

The same accesses in a thread (`FTTotalTriple`): the sequential rules apply with the locality of
the access, whose bytes the parts own together (`OwnsPtr` joined at each part's start,
`OwnsPtr.join_at`; ledger row #62). -/

theorem load_state_thread (p : Ptr) (a b : Option Ptr) (h0 : 0 ≤ p.off) :
    FTTotalTriple (aptsE p a ⋆ aptsE (p.add 8) b) (load State 8 p)
      (fun r => ⟪r = ⟨a, b⟩⟫ ⋆ aptsE p a ⋆ aptsE (p.add 8) b) := by
  fsym

theorem load_arena_thread (ctx : Ptr) (A S : Nat) (K : BlockKind) (bs : Array Byte) (c : Alloc)
    (a b : Option Ptr) (hs : bs.size = 16) (hc : Enc.decode bs = pure c) (h0 : 0 ≤ ctx.off) :
    FTTotalTriple (up (regionIn ctx A S K 8 bs) ⋆ aptsE (ctx.add 16) a ⋆ aptsE (ctx.add 24) b)
      (load Arena 8 ctx)
      (fun r => ⟪r = ⟨c, ⟨a, b⟩⟩⟫ ⋆ up (regionIn ctx A S K 8 bs) ⋆ aptsE (ctx.add 16) a ⋆
        aptsE (ctx.add 24) b) := by
  fsym

theorem reset_state_thread (ctx : Ptr) (A S : Nat) (K : BlockKind) (bs : Array Byte)
    (a b : Option Ptr) (h0 : 0 ≤ ctx.off) :
    FTTotalTriple (up (regionIn ctx A S K 8 bs) ⋆ aptsE (ctx.add 16) a ⋆ aptsE (ctx.add 24) b)
      (store 8 (ctx.add 16) ({ used_list := none, free_list := none } : State))
      (fun _ => up (regionIn ctx A S K 8 bs) ⋆ aptsE (ctx.add 16) (none : Option Ptr) ⋆
        aptsE (ctx.add 24) (none : Option Ptr)) := by
  fsym

theorem load_hdr_thread (p : Ptr) (s : Slice) (c : BitVec 64) (l : Lock) (h0 : 0 ≤ p.off) :
    FTTotalTriple (up (pts p 8 s) ⋆ up (pts (p.add 16) 8 c) ⋆ up (pts (p.add 24) 8 l)) (load Hdr 8 p)
      (fun r => ⟪r = ⟨s, c, l⟩⟫ ⋆ up (pts p 8 s) ⋆ up (pts (p.add 16) 8 c) ⋆
        up (pts (p.add 24) 8 l)) := by
  fsym

end SepAuto.Parts
