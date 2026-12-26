import ZigLean.Sep.Fsym.Auto

/-!
# Plain accesses of atomic words (`ZigLean/Sep/Atomic/AtomicPlain.lean`)

A word that atomic ops use is also read and written by plain loads and stores (the arena's list
heads, a node's packed size word). `fsym` walks them with the word's own rules, and the word keeps
its atomic tag (`apts`/`aptsE` after the access), so the atomic ops still apply; a word with any
tag constraint (`wpts`/`wptsE`) keeps its constraint.
-/

namespace SepAuto.AtomicPlain

open Zig Zig.FAssn

/-- A packed struct over a 64-bit word, as the translator writes it. -/
structure Size where
  resizing : Bool
  «_» : BitVec 63
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Packed Size 64 where
  toBits v := ((Zig.Packed.toBits v.resizing).setWidth 64 <<< 0) ||| ((Zig.Packed.toBits v.«_»).setWidth 64 <<< 1)
  ofBits b := { resizing := Zig.Packed.get b 0, «_» := Zig.Packed.get b 1 }

instance : Zig.Enc Size where
  size := 8
  align := 8
  encode v := Zig.Enc.encode (Zig.Packed.toBits v)
  decode bs := do
    let b : BitVec 64 ← Zig.Enc.decode bs
    Zig.Packed.ofBits? b

/-- A plain load and store of an atomic pointer word (a list head): the tag stays. -/
theorem head_swap (p : Ptr) (x y : Option Ptr) :
    FTotalTriple (aptsE p x ⋆ aptsE (p.add 8) y)
      (do let a ← load (Option Ptr) 8 p; store 8 (p.add 8) a; store 8 p (none : Option Ptr))
      (fun _ => aptsE p (none : Option Ptr) ⋆ aptsE (p.add 8) x) := by
  fsym

/-- A plain load and store of an atomic word. -/
theorem word_inc (p : Ptr) (v : BitVec 64) :
    FTotalTriple (apts p v) (do let a ← load (BitVec 64) 8 p; store 8 p (a + 1))
      (fun _ => apts p (v + 1)) := by
  fsym

/-- A packed struct over an atomic word: loaded from the word's bits, stored as its bits. -/
theorem packed_load (p : Ptr) (v : BitVec 64) :
    FTotalTriple (apts p v) (load Size 8 p)
      (fun r => ⟪r = Packed.ofBits v⟫ ⋆ apts p v) := by
  fsym

theorem packed_store (p : Ptr) (v : BitVec 64) (s : Size) :
    FTotalTriple (apts p v) (store 8 p s) (fun _ => apts p (Packed.toBits s)) := by
  fsym

/-! The same rules for a word with any tag constraint (`wpts`, `wptsE`: memory an allocator
handed out as plain bytes, such as the arena's node headers): one family over an explicit
constraint (`tptsE`), and the word keeps the constraint it has. -/

theorem wpts_word_inc (p : Ptr) (v : BitVec 64) :
    FTotalTriple (wpts p v) (do let a ← load (BitVec 64) 8 p; store 8 p (a + 1))
      (fun _ => wpts p (v + 1)) := by
  fsym

theorem wpts_packed (p : Ptr) (v : BitVec 64) (s : Size) :
    FTotalTriple (wpts p v) (do let _ ← load Size 8 p; store 8 p s)
      (fun _ => wpts p (Packed.toBits s)) := by
  fsym

theorem wptsE_swap (p : Ptr) (x y : Option Ptr) :
    FTotalTriple (wptsE p x ⋆ aptsE (p.add 8) y)
      (do let a ← load (Option Ptr) 8 p; store 8 (p.add 8) a; store 8 p (none : Option Ptr))
      (fun _ => wptsE p (none : Option Ptr) ⋆ aptsE (p.add 8) x) := by
  fsym

/-! Accesses at an offset next to another word of the block, where a region rule is tried first
(ledger #word-family-views: the words' own rules, not views of the family's). -/

theorem store_beside_aptsE (p : Ptr) (x y z : Option Ptr) :
    FTotalTriple (aptsE p x ⋆ aptsE (p.add 8) y) (store 8 (p.add 8) z)
      (fun _ => aptsE p x ⋆ aptsE (p.add 8) z) := by
  fsym

theorem store_beside_wpts (p : Ptr) (x y z : BitVec 64) :
    FTotalTriple (wpts p x ⋆ wpts (p.add 8) y) (store 8 (p.add 8) z)
      (fun _ => wpts p x ⋆ wpts (p.add 8) z) := by
  fsym

theorem store_beside_packed (p : Ptr) (x y : BitVec 64) (s : Size) :
    FTotalTriple (apts p x ⋆ apts (p.add 8) y) (store 8 (p.add 8) s)
      (fun _ => apts p x ⋆ apts (p.add 8) (Packed.toBits s)) := by
  fsym

theorem store_beside_bytes (p : Ptr) (x y z : Option Ptr) (cs : Array Byte) (hc : cs.size = 8)
    (hz : Enc.decode cs = pure z) :
    FTotalTriple (wptsE p x ⋆ wptsE (p.add 8) y) (storeBytes (p.add 8) 8 cs)
      (fun _ => wptsE p x ⋆ wptsE (p.add 8) z) := by
  fsym

theorem load_beside_wptsE (p : Ptr) (x y : Option Ptr) :
    FTotalTriple (wptsE p x ⋆ wptsE (p.add 8) y) (load (Option Ptr) 8 (p.add 8))
      (fun r => ⟪r = y⟫ ⋆ wptsE p x ⋆ wptsE (p.add 8) y) := by
  fsym

theorem load_beside_packed (p : Ptr) (x y : BitVec 64) :
    FTotalTriple (wpts p x ⋆ wpts (p.add 8) y) (load Size 8 (p.add 8))
      (fun r => ⟪r = Packed.ofBits y⟫ ⋆ wpts p x ⋆ wpts (p.add 8) y) := by
  fsym

/-! A packed struct's bits (ledger #packed-bits-steps): its encoding's size is its bits'
(`reduceEncodeVia`), and a `fromInt` (`Packed.ofBits?` of valid bits) is a step
(`packedOfBits_step`). -/

/-- The bytes of a symbolic packed value: 8. -/
theorem packed_encode_size (s : Size) : (Enc.encode s).size = 8 := by
  fsym_arith

/-- Bits as a packed value. -/
theorem packed_ofBits (P : FAssn) (b : BitVec 64) :
    FTotalTriple P (StateT.lift (Packed.ofBits? (α := Size) b) : MemM Size)
      (fun r => ⟪r = Packed.ofBits b⟫ ⋆ P) := by
  fsym

/-- A pointer load next to a word (ledger #rule-instances-first): the packed load rules
(`[Packed T 64]`) have no `Packed Ptr 64` and are dropped before their precondition is planned
through views. The trace says so: the cost of the plan alone (about 5% of this walk) is no test. -/
theorem ptr_beside_word (p q : Ptr) (v : BitVec 64) (x : Ptr) :
    FTotalTriple (wpts q v ⋆ up (pts p 8 x)) (load Ptr 8 p)
      (fun r => ⟪r = x⟫ ⋆ wpts q v ⋆ up (pts p 8 x)) := by
  run_tac
    let old ← Lean.getTraceState
    Lean.withOptions (·.setBool `trace.fsym true) do
      Lean.Elab.Tactic.evalTactic (← `(tactic| fsym))
    let log ← (← Lean.getTraces).toList.mapM (·.msg.toString)
    Lean.setTraceState old
    unless log.any (·.endsWith "wpts_loadPacked: no instance") do
      throwError "the packed load rule is not dropped for its instance"

end SepAuto.AtomicPlain
