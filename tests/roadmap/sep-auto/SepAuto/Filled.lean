import ZigLean.Sep.Fsym.AutoAll
import ZigLean.Sep.Mem.ArrRegion
import ZigLean.Sep.Mem.Items

/-!
# `fsym` with array values read and written by item

Library-only examples: an `undefined` array filled in order, each item from an earlier one
(`FirstItems`, `Mem/Items.lean`), also through a copy of the whole array (`Mem/ItemCopy.lean`), as an array
value at its end (`EUpd.region_firstItems`); an owned
`[n]T` read and written at an index that the code computes (`vector_loadElem`, `vector_storeElem`,
`Mem/Typed.lean`) and at literal ones (`vectorGetSet`, `Mem/EncViews.lean`); a block assigned whole
(`store_value`), some bytes of a buffer read as one array (`arr_loadVecAt`, `Mem/ArrVec.lean`), and a buffer
filled by `@memcpy` and `@memset` (`memcpyFill`, `memsetFill`, `Mem/ArrRegion.lean`).
-/

namespace SepAuto.Filled

open Zig Zig.FAssn Zig.Auto

variable (p : Ptr) (A S : Nat) (K : BlockKind)

/-- `w[i] = w[i - 1]`. -/
def copyLast (i : BitVec 64) : MemM Unit := do
  let j ← Zig.sub false i 1
  let x ← Zig.load (BitVec 32) 4 (p.elem 4 j)
  Zig.store 4 (p.elem 4 i) x

/-- One step of the filling loop: item `i` from item `i - 1`. The items from `i` on may be undefined. -/
theorem copyLast_total (i : BitVec 64) (x : BitVec 32) (h0 : 0 < i.toNat) (h : i.toNat < 16) :
    FTotalTriple (FAssn.ex fun ws : Array Byte => ⟪ws.size = 64 ∧ FirstItems (fun _ => x) ws i.toNat⟫ ⋆
        up (regionIn p A S K 4 ws)) (copyLast p i)
      (fun _ => FAssn.ex fun ws : Array Byte => ⟪ws.size = 64 ∧ FirstItems (fun _ => x) ws (i.toNat + 1)⟫ ⋆
        up (regionIn p A S K 4 ws)) := by
  unfold copyLast
  fsym

/-- `w[i] = w[i - 1]` as Zig 0.14.1 and 0.15.2 lower it: the item of a copy of the whole array
(`regionLoadCopy`, `copiedItemFirst`, `Mem/ItemCopy.lean`). -/
def copyLastWhole (i : BitVec 64) : MemM Unit := (do
  let w ← Zig.callM (Zig.loadCopy (Vector (BitVec 32) 16) 64 4 p
    (Zig.Bytes.Copy.items 16 4 (Zig.Bytes.Copy.leaf (BitVec 32))))
  let j ← Zig.sub false i 1
  let x ← Zig.callR (Zig.Bytes.item (BitVec 32) w 16 4 j >>= fun bs => Zig.Bytes.get (BitVec 32) bs 0)
  Zig.callM (Zig.store 4 (p.elem 4 i) x) : Zig.MM Unit Unit).run' ()

/-- The same step of the filling loop. -/
theorem copyLastWhole_total (i : BitVec 64) (x : BitVec 32) (h0 : 0 < i.toNat) (h : i.toNat < 16) :
    FTotalTriple (FAssn.ex fun ws : Array Byte => ⟪ws.size = 64 ∧ FirstItems (fun _ => x) ws i.toNat⟫ ⋆
        up (regionIn p A S K 4 ws)) (copyLastWhole p i)
      (fun _ => FAssn.ex fun ws : Array Byte => ⟪ws.size = 64 ∧ FirstItems (fun _ => x) ws (i.toNat + 1)⟫ ⋆
        up (regionIn p A S K 4 ws)) := by
  unfold copyLastWhole
  fsym

set_option linter.unusedVariables false in
/-- Rejected: an item of the copy that may be undefined. -/
example (i : BitVec 64) (x : BitVec 32) (ws : Array Byte) (hs : ws.size = 64) (h : i.toNat < 16)
    (hf : FirstItems (fun _ => x) ws i.toNat) : True := by
  fail_if_success
    have : FTotalTriple (up (regionIn p A S K 4 ws))
        ((do let w ← Zig.callM (Zig.loadCopy (Vector (BitVec 32) 16) 64 4 p
               (Zig.Bytes.Copy.items 16 4 (Zig.Bytes.Copy.leaf (BitVec 32))))
             Zig.callR (Zig.Bytes.item (BitVec 32) w 16 4 i >>= fun bs => Zig.Bytes.get (BitVec 32) bs 0) :
          Zig.MM Unit (BitVec 32)).run' ())
        (fun _ => up (regionIn p A S K 4 ws)) := by fsym; done
  trivial

/-- At the end of the loop the region is an array value. -/
theorem filled_total (x : BitVec 32) :
    FTotalTriple (FAssn.ex fun ws : Array Byte => ⟪ws.size = Enc.size (BitVec 32) * 16 ∧ FirstItems (fun _ => x) ws 16⟫ ⋆
        up (regionIn p A S K 4 ws)) (pure ())
      (fun _ => up (pts p 4 (Vector.ofFn (n := 16) fun _ => x))) := by
  have hu : ∀ ws, FirstItems (fun _ => x) ws 16 → ws.size = Enc.size (BitVec 32) * 16 →
      EUpd (up (regionIn p A S K 4 ws)) (up (pts p 4 (Vector.ofFn (n := 16) fun _ => x))) :=
    fun _ h hs => .region_firstItems h hs rfl
  fsym [hu]

/-- Four bytes of a buffer as one `[4]u8`, as `std.mem.readInt` reads them. -/
def four (i : BitVec 64) : MemM (Vector (BitVec 8) 4) :=
  Zig.load (Vector (BitVec 8) 4) 1 (p.elem 1 i)

theorem four_total (i : BitVec 64) (bs : List (BitVec 8)) (h : i.toNat + 4 ≤ bs.length) :
    FTotalTriple (up (arr p bs)) (four p i) (fun r => ⟪r = itemsAt bs i.toNat 4 h⟫ ⋆ up (arr p bs)) := by
  unfold four
  fsym

/-- `v[i] += 1`, at an index the caller gives. -/
def bump (i : BitVec 64) : MemM Unit := do
  let x ← Zig.load (BitVec 32) 4 (p.elem 4 i)
  Zig.store 4 (p.elem 4 i) (addWrap x 1)

theorem bump_total (i : BitVec 64) (v : Vector (BitVec 32) 8) (h : i.toNat < 8) :
    FTotalTriple (up (pts p 4 v)) (bump p i) (fun _ => up (pts p 4 (v.set i.toNat (addWrap v[i.toNat] 1)))) := by
  unfold bump
  fsym

/-- `v[2] = x`, then `v[2]` and `v[5]`: the stored value, and the item as it was. -/
def literal (x : BitVec 32) : MemM (BitVec 32 × BitVec 32) := do
  Zig.store 4 (p.elem 4 2) x
  let a ← Zig.load (BitVec 32) 4 (p.elem 4 2)
  let b ← Zig.load (BitVec 32) 4 (p.elem 4 5)
  pure (a, b)

theorem literal_total (x : BitVec 32) (v : Vector (BitVec 32) 8) :
    FTotalTriple (up (pts p 4 v)) (literal p x) (fun r => ⟪r = (x, v[5])⟫ ⋆ up (pts p 4 (v.set 2 x))) := by
  unfold literal
  fsym

/-- A local array assigned whole, then one item of it read. -/
def assign (v : Vector (BitVec 32) 8) : MemM (BitVec 32) := do
  Zig.store 4 p v
  Zig.load (BitVec 32) 4 (p.elem 4 3)

theorem assign_total (v : Vector (BitVec 32) 8) (h : (A + p.off.toNat) % 4 = 0) :
    FTotalTriple (up (bytesAt p A 32 .stack (Array.replicate 32 .undef))) (assign p v)
      (fun r => ⟪r = v[3]⟫ ⋆ up (pts p 4 v)) := by
  have := lawfulEnc_vector (α := BitVec 32) 8
  unfold assign
  fsym [FTotalTriple.store_value]

/-- `@memcpy(buf[0..n], src[0..n]); @memset(buf[n..], 0);` for a `[64]u8`. -/
def copyPad (s : Ptr) (n : BitVec 64) : MemM Unit := do
  Zig.memcpy 1 1 1 (p.elem 1 (0 : BitVec 64)) s n n
  let r ← Zig.sub false (64 : BitVec 64) n
  Zig.memset (α := BitVec 8) 1 (p.elem 1 n) r (some 0)

/-- What the caller says about the filled bytes: all of `bs`, then `m` zeros. -/
@[local fsym] theorem padded {bs : List (BitVec 8)} {bd : Array Byte} {i k r m : Nat}
    (h : Filled bd ([] ++ (bs.drop i).take k ++ List.replicate r (0 : BitVec 8))) (hi : i = 0) (hk : k = bs.length)
    (hr : r = m) : Filled bd (bs ++ List.replicate m 0) := by
  subst hi hk hr
  simpa using h

/-- A buffer filled in two steps, for every length of the first: `@memcpy` and `@memset` each extend its written part. -/
theorem copyPad_total (s : Ptr) (n : BitVec 64) (bs : List (BitVec 8)) (bd : Array Byte) (hd : bd.size = 64)
    (hn : bs.length = n.toNat) (h : n.toNat ≤ 64) :
    FTotalTriple (up (arr s bs) ⋆ up (regionIn p A S K 1 bd)) (copyPad p s n)
      (fun _ => up (arr s bs) ⋆ FAssn.ex fun bt : Array Byte =>
        ⟪bt.size = 64 ∧ Filled bt (bs ++ List.replicate (64 - n.toNat) (0 : BitVec 8))⟫ ⋆ up (regionIn p A S K 1 bt)) := by
  have h0 : Filled bd ([] : List (BitVec 8)) := .nil
  unfold copyPad
  fsym [FTotalTriple.memcpyFill, FTotalTriple.memsetFill]

end SepAuto.Filled
