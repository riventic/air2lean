import ZigLean.Env.Linux
import ZigLean.Mem.Null
import ZigLean.Mem.Thread

/-! Small execution checks of the registry models. Two disjoint ranges of one buffer,
separated by an empty vector, exercise partial transfers in both directions. -/
namespace Iovec
open Zig Zig.Env Zig.Env.Linux

private def table : Ptr := ⟨some 0, 0⟩
private def buf : Ptr := ⟨some 1, 0⟩
private def entry (p : Ptr) (n : Nat) : Array Byte :=
  Enc.encode p ++ Enc.encode (BitVec.ofNat 64 n)

private def vectors := entry buf 2 ++ entry Ptr.null 0 ++ entry (buf.add 3) 2

private def memory (entries : Array Byte) : Mem :=
  { blocks := #[⟨entries, 8, .heap, true, 4096⟩,
                ⟨received [1, 2, 3, 4, 5], 1, .heap, true, 8192⟩]
    host := { ops := { Ops.closedAll with
      isOpen := fun _ h => h == 7
      write := fun hist h bytes => (.ok 3, .write h bytes :: hist)
      read := fun hist h n => (.ok [9, 8, 7], .read h n :: hist) } } }

private def checkTransfer (op : MemM (BitVec 64)) (request : Req) (event : Event)
    (expected : List UInt8) : Bool :=
  match op (memory vectors) with
  | some (.ok (n, m)) =>
    n == 3 && decide (m.host.env = [request]) && decide (m.host.log = [event]) &&
      m.blocks[1]?.any (fun b => b.bytes == received expected)
  | _ => false

#guard checkTransfer (writev (7, table, 3)) (.write 7 [1, 2, 4, 5]) (.wrote 7 [1, 2, 4]) [1, 2, 3, 4, 5]
#guard checkTransfer (readv (7, table, 3)) (.read 7 4) (.received 7 [9, 8, 7]) [9, 8, 3, 7, 5]

private def rejected (op : MemM (BitVec 64)) (entries : Array Byte) : Bool :=
  match op (memory entries) with
  | some (.error .illegal) => true
  | _ => false

-- A zero transfer neither calls the host nor dereferences a base.
private def skipped (op : MemM (BitVec 64)) : Bool :=
  match op (memory (entry Ptr.null 0)) with
  | some (.ok (n, m)) => n == 0 && m.host.env.isEmpty && m.host.log.isEmpty
  | _ => false

#guard skipped (readv (7, Ptr.null, 0))
#guard skipped (writev (7, table, 1))
-- A readable, all-empty table would succeed if the vector count check were missing.
#guard rejected (writev (7, table, 1025)) (Array.replicate 1025 (entry Ptr.null 0)).flatten
#guard rejected (writev (7, table, 1)) (entry buf 2)
#guard rejected (readv (7, table, 1)) (entry buf (2 ^ 63))
-- Every individual length fits. Their sum would wrap a 64-bit result to zero.
#guard rejected (readv (7, table, 3)) (entry buf iovByteLimit ++ entry buf iovByteLimit ++ entry buf 2)
-- The host returned more than requested. Never claim that all three bytes were stored.
#guard rejected (readv (7, table, 1)) (entry buf 2)

/-! ENV-03: `readv` records a write of every iovec's whole range before the request. -/

/-- Two threads, neither synchronized with the other: `x` in thread 1, then `y` in thread 2. -/
private def par (x y : MemM Unit) : MemM Unit := do
  discard Thread.fork
  discard Thread.fork
  modify ({ · with current := 1 }); x
  modify ({ · with current := 2 }); y

private def accepted (op : MemM Unit) : Bool :=
  match op (memory (entry buf 2 ++ entry (buf.add 3) 2)) with
  | some (.ok _) => true
  | _ => false

private def races (op : MemM Unit) : Bool :=
  match op (memory (entry buf 2 ++ entry (buf.add 3) 2)) with
  | some (.error .illegal) => true
  | _ => false

private def store (i : Int) : MemM Unit := storeBytes (buf.add i) 1 #[.int 9]
private def readTwo : MemM Unit := discard (readv (7, table, 2))

-- The host sends 3 of 4 bytes. A store to the fourth, which `scatter` leaves alone, races too.
#guard races (par readTwo (store 4))
#guard races (par (store 4) readTwo)
-- No iovec names byte 2.
#guard accepted (par readTwo (store 2))
-- A range past the end of its block is no valid request, however few bytes the host sends.
#guard rejected (readv (7, table, 1)) (entry buf 6)

end Iovec
