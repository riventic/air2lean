import ZigLean.Mem.Alloc
open Zig

/-! Executable regressions for the `std` model's byte `realloc` under a sentinel client. Run with
`lake env lean --run tests/roadmap/sentinel-realloc/Check.lean`; any failed assertion exits
nonzero. They check the memory after the call, which `check.sh`'s native comparison does not
observe: the byte a growth adds is undefined, the old block is dead, and a failed allocation
leaves the old block as it was. -/

private def require (ok : Bool) (what : String) : IO Unit :=
  unless ok do throw (IO.userError s!"sentinel-realloc check failed: {what}")

private def result (f : MemM α) (m : Mem := {}) := (f.run m).run

private def blockOf (m : Mem) (p : Ptr) : Option Block := p.block.bind (m.blocks[·]?)

private def illegal (f : MemM α) (m : Mem := {}) : Bool := match result f m with
  | some (.error .illegal) => true
  | _ => false

/-- `source.zig`'s `resize` over the model: `realloc` of the absorbed `len + 1`-byte buffer to
`n + 1` bytes, then the sentinel at `n`. Only for an `n` below `2 ^ 64 - 1`: the ReleaseSafe
overflow panic of `n + 1` is the translated code's, not repeated here. -/
private def resizeSentinel (s : Slice) (n : BitVec 64) : MemM (Except ErrName Slice) := do
  match ← Allocator.realloc {} ⟨s.ptr, s.len + 1⟩ (n + 1) with
  | .error e => pure (.error e)
  | .ok g =>
    store 1 (g.ptr.add n.toNat) (0 : BitVec 8)
    pure (.ok ⟨g.ptr, n⟩)

/-- A one-byte frame, then `ab` with sentinel 0, reallocated to `n`. -/
private def grow (n : BitVec 64) : MemM (Ptr × Slice × Except ErrName Slice) := do
  let frame ← match ← Allocator.alloc {} 1 1 1 with
    | .ok f => pure f.ptr | .error _ => throw .illegal
  store 1 frame (41#8)
  let s ← match ← Allocator.allocSentinel {} 2 0 with
    | .ok s => pure s | .error _ => throw .illegal
  store 1 s.ptr (0x61#8)
  store 1 (s.ptr.add 1) (0x62#8)
  let r ← resizeSentinel s n
  pure (frame, s, r)

/-- The growth to 4 under the failure indices `failures` (the realloc's allocation is attempt 2,
after the frame and the buffer). -/
private def checkGrow (failures : List Nat := []) : IO Unit := do
  let what := if failures.isEmpty then "grow" else "failed grow"
  let m0 : Mem := { allocPolicy := { failures } }
  match result (grow 4) m0 with
  | some (.ok ((frame, s, r), m)) =>
    require ((blockOf m frame).map (·.bytes) == some #[.int 41]) s!"{what}: frame"
    match r with
    | .ok g =>
      require failures.isEmpty s!"{what}: the failing allocation succeeded"
      let some blk := blockOf m g.ptr | throw (IO.userError "no block")
      -- Payload, retained old sentinel byte, undefined growth, new sentinel at the new length.
      require (g.len == 4 && blk.live &&
        blk.bytes == #[.int 0x61, .int 0x62, .int 0, .undef, .int 0]) s!"{what}: grown bytes"
      -- The model's realloc never grows in place: a new block, and the old one freed.
      require (!(g.ptr == s.ptr) && !((blockOf m s.ptr).map (·.live)).getD true)
        s!"{what}: old block freed"
      -- Release of the whole buffer, including its sentinel, leaves only the frame.
      match result (Allocator.freeSentinel {} 1 g) m with
      | some (.ok ((), m')) =>
        require ((m'.blocks.filter (·.live)).size == 1) s!"{what}: whole release"
      | _ => throw (IO.userError "release failed")
      -- Releasing only the payload of the reallocated buffer is illegal.
      require (illegal (Allocator.free {} 1 g) m) s!"{what}: payload-only free"
    | .error e =>
      require (!failures.isEmpty && e == "OutOfMemory") s!"{what}: unexpected failure"
      let some blk := blockOf m s.ptr | throw (IO.userError "no block")
      require (blk.live && blk.bytes == #[.int 0x61, .int 0x62, .int 0])
        s!"{what}: failure keeps the original bytes and sentinel"
  | some (.error e) => throw (IO.userError s!"{what}: grow errored: {repr e}")
  | none => throw (IO.userError s!"{what}: grow did not return")

/-- Reallocating the payload without its sentinel byte is not a whole-block request. -/
private def payloadOnly : MemM Unit := do
  match ← Allocator.allocSentinel {} 3 0 with
  | .error _ => pure ()
  | .ok s => let _ ← Allocator.realloc {} s 5; pure ()

def main : IO Unit := do
  checkGrow
  checkGrow [2]
  require (illegal payloadOnly) "payload-only realloc"
  IO.println "sentinel-realloc model checks passed: grow, failed grow, payload-only"
