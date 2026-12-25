import AllocArena.ArenaFixedLinux
import ZigLean.Sep.Core.Conc

/-!
# The sessions run (`check.sh`)

The translated sessions of `session.zig` on the first schedule, equal to their native runs
(`native_session.zig`, `expected-session.txt`): over the arena and over the fixed buffer itself, when neither
request, one request and both requests get their memory. What a session leaves: no stack slot or mapping, and
the arena's child with its whole buffer back.

The wrong clients: a read after the reset is illegal, a block of the arena given to another allocator stops that
allocator's `free`, and without `deinit` the arena's page stays mapped.
-/

namespace Session.Eval

open Zig AllocArena.ArenaFixedLinux

def run {α : Type} (main : ConcM Tgt α) : Except String (α × Mem) :=
  match (Sched.run ⟨.any, .available⟩ dispatch 100000 (fun _ => 0) main (mem0 .fresh #[])).run with
  | some (.ok r) => .ok r
  | some (.error e) => .error s!"fail {repr e}"
  | none => .error "diverge"

def result (main : ConcM Tgt (BitVec w)) : String :=
  match run main with
  | .ok (v, _) => s!"ok {v.toHex}"
  | .error e => e

/-- The blocks that a run made and did not end. -/
def leaked (main : ConcM Tgt α) : Except String (List BlockKind) :=
  (run main).map fun (_, m) => ((m.blocks.toList.drop globals0.length).filter (·.live)).map (·.kind)

/-- The bytes in use of `session_fixed` (its `end_index`) after a run. -/
def childUsed (main : ConcM Tgt α) : Except String (Option Nat) :=
  (run main).map fun (_, m) => m.blocks[21]?.bind fun b =>
    match (Enc.decode (α := BitVec 64) (b.bytes.extract 0 8)).run with
    | some (.ok n) => some n.toNat
    | _ => none

#guard [0, 32, 64, 100, 120, 5000].map (fun cap => (result (session_arena_session 7 cap), result (session_arena_session_fixed 7 cap))) =
  [("ok 00000007ffffffff", "ok 00000000ffffffff"), ("ok 00000007ffffffff", "ok 000000000009ffff"),
    ("ok 00000007ffffffff", "ok 000000000009000f"), ("ok 00000007ffffffff", "ok 000000000009000f"),
    ("ok 000000070009000f", "ok 000000000009000f"), ("ok 000000070009000f", "ok 000000000009000f")]

-- The arena's child has back what it gave; its `end_index` keeps the 2 bytes that align the first node
-- (the buffer is at an address `8 n + 6` here): `FixedBufferAllocator.free` does not return padding.
#guard [0, 100, 120, 5000].map (fun cap => match leaked (session_arena_session 7 cap), childUsed (session_arena_session 7 cap) with
  | .ok [], .ok (some n) => n
  | _, _ => 1000) = [0, 0, 2, 2]

/-! ## The kernel's runs -/

/-- The outcome of a run in the caller's thread and the kinds of the blocks that it left. -/
def outcome (main : ConcM Tgt α) : Option (Except Error (α × List BlockKind)) :=
  ((Sched.soloRun 1000 main).run (mem0 .fresh #[])).run.map fun r =>
    r.map fun (v, m) => (v, ((m.blocks.toList.drop globals0.length).filter (·.live)).map (·.kind))

set_option maxRecDepth 100000

-- The kernel does not compute a loop; the `zig_run` set unfolds each one the run reaches (docs/proof-tools.md).
/-- **Use after reset**: the read of a block that the reset ended is illegal. -/
theorem stale_illegal : outcome (session_arena_stale 3) = some (.error .illegal) := by
  unfold outcome session_arena_stale
  iterate 5 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

/-- **A block of the arena given to another allocator**: that allocator's `free` stops at its ownership check. -/
theorem cross_free_stops : outcome (session_arena_cross_free 3) = some (.error .unreachable) := by
  unfold outcome session_arena_cross_free
  iterate 5 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

/-- With `deinit` the arena's page is unmapped. -/
theorem close_ends : outcome (session_arena_close 3 true) = some (.ok (3, [])) := by
  unfold outcome session_arena_close
  iterate 5 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

/-- **A leak past the end**: without `deinit` the arena's page stays mapped. -/
theorem unclosed_leaks : outcome (session_arena_close 3 false) = some (.ok (3, [.mapped 0])) := by
  unfold outcome session_arena_close
  iterate 5 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

end Session.Eval
