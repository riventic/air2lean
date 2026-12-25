import Air2Lean
import Air2Lean.Check
import Air2Lean.Emit
open Lean Air2Lean

/-! Synthetic AIR for the comptime sentinel of a `[:s]u8` (`sentinel_byte`, Zig 0.16.0 on), in the
default allocator mode: the byte is read exactly, the check of a slicing `p[0..n :s]` compares
with it, a slicing whose byte is not in the export is rejected, and a spawned thread's captured
slice has the sentinel that its worker declares. `check.sh` checks the byte in real exports. -/

private def obj := Json.mkObj
private def num (n : Nat) : Json := toJson n
private def ref (n : Nat) := obj [("inst", num n)]
private def intTy (bits : Nat) := obj [("k", .str "int"), ("signed", .bool false),
  ("bits", num bits), ("abi_size", num (Zig.intSize bits)), ("abi_align", num (Zig.intAlign bits))]
private def pointer (size : String) (abiSize : Nat) (sentinel : Bool) (value : Option String) :=
  obj ([("k", .str "ptr"), ("size", .str size), ("const", .bool false),
    ("child", num 1), ("sentinel", .bool sentinel), ("ptr_align", num 1),
    ("abi_size", num abiSize), ("abi_align", num 8)] ++
    (value.toList.map fun s => ("sentinel_byte", .str s)))
private def inst (id : Nat) (tag : String) (ty : Nat) (args : Array Json := #[])
    (extra : List (String × Json) := []) :=
  obj ([("id", num id), ("tag", .str tag), ("ty", num ty), ("args", .arr args)] ++ extra)

/-- `fn cut(p: [*]u8, n: usize) [:s]u8 { return p[0..n :s]; }` without Sema's own sentinel check;
the result's type is a slice with the `sentinel` flag and the `sentinel_byte` `value`. -/
private def input (value : Option String) (sentinel : Bool := true) :=
  obj [("schema", num 11), ("zig_version", .str "0.16.0"), ("name", .str "cut"),
    ("types", .arr #[intTy 64, intTy 8, pointer "slice" 16 sentinel value,
      pointer "many" 8 false none, obj [("k", .str "noreturn")]]),
    ("params", toJson #[3, 0]), ("ret", num 2), ("body", .arr #[
      inst 0 "arg" 3 #[] [("param", num 0)], inst 1 "arg" 0 #[] [("param", num 1)],
      inst 2 "slice" 2 #[ref 0, ref 1], inst 3 "ret" 4 #[ref 2]])]
private def process (j : Json) : Except String Func := do
  let f ← normalize (← Raw.parseFunc j .default)
  check f
  checkProgram #[f]
  pure f
private def get {α : Type} (e : Except String α) : IO α :=
  match e with | .ok a => pure a | .error e => throw (IO.userError e)
private def reject {α : Type} (result : Except String α) (expected : String) : IO Unit := do
  match result with
  | .ok _ => throw (IO.userError s!"accepted negative fixture: {expected}")
  | .error e => unless (e.splitOn expected).length > 1 do
      throw (IO.userError s!"wrong rejection: {e}; expected {expected}")

def main : IO Unit := do
  for value in ["0", "42", "255"] do
    let source := emit #[← get (process (input (some value)))] "Sentinel" ""
    unless (source.splitOn s!"Zig.checkSentinelByte p0 p1 ({value} : BitVec 8)").length > 1 do
      throw (IO.userError s!"emitter lost the explicit comptime sentinel:\n{source}")
  reject (process (input none)) "needs the exported sentinel value"
  reject (process (input (some "256"))) "sentinel_byte must be in 0..255"
  reject (process (input (some "-1"))) "sentinel_byte must be decimal byte text"
  reject (process (input (some "42") (sentinel := false))) "sentinel_byte requires sentinel=true"
  let base ← get (process (input (some "42")))
  let withByte (byte : Option Nat) : Func :=
    { base with layouts := base.layouts.set! 2 { base.layouts[2]! with sentinelByte := byte } }
  let zero := withByte (some 0)
  let legacy := withByte none
  unless !(sameSpawnTy base zero 2 2) && sameSpawnTy base base 2 2 do
    throw (IO.userError "spawned pointer compatibility lost the exact known byte sentinel")
  unless !(sameSpawnTy base legacy 2 2) && !(sameSpawnTy legacy base 2 2) &&
      sameSpawnTy legacy legacy 2 2 do
    throw (IO.userError "spawn compatibility did not distinguish known and missing sentinel metadata")
  -- The public capture checker must apply the same rule, not just the comparison helper.
  let capture (f : Func) : Func := { f with types := f.types.push (.tuple #[2]) }
  let worker (f : Func) : Func := { f with name := "sentinelWorker", params := #[2], ret := 4 }
  let captures : Array Val := #[.void, .agg 5 #[.undef 2]]
  let spawn (caller target : Func) :=
    checkThreadSpawn (capture caller) (worker target) "Thread.spawn" 1 captures
  for (caller, target) in #[(base, zero), (base, legacy), (legacy, base)] do
    reject (spawn caller target) "does not match worker"
  unless (spawn base base).toOption.isSome && (spawn legacy legacy).toOption.isSome do
    throw (IO.userError "rejected equal known or both-missing legacy sentinel captures")
  IO.println "3 explicit sentinel checks emitted; 4 rejections; known spawn sentinel checks"
