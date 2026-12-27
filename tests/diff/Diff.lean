import Concurrent
import TestAllocator
import Outcome
import ScheduleSearch
import Lean.Data.Json
import Air2Lean.Air.Json
import ZigLean.Conc.Retarget
import Proofs.Basic.Gen
import Proofs.Recursion.Gen
import Proofs.Options.Gen
import Proofs.Errors.Gen
import Proofs.Floatops.Gen
import Proofs.Floatconv.Gen
import Proofs.Floats.Gen
import Proofs.Variants.Gen
import Proofs.Pointers.Gen
import Proofs.Slices.Gen
import Proofs.Lists.Gen
import Proofs.Threads.Gen
import Proofs.Atomics.Gen
import Proofs.Sync.Gen
import Proofs.Threadsync.Gen
import Proofs.Iogroup.Gen
import Proofs.Vectors.Gen
import Proofs.Asm.Gen
import Proofs.Layout.Gen

/-!
# Differential-test Lean-side runner

Companion to `tests/diff/<ex>/harness.zig` (docs/generated-code.md names the functions per
example). Reads the same `tests/diff/<ex>/inputs/<fn>.jsonl` files
(tests/diff/gen_inputs.zig), calls the generated `<Ex>.<fn>`, and writes
`tests/diff/out/lean/<ex>/<fn>.jsonl`: one line per input, one of `{"ok": v}` /
`{"fail": "<error>"}` / `{"diverge": true}` (the legacy `none` wire shape; the typed sidecar reports bounded no-result).

A `u64`/`usize` `ok` value (`sum`, `totalWeightedTardiness`, the options functions) is quoted
as a decimal string for JS-safety, matching common.zig's `renderPayload`. `isEven`/`isOdd`
return `Bool`, rendered as `0`/`1`. An optional renders as `null` or its value, an error union
as `{"err":"Name"}` or its value. A float leaf (`floatops`, `floatconv`, `floats`) renders as
`"nan"` (any NaN) or `"0x"` + zero-padded lowercase hex of its bits (docs/floats.md); a
`[]const f64` argument (`dot`) is a JSON array of such tokens, and a `u64`/`i64`/`u128`
argument (the int-to-float conversions) is a quoted decimal string, the input-side mirror of
the `u64`/`usize` output-quoting rule above.

This tool has no external user, only its own generator and this file as producer/consumer — a
parse failure here is a bug in one of the two, not bad data, so it fails loudly (`IO.userError`)
rather than skipping a line.

Run: `lake exe difftest` from `tests/diff/` (its own Lake package, see lakefile.toml), or via
`scripts/diff.sh` from the repo root.
-/

open Lean (Json)
open DiffOutcome (Observation ReturnedError)

/-! ## Asm

`Proofs/Asm/Gen.lean`'s asm blocks are defined functions over the x86_64 instruction model
(`Asm.airIsa_*`, `ZigLean/Isa/X86.lean`; A02 decision 1, premise ASM-07), so the generated
wrappers (`Asm.bswap32`, ...) run as they are: the differential test compares the model's
instruction semantics with `examples/asm/asm.zig`'s real inline asm on the native CPU. Nothing
here stands in for an instruction (the earlier `@[extern]` archive of Zig builtins and its
`@[csimp]` redirection by `sorry` are gone). -/

namespace DiffTest

def orFail {α : Type} (r : Except String α) (ctx : String) : IO α :=
  match r with
  | .ok v => pure v
  | .error e => throw (IO.userError s!"{ctx}: {e}")

/-- Every Zig `uN`/`iN` param is a `BitVec N` (docs/generated-code.md); signedness only affects
which two's-complement value a JSON int denotes, not the Lean type. `BitVec.ofInt` wraps either
sign into that representation, so this one helper covers both. -/
def bv (n : Nat) (i : Int) : BitVec n := BitVec.ofInt n i

def getInt (j : Json) : IO Int := orFail j.getInt? "getInt"

def getArr (j : Json) : IO (Array Json) := orFail j.getArr? "getArr"

def getStr (j : Json) : IO String := orFail j.getStr? "getStr"

/-- A diff-protocol float argument: `"0x"` + hex bits, width from `fmt` (docs/floats.md). -/
def getFloat (fmt : Zig.FloatFmt) (j : Json) : IO (Zig.Float fmt) := do
  let s ← getStr j
  let bits ← orFail (Air2Lean.Raw.parseHexNat "diff" fmt.width s) s!"float hex {s}"
  pure (Zig.Float.ofBits (BitVec.ofNat fmt.width bits))

/-- A `u64`/`i64`/`u128` argument: quoted decimal (gen_inputs.zig's rule for any `>= 64`-bit
int argument), the input-side mirror of `natStr`'s `wide` output quoting below. -/
def getWideInt (j : Json) : IO Int := do
  let s ← getStr j
  match s.toInt? with
  | some n => pure n
  | none => throw (IO.userError s!"getWideInt: not an int: {s}")

def hexDigitChar (d : Nat) : Char :=
  if d < 10 then Char.ofNat (d + '0'.toNat) else Char.ofNat (d - 10 + 'a'.toNat)

/-- `n`'s value as exactly `digits` hex digits, most significant first, zero-padded. -/
def natToHex (n digits : Nat) : String :=
  let rec go (n k : Nat) (acc : List Char) : List Char :=
    match k with
    | 0 => acc
    | k + 1 => go (n / 16) k (hexDigitChar (n % 16) :: acc)
  String.ofList (go n digits [])

def getField (j : Json) (k : String) : IO Int := do
  let f ← orFail (j.getObjVal? k) s!"field {k}"
  getInt f

def jobOf (j : Json) : IO Basic.Job := do
  let duration ← getField j "duration"
  let due ← getField j "due"
  let weight ← getField j "weight"
  pure { duration := bv 32 duration, due := bv 32 due, weight := bv 8 weight }

/-- Render a `Zig.Result` outcome as one JSONL line; `payload` renders the `ok` value as
common.zig's `renderPayload` writes it. -/
def renderOk {α : Type} [ReturnedError α] (r : Zig.Result α) (payload : α → String) : Observation :=
  match r.run with
  | none => DiffOutcome.noResult
  | some (.error e) => DiffOutcome.failure e
  | some (.ok v) => {
      line := "{\"ok\":" ++ payload v ++ "}"
      kind := DiffOutcome.valueKind v }

/-- An integer value; `wide`: quoted (u64 results). -/
def natStr {n : Nat} (v : BitVec n) (wide : Bool) : String :=
  if wide then "\"" ++ toString v.toNat ++ "\"" else toString v.toNat

def render {n : Nat} (r : Zig.Result (BitVec n)) (wide : Bool) : Observation :=
  renderOk r (natStr · wide)

/-- A signed integer value (a Zig `iN` result, e.g. `toI32`'s `i32`): two's-complement decoding
of the `BitVec`, matching `renderPayload`'s `{d}` on a signed Zig int. -/
def renderSigned {n : Nat} (r : Zig.Result (BitVec n)) : Observation :=
  renderOk r fun v => toString v.toInt

/-- A `bool` as `0`/`1`. -/
def renderBool (r : Zig.Result Bool) : Observation :=
  renderOk r fun v => if v then "1" else "0"

def optStr {n : Nat} (v : Option (BitVec n)) (wide : Bool) : String :=
  match v with
  | none => "null"
  | some x => natStr x wide

def errStr {n : Nat} (v : Except Zig.ErrName (BitVec n)) (wide : Bool) : String :=
  match v with
  | .error name => "{\"err\":\"" ++ name ++ "\"}"
  | .ok x => natStr x wide

/-- The harness tests a float for NaN with `v != v` (common.zig's `renderPayload`). On an
aarch64 host an `f80` `!=` is compiler_rt's `__nexf2`, which reads a NaN only off the maximum
exponent (`comparef.cmp_f80`): an unnormal or pseudo-denormal renders as its bits there. x87
reads every invalid encoding as a NaN (`Float.isNaN`). The model makes every soft-float `f80` op
on these encodings `.unspecified` (`Zig.Float.softF80Chk`); only a sign-bit op returns one. -/
def softF80Host : Bool :=
  System.Platform.target.startsWith "arm64" || System.Platform.target.startsWith "aarch64"

def renderedNaN {fmt : Zig.FloatFmt} (v : Zig.Float fmt) : Bool :=
  match fmt with
  | .f80 =>
    if softF80Host then
      let n := v.bits.toNat
      (n >>> 64) % 2 ^ 15 == 2 ^ 15 - 1 && n % 2 ^ 64 != 2 ^ 63
    else v.isNaN
  | _ => v.isNaN

/-- A float leaf: `"nan"` (a NaN to the harness's `v != v`, `renderedNaN`) or `"0x"` +
zero-padded lowercase hex of its bits (docs/floats.md; common.zig's `renderPayload` mirrors
this). -/
def floatStr {fmt : Zig.FloatFmt} (v : Zig.Float fmt) : String :=
  if renderedNaN v then "\"nan\"" else "\"0x" ++ natToHex v.bits.toNat (fmt.width / 4) ++ "\""

/-- `?T` for a float `T`: `null` or the payload's own float rendering. -/
def optFloatStr {fmt : Zig.FloatFmt} (v : Option (Zig.Float fmt)) : String :=
  match v with
  | none => "null"
  | some x => floatStr x

/-! ## Per-case CPU budget

A generated function with a `loop` or a recursive call is a `partial_fixpoint`: its compiled code
never stops on an input where the model diverges (a mutant that never advances a loop counter).
Each case therefore runs on its own thread, and the runner stops waiting for it once that thread
has used `caseCpuBudgetNs` of CPU time (`tests/diff/cpuclock/cpuclock.c`). CPU time, not wall-clock
time: a loaded host delays a slow but terminating case without charging it more CPU. The budget
is a fixed count far above every terminating case (the slowest is printed at the end of a run), not
a multiple of the native time: a native case takes microseconds, and the model's cost per native
step differs by orders of magnitude between examples (a schedule search against straight-line
integer code). The model itself has no fuel; the budget bounds only this runner. -/

@[extern "air2lean_thread_handle"] opaque threadHandle : BaseIO UInt64
@[extern "air2lean_thread_cpu_ns"] opaque threadCpuNs (handle : UInt64) : BaseIO UInt64

/-- The model's CPU budget for one case. -/
def caseCpuBudgetNs : UInt64 := 120 * 1000000000

/-- `step` on a dedicated thread, with the CPU time it used, or `none` when that thread used more
than `caseCpuBudgetNs` before it finished. Its thread then keeps running: the caller ends the
process (`processFile`). -/
def withCpuBudget (step : IO Observation) : IO (Option (Observation × UInt64)) := do
  let handle ← IO.Promise.new
  let task ← IO.asTask (prio := .dedicated) do
    let self ← threadHandle
    if (← threadCpuNs self) == UInt64.ofNat (2 ^ 64 - 1) then
      throw (IO.userError "difftest: this host gives no thread CPU clock (tests/diff/cpuclock)")
    handle.resolve self
    let out ← step
    pure (out, ← threadCpuNs self)
  let wait (task : Task (Except IO.Error (Observation × UInt64))) : IO (Observation × UInt64) := do
    match ← IO.wait task with
    | .ok out => pure out
    | .error e => throw e
  -- A failure before the handle resolves (no clock) ends the task without one.
  let worker ← IO.waitAny [handle.result?.map (fun h => some h), task.map (fun _ => none)]
  let some (some thread) := worker | some <$> wait task
  let mut polls := 0
  repeat
    if ← IO.hasFinished task then break
    -- Recheck completion after the clock: an exited thread's clock is gone (UINT64_MAX).
    if (← threadCpuNs thread) > caseCpuBudgetNs && !(← IO.hasFinished task) then return none
    -- A case takes microseconds: yield first, then back off to 50 ms between clock reads.
    IO.sleep (if polls < 64 then 0 else min 50 (polls - 63).toUInt32)
    polls := polls + 1
  some <$> wait task

/-- The functions a run finished (`AIR2LEAN_DIFF_RESUME`, `scripts/diff.sh`). -/
def finishedPath : String := "tests/diff/out/lean/finished.txt"

/-- The slowest case of this run: (CPU ns, `<ex>.<fn> input#<n>`). -/
initialize slowestCase : IO.Ref (UInt64 × String) ← IO.mkRef (0, "")

/-- Read `tests/diff/<ex>/inputs/<name>.jsonl`, write `tests/diff/out/lean/<ex>/<name>.jsonl`:
`step` runs once per non-empty input line and returns the already-rendered output line.

A case that uses up its CPU budget (`withCpuBudget`) is written as `budgetExceeded`, the function
stops there and the process exits with status 3 (its runaway thread cannot be stopped otherwise):
`scripts/diff.sh` runs it again with `AIR2LEAN_DIFF_RESUME=1`, which skips every function listed in
`finishedPath`. The inputs after the overrun stay without a model line (`scripts/diff-report.py`
counts them as not run). -/
def processFile (ex name : String) (step : Json → IO Observation) : IO Unit := do
  let fn := ex ++ "." ++ name
  if (← IO.getEnv "AIR2LEAN_DIFF_RESUME").isSome &&
      (← IO.FS.lines finishedPath).contains fn then return
  let inPath := "tests/diff/" ++ ex ++ "/inputs/" ++ name ++ ".jsonl"
  let outPath := "tests/diff/out/lean/" ++ ex ++ "/" ++ name ++ ".jsonl"
  let raw ← IO.FS.lines inPath
  let overrun ← IO.FS.withFile outPath .write fun h =>
    IO.FS.withFile (outPath ++ ".outcomes") .write fun metadata => do
      let mut index := 0
      for line in raw do
        if line.trimAscii.isEmpty then continue
        index := index + 1
        let recordFailure : IO Unit := metadata.putStrLn
          (({
              line := "{}"
              kind := .inputFailure } : Observation).metadata.compress)
        let j ← match Json.parse line with
          | .ok j => pure j
          | .error e => do
            recordFailure
            throw (IO.userError s!"{ex}.{name}: parse {e}")
        let out ← try
          withCpuBudget (step j)
        catch e =>
          recordFailure
          throw e
        let some (out, cpu) := out | do
          h.putStrLn DiffOutcome.budgetExceeded.line
          metadata.putStrLn DiffOutcome.budgetExceeded.metadata.compress
          IO.eprintln s!"difftest: {fn} input#{index} used up its CPU budget of {caseCpuBudgetNs / 1000000000} s; the function stops here"
          return true
        if cpu > (← slowestCase.get).1 then slowestCase.set (cpu, s!"{fn} input#{index}")
        h.putStrLn out.line
        metadata.putStrLn out.metadata.compress
      return false
  IO.FS.withFile finishedPath .append fun f => f.putStrLn fn
  if overrun then IO.Process.exit 3

def runScale : IO Unit :=
  processFile "basic" "scale" fun j => do
    let items ← getArr j
    let a ← getInt items[0]!
    let b ← getInt items[1]!
    pure (render (Basic.scale (bv 32 a) (bv 8 b)) false)

def runClampAdd : IO Unit :=
  processFile "basic" "clampAdd" fun j => do
    let items ← getArr j
    let a ← getInt items[0]!
    let b ← getInt items[1]!
    pure (render (Basic.clampAdd (bv 16 a) (bv 16 b)) false)

def runAbsDiff : IO Unit :=
  processFile "basic" "absDiff" fun j => do
    let items ← getArr j
    let a ← getInt items[0]!
    let b ← getInt items[1]!
    pure (render (Basic.absDiff (bv 32 a) (bv 32 b)) false)

def runTardiness : IO Unit :=
  processFile "basic" "tardiness" fun j => do
    let items ← getArr j
    let a ← getInt items[0]!
    let b ← getInt items[1]!
    pure (render (Basic.tardiness (bv 32 a) (bv 32 b)) false)

def runWeightedTardiness : IO Unit :=
  processFile "basic" "weightedTardiness" fun j => do
    let items ← getArr j
    let job ← jobOf items[0]!
    let start ← getInt items[1]!
    pure (render (Basic.weightedTardiness job (bv 32 start)) false)

def runSum : IO Unit :=
  processFile "basic" "sum" fun j => do
    let items ← getArr j
    let xsJson ← getArr items[0]!
    let xs ← xsJson.mapM fun v => return bv 32 (← getInt v)
    pure (render (Basic.sum xs) true)

/-- A function over a `[]const T` that only reads it: its translation takes the items if it reads
them as wholes, and the slice and the memory if it reads a part of one in place (`jobs[i].duration`
in 0.16.0 and later). A check tree holds either translation. -/
class OnItems (F T : Type) (β : outParam Type) where
  run : F → Array T → IO (Zig.Result β)

instance {T β : Type} : OnItems (Array T → Zig.Result β) T β := ⟨fun f items => pure (f items)⟩

/-- The items are the one block of the memory, 16-byte aligned as in `memOf`. -/
instance {T β : Type} [Zig.Enc T] : OnItems (Zig.Slice → Zig.MemM β) T β where
  run f items := do
    let act : Zig.MemM Zig.Slice := do
      let p ← Zig.alloc .stack (Zig.Enc.size T * items.size) 16
      Zig.storeBytes p 1 (items.flatMap Zig.Enc.encode)
      pure ⟨p, bv 64 items.size⟩
    match (act.run (Zig.Mem.ofGlobals .fresh [])).run with
    | some (.ok (xs, m)) => pure (Prod.fst <$> (f xs).run m)
    | _ => throw (IO.userError "OnItems: cannot make the items")

def runTotalWeightedTardiness : IO Unit :=
  processFile "basic" "totalWeightedTardiness" fun j => do
    let items ← getArr j
    let jobsJson ← getArr items[0]!
    let jobs ← jobsJson.mapM jobOf
    pure (render (← OnItems.run Basic.totalWeightedTardiness jobs) true)

def runClassify : IO Unit :=
  processFile "basic" "classify" fun j => do
    let items ← getArr j
    let x ← getInt items[0]!
    pure (render (Basic.classify (bv 8 x)) false)

def runGcd : IO Unit :=
  processFile "recursion" "gcd" fun j => do
    let items ← getArr j
    let a ← getInt items[0]!
    let b ← getInt items[1]!
    pure (render (Recursion.gcd (bv 32 a) (bv 32 b)) false)

def runIsEven : IO Unit :=
  processFile "recursion" "isEven" fun j => do
    let items ← getArr j
    let n ← getInt items[0]!
    pure (renderBool (Recursion.isEven (bv 32 n)))

def runIsOdd : IO Unit :=
  processFile "recursion" "isOdd" fun j => do
    let items ← getArr j
    let n ← getInt items[0]!
    pure (renderBool (Recursion.isOdd (bv 32 n)))

def runFact : IO Unit :=
  processFile "recursion" "fact" fun j => do
    let items ← getArr j
    let n ← getInt items[0]!
    pure (render (Recursion.fact (bv 32 n)) false)

/-- `(xs, x)` inputs of the options functions. -/
def xsAndX (j : Json) : IO (Array (BitVec 32) × BitVec 32) := do
  let items ← getArr j
  let xs ← (← getArr items[0]!).mapM fun v => return bv 32 (← getInt v)
  pure (xs, bv 32 (← getInt items[1]!))

def runFind : IO Unit :=
  processFile "options" "find" fun j => do
    let (xs, x) ← xsAndX j
    pure (renderOk (Options.find xs x) (optStr · true))

def runFindOr : IO Unit :=
  processFile "options" "findOr" fun j => do
    let (xs, x) ← xsAndX j
    pure (render (Options.findOr xs x) true)

def runFirstIndexPlusOne : IO Unit :=
  processFile "options" "firstIndexPlusOne" fun j => do
    let (xs, x) ← xsAndX j
    pure (render (Options.firstIndexPlusOne xs x) true)

def runParseDigit : IO Unit :=
  processFile "errors" "parseDigit" fun j => do
    let items ← getArr j
    let c ← getInt items[0]!
    pure (renderOk (Errors.parseDigit (bv 8 c)) (errStr · false))

def runSumDigits : IO Unit :=
  processFile "errors" "sumDigits" fun j => do
    let items ← getArr j
    let s ← (← getArr items[0]!).mapM fun v => return bv 8 (← getInt v)
    pure (renderOk (Errors.sumDigits s) (errStr · false))

def runDigitOrZero : IO Unit :=
  processFile "errors" "digitOrZero" fun j => do
    let items ← getArr j
    let c ← getInt items[0]!
    pure (render (Errors.digitOrZero (bv 8 c)) false)

/-- `sel a b c` shared shape of `op16`/`op32`/`op64`/`op80`/`op128` (`examples/floatops`): a
`u8` opcode plus three same-format float operands (unused ones filled with `0`, gen_inputs.zig).
Memory functions, because a transcendental call reads the oracle: with no words every call is the
routine that the operation names (`Zig.LibmImpl.pick_zero`). -/
def runFloatOp (fmt : Zig.FloatFmt) (name : String)
    (f : BitVec 8 → Zig.Float fmt → Zig.Float fmt → Zig.Float fmt → Zig.MemM (Zig.Float fmt)) :
    IO Unit :=
  processFile "floatops" name fun j => do
    let items ← getArr j
    let sel ← getInt items[0]!
    let a ← getFloat fmt items[1]!
    let b ← getFloat fmt items[2]!
    let c ← getFloat fmt items[3]!
    pure (renderOk ((f (bv 8 sel) a b c).run' (Floatops.mem0 .fresh #[])) floatStr)

def runOp16 : IO Unit := runFloatOp .f16 "op16" Floatops.op16
def runOp32 : IO Unit := runFloatOp .f32 "op32" Floatops.op32
def runOp64 : IO Unit := runFloatOp .f64 "op64" Floatops.op64
def runOp80 : IO Unit := runFloatOp .f80 "op80" Floatops.op80
def runOp128 : IO Unit := runFloatOp .f128 "op128" Floatops.op128

def runCmp64 : IO Unit :=
  processFile "floatops" "cmp64" fun j => do
    let items ← getArr j
    let a ← getFloat .f64 items[0]!
    let b ← getFloat .f64 items[1]!
    pure (render (Floatops.cmp64 a b) false)

def runDivExact64 : IO Unit :=
  processFile "floatops" "divExact64" fun j => do
    let items ← getArr j
    let a ← getFloat .f64 items[0]!
    let b ← getFloat .f64 items[1]!
    pure (renderOk (Floatops.divExact64 a b) floatStr)

def runToI32 : IO Unit :=
  processFile "floatconv" "toI32" fun j => do
    let items ← getArr j
    let x ← getFloat .f64 items[0]!
    pure (renderSigned (Floatconv.toI32 x))

def runToU64 : IO Unit :=
  processFile "floatconv" "toU64" fun j => do
    let items ← getArr j
    let x ← getFloat .f32 items[0]!
    pure (render (Floatconv.toU64 x) true)

def runToByte : IO Unit :=
  processFile "floatconv" "toByte" fun j => do
    let items ← getArr j
    let x ← getFloat .f32 items[0]!
    pure (render (Floatconv.toByte x) false)

def runFromI64 : IO Unit :=
  processFile "floatconv" "fromI64" fun j => do
    let items ← getArr j
    let x ← getWideInt items[0]!
    pure (renderOk (Floatconv.fromI64 (bv 64 x)) floatStr)

def runFromU128 : IO Unit :=
  processFile "floatconv" "fromU128" fun j => do
    let items ← getArr j
    let x ← getWideInt items[0]!
    pure (renderOk (Floatconv.fromU128 (bv 128 x)) floatStr)

def runF64ToF16 : IO Unit :=
  processFile "floatconv" "f64ToF16" fun j => do
    let items ← getArr j
    let x ← getFloat .f64 items[0]!
    pure (renderOk (Floatconv.f64ToF16 x) floatStr)

def runF16ToF128 : IO Unit :=
  processFile "floatconv" "f16ToF128" fun j => do
    let items ← getArr j
    let x ← getFloat .f16 items[0]!
    pure (renderOk (Floatconv.f16ToF128 x) floatStr)

def runF80ToF64 : IO Unit :=
  processFile "floatconv" "f80ToF64" fun j => do
    let items ← getArr j
    let x ← getFloat .f80 items[0]!
    pure (renderOk (Floatconv.f80ToF64 x) floatStr)

def runBits32 : IO Unit :=
  processFile "floatconv" "bits32" fun j => do
    let items ← getArr j
    let x ← getFloat .f32 items[0]!
    pure (render (Floatconv.bits32 x) false)

def runOfBits64 : IO Unit :=
  processFile "floatconv" "ofBits64" fun j => do
    let items ← getArr j
    let x ← getWideInt items[0]!
    pure (renderOk (Floatconv.ofBits64 (bv 64 x)) floatStr)

def runLerp : IO Unit :=
  processFile "floats" "lerp" fun j => do
    let items ← getArr j
    let a ← getFloat .f64 items[0]!
    let b ← getFloat .f64 items[1]!
    let t ← getFloat .f64 items[2]!
    pure (renderOk (Floats.lerp a b t) floatStr)

def runClamp : IO Unit :=
  processFile "floats" "clamp" fun j => do
    let items ← getArr j
    let x ← getFloat .f32 items[0]!
    let lo ← getFloat .f32 items[1]!
    let hi ← getFloat .f32 items[2]!
    pure (renderOk (Floats.clamp x lo hi) floatStr)

def runIsNan : IO Unit :=
  processFile "floats" "isNan" fun j => do
    let items ← getArr j
    let x ← getFloat .f64 items[0]!
    pure (renderBool (Floats.isNan x))

def runHypot2 : IO Unit :=
  processFile "floats" "hypot2" fun j => do
    let items ← getArr j
    let a ← getFloat .f64 items[0]!
    let b ← getFloat .f64 items[1]!
    pure (renderOk (Floats.hypot2 a b) floatStr)

def runCelsius : IO Unit :=
  processFile "floats" "celsius" fun j => do
    let items ← getArr j
    let k ← getFloat .f32 items[0]!
    pure (renderOk (Floats.celsius k) optFloatStr)

def runDot : IO Unit :=
  processFile "floats" "dot" fun j => do
    let items ← getArr j
    let xs ← (← getArr items[0]!).mapM (getFloat .f64)
    let ys ← (← getArr items[1]!).mapM (getFloat .f64)
    pure (renderOk (Floats.dot xs ys) floatStr)

def runFitness : IO Unit :=
  processFile "floats" "fitness" fun j => do
    let items ← getArr j
    let xs ← (← getArr items[0]!).mapM (getFloat .f64)
    let ws ← (← getArr items[1]!).mapM (getFloat .f64)
    let target ← getFloat .f64 items[2]!
    let penalty ← getFloat .f64 items[3]!
    pure (renderOk (Floats.fitness xs ws target penalty) floatStr)

/-! ### vectors: every function takes/returns `@Vector(4, T)` (examples/vectors/vectors.zig) -/

/-- A `@Vector(4, α)` from 4 already-parsed lanes, lane 0 first (Zig's lane order; matches
`common.zig`'s `renderPayload` and `tests/diff/gen_inputs.zig`'s writer). -/
def vec4 {α : Type} (a b c d : α) : Zig.Vec α 4 := ⟨#v[a, b, c, d]⟩

/-- A `@Vector(4, uN/iN)` argument: a JSON array of 4 bare ints. -/
def intVecOf (n : Nat) (j : Json) : IO (Zig.Vec (BitVec n) 4) := do
  let items ← getArr j
  pure (vec4 (bv n (← getInt items[0]!)) (bv n (← getInt items[1]!))
    (bv n (← getInt items[2]!)) (bv n (← getInt items[3]!)))

/-- A `@Vector(4, fN)` argument: a JSON array of 4 float-hex strings. -/
def floatVecOf (fmt : Zig.FloatFmt) (j : Json) : IO (Zig.Vec (Zig.Float fmt) 4) := do
  let items ← getArr j
  pure (vec4 (← getFloat fmt items[0]!) (← getFloat fmt items[1]!)
    (← getFloat fmt items[2]!) (← getFloat fmt items[3]!))

/-- A `@Vector(4, uN/iN)` result: a JSON array of 4 ints, lane 0 first, matching
`common.zig`'s `renderPayload` `.vector` case. -/
def vecStr {n : Nat} (v : Zig.Vec (BitVec n) 4) : String :=
  "[" ++ ",".intercalate (v.lanes.toArray.toList.map (natStr · false)) ++ "]"

def renderVec {n : Nat} (r : Zig.Result (Zig.Vec (BitVec n) 4)) : Observation :=
  renderOk r vecStr

/-- A `@Vector(4, iN)` result: signed lanes. -/
def renderVecS {n : Nat} (r : Zig.Result (Zig.Vec (BitVec n) 4)) : Observation :=
  renderOk r fun v => "[" ++ ",".intercalate (v.lanes.toArray.toList.map (toString ·.toInt)) ++ "]"

/-- A `@Vector(4, fN)` result: float-hex lanes. -/
def renderVecF {fmt : Zig.FloatFmt} (r : Zig.Result (Zig.Vec (Zig.Float fmt) 4)) : Observation :=
  renderOk r fun v => "[" ++ ",".intercalate (v.lanes.toArray.toList.map floatStr) ++ "]"

def runFDot : IO Unit :=
  processFile "vectors" "fDot" fun j => do
    let items ← getArr j
    let a ← floatVecOf .f32 items[0]!
    let b ← floatVecOf .f32 items[1]!
    pure (renderOk (Vectors.fDot a b) floatStr)

def runUDotWrap : IO Unit :=
  processFile "vectors" "uDotWrap" fun j => do
    let items ← getArr j
    let a ← intVecOf 32 items[0]!
    let b ← intVecOf 32 items[1]!
    pure (render (Vectors.uDotWrap a b) false)

def runSatAdd : IO Unit :=
  processFile "vectors" "satAdd" fun j => do
    let items ← getArr j
    let a ← intVecOf 32 items[0]!
    let b ← intVecOf 32 items[1]!
    pure (renderVec (Vectors.satAdd a b))

def runMaxLane : IO Unit :=
  processFile "vectors" "maxLane" fun j => do
    let items ← getArr j
    let v ← intVecOf 32 items[0]!
    pure (renderSigned (Vectors.maxLane v))

def runReverse : IO Unit :=
  processFile "vectors" "reverse" fun j => do
    let items ← getArr j
    let v ← intVecOf 32 items[0]!
    pure (renderVec (Vectors.reverse v))

def runCheckedAdd : IO Unit :=
  processFile "vectors" "checkedAdd" fun j => do
    let items ← getArr j
    let a ← intVecOf 32 items[0]!
    let b ← intVecOf 32 items[1]!
    pure (renderVec (Vectors.checkedAdd a b))

/-- A `@Vector(4, bool)` argument: a JSON array of 4 bools. -/
def boolVecOf (j : Json) : IO (Zig.Vec Bool 4) := do
  let items ← getArr j
  let b (x : Json) : IO Bool := match x with
    | .bool v => pure v
    | _ => throw (IO.userError s!"not a bool: {x.compress}")
  pure (vec4 (← b items[0]!) (← b items[1]!) (← b items[2]!) (← b items[3]!))

/-- `f` on the two `@Vector(4, u32/i32)` arguments of the line `j`. -/
def pairI {α : Type} (f : Zig.Vec (BitVec 32) 4 → Zig.Vec (BitVec 32) 4 → α) (j : Json) :
    IO α := do
  let items ← getArr j
  pure (f (← intVecOf 32 items[0]!) (← intVecOf 32 items[1]!))

/-- `f` on the one `@Vector(4, u32/i32)` argument of the line `j`. -/
def oneI {α : Type} (f : Zig.Vec (BitVec 32) 4 → α) (j : Json) : IO α := do
  pure (f (← intVecOf 32 (← getArr j)[0]!))

/-- The coverage functions (`examples/vectors/vectors.zig` after `checkedAdd`). -/
def runVectorCoverage : IO Unit := do
  let ex := "vectors"
  processFile ex "splatAdd" fun j => do
    let items ← getArr j
    pure (renderVec (Vectors.splatAdd (← intVecOf 32 items[0]!) (bv 32 (← getInt items[1]!))))
  processFile ex "pick" fun j => do
    let items ← getArr j
    pure (renderVec (Vectors.pick (← boolVecOf items[0]!) (← intVecOf 32 items[1]!)
      (← intVecOf 32 items[2]!)))
  processFile ex "interleave" fun j => do
    let items ← getArr j
    pure (renderVec (Vectors.interleave (← intVecOf 32 items[0]!) (← intVecOf 32 items[1]!)))
  processFile ex "andLanes" fun j => do
    pure (render (Vectors.andLanes (← intVecOf 32 (← getArr j)[0]!)) false)
  processFile ex "orLanes" fun j => do
    pure (render (Vectors.orLanes (← intVecOf 32 (← getArr j)[0]!)) false)
  processFile ex "xorLanes" fun j => do
    pure (render (Vectors.xorLanes (← intVecOf 32 (← getArr j)[0]!)) false)
  processFile ex "minLane" fun j => do
    pure (renderSigned (Vectors.minLane (← intVecOf 32 (← getArr j)[0]!)))
  processFile ex "uMinLane" fun j => do
    pure (render (Vectors.uMinLane (← intVecOf 32 (← getArr j)[0]!)) false)
  processFile ex "fMin" fun j => do
    pure (renderOk (Vectors.fMin (← floatVecOf .f32 (← getArr j)[0]!)) floatStr)
  processFile ex "fMax" fun j => do
    pure (renderOk (Vectors.fMax (← floatVecOf .f32 (← getArr j)[0]!)) floatStr)
  -- A memory function: run from `mem0` under the harness's concrete placement.
  processFile ex "twiceInMem" fun j => do
    pure (renderVec ((Vectors.twiceInMem (← intVecOf 32 (← getArr j)[0]!)).run' (Vectors.mem0 .fresh)))
  processFile ex "vDiv" fun j => renderVecS <$> pairI Vectors.vDiv j
  processFile ex "vMod" fun j => renderVecS <$> pairI Vectors.vMod j
  processFile ex "sRem" fun j => do
    let items ← getArr j
    pure (renderSigned (Vectors.sRem (bv 32 (← getInt items[0]!)) (bv 32 (← getInt items[1]!))))
  processFile ex "sMod" fun j => do
    let items ← getArr j
    pure (renderSigned (Vectors.sMod (bv 32 (← getInt items[0]!)) (bv 32 (← getInt items[1]!))))
  processFile ex "vMinMax" fun j => renderVecS <$> pairI Vectors.vMinMax j
  processFile ex "vBits" fun j => renderVec <$> pairI Vectors.vBits j
  processFile ex "vShift" fun j => renderVec <$> pairI Vectors.vShift j
  processFile ex "vNeg" fun j => renderVecS <$> oneI Vectors.vNeg j
  processFile ex "vAbs" fun j => renderVec <$> oneI Vectors.vAbs j
  processFile ex "vLess" fun j => renderVecS <$> pairI Vectors.vLess j
  processFile ex "vNarrow" fun j => renderVecS <$> oneI Vectors.vNarrow j
  processFile ex "vOverflow" fun j => renderVec <$> pairI Vectors.vOverflow j
  processFile ex "vToFloat" fun j => renderVecF <$> oneI Vectors.vToFloat j

/-! ### variants: an enum is its tag value; a `Shape` is an object with its active field -/

def lightOf (j : Json) : IO Variants.Light := do
  match Variants.Light.ofInt? (← getInt j) with
  | some l => pure l
  | none => throw (IO.userError s!"not a Light: {j.compress}")

def prioOf (j : Json) : IO Variants.Prio := do
  match Variants.Prio.ofInt? (← getInt j) with
  | some p => pure p
  | none => throw (IO.userError s!"not a Prio: {j.compress}")

def shapeOf (j : Json) : IO Variants.Shape := do
  let size (k : String) : IO (BitVec 32) := do pure (bv 32 (← getField j k))
  if (j.getObjVal? "circle").isOk then return .circle (← size "circle")
  if (j.getObjVal? "square").isOk then return .square (← size "square")
  if (j.getObjVal? "empty").isOk then return .empty
  let r ← orFail (j.getObjVal? "rect") "shape"
  pure (.rect { w := bv 32 (← getField r "w"), h := bv 32 (← getField r "h") })

def shapeStr : Variants.Shape → String
  | .circle r => s!"\{\"circle\":{r.toNat}}"
  | .rect r => s!"\{\"rect\":\{\"w\":{r.w.toNat},\"h\":{r.h.toNat}}}"
  | .square a => s!"\{\"square\":{a.toNat}}"
  | .empty => "{\"empty\":null}"
  -- A payload that a retag left undefined (MM-13) is no Zig value: it never matches native.
  | .undef_circle .. | .undef_rect .. | .undef_square .. => "{\"undefined_payload\":null}"

def runVariants : IO Unit := do
  processFile "variants" "next" fun j => do
    let items ← getArr j
    pure (renderOk (Variants.next (← lightOf items[0]!)) (natStr ·.toBits false))
  processFile "variants" "advance" fun j => do
    let items ← getArr j
    let n ← getInt items[1]!
    pure (renderOk (Variants.advance (← lightOf items[0]!) (bv 32 n)) (natStr ·.toBits false))
  processFile "variants" "lightOf" fun j => do
    let items ← getArr j
    pure (renderOk (Variants.lightOf (bv 8 (← getInt items[0]!))) (natStr ·.toBits false))
  processFile "variants" "prioValue" fun j => do
    let items ← getArr j
    pure (renderSigned (Variants.prioValue (← prioOf items[0]!)))
  processFile "variants" "isUrgent" fun j => do
    let items ← getArr j
    pure (renderBool (Variants.isUrgent (← prioOf items[0]!)))
  processFile "variants" "severity" fun j => do
    let items ← getArr j
    pure (render (Variants.severity ⟨bv 8 (← getInt items[0]!)⟩) false)
  processFile "variants" "codeOf" fun j => do
    let items ← getArr j
    pure (renderOk (Variants.codeOf (bv 8 (← getInt items[0]!))) (natStr ·.toBits false))
  processFile "variants" "area" fun j => do
    let items ← getArr j
    pure (render (Variants.area (← shapeOf items[0]!)) true)
  processFile "variants" "totalArea" fun j => do
    let items ← getArr j
    let shapes ← (← getArr items[0]!).mapM shapeOf
    pure (render (Variants.totalArea shapes) true)
  processFile "variants" "scale" fun j => do
    let items ← getArr j
    let k ← getInt items[1]!
    pure (renderOk (Variants.scale (← shapeOf items[0]!) (bv 32 k)) shapeStr)
  processFile "variants" "radius" fun j => do
    let items ← getArr j
    pure (render (Variants.radius (← shapeOf items[0]!)) false)
  processFile "variants" "isRound" fun j => do
    let items ← getArr j
    pure (renderBool (Variants.isRound (← shapeOf items[0]!)))

/-! ### Memory: `{"bufs":[…],"args":[…]}` (docs/generated-code.md §Differential test)

The memory at the start is the example's `mem0 .fresh` (the harness's concrete placement): its `g` globals are blocks `0 … g-1`. Input
buffer `i` is block `g + i`. -/

/-- One 16-byte aligned block per input buffer, after the globals of `m0`. -/
def memOf (m0 : Zig.Mem) (bufs : Array (Array (BitVec 8))) : IO Zig.Mem := do
  let act : Zig.MemM Unit := bufs.forM fun bytes => do
    let p ← Zig.alloc .stack bytes.size 16
    Zig.storeBytes p 1 (bytes.map .int)
  match (act.run m0).run with
  | some (.ok (_, m)) => pure m
  | _ => throw (IO.userError "memOf: cannot make the input buffers")

/-- A pointer argument `{"buf":i,"off":o}`, after `g` globals. -/
def ptrOf (g : Nat) (j : Json) : IO Zig.Ptr := do
  pure ⟨some (g + (← getField j "buf").toNat), ← getField j "off"⟩

/-- An optional pointer argument: `null` or a pointer. -/
def optPtrOf (g : Nat) (j : Json) : IO (Option Zig.Ptr) :=
  if j.isNull then pure none else some <$> ptrOf g j

/-- A slice argument `{"buf":i,"off":o,"len":n}`, after `g` globals. -/
def sliceOf (g : Nat) (j : Json) : IO Zig.Slice := do
  pure ⟨← ptrOf g j, bv 64 (← getField j "len")⟩

/-- A byte of a buffer, per bit (docs/generated-code.md §Differential test): from its defined
bits `d` and their values `x` (`Zig.Byte.defBits`), a hex digit where all four bits of the digit
are defined and `?` where none is; a byte with a digit that is only partly defined is
`(<d>:<x>)`, both two hex digits. `scripts/diff-report.py` matches a Zig byte `z` iff
`z &&& d = x`, so every defined bit is compared (BM-3,
docs/architecture-audit/2026-11-25-build-modes-0171.md). A pointer byte is `pp` (it matches no
Zig byte). An error-code byte (the compiler numbers the errors per compilation; the model keeps
the name) and a model handle's byte (the target's data the model does not have) have no defined
bits: `??`. -/
def byteStr (b : Zig.Byte) : String :=
  match b with
  | .ptrFrag .. => "pp"
  | _ =>
    let (d, x) := b.defBits.getD (0, 0)
    let nib (v : BitVec 8) (k : Nat) := (v.toNat >>> k) % 16
    let digit (k : Nat) := if nib d k = 15 then natToHex (nib x k) 1 else "?"
    if [0, 15].contains (nib d 4) && [0, 15].contains (nib d 0) then digit 4 ++ digit 0
    else "(" ++ natToHex d.toNat 2 ++ ":" ++ natToHex x.toNat 2 ++ ")"

-- BM-3 regression: a byte with 1 to 3 (or 5 to 7) defined bits shows them, so a wrong defined
-- bit of a `bool`, `u1`…`u7` or packed field is a mismatch (tests/roadmap/outcome-accounting).
#guard byteStr (.int 0xa5) = "a5"
#guard byteStr .undef = "??"
#guard byteStr (.part 1 1) = "(01:01)"
#guard byteStr (.part 3 5) = "(07:05)"
#guard byteStr (.part 4 0xc) = "?c"
#guard byteStr (.part 7 0x5a) = "(7f:5a)"
#guard byteStr (.mask 0xf0 0x30) = "3?"
#guard byteStr (.mask 0x24 0x04) = "(24:04)"

/-- A pointer result, the same as common.zig writes it: `{"buf":i,"off":o}` (with `"len":n` for
a slice) into the input buffers, else `{"bytes":"<hex>"}`, the `size` bytes at the pointer (a
global, or memory of the allocator). -/
def ptrStr (g : Nat) (m : Zig.Mem) (p : Zig.Ptr) (size : Nat) (len : Option Nat := none) :
    String :=
  let lenStr := match len with | some n => s!",\"len\":{n}" | none => ""
  match p.block with
  | some b =>
    if g ≤ b && (m.blocks[b]?.map (·.kind == .stack)).getD true then
      s!"\{\"buf\":{b - g},\"off\":{p.off}{lenStr}}"
    else
      let bytes := (m.blocks[b]?.map (·.bytes)).getD #[]
      let o := p.off.toNat
      "{\"bytes\":\"" ++ String.join ((bytes.extract o (o + size)).toList.map byteStr) ++ "\"}"
  -- An allocation of 0 bytes has no block: std gives it an integer pointer.
  | none => if size = 0 then "{\"bytes\":\"\"}" else "\"outside the buffers\""

/-- A slice result of items of `size` bytes (`ptrStr`). -/
def sliceStr (g : Nat) (m : Zig.Mem) (size : Nat) (s : Zig.Slice) : String :=
  ptrStr g m s.ptr (size * s.len.toNat) (some s.len.toNat)

/-- `renderOk` for a function that uses memory: the result, then the bytes of the `n` input
buffers after the call (blocks `g` to `g + n - 1`). `live`: then the number of live allocations of
the allocator in block `g + n`, `,"live":<n>`. -/
def renderMem {α : Type} [ReturnedError α] (g n : Nat) (r : Zig.Result (α × Zig.Mem)) (payload : Zig.Mem → α → String)
    (live : Option (Nat → Zig.Mem → String) := none) : Observation :=
  match r.run with
  | none => DiffOutcome.noResult
  | some (.error e) => DiffOutcome.failure e
  | some (.ok (v, m)) =>
    let bufs := (m.blocks.extract g (g + n)).toList.map fun blk =>
      "\"" ++ String.join (blk.bytes.toList.map byteStr) ++ "\""
    let live := match live with | some count => s!",\"live\":{count (g + n) m}" | none => ""
    {
      line := "{\"ok\":" ++ payload m v ++ ",\"bufs\":[" ++ ",".intercalate bufs ++ "]" ++ live ++ "}"
      kind := DiffOutcome.valueKind v }

/-- Run `call` on each line of `tests/diff/<ex>/inputs/<name>.jsonl` of a function that uses
memory, from the memory `m0` of the example. `call` gets the number of globals. `live`: the
function takes an allocator (`renderMem`). -/
def processMem {α : Type} [ReturnedError α] (ex : String) (m0 : Zig.Mem) (name : String)
    (call : Nat → Array Json → IO (Zig.MemM α)) (payload : Zig.Mem → α → String)
    (live : Option (Nat → Zig.Mem → String) := none) : IO Unit :=
  processFile ex name fun j => do
    let bufsJ ← getArr (← orFail (j.getObjVal? "bufs") "bufs")
    let bufs ← bufsJ.mapM fun b => do (← getArr b).mapM fun x => return bv 8 (← getInt x)
    let args ← getArr (← orFail (j.getObjVal? "args") "args")
    let g := m0.blocks.size
    pure (renderMem g bufs.size ((← call g args).run (← memOf m0 bufs)) payload live)

def unitStr (_ : Zig.Mem) (_ : Unit) : String := "null"

def runPointers : IO Unit := do
  let ex := "pointers"
  let m0 := (Pointers.mem0 .fresh)
  processMem ex m0 "swap" (fun g a => return Pointers.swap (← ptrOf g a[0]!) (← ptrOf g a[1]!)) unitStr
  processMem ex m0 "delay"
    (fun g a => return Pointers.delay (← ptrOf g a[0]!) (bv 32 (← getInt a[1]!))) unitStr
  processMem ex m0 "maxPtr" (fun g a => return Pointers.maxPtr (← optPtrOf g a[0]!) (← optPtrOf g a[1]!))
    fun m p => match p with | none => "null" | some p => ptrStr m0.blocks.size m p 4
  processMem ex m0 "dueOf" (fun g a => return Pointers.dueOf (← ptrOf g a[0]!)) fun m p => ptrStr m0.blocks.size m p 4
  processMem ex m0 "sumTo" (fun _ a => return Pointers.sumTo (bv 32 (← getInt a[0]!))) fun _ v => natStr v true
  processMem ex m0 "copyJob" (fun g a => return Pointers.copyJob (← ptrOf g a[0]!) (← ptrOf g a[1]!))
    unitStr
  processMem ex m0 "bumpOpt" (fun g a => return Pointers.bumpOpt (← ptrOf g a[0]!)) unitStr
  processMem ex m0 "setOpt" (fun g a => do
      let x ← if a[1]!.isNull then pure none else pure (some (bv 32 (← getInt a[1]!)))
      return Pointers.setOpt (← ptrOf g a[0]!) x) unitStr
  processMem ex m0 "same" (fun g a => return Pointers.same (← ptrOf g a[0]!) (← ptrOf g a[1]!))
    fun _ b => if b then "1" else "0"
  processMem ex m0 "setOptJob"
    (fun g a => return Pointers.setOptJob (← ptrOf g a[0]!) (bv 32 (← getInt a[1]!))) unitStr
  processMem ex m0 "addDown"
    (fun g a => return Pointers.addDown (← ptrOf g a[0]!) (bv 32 (← getInt a[1]!))) unitStr

/-- A pure function in the memory protocol (no buffers). -/
def pureMem {α : Type} (r : Zig.Result α) : Zig.MemM α := StateT.lift r

def runLayout : IO Unit := do
  let ex := "layout"
  let m0 := (Layout.mem0 .fresh)
  let ptrRes (size : Nat) (m : Zig.Mem) (p : Zig.Ptr) := ptrStr m0.blocks.size m p size
  processMem ex m0 "addrEq" (fun g a => return Layout.addrEq (← ptrOf g a[0]!) (← ptrOf g a[1]!))
    fun _ b => if b then "1" else "0"
  processMem ex m0 "ptrRoundTrip" (fun g a => return Layout.ptrRoundTrip (← ptrOf g a[0]!))
    (ptrRes 4)
  processMem ex m0 "ptrFromAddr"
    (fun _ a => return Layout.ptrFromAddr (bv 64 (← getWideInt a[0]!))) (ptrRes 4)
  processMem ex m0 "asConst" (fun g a => return Layout.asConst (← ptrOf g a[0]!)) (ptrRes 4)
  processMem ex m0 "dropConst" (fun g a => return Layout.dropConst (← ptrOf g a[0]!)) (ptrRes 4)
  processMem ex m0 "asVolatile" (fun g a => return Layout.asVolatile (← ptrOf g a[0]!)) (ptrRes 4)
  processMem ex m0 "align4" (fun g a => return Layout.align4 (← ptrOf g a[0]!)) (ptrRes 4)
  processMem ex m0 "parentOfX" (fun g a => return Layout.parentOfX (← ptrOf g a[0]!)) (ptrRes 8)
  processMem ex m0 "parentOfY" (fun g a => return Layout.parentOfY (← ptrOf g a[0]!)) (ptrRes 8)
  -- `Flags` field by field from a byte (not `Zig.Packed.ofBits`, which is what the tests check).
  let flagsOf (b : Nat) : Layout.Flags :=
    { ready := b % 2 == 1, err := b / 2 % 2 == 1, mode := BitVec.ofNat 2 (b / 4), count := BitVec.ofNat 4 (b / 16) }
  let b01 (b : Bool) := if b then "1" else "0"
  let flagsStr (_ : Zig.Mem) (f : Layout.Flags) : String :=
    s!"\{\"ready\":{b01 f.ready},\"err\":{b01 f.err},\"mode\":{f.mode.toNat},\"count\":{f.count.toNat}}"
  processMem ex m0 "flagsToByte"
    (fun _ a => return pureMem (Layout.flagsToByte (flagsOf (← getInt a[0]!).toNat))) fun _ v => natStr v false
  processMem ex m0 "byteToFlags"
    (fun _ a => return pureMem (Layout.byteToFlags (bv 8 (← getInt a[0]!)))) flagsStr
  processMem ex m0 "setMode"
    (fun _ a => return pureMem (Layout.setMode (bv 8 (← getInt a[0]!)) (bv 2 (← getInt a[1]!))))
    fun _ v => natStr v false
  processMem ex m0 "incCount" (fun g a => return Layout.incCount (← ptrOf g a[0]!)) unitStr
  processMem ex m0 "isOk" (fun g a => return Layout.isOk (← ptrOf g a[0]!)) fun _ b => b01 b
  processMem ex m0 "ctlSum" (fun _ a => return pureMem (Layout.ctlSum (bv 8 (← getInt a[0]!))))
    fun _ v => natStr v false
  processMem ex m0 "ctlMode" (fun g a => return Layout.ctlMode (← ptrOf g a[0]!))
    fun _ v => natStr v false
  processMem ex m0 "maskStore"
    (fun g a => return Layout.maskStore (← ptrOf g a[0]!) (bv 32 (← getInt a[1]!)))
    fun _ v => natStr v false
  processMem ex m0 "maskCount" (fun g a => return Layout.maskCount (← ptrOf g a[0]!))
    fun _ v => natStr v false
  processMem ex m0 "laneSet"
    (fun g a => return Layout.laneSet (← ptrOf g a[0]!) (bv 32 (← getInt a[1]!)))
    fun _ v => natStr v false
  let headerStr (m : Zig.Mem) (h : Layout.Header) : String :=
    s!"\{\"magic\":{h.magic.toNat},\"len\":{h.len.toNat},\"kind\":{h.kind.toNat},\"flags\":{flagsStr m h.flags}}"
  processMem ex m0 "headerLen" (fun g a => return Layout.headerLen (← sliceOf g a[0]!))
    fun _ v => optStr v false
  processMem ex m0 "readHeader" (fun g a => return Layout.readHeader (← sliceOf g a[0]!)) headerStr
  processMem ex m0 "floatBits" (fun g a => return Layout.floatBits (← ptrOf g a[0]!))
    fun _ v => natStr v false
  processMem ex m0 "bitsToFloat"
    (fun g a => return Layout.bitsToFloat (← ptrOf g a[0]!) (bv 32 (← getInt a[1]!))) fun _ v => floatStr v
  processMem ex m0 "applyOp"
    (fun _ a => return Layout.applyOp (bv 64 (← getInt a[0]!)) (bv 32 (← getInt a[1]!)))
    fun _ v => natStr v false
  processMem ex m0 "twice"
    (fun _ a => return Layout.twice (← orFail a[0]!.getBool? "twice") (bv 32 (← getInt a[1]!)))
    fun _ v => natStr v false
  processMem ex m0 "setCircle"
    (fun g a => return Layout.setCircle (← ptrOf g a[0]!) (bv 32 (← getInt a[1]!))) unitStr
  processMem ex m0 "shapeArea" (fun g a => return Layout.shapeArea (← ptrOf g a[0]!))
    fun _ v => natStr v false
  processMem ex m0 "growCircle" (fun g a => return Layout.growCircle (← ptrOf g a[0]!)) unitStr
  -- A `Shape` value from `[kind, a, b]`, as tests/diff/layout/harness.zig's `shapeOf`.
  let shapeOf (k x y : Int) : Layout.Shape :=
    match k with
    | 0 => .circle (bv 32 x)
    | 1 => .rect { w := bv 16 x, h := bv 16 y }
    | _ => .none
  processMem ex m0 "copyShape" (fun g a => do
    return Layout.copyShape (← ptrOf g a[0]!)
      (shapeOf (← getInt a[1]!) (← getInt a[2]!) (← getInt a[3]!)))
    fun _ v => natStr v false
  processMem ex m0 "bumpTagged"
    (fun g a => return Layout.bumpTagged (← ptrOf g a[0]!) (bv 8 (← getInt a[1]!)))
    fun _ v => natStr v false
  processMem ex m0 "bumpInner" (fun g a => do
    return Layout.bumpInner (← ptrOf g a[0]!) (bv 16 (← getInt a[1]!)) (bv 8 (← getInt a[2]!)))
    fun _ v => natStr v false
  processMem ex m0 "bumpDigit" (fun _ a => return Layout.bumpDigit (bv 8 (← getInt a[0]!)))
    fun _ v => natStr v false
  processMem ex m0 "setNum" (fun g a => do
    return Layout.setNum (← ptrOf g a[0]!) (← orFail a[1]!.getBool? "setNum") (bv 32 (← getInt a[2]!)))
    unitStr
  processMem ex m0 "numInt" (fun g a => return Layout.numInt (← ptrOf g a[0]!))
    fun _ v => natStr v false
  processMem ex m0 "numRoundTrip" (fun _ a => do
    return Layout.numRoundTrip (← orFail a[0]!.getBool? "numRoundTrip") (bv 32 (← getInt a[1]!)))
    fun _ v => natStr v false
  processMem ex m0 "wordByte"
    (fun _ a => return Layout.wordByte (bv 32 (← getInt a[0]!)) (bv 2 (← getInt a[1]!)))
    fun _ v => natStr v false
  processMem ex m0 "wordHalf" (fun _ a => return pureMem (Layout.wordHalf (bv 32 (← getInt a[0]!))))
    fun _ v => natStr v false
  processMem ex m0 "useRec"
    (fun _ a => return pureMem (Layout.useRec (bv 32 (← getInt a[0]!)) (bv 8 (← getInt a[1]!))))
    fun _ v => natStr v false
  processMem ex m0 "setHalf"
    (fun g a => return Layout.setHalf (← ptrOf g a[0]!) (bv 16 (← getInt a[1]!)))
    fun _ v => natStr v false
  processMem ex m0 "regSigned"
    (fun _ a => return pureMem (Layout.regSigned (bv 8 (← getInt a[0]!)))) fun _ v => toString v.toInt
  processMem ex m0 "setRegFlags"
    (fun g a => return Layout.setRegFlags (← ptrOf g a[0]!) (flagsOf (← getInt a[1]!).toNat))
    fun _ v => natStr v false
  processMem ex m0 "wordArg" (fun _ a => return Layout.wordArg (bv 32 (← getInt a[0]!)))
    fun _ v => natStr v false
  processMem ex m0 "nibArg"
    (fun _ a => return pureMem (Layout.nibArg (bv 4 (← getInt a[0]!)))) fun _ v => toString v.toInt
  processMem ex m0 "setNib"
    (fun g a => return Layout.setNib (← ptrOf g a[0]!) (bv 4 (← getInt a[1]!)))
    fun _ v => toString v.toInt
  processMem ex m0 "bumpPair"
    (fun g a => return Layout.bumpPair (← ptrOf g a[0]!) (bv 6 (← getInt a[1]!)))
    fun _ v => natStr v false
  processMem ex m0 "writeTable"
    (fun _ a => return Layout.writeTable (bv 64 (← getInt a[0]!)) (bv 32 (← getInt a[1]!)))
    fun _ v => natStr v false
  processMem ex m0 "waiterInit" (fun g a => do
    return Layout.waiterInit (← ptrOf g a[0]!) (bv 32 (← getInt a[1]!)) (bv 8 (← getInt a[2]!)))
    fun _ v => natStr v false
  processMem ex m0 "waiterCopy"
    (fun g a => return Layout.waiterCopy (← ptrOf g a[0]!) (← ptrOf g a[1]!))
    fun _ v => natStr v false
  processMem ex m0 "nestSet" (fun g a => do
    return Layout.nestSet (← ptrOf g a[0]!) (← orFail a[1]!.getBool? "nestSet"))
    fun _ v => natStr v false
  processMem ex m0 "failedSet" (fun g a => do
    return Layout.failedSet (← ptrOf g a[0]!) (← orFail a[1]!.getBool? "failedSet"))
    fun _ v => natStr v false

def runSlices : IO Unit := do
  let ex := "slices"
  let m0 := (Slices.mem0 .fresh)
  let u32 (_ : Zig.Mem) (v : BitVec 32) := natStr v false
  let bytes (m : Zig.Mem) (s : Zig.Slice) := sliceStr m0.blocks.size m 1 s
  processMem ex m0 "reverse" (fun g a => return Slices.reverse (← sliceOf g a[0]!)) unitStr
  processMem ex m0 "fill" (fun g a => return Slices.fill (← sliceOf g a[0]!) (bv 8 (← getInt a[1]!))) unitStr
  processMem ex m0 "clear" (fun g a => return Slices.clear (← sliceOf g a[0]!)) unitStr
  processMem ex m0 "copyWithin" (fun g a => return (Slices.copyWithin (← sliceOf g a[0]!)
    (bv 64 (← getInt a[1]!)) (bv 64 (← getInt a[2]!)) (bv 64 (← getInt a[3]!)))) unitStr
  processMem ex m0 "copy" (fun g a => return Slices.copy (← sliceOf g a[0]!) (← sliceOf g a[1]!)) unitStr
  processMem ex m0 "indexOfScalar" (fun _ a => return Slices.indexOfScalar (bv 8 (← getInt a[0]!)))
    fun _ v => optStr v true
  processMem ex m0 "factorial" (fun _ a => return pureMem (Slices.factorial (bv 64 (← getInt a[0]!))))
    fun _ v => natStr v false
  processMem ex m0 "bump" (fun _ _ => return Slices.bump) u32
  processMem ex m0 "sumZ" (fun g a => return Slices.sumZ (← ptrOf g a[0]!)) u32
  processMem ex m0 "subZ" (fun g a => return (Slices.subZ (← sliceOf g a[0]!)
    (bv 64 (← getInt a[1]!)) (bv 64 (← getInt a[2]!)))) bytes
  processMem ex m0 "sumMid" (fun g a => return Slices.sumMid (← sliceOf g a[0]!)) u32
  processMem ex m0 "total" (fun g a => return Slices.total (← ptrOf g a[0]!)) u32
  processMem ex m0 "at" (fun g a => return Slices.«at» (← ptrOf g a[0]!) (bv 64 (← getInt a[1]!))) u32
  processMem ex m0 "second" (fun g a => return Slices.second (← ptrOf g a[0]!)) u32
  processMem ex m0 "prevItem" (fun g a => return Slices.prevItem (← ptrOf g a[0]!)) u32
  processMem ex m0 "colorName" (fun _ a => do
      let c ← match (← getInt a[0]!) with
        | 0 => pure Slices.Color.red | 1 => pure .green | _ => pure .blue
      return Slices.colorName c) bytes
  processMem ex m0 "failName" (fun _ a => return Slices.failName (bv 8 (← getInt a[0]!))) bytes
  processMem ex m0 "bumpAt" (fun g a => return Slices.bumpAt (← ptrOf g a[0]!) (bv 64 (← getInt a[1]!)))
    fun _ v => natStr v false
  processMem ex m0 "localArr" (fun _ a => return Slices.localArr (bv 64 (← getInt a[0]!)))
    fun _ v => natStr v false
  processMem ex m0 "sentinelArr" (fun _ a => return Slices.sentinelArr (bv 64 (← getInt a[0]!)))
    fun _ v => natStr v false
  processMem ex m0 "lenOr" (fun g a => do
      let s ← if a[0]!.isNull then pure none else some <$> sliceOf g a[0]!
      return Slices.lenOr s) fun _ v => natStr v true

/-- JSON policy indices/caps are nonnegative reference-machine integers. -/
def allocationPolicyNat (j : Json) : IO Nat := do
  let n ← getInt j
  if n < 0 ∨ 2 ^ 63 ≤ n then throw (IO.userError "invalid allocator policy integer")
  return n.toNat

/-- The fields of a policy object, each a natural or (with `nullable`) `null`; any other field
is rejected, since the native side would not read it. -/
def allocationPolicyFields (j : Json) (allowed nullable : List String) (skip : List String := []) :
    IO (String → Option Nat) := do
  let mut found : List (String × Nat) := []
  for (k, v) in (← orFail j.getObj? "allocator policy").toArray do
    if skip.contains k then continue
    unless allowed.contains k do throw (IO.userError s!"invalid allocator policy field {k}")
    if v.isNull && nullable.contains k then continue
    found := (k, ← allocationPolicyNat v) :: found
  return fun k => found.lookup k

/-- One rule of a failure oracle over (attempt index, request bytes), as
`TestAllocator.OracleRule` (`tests/diff/lists/test_allocator.zig`): it matches when every bound holds. -/
def allocationOracleRule (j : Json) : IO TestAllocator.OracleRule := do
  let f ← allocationPolicyFields j
    ["attempt_min", "attempt_max", "attempt_mod", "attempt_rem", "bytes_min", "bytes_max"] []
  if f "attempt_mod" = some 0 then throw (IO.userError "invalid allocator policy: attempt_mod 0")
  let field (k : String) (default : BitVec 64) := ((f k).map (BitVec.ofNat 64)).getD default
  return {
    attempt_min := field "attempt_min" 0
    attempt_max := field "attempt_max" (BitVec.allOnes 64)
    attempt_mod := field "attempt_mod" 1
    attempt_rem := field "attempt_rem" 0
    bytes_min := field "bytes_min" 0
    bytes_max := field "bytes_max" (BitVec.allOnes 64) }

/-- The turns of one run (`Zig.Sched.run`'s `fuel`). -/
def scheduleFuel : Nat := 100000

/-- The environment of the open lists translation (tests/diff/TestAllocator.lean). -/
instance : Lists.Ext where
  call0 f ctx len a ra := TestAllocator.alloc f ctx len a.bits ra
  call1 f ctx s a len ra := TestAllocator.remap f ctx s a.bits len ra
  call2 f ctx s a ra := TestAllocator.free f ctx s a.bits ra

/-- The policy that `TestAllocator.fromJson` reads from `j`: legacy null/index or an explicit
object with `fail_at`, `failures`, `max_bytes` (`null`: no cap; missing: the harness cap),
`oracle` (a list of rules) and `budget`. -/
def allocationPolicy (j : Json) : IO TestAllocator.Policy := do
  match j with
  | .null => return {}
  | .num _ => return { failAt := some (← allocationPolicyNat j) }
  | .obj _ =>
    let nat ← allocationPolicyFields j ["fail_at", "max_bytes", "budget"]
      ["fail_at", "max_bytes", "budget"] (skip := ["failures", "oracle"])
    let harness : TestAllocator.Policy := {}
    return {
      failAt := nat "fail_at"
      failures := ← match j.getObjVal? "failures" with
        | .ok items => do (← getArr items).mapM allocationPolicyNat
        | .error _ => pure #[]
      requestCap := match j.getObjVal? "max_bytes" with
        | .ok .null => 2 ^ 64 - 1
        | _ => (nat "max_bytes").getD harness.requestCap
      oracle := ← match j.getObjVal? "oracle" with
        | .ok rules => do (← getArr rules).mapM allocationOracleRule
        | .error _ => pure #[]
      budget := nat "budget" }
  | _ => throw (IO.userError "invalid allocator policy")

/-- Runs `call` with the allocator of the policy `j`. The first block after the input buffers holds
the `TestAllocator`. -/
def withAllocator {α : Type} (j : Json) (call : Lists.mem_Allocator → Zig.ConcM Lists.Tgt α) :
    IO (Zig.MemM α) := do
  let policy ← allocationPolicy j
  return do
    let a ← TestAllocator.new policy
    TestAllocator.run Lists.dispatch (call ⟨a.ptr, a.vtable⟩) scheduleFuel

/-- The number of live allocations of the `TestAllocator` that `withAllocator` made in block `b`. -/
def liveAllocations (b : Nat) (m : Zig.Mem) : String :=
  match ((TestAllocator.live ⟨some b, 0⟩).run m).run with
  | some (.ok (n, _)) => toString n
  | _ => "\"unreadable\""

def runLists : IO Unit := do
  let ex := "lists"
  let m0 := TestAllocator.mem0 Lists.globals0
  let wide (_ : Zig.Mem) (v : Except Zig.ErrName (BitVec 64)) := errStr v true
  let items (size : Nat) (m : Zig.Mem) : Except Zig.ErrName Zig.Slice → String
    | .error e => "{\"err\":\"" ++ e ++ "\"}"
    | .ok s => sliceStr m0.blocks.size m size s
  let live := some liveAllocations
  processMem ex m0 "sumRange" (live := live) (payload := wide)
    fun _ x => do let n := bv 64 (← getInt x[1]!); withAllocator x[0]! (Lists.sumRange · n)
  processMem ex m0 "dupe" (live := live) (payload := items 1)
    fun g x => do let s ← sliceOf g x[1]!; withAllocator x[0]! (Lists.dupe · s)
  processMem ex m0 "dupeZLen" (live := live) (payload := wide)
    fun g x => do let s ← sliceOf g x[1]!; withAllocator x[0]! (Lists.dupeZLen · s)
  processMem ex m0 "evens" (live := live) (payload := items 4)
    fun g x => do let s ← sliceOf g x[1]!; withAllocator x[0]! (Lists.evens · s)
  processMem ex m0 "listSum" (live := live) (payload := wide)
    fun g x => do let s ← sliceOf g x[1]!; withAllocator x[0]! (Lists.listSum · s)
  -- The word is an address: compared with the vtable's on each side, not between the sides.
  processMem ex m0 "allocatorWord" (live := live) (payload := fun _ v => natStr v false)
    fun _ x => withAllocator x[0]! fun a => Zig.ConcM.liftMem do
      let word ← Lists.allocatorWord a
      return BitVec.ofBool ((word.toNat : Int) == (← Zig.ptrAddr a.vtable))

/-- `processFile` for a concurrent function: each input line with Zig's line for it
(`tests/diff/out/zig/<ex>/<name>.jsonl`, written before the Lean side runs). -/
def processConc (ex name : String) (step : Json → String → IO Observation) : IO Unit := do
  let zig ← IO.FS.lines ("tests/diff/out/zig/" ++ ex ++ "/" ++ name ++ ".jsonl")
  let k ← IO.mkRef 0
  processFile ex name fun j => do
    let i ← k.modifyGet fun i => (i, i + 1)
    step j (zig[i]?.getD "")

/-- The environment of this run's concurrent functions (`main`). -/
initialize runEnv : IO.Ref Zig.Env ← IO.mkRef DiffConcurrent.diffEnv

/-- Resolve the shared concurrent registry before observed-result matching. -/
def processConcurrent (ex name : String) : IO Unit :=
  processConc ex name fun j zig => do
    let run ← DiffConcurrent.runner ex name j scheduleFuel (← runEnv.get)
    pure (searchObservations scheduleFuel run zig)

def runParallelCounter : IO Unit := processConcurrent "threads" "parallelCounter"
def runRace : IO Unit := processConcurrent "threads" "race"
def runDisjoint : IO Unit := processConcurrent "threads" "disjoint"
def runClaimOnce : IO Unit := processConcurrent "threads" "claimOnce"
def runXchgRace : IO Unit := processConcurrent "threads" "xchgRace"

def runAtomics : IO Unit := do
  for name in ["mpRelAcq", "mpRelaxed", "sbRelaxed", "twoPlusTwoW", "stackPush"] do
    processConcurrent "atomics" name

def runSync : IO Unit := do
  for name in ["mutexCounter", "handoff", "handoffAll", "gatePair", "semaphoreCounter",
      "rwLockRead", "rwLockSnapshotPair"] do
    processConcurrent "sync" name

def runThreadsync : IO Unit := do
  for name in ["mutexCounter", "handoff", "handoffAll", "waitGroup"] do
    processConcurrent "threadsync" name

def runIogroup : IO Unit := do
  for name in ["groupCounter", "groupConcurrent"] do
    processConcurrent "iogroup" name

-- The generated wrappers themselves (`Asm.bswap32`, ...): each runs its decoded block on the
-- instruction model. The native side runs `examples/asm/asm.zig`'s inline asm.
def runBswap32 : IO Unit :=
  processFile "asm" "bswap32" fun j => do
    let items ← getArr j
    let x ← getInt items[0]!
    pure (render (Asm.bswap32 (bv 32 x)) false)

def runPopcnt64 : IO Unit :=
  processFile "asm" "popcnt64" fun j => do
    let items ← getArr j
    let x ← getWideInt items[0]!
    pure (render (Asm.popcnt64 (bv 64 x)) true)

def runLzcnt64 : IO Unit :=
  processFile "asm" "lzcnt64" fun j => do
    let items ← getArr j
    let x ← getWideInt items[0]!
    pure (render (Asm.lzcnt64 (bv 64 x)) true)

-- `divmod`: the wrapper's fault guard is the block's own (`div`'s #DE, `Zig.Asm.isaFault`): a
-- zero divisor is `trap` in the model and SIGFPE natively.
def runDivmod : IO Unit :=
  processFile "asm" "divmod" fun j => do
    let items ← getArr j
    let a := bv 32 (← getInt items[0]!)
    let b := bv 32 (← getInt items[1]!)
    pure (render (Asm.divmod a b) true)

end DiffTest

/-- Runs the examples named in `AIR2LEAN_EXAMPLES` (space-separated, the same variable as
`scripts/diff.sh`), or all of them if it is unset or empty. `--spawn available|fallible` chooses
the environment of the concurrent functions: whether a thread assignment can fail
(`Zig.SpawnPolicy`). `scripts/diff.sh` passes no option, so it runs in `DiffConcurrent.diffEnv`. -/
def main (args : List String) : IO Unit := do
  match args with
  | [] => pure ()
  | ["--spawn", "available"] => DiffTest.runEnv.set { DiffConcurrent.diffEnv with spawn := .available }
  | ["--spawn", "fallible"] => DiffTest.runEnv.set { DiffConcurrent.diffEnv with spawn := .fallible }
  | _ => throw (IO.userError "usage: difftest [--spawn available|fallible]")
  let only := ((← IO.getEnv "AIR2LEAN_EXAMPLES").getD "").splitOn " " |>.filter (· != "")
  IO.FS.createDirAll "tests/diff/out/lean"
  if (← IO.getEnv "AIR2LEAN_DIFF_RESUME").isNone then IO.FS.writeFile DiffTest.finishedPath ""
  let run (ex : String) (tests : IO Unit) : IO Unit := do
    if only.isEmpty || only.contains ex then
      IO.FS.createDirAll s!"tests/diff/out/lean/{ex}"
      tests

  run "basic" do
    DiffTest.runScale
    DiffTest.runClampAdd
    DiffTest.runAbsDiff
    DiffTest.runTardiness
    DiffTest.runWeightedTardiness
    DiffTest.runSum
    DiffTest.runTotalWeightedTardiness
    DiffTest.runClassify

  run "recursion" do
    DiffTest.runGcd
    DiffTest.runIsEven
    DiffTest.runIsOdd
    DiffTest.runFact

  run "options" do
    DiffTest.runFind
    DiffTest.runFindOr
    DiffTest.runFirstIndexPlusOne

  run "errors" do
    DiffTest.runParseDigit
    DiffTest.runSumDigits
    DiffTest.runDigitOrZero

  run "floatops" do
    DiffTest.runOp16
    DiffTest.runOp32
    DiffTest.runOp64
    DiffTest.runOp80
    DiffTest.runOp128
    DiffTest.runCmp64
    DiffTest.runDivExact64

  run "floatconv" do
    DiffTest.runToI32
    DiffTest.runToU64
    DiffTest.runToByte
    DiffTest.runFromI64
    DiffTest.runFromU128
    DiffTest.runF64ToF16
    DiffTest.runF16ToF128
    DiffTest.runF80ToF64
    DiffTest.runBits32
    DiffTest.runOfBits64

  run "variants" DiffTest.runVariants

  run "pointers" DiffTest.runPointers

  run "slices" DiffTest.runSlices

  run "lists" DiffTest.runLists

  run "threads" do
    DiffTest.runParallelCounter
    DiffTest.runRace
    DiffTest.runDisjoint
    DiffTest.runXchgRace
    DiffTest.runClaimOnce

  run "atomics" DiffTest.runAtomics

  run "sync" DiffTest.runSync

  run "threadsync" DiffTest.runThreadsync

  run "iogroup" DiffTest.runIogroup

  run "floats" do
    DiffTest.runLerp
    DiffTest.runClamp
    DiffTest.runIsNan
    DiffTest.runHypot2
    DiffTest.runCelsius
    DiffTest.runDot
    DiffTest.runFitness

  run "vectors" do
    DiffTest.runFDot
    DiffTest.runUDotWrap
    DiffTest.runSatAdd
    DiffTest.runMaxLane
    DiffTest.runReverse
    DiffTest.runCheckedAdd
    DiffTest.runVectorCoverage

  run "asm" do
    DiffTest.runBswap32
    DiffTest.runPopcnt64
    DiffTest.runLzcnt64
    DiffTest.runDivmod

  run "layout" DiffTest.runLayout

  let (cpu, slowest) ← DiffTest.slowestCase.get
  if !slowest.isEmpty then
    IO.eprintln s!"difftest: slowest case {slowest}: {cpu / 1000000} ms of CPU (budget {DiffTest.caseCpuBudgetNs / 1000000} ms)"
