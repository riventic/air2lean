import LangLongTail.FloatLanes

/-! L09: the translated `float_lanes.zig` against `probe_float_lanes.zig`'s native output.

    lake env lean --run tests/roadmap/lang-long-tail/ModelFloatLanes.lean <native output>

(with the compiled `LangLongTail.FloatLanes` of a version on `LEAN_PATH`, as `check.sh` does)
prints the probe's lines from the translation. The caller provides the packed
encoding or the array encoding (`--array`, AArch64 0.17.1) for its own vector.
It fails unless the native file has exactly these lines. -/

open FloatLanes Zig

def hexNat (n : Nat) : String := String.ofList (Nat.toDigits 16 n)

def f (bits : Nat) : F80 := ⟨BitVec.ofNat 80 bits⟩

def swapLine (enc : Enc (Vec F80 2)) : String :=
  letI : Enc (Vec F80 2) := enc
  let r : MemM (Vec F80 2) := do
    let p ← alloc .stack enc.size enc.align
    store enc.align p (⟨#v[f 0x3fffc000000000000000, f 0xc0009000000000000000]⟩ : Vec F80 2)
    swap p
    load (Vec F80 2) enc.align p
  match (r.run (mem0 .fresh)).run with
  | some (.ok (v, _)) => "swap" ++ String.join (v.lanes.toList.map (" " ++ hexNat ·.bits.toNat))
  | _ => "swap model-error"

def middleLine (x : Nat) : String :=
  match ((middle (f x)).run (mem0 .fresh)).run with
  | some (.ok (v, _)) => s!"middle {hexNat x} {hexNat v.bits.toNat}"
  | _ => s!"middle {hexNat x} model-error"

def modelLines (enc : Enc (Vec F80 2)) : List String :=
  [swapLine enc, middleLine 0, middleLine 0x4002a000000000000000, middleLine 0xc001f000000000000000]

def main (args : List String) : IO UInt32 := do
  let (path, enc) : String × Enc (Vec F80 2) ← match args with
    | [path] => pure (path, inferInstance)
    | [path, "--array"] => pure (path, @Vec.stridedEnc F80 (floatEncOf .little .f80 (some 8)) 2 8)
    | _ => IO.eprintln "usage: ModelFloatLanes.lean <native output> [--array]"; return 2
  let modelLines := modelLines enc
  let native := (← IO.FS.lines path).toList.filter (· ≠ "")
  if native == modelLines then
    IO.println s!"float_lanes: {modelLines.length} native lines match the model"
    return 0
  IO.eprintln "float_lanes: the native output differs from the model"
  for m in modelLines do IO.eprintln s!"  model:  {m}"
  for n in native do IO.eprintln s!"  native: {n}"
  return 1
