import PointerWidth.Atomics.V0_17_1.Wasm32.Gen

/-! T02: the model of `atomics.zig` on `atomics_native.zig`'s inputs, one line per case in its
format, from the translation of one export (`PointerWidth.Atomics.V0_17_1.Wasm32.Gen`). It is
written for Zig 0.17.1 on wasm32-freestanding; the module of every other version (0.16.0, 0.15.2,
0.14.1) and target (wasm32-wasi, x86_64-linux) is this one with the version and target renamed
(`check.sh`, `scripts/fixtures.py instance`). Every case runs under 24 scheduler oracles from
the translation's initial memory and must give the same result under each; the line is that
result. The inputs are width-generic (`BitVec.allOnes _`: `maxInt(usize)` of the target). -/

open Zig PointerWidth.Atomics.V0_17_1.Wasm32

namespace PointerWidth.Atomics.V0_17_1.Wasm32.Lines

/-- The line of `x` under 24 scheduler oracles: their common result (`f` formats a value), or
`schedule-dependent`. -/
def runAll {α : Type} (f : α → String) (x : ConcM Tgt α) : String :=
  let rs := (List.range 24).map fun seed =>
    match (Sched.run ⟨.any, .available⟩ dispatch 2000 (fun turn => seed + turn * 7) x
        (mem0 .fresh)).run with
    | some (.ok (v, _)) => f v
    | some (.error e) => s!"error {repr e}"
    | none => "none"
  match rs with
  | r :: rest => if rest.all (· == r) then r else "schedule-dependent"
  | [] => "none"

def bv {n : Nat} (v : BitVec n) : String := toString v.toNat
def sbv {n : Nat} (v : BitVec n) : String := toString v.toInt

end PointerWidth.Atomics.V0_17_1.Wasm32.Lines

open PointerWidth.Atomics.V0_17_1.Wasm32.Lines in
/-- The lines (`lean --run`, `check.sh`). -/
def main : IO Unit := do
  let line (name s : String) : IO Unit := IO.println s!"{name}: {s}"
  line "usizeAdd" (runAll bv (usizeAdd 0xFFFFFFFF 2))
  line "usizeAddTop" (runAll bv (usizeAdd (BitVec.allOnes _) 3))
  line "usizeSub" (runAll bv (usizeSub 1 2))
  line "isizeMaxMin" (runAll sbv (isizeMaxMin (BitVec.ofInt _ (-1)) 0x7FFFFFFF
    (BitVec.ofInt _ (-0x80000000))))
  line "usizeCas" (runAll bv (usizeCas 5 (BitVec.allOnes _)))
  line "usizeCasWeak" (runAll bv (usizeCasWeak (BitVec.allOnes _) 0))
  line "usizeBytes" (runAll bv (usizeBytes 0x12345678))
  line "valueFetch" (runAll bv (valueFetch (BitVec.allOnes _) 2))
  line "u8Nand" (runAll bv (u8Nand 0xF0 0x3C))
  line "u16Bits" (runAll bv (u16Bits 0x1234 0xFF00))
  line "u32MaxXchg" (runAll bv (u32MaxXchg 0x80000001 0x7FFFFFFF))
  line "i32Min" (runAll sbv (i32Min 5 (BitVec.ofInt _ (-7))))
  line "enumOps" (runAll bv enumOps)
  line "boolOps" (runAll bv (boolOps true))
  line "packedOps" (runAll bv (packedOps 0xA 0x5C3))
