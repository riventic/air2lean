import StdSha2.Gen
import ZigLean.Sha2

/-!
# std's translated SHA-2 on concrete inputs (A02)

    lean --run Runner.lean FILE

`FILE` is the output of `native.zig`: a row `name split .message .digest` for each message. The message goes
through the generated `update`, twice, and `final`, on a memory with the state, the message and the digest as
its blocks. The digest must be the native one (`native.sh`).

    lean --run Runner.lean --undefined-item

For the translations of 0.15.2 and 0.14.1 (`check.sh`): `round` must stop with `.unspecified` on a zero block.
These versions read `w[i - 16]` as a load of the whole array `w`, whose later words are still undefined, and
the model decodes every item of a loaded array (docs/research/A02.md).
-/

open Zig

namespace StdSha2.Native

def digit? (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - '0'.toNat) else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10) else none

def bytes? : List Char → Option (List (BitVec 8))
  | [] => some []
  | a :: b :: rest => do return BitVec.ofNat 8 (16 * (← digit? a) + (← digit? b)) :: (← bytes? rest)
  | _ => none

structure Row where
  name : String
  split : Nat
  message : List (BitVec 8)
  digest : List (BitVec 8)

def row? (line : String) : Option Row := do
  let [name, split, message, digest] := line.splitOn " " | none
  let '.' :: message := message.toList | none
  let '.' :: digest := digest.toList | none
  return ⟨name, ← split.toNat?, ← bytes? message, ← bytes? digest⟩

/-- A state as `init` makes it. -/
def state256 : crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256 :=
  { s := Sha2.iv256, buf := .replicate _ 0, buf_len := 0, total_len := 0 }

def state512 : crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512 :=
  { s := Sha2.iv512, buf := .replicate _ 0, buf_len := 0, total_len := 0 }

def memory (state : Array Byte) (message : List (BitVec 8)) (digest : Nat) : Mem :=
  Mem.ofGlobals .fresh [(state, 16, .global), ((message.map Byte.int).toArray, 1, .constGlobal),
    (.replicate digest .undef, 1, .global)]

/-- The digest of a message given in two pieces, by the generated functions. -/
def digest (state : Array Byte) (n : Nat) (update : Ptr → Ptr → BitVec 64 → MemM Unit) (final : Ptr → Ptr → MemM Unit)
    (r : Row) : Option (List (BitVec 8)) :=
  let run : MemM (Vector (BitVec 8) n) := do
    let split := BitVec.ofNat 64 r.split
    update ⟨some 0, 0⟩ ⟨some 1, 0⟩ split
    update ⟨some 0, 0⟩ ⟨some 1, r.split⟩ (BitVec.ofNat 64 r.message.length - split)
    final ⟨some 0, 0⟩ ⟨some 2, 0⟩
    load (Vector (BitVec 8) n) 1 ⟨some 2, 0⟩
  match (run.run (memory state r.message n)).run with
  | some (.ok (v, _)) => some v.toList
  | _ => none

def functions : List (String × Nat × (Row → Option (List (BitVec 8)))) :=
  [("sha256", 64, digest (Enc.encode state256) 32 sha256Update sha256Final),
    ("sha512", 128, digest (Enc.encode state512) 64 sha512Update sha512Final)]

/-- The digests of the message `abc` that NIST publishes with FIPS 180-4. -/
def published : List (String × String) :=
  [("sha256", "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"),
    ("sha512", "ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a" ++
      "2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f")]

def rows (path : System.FilePath) : IO UInt32 := do
  let mut all : Array Row := #[]
  for line in ← IO.FS.lines path do
    let some r := row? line | IO.eprintln s!"not a row: {line}"; return 1
    all := all.push r
  for (name, block, f) in functions do
    let rows := all.filter (·.name == name)
    for n in [0:2 * block + 12] do
      unless rows.any (·.message.length == n) do IO.eprintln s!"{name}: no message of {n} bytes"; return 1
    for r in rows do
      let model := f r
      if model != some r.digest then
        IO.eprintln s!"{name} {r.split} {r.message}: model {model}, native {r.digest}"
        return 1
  for (name, value) in published do
    let abc := "abc".toList.map fun c => BitVec.ofNat 8 c.toNat
    unless all.any (fun r => r.name == name && r.message == abc && some r.digest == bytes? value.toList) do
      IO.eprintln s!"{name}: no row with the published digest"; return 1
  IO.println s!"the generated functions agree with the native ones on {all.size} rows"
  return 0

def undefinedItem : IO UInt32 := do
  for (name, state, block, round) in
      [("sha256", Enc.encode state256, 64, crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round),
        ("sha512", Enc.encode state512, 128, crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round)] do
    match ((round ⟨some 0, 0⟩ ⟨some 1, 0⟩).run (memory state (.replicate block 0) 0)).run with
    | some (.error .unspecified) => IO.println s!"{name}: `round` stops at an undefined item"
    | some (.error e) => IO.eprintln s!"{name}: `round` stops with {repr e}"; return 1
    | some (.ok _) => IO.eprintln s!"{name}: `round` returns: prove it (proofs.py), and drop this row"; return 1
    | none => IO.eprintln s!"{name}: `round` does not end"; return 1
  return 0

end StdSha2.Native

def main : List String → IO UInt32
  | ["--undefined-item"] => StdSha2.Native.undefinedItem
  | [path] => StdSha2.Native.rows path
  | _ => IO.eprintln "usage: Runner.lean FILE | --undefined-item" *> pure 2
