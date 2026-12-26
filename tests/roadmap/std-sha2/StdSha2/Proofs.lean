import StdSha2.Gen
import StdSha2.Rules
import StdSha2.Inv
import StdSha2.CallsInv

/-!
# std's software SHA-2 `round` is the compression function of FIPS 180-4 (A02)

`round256_spec` and `round512_spec`: from any state and any block, `round` ends with the state's hash value
replaced by `compress` of it and the block, keeps the block, and gives its stack room back. The state is
owned as its field `s` alone, so the block may be the state's own buffer (as `update` calls it).

One text for Zig 0.17.1 and 0.16.0 (`check.sh`). The invariants of the three loops are generated
(`Inv.lean`, and `CallsInv.lean` for a loop with a call of `Calls.lean`). The tail calls have contracts because one walk of `round` ends at
`fsym`'s step budget (ledger `fsym-step-budget`).
-/

open Zig Zig.FAssn Zig.Sha2

namespace StdSha2

/-! ## SHA-256 -/

namespace Sha256

open crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round

local notation "Locals" => crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals
local notation "Exit" => crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit

/-! ### The rounds

Each tail call of the 64 unrolled rounds is the rest of the function (`Rest c t`: from the array after `t`
rounds). Once proved it is irreducible: a call whose state does not fit the contract fails there, and is not
walked into the rounds that follow. -/

abbrev Rest := FromRound sha256 64 (fun p => p) 16 4 16 (L := Locals) (X := Exit) .ret

theorem part3246_spec : Rest part3246 59 := by
  intro p0 i2 v s W H H' hp
  unfold part3246
  fsym [rotr, words_get, round_store, round_store0, FTotalTriple.encField_loadElem, sums_done]

attribute [local irreducible] part3246

theorem part2931_spec : Rest part2931 53 := by
  intro p0 i2 v s W H H' hp
  unfold part2931
  fsym [rotr, words_get, round_store, round_store0, FTotalTriple.encField_loadElem, (part3246_spec _ _ _ _ _ _ _)]

attribute [local irreducible] part2931

theorem part2616_spec : Rest part2616 47 := by
  intro p0 i2 v s W H H' hp
  unfold part2616
  fsym [rotr, words_get, round_store, round_store0, FTotalTriple.encField_loadElem, (part2931_spec _ _ _ _ _ _ _)]

attribute [local irreducible] part2616

theorem part2353_spec : Rest part2353 42 := by
  intro p0 i2 v s W H H' hp
  unfold part2353
  fsym [rotr, words_get, round_store, round_store0, FTotalTriple.encField_loadElem, (part2616_spec _ _ _ _ _ _ _)]

attribute [local irreducible] part2353

theorem part2038_spec : Rest part2038 36 := by
  intro p0 i2 v s W H H' hp
  unfold part2038
  fsym [rotr, words_get, round_store, round_store0, FTotalTriple.encField_loadElem, (part2353_spec _ _ _ _ _ _ _)]

attribute [local irreducible] part2038

theorem part1723_spec : Rest part1723 30 := by
  intro p0 i2 v s W H H' hp
  unfold part1723
  fsym [rotr, words_get, round_store, round_store0, FTotalTriple.encField_loadElem, (part2038_spec _ _ _ _ _ _ _)]

attribute [local irreducible] part1723

theorem part1461_spec : Rest part1461 25 := by
  intro p0 i2 v s W H H' hp
  unfold part1461
  fsym [rotr, words_get, round_store, round_store0, FTotalTriple.encField_loadElem, (part1723_spec _ _ _ _ _ _ _)]

attribute [local irreducible] part1461

theorem part1146_spec : Rest part1146 19 := by
  intro p0 i2 v s W H H' hp
  unfold part1146
  fsym [rotr, words_get, round_store, round_store0, FTotalTriple.encField_loadElem, (part1461_spec _ _ _ _ _ _ _)]

attribute [local irreducible] part1146

theorem part831_spec : Rest part831 13 := by
  intro p0 i2 v s W H H' hp
  unfold part831
  fsym [rotr, words_get, round_store, round_store0, FTotalTriple.encField_loadElem, (part1146_spec _ _ _ _ _ _ _)]

attribute [local irreducible] part831

theorem part516_spec : Rest part516 7 := by
  intro p0 i2 v s W H H' hp
  unfold part516
  fsym [rotr, words_get, round_store, round_store0, FTotalTriple.encField_loadElem, (part831_spec _ _ _ _ _ _ _)]

attribute [local irreducible] part516

theorem part253_spec : Rest part253 2 := by
  intro p0 i2 v s W H H' hp
  unfold part253
  fsym [rotr, words_get, round_store, round_store0, FTotalTriple.encField_loadElem, (part516_spec _ _ _ _ _ _ _)]

attribute [local irreducible] part253

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
/-- **std's software SHA-256 `round` is the compression function**, for every hash value `H` and every block
`bs` of 64 bytes: it terminates without illegal behaviour, the hash value becomes `compress sha256 H bs`, and
the block, the stack and everything else are as before. -/
theorem _root_.StdSha2.round256_spec {κ : StackPos} [κ.Budgeted] {k : Nat}
    (hk : stackCharge 256 16 + stackCharge 32 4 ≤ k) (p0 p1 : Ptr) (H : Vector (BitVec 32) 8)
    (bs : List (BitVec 8)) (h : bs.length = 64) :
    FTotalTriple (up (pts p0 16 H) ⋆ up (arr p1 bs) ⋆ room κ k ⋆ unmetered) (crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round p0 p1)
      (fun _ => up (pts p0 16 (compress sha256 H (blockWord 32 bs))) ⋆ up (arr p1 bs) ⋆ room κ k ⋆ unmetered) := by
  have := lawfulEnc_vector (α := BitVec 32) 8
  have e : pts p0 16 H = pts p0 16 (Sha2.state sha256 (schedule sha256 (blockWord 32 bs)) H 0) := by
    rw [state_zero]
  rw [compress_eq (n := 64) rfl rfl, e]
  unfold crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round
  fsym [rotr, words_get, round_store, round_store0, FTotalTriple.encField_loadElem, (part253_spec _ _ _ _ _ _ _), bytes_word, schedule_done (N := 64) (b := 16) (P := sha256)
    (fun u hu _ => block_word 4 bs (by omega) u hu) (next_word (P := sha256) (r₃ := 3#5) (q₃ := 10#5) rfl rfl), FTotalTriple.store_value]

end Sha256

/-! ## SHA-512 -/

namespace Sha512

open crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round

local notation "Locals" => crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals
local notation "Exit" => crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit

/-! ### The rounds

Each tail call of the 80 unrolled rounds is the rest of the function (`Rest c t`: from the array after `t`
rounds). Once proved it is irreducible: a call whose state does not fit the contract fails there, and is not
walked into the rounds that follow. -/

abbrev Rest := FromRound sha512 80 (·.add 16) 8 8 8 (L := Locals) (X := Exit) .ret

theorem part4004_spec : Rest part4004 74 := by
  intro p0 i2 v s W H H' hp
  unfold part4004
  fsym [rotr, words_get, round_store, round_store0, FTotalTriple.encField_loadElem, sums_done]

attribute [local irreducible] part4004

theorem part3692_spec : Rest part3692 68 := by
  intro p0 i2 v s W H H' hp
  unfold part3692
  fsym [rotr, words_get, round_store, round_store0, FTotalTriple.encField_loadElem, (part4004_spec _ _ _ _ _ _ _)]

attribute [local irreducible] part3692

theorem part3380_spec : Rest part3380 62 := by
  intro p0 i2 v s W H H' hp
  unfold part3380
  fsym [rotr, words_get, round_store, round_store0, FTotalTriple.encField_loadElem, (part3692_spec _ _ _ _ _ _ _)]

attribute [local irreducible] part3380

theorem part3068_spec : Rest part3068 56 := by
  intro p0 i2 v s W H H' hp
  unfold part3068
  fsym [rotr, words_get, round_store, round_store0, FTotalTriple.encField_loadElem, (part3380_spec _ _ _ _ _ _ _)]

attribute [local irreducible] part3068

theorem part2756_spec : Rest part2756 50 := by
  intro p0 i2 v s W H H' hp
  unfold part2756
  fsym [rotr, words_get, round_store, round_store0, FTotalTriple.encField_loadElem, (part3068_spec _ _ _ _ _ _ _)]

attribute [local irreducible] part2756

theorem part2444_spec : Rest part2444 44 := by
  intro p0 i2 v s W H H' hp
  unfold part2444
  fsym [rotr, words_get, round_store, round_store0, FTotalTriple.encField_loadElem, (part2756_spec _ _ _ _ _ _ _)]

attribute [local irreducible] part2444

theorem part2132_spec : Rest part2132 38 := by
  intro p0 i2 v s W H H' hp
  unfold part2132
  fsym [rotr, words_get, round_store, round_store0, FTotalTriple.encField_loadElem, (part2444_spec _ _ _ _ _ _ _)]

attribute [local irreducible] part2132

theorem part1820_spec : Rest part1820 32 := by
  intro p0 i2 v s W H H' hp
  unfold part1820
  fsym [rotr, words_get, round_store, round_store0, FTotalTriple.encField_loadElem, (part2132_spec _ _ _ _ _ _ _)]

attribute [local irreducible] part1820

theorem part1508_spec : Rest part1508 26 := by
  intro p0 i2 v s W H H' hp
  unfold part1508
  fsym [rotr, words_get, round_store, round_store0, FTotalTriple.encField_loadElem, (part1820_spec _ _ _ _ _ _ _)]

attribute [local irreducible] part1508

theorem part1196_spec : Rest part1196 20 := by
  intro p0 i2 v s W H H' hp
  unfold part1196
  fsym [rotr, words_get, round_store, round_store0, FTotalTriple.encField_loadElem, (part1508_spec _ _ _ _ _ _ _)]

attribute [local irreducible] part1196

theorem part884_spec : Rest part884 14 := by
  intro p0 i2 v s W H H' hp
  unfold part884
  fsym [rotr, words_get, round_store, round_store0, FTotalTriple.encField_loadElem, (part1196_spec _ _ _ _ _ _ _)]

attribute [local irreducible] part884

theorem part572_spec : Rest part572 8 := by
  intro p0 i2 v s W H H' hp
  unfold part572
  fsym [rotr, words_get, round_store, round_store0, FTotalTriple.encField_loadElem, (part884_spec _ _ _ _ _ _ _)]

attribute [local irreducible] part572

theorem part260_spec : Rest part260 2 := by
  intro p0 i2 v s W H H' hp
  unfold part260
  fsym [rotr, words_get, round_store, round_store0, FTotalTriple.encField_loadElem, (part572_spec _ _ _ _ _ _ _)]

attribute [local irreducible] part260

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
/-- **std's software SHA-512 `round` is the compression function**, for every hash value `H` and every block
`bs` of 128 bytes: it terminates without illegal behaviour, the hash value becomes `compress sha512 H bs`, and
the block, the stack and everything else are as before. -/
theorem _root_.StdSha2.round512_spec {κ : StackPos} [κ.Budgeted] {k : Nat}
    (hk : stackCharge 640 8 + stackCharge 64 8 ≤ k) (p0 p1 : Ptr) (H : Vector (BitVec 64) 8)
    (bs : List (BitVec 8)) (h : bs.length = 128) (hp : 0 ≤ p0.off) :
    FTotalTriple (up (pts (p0.add 16) 8 H) ⋆ up (arr p1 bs) ⋆ room κ k ⋆ unmetered) (crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round p0 p1)
      (fun _ => up (pts (p0.add 16) 8 (compress sha512 H (blockWord 64 bs))) ⋆ up (arr p1 bs) ⋆ room κ k ⋆ unmetered) := by
  have := lawfulEnc_vector (α := BitVec 64) 8
  have e : pts (p0.add 16) 8 H = pts (p0.add 16) 8 (Sha2.state sha512 (schedule sha512 (blockWord 64 bs)) H 0) := by
    rw [state_zero]
  rw [compress_eq (n := 80) rfl rfl, e]
  unfold crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round
  fsym [rotr, words_get, round_store, round_store0, FTotalTriple.encField_loadElem, (part260_spec _ _ _ _ _ _ _), bytes_word, schedule_done (N := 80) (b := 8) (P := sha512)
    (fun u hu _ => block_word 8 bs (by omega) u hu) (next_word (P := sha512) (r₃ := 7#6) (q₃ := 6#6) rfl rfl), FTotalTriple.store_value]

end Sha512

end StdSha2
