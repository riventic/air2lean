import StdSha2.Gen
import StdSha2.Rules

/-!
# std's software SHA-2 `round` is the compression function of FIPS 180-4 (A02)

`round256_spec` and `round512_spec`: from any state and any block, `round` ends with the state's hash value
replaced by `compress` of it and the block, keeps the block, and gives its stack room back. The state is
owned as its field `s` alone, so the block may be the state's own buffer (as `update` calls it).

One text for Zig 0.17.1 and 0.16.0 (`check.sh`). The invariants of the three loops are written by hand:
`air2lean-invgen` has no family for an array filled by index from its earlier items, nor for one array added to
another (ledger `invgen-indexed-fill`). One `fsym` walks all of `round`, through the tail calls that the
translation cuts the unrolled rounds into.
-/

open Zig Zig.FAssn Zig.Sha2

namespace StdSha2

/-! ## SHA-256 -/

namespace Sha256

open crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round

local notation "Locals" => crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals
local notation "Exit" => crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit

/-- `std.math.rotr` rotates. -/
theorem rotr (x r : BitVec 32) (h : r.toNat < 32) : math_rotr__anon_40479be1b309 x r = pure (x.rotateRight r.toNat) := by
  have hm : Zig.mod false r (32 : BitVec 32) = pure r := by
    simp [Zig.mod]; exact congrArg pure (BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt h]))
  have hc : Zig.intCast false false 5 r = pure (BitVec.ofNat 5 r.toNat) := intCast_unsigned_of_lt h
  have e : (BitVec.ofNat 5 r.toNat).toNat = r.toNat := (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt h)
  have hr := (rotateRight_shifts (k := 5) rfl x (BitVec.ofNat 5 r.toNat)).trans (congrArg x.rotateRight e)
  unfold math_rotr__anon_40479be1b309
  rw [hm]
  simp only [zig_unfold, hc]
  exact congrArg (fun x => some (Except.ok x)) hr

/-- Up to Zig 0.16 the bytes of a word are cast through memory. -/
theorem bytes_word (v : Vector (BitVec 8) 4) : reprCast (BitVec 32) v = pure (BitCast.ofLanes v) :=
  reprCast_array_int 1 4 rfl rfl v

/-- `store_word` at the word size: std's big-endian load of word `n` of the block, stored to the schedule. -/
@[fsym] theorem load_word {bs : List (BitVec 8)} {ws : Array Byte} {n m k o : Nat} {hl : k + 4 ≤ bs.length}
    (h : FirstItems (schedule sha256 (blockWord 32 bs)) ws n) (hn : n < 16) (hk : k = 4 * n) (ho : o = 4 * n)
    (hfit : o + 4 ≤ ws.size) (hm : m = n + 1) :
    FirstItems (schedule sha256 (blockWord 32 bs))
      (writeBytes ws o (Enc.encode (byteSwap (BitCast.ofLanes (itemsAt bs k 4 hl)) : BitVec 32))) m :=
  store_word (l := 4) (P := sha256) h hn hk ho hfit hm

/-! ### The loops -/

@[fsym_inv] def _root_.StdSha2.crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round.loop8.inv (i2 i6 v : Ptr) (i local3508 : BitVec 64) (bs : List (BitVec 8)) (A : Nat)
    (s : Locals) : FAssn :=
  (FAssn.ex fun n => ⟪s = { s := i2, local4 := n, i := i, v := v, local3508 := local3508 }⟫) ⋆ ⟪bs.length = 64 ∧ s.local4.toNat ≤ 16⟫ ⋆ up (arr i6 bs) ⋆
    filled 256 16 i2 A (schedule sha256 (blockWord 32 bs)) s.local4.toNat ⋆ unmetered

@[fsym_inv] def _root_.StdSha2.crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round.loop8.meas (s : Locals) : Nat := 16 - s.local4.toNat

@[fsym_inv] def _root_.StdSha2.crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round.loop8.post (i2 i6 v : Ptr) (i local3508 : BitVec 64) (bs : List (BitVec 8)) (A : Nat)
    (r : Exit × Locals) : FAssn :=
  (FAssn.ex fun n => ⟪n.toNat = 16 ∧ r = (.br7, { s := i2, local4 := n, i := i, v := v, local3508 := local3508 })⟫) ⋆ up (arr i6 bs) ⋆
    filled 256 16 i2 A (schedule sha256 (blockWord 32 bs)) 16 ⋆ unmetered

@[fsym_inv] def _root_.StdSha2.crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round.loop38.inv (i2 v : Ptr) (local4 local3508 : BitVec 64) (M : Nat → BitVec 32) (A : Nat)
    (s : Locals) : FAssn :=
  (FAssn.ex fun n => ⟪s = { s := i2, local4 := local4, i := n, v := v, local3508 := local3508 }⟫) ⋆ ⟪16 ≤ s.i.toNat ∧ s.i.toNat ≤ 64⟫ ⋆
    filled 256 16 i2 A (schedule sha256 M) s.i.toNat ⋆ unmetered

@[fsym_inv] def _root_.StdSha2.crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round.loop38.meas (s : Locals) : Nat := 64 - s.i.toNat

set_option linter.unusedVariables false in
@[fsym_inv] def _root_.StdSha2.crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round.loop38.post (i2 v : Ptr) (local4 local3508 : BitVec 64) (M : Nat → BitVec 32) (A : Nat)
    (r : Exit × Locals) : FAssn :=
  (FAssn.ex fun n => ⟪r = (.br37, { s := i2, local4 := local4, i := n, v := v, local3508 := local3508 })⟫) ⋆ up (pts i2 16 (words 64 (schedule sha256 M))) ⋆ unmetered

@[fsym_inv] def _root_.StdSha2.crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round.loop3513.inv (q : Ptr) (v H : Vector (BitVec 32) 8) (s : Locals) : FAssn :=
  FAssn.ex fun u : Vector (BitVec 32) 8 =>
    ⟪s.local3508.toNat ≤ 8 ∧ Added H v u s.local3508.toNat⟫ ⋆ up (pts q 16 u) ⋆ unmetered

@[fsym_inv] def _root_.StdSha2.crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round.loop3513.meas (s : Locals) : Nat := 8 - s.local3508.toNat

@[fsym_inv] def _root_.StdSha2.crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round.loop3513.post (q : Ptr) (v H : Vector (BitVec 32) 8) (r : Exit × Locals) : FAssn :=
  ⟪r.1 = .br3512⟫ ⋆ up (pts q 16 (Vector.zipWith (· + ·) H v)) ⋆ unmetered

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2450000 in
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
  fsym [rotr, words_get, round_store, round_store0, bytes_word, words_done (N := 64), FTotalTriple.store_value, Added.sum]

end Sha256

/-! ## SHA-512 -/

namespace Sha512

open crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round

local notation "Locals" => crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals
local notation "Exit" => crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit

/-- `std.math.rotr` rotates. -/
theorem rotr (x r : BitVec 64) (h : r.toNat < 64) : math_rotr__anon_73568ece3220 x r = pure (x.rotateRight r.toNat) := by
  have hm : Zig.mod false r (64 : BitVec 64) = pure r := by
    simp [Zig.mod]; exact congrArg pure (BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt h]))
  have hc : Zig.intCast false false 6 r = pure (BitVec.ofNat 6 r.toNat) := intCast_unsigned_of_lt h
  have e : (BitVec.ofNat 6 r.toNat).toNat = r.toNat := (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt h)
  have hr := (rotateRight_shifts (k := 6) rfl x (BitVec.ofNat 6 r.toNat)).trans (congrArg x.rotateRight e)
  unfold math_rotr__anon_73568ece3220
  rw [hm]
  simp only [zig_unfold, hc]
  exact congrArg (fun x => some (Except.ok x)) hr

/-- Up to Zig 0.16 the bytes of a word are cast through memory. -/
theorem bytes_word (v : Vector (BitVec 8) 8) : reprCast (BitVec 64) v = pure (BitCast.ofLanes v) :=
  reprCast_array_int 1 8 rfl rfl v

/-- `store_word` at the word size: std's big-endian load of word `n` of the block, stored to the schedule. -/
@[fsym] theorem load_word {bs : List (BitVec 8)} {ws : Array Byte} {n m k o : Nat} {hl : k + 8 ≤ bs.length}
    (h : FirstItems (schedule sha512 (blockWord 64 bs)) ws n) (hn : n < 16) (hk : k = 8 * n) (ho : o = 8 * n)
    (hfit : o + 8 ≤ ws.size) (hm : m = n + 1) :
    FirstItems (schedule sha512 (blockWord 64 bs))
      (writeBytes ws o (Enc.encode (byteSwap (BitCast.ofLanes (itemsAt bs k 8 hl)) : BitVec 64))) m :=
  store_word (l := 8) (P := sha512) h hn hk ho hfit hm

/-! ### The loops -/

@[fsym_inv] def _root_.StdSha2.crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round.loop7.inv (p1 i2 v : Ptr) (local4316 : BitVec 64) (bs : List (BitVec 8)) (A : Nat)
    (s : Locals) : FAssn :=
  (FAssn.ex fun n => ⟪s = { s := i2, i := n, v := v, local4316 := local4316 }⟫) ⋆ ⟪bs.length = 128 ∧ s.i.toNat ≤ 16⟫ ⋆ up (arr p1 bs) ⋆
    filled 640 8 i2 A (schedule sha512 (blockWord 64 bs)) s.i.toNat ⋆ unmetered

@[fsym_inv] def _root_.StdSha2.crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round.loop7.meas (s : Locals) : Nat := 16 - s.i.toNat

@[fsym_inv] def _root_.StdSha2.crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round.loop7.post (p1 i2 v : Ptr) (local4316 : BitVec 64) (bs : List (BitVec 8)) (A : Nat)
    (r : Exit × Locals) : FAssn :=
  (FAssn.ex fun n => ⟪n.toNat = 16 ∧ r = (.br6, { s := i2, i := n, v := v, local4316 := local4316 })⟫) ⋆ up (arr p1 bs) ⋆
    filled 640 8 i2 A (schedule sha512 (blockWord 64 bs)) 16 ⋆ unmetered

@[fsym_inv] def _root_.StdSha2.crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round.loop46.inv (i2 v : Ptr) (local4316 : BitVec 64) (M : Nat → BitVec 64) (A : Nat)
    (s : Locals) : FAssn :=
  (FAssn.ex fun n => ⟪s = { s := i2, i := n, v := v, local4316 := local4316 }⟫) ⋆ ⟪16 ≤ s.i.toNat ∧ s.i.toNat ≤ 80⟫ ⋆
    filled 640 8 i2 A (schedule sha512 M) s.i.toNat ⋆ unmetered

@[fsym_inv] def _root_.StdSha2.crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round.loop46.meas (s : Locals) : Nat := 80 - s.i.toNat

set_option linter.unusedVariables false in
@[fsym_inv] def _root_.StdSha2.crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round.loop46.post (i2 v : Ptr) (local4316 : BitVec 64) (M : Nat → BitVec 64) (A : Nat)
    (r : Exit × Locals) : FAssn :=
  (FAssn.ex fun n => ⟪r = (.br45, { s := i2, i := n, v := v, local4316 := local4316 })⟫) ⋆ up (pts i2 8 (words 80 (schedule sha512 M))) ⋆ unmetered

@[fsym_inv] def _root_.StdSha2.crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round.loop4321.inv (q : Ptr) (v H : Vector (BitVec 64) 8) (s : Locals) : FAssn :=
  FAssn.ex fun u : Vector (BitVec 64) 8 =>
    ⟪s.local4316.toNat ≤ 8 ∧ Added H v u s.local4316.toNat⟫ ⋆ up (pts q 8 u) ⋆ unmetered

@[fsym_inv] def _root_.StdSha2.crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round.loop4321.meas (s : Locals) : Nat := 8 - s.local4316.toNat

@[fsym_inv] def _root_.StdSha2.crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round.loop4321.post (q : Ptr) (v H : Vector (BitVec 64) 8) (r : Exit × Locals) : FAssn :=
  ⟪r.1 = .br4320⟫ ⋆ up (pts q 8 (Vector.zipWith (· + ·) H v)) ⋆ unmetered

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3050000 in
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
  fsym [rotr, words_get, round_store, round_store0, bytes_word, words_done (N := 80), FTotalTriple.store_value, Added.sum]

end Sha512

end StdSha2
