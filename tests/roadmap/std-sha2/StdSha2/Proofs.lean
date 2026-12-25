import StdSha2.Gen
import StdSha2.Rules

/-!
# std's software SHA-2 `round` is the compression function of FIPS 180-4 (A02)

`round256_spec` and `round512_spec`: from any state and any block, `round` ends with the state's hash value
replaced by `compress` of it and the block, keeps the block, and gives its stack room back. The state is
owned as its field `s` alone, so the block may be the state's own buffer (as `update` calls it).

Rendered by `proofs.py` from `Gen.lean` (one text for both functions and every Zig version). The invariants
of the three loops are written by hand: `air2lean-invgen` has no family for an array filled by index from its
earlier items, nor for one array added to another (ledger `invgen-indexed-fill`).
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

/-- The schedule in memory: the first `n` words of `f`. -/
abbrev filled (q : Ptr) (A : Nat) (f : Nat → BitVec 32) (n : Nat) : FAssn :=
  FAssn.ex fun ws : Array Byte => ⟪ws.size = 256 ∧ FirstItems f ws n⟫ ⋆ up (regionIn q A 256 .stack 16 ws)

@[fsym_inv] def _root_.StdSha2.crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round.loop8.inv (i2 i6 v : Ptr) (i local3508 : BitVec 64) (bs : List (BitVec 8)) (A : Nat)
    (s : Locals) : FAssn :=
  (FAssn.ex fun n => ⟪s = { s := i2, local4 := n, i := i, v := v, local3508 := local3508 }⟫) ⋆ ⟪bs.length = 64 ∧ s.local4.toNat ≤ 16⟫ ⋆ up (arr i6 bs) ⋆
    filled i2 A (schedule sha256 (blockWord 32 bs)) s.local4.toNat ⋆ unmetered

@[fsym_inv] def _root_.StdSha2.crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round.loop8.meas (s : Locals) : Nat := 16 - s.local4.toNat

@[fsym_inv] def _root_.StdSha2.crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round.loop8.post (i2 i6 v : Ptr) (i local3508 : BitVec 64) (bs : List (BitVec 8)) (A : Nat)
    (r : Exit × Locals) : FAssn :=
  (FAssn.ex fun n => ⟪n.toNat = 16 ∧ r = (.br7, { s := i2, local4 := n, i := i, v := v, local3508 := local3508 })⟫) ⋆ up (arr i6 bs) ⋆
    filled i2 A (schedule sha256 (blockWord 32 bs)) 16 ⋆ unmetered

@[fsym_inv] def _root_.StdSha2.crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round.loop38.inv (i2 v : Ptr) (local4 local3508 : BitVec 64) (M : Nat → BitVec 32) (A : Nat)
    (s : Locals) : FAssn :=
  (FAssn.ex fun n => ⟪s = { s := i2, local4 := local4, i := n, v := v, local3508 := local3508 }⟫) ⋆ ⟪16 ≤ s.i.toNat ∧ s.i.toNat ≤ 64⟫ ⋆
    filled i2 A (schedule sha256 M) s.i.toNat ⋆ unmetered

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

/-! ### The rounds

The translation cuts the 64 unrolled rounds into tail calls (`part…`). The specification of each is the rest
of the function: from the array after `t` rounds to the sum at `d.s`. Once proved, a part is irreducible: a
call whose state does not fit the specification fails there, and is not walked into the rounds that follow. -/

abbrev FromRound (c : Ptr → Ptr → Ptr → MM Locals Exit) (t : Nat) : Prop :=
  ∀ (p0 i2 v : Ptr) (s : Locals) (W : Nat → BitVec 32) (H H' : Vector (BitVec 32) 8), 0 ≤ p0.off →
    FTotalTriple (up (pts p0 16 H') ⋆ up (pts v 4 (Sha2.state sha256 W H t)) ⋆ up (pts i2 16 (words 64 W)) ⋆
        unmetered)
      ((c p0 i2 v).run s)
      (fun r => ⟪r.1 = .ret⟫ ⋆ up (pts p0 16 (Vector.zipWith (· + ·) H' (Sha2.state sha256 W H 64))) ⋆
        (FAssn.ex fun x : Vector (BitVec 32) 8 => up (pts v 4 x)) ⋆ up (pts i2 16 (words 64 W)) ⋆ unmetered)

theorem part3246_spec : FromRound part3246 59 := by
  intro p0 i2 v s W H H' hp
  have h0 : Added H' (Sha2.state sha256 W H 64) H' 0 := .zero rfl
  unfold part3246
  fsym [rotr, words_get, round_store, round_store0, FTotalTriple.encField_loadElem, Added.sum]

attribute [local irreducible] part3246

theorem part2931_spec : FromRound part2931 53 := by
  intro p0 i2 v s W H H' hp
  unfold part2931
  fsym [rotr, words_get, round_store, round_store0, FTotalTriple.encField_loadElem, (part3246_spec _ _ _ _ _ _ _)]

attribute [local irreducible] part2931

theorem part2616_spec : FromRound part2616 47 := by
  intro p0 i2 v s W H H' hp
  unfold part2616
  fsym [rotr, words_get, round_store, round_store0, FTotalTriple.encField_loadElem, (part2931_spec _ _ _ _ _ _ _)]

attribute [local irreducible] part2616

theorem part2353_spec : FromRound part2353 42 := by
  intro p0 i2 v s W H H' hp
  unfold part2353
  fsym [rotr, words_get, round_store, round_store0, FTotalTriple.encField_loadElem, (part2616_spec _ _ _ _ _ _ _)]

attribute [local irreducible] part2353

theorem part2038_spec : FromRound part2038 36 := by
  intro p0 i2 v s W H H' hp
  unfold part2038
  fsym [rotr, words_get, round_store, round_store0, FTotalTriple.encField_loadElem, (part2353_spec _ _ _ _ _ _ _)]

attribute [local irreducible] part2038

theorem part1723_spec : FromRound part1723 30 := by
  intro p0 i2 v s W H H' hp
  unfold part1723
  fsym [rotr, words_get, round_store, round_store0, FTotalTriple.encField_loadElem, (part2038_spec _ _ _ _ _ _ _)]

attribute [local irreducible] part1723

theorem part1461_spec : FromRound part1461 25 := by
  intro p0 i2 v s W H H' hp
  unfold part1461
  fsym [rotr, words_get, round_store, round_store0, FTotalTriple.encField_loadElem, (part1723_spec _ _ _ _ _ _ _)]

attribute [local irreducible] part1461

theorem part1146_spec : FromRound part1146 19 := by
  intro p0 i2 v s W H H' hp
  unfold part1146
  fsym [rotr, words_get, round_store, round_store0, FTotalTriple.encField_loadElem, (part1461_spec _ _ _ _ _ _ _)]

attribute [local irreducible] part1146

theorem part831_spec : FromRound part831 13 := by
  intro p0 i2 v s W H H' hp
  unfold part831
  fsym [rotr, words_get, round_store, round_store0, FTotalTriple.encField_loadElem, (part1146_spec _ _ _ _ _ _ _)]

attribute [local irreducible] part831

theorem part516_spec : FromRound part516 7 := by
  intro p0 i2 v s W H H' hp
  unfold part516
  fsym [rotr, words_get, round_store, round_store0, FTotalTriple.encField_loadElem, (part831_spec _ _ _ _ _ _ _)]

attribute [local irreducible] part516

theorem part253_spec : FromRound part253 2 := by
  intro p0 i2 v s W H H' hp
  unfold part253
  fsym [rotr, words_get, round_store, round_store0, FTotalTriple.encField_loadElem, (part516_spec _ _ _ _ _ _ _)]

attribute [local irreducible] part253


set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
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
  fsym [rotr, words_get, round_store, round_store0, FTotalTriple.encField_loadElem, (part253_spec _ _ _ _ _ _ _), bytes_word, words_done (N := 64), FTotalTriple.store_value]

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

/-- The schedule in memory: the first `n` words of `f`. -/
abbrev filled (q : Ptr) (A : Nat) (f : Nat → BitVec 64) (n : Nat) : FAssn :=
  FAssn.ex fun ws : Array Byte => ⟪ws.size = 640 ∧ FirstItems f ws n⟫ ⋆ up (regionIn q A 640 .stack 8 ws)

@[fsym_inv] def _root_.StdSha2.crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round.loop7.inv (p1 i2 v : Ptr) (local4316 : BitVec 64) (bs : List (BitVec 8)) (A : Nat)
    (s : Locals) : FAssn :=
  (FAssn.ex fun n => ⟪s = { s := i2, i := n, v := v, local4316 := local4316 }⟫) ⋆ ⟪bs.length = 128 ∧ s.i.toNat ≤ 16⟫ ⋆ up (arr p1 bs) ⋆
    filled i2 A (schedule sha512 (blockWord 64 bs)) s.i.toNat ⋆ unmetered

@[fsym_inv] def _root_.StdSha2.crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round.loop7.meas (s : Locals) : Nat := 16 - s.i.toNat

@[fsym_inv] def _root_.StdSha2.crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round.loop7.post (p1 i2 v : Ptr) (local4316 : BitVec 64) (bs : List (BitVec 8)) (A : Nat)
    (r : Exit × Locals) : FAssn :=
  (FAssn.ex fun n => ⟪n.toNat = 16 ∧ r = (.br6, { s := i2, i := n, v := v, local4316 := local4316 })⟫) ⋆ up (arr p1 bs) ⋆
    filled i2 A (schedule sha512 (blockWord 64 bs)) 16 ⋆ unmetered

@[fsym_inv] def _root_.StdSha2.crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round.loop46.inv (i2 v : Ptr) (local4316 : BitVec 64) (M : Nat → BitVec 64) (A : Nat)
    (s : Locals) : FAssn :=
  (FAssn.ex fun n => ⟪s = { s := i2, i := n, v := v, local4316 := local4316 }⟫) ⋆ ⟪16 ≤ s.i.toNat ∧ s.i.toNat ≤ 80⟫ ⋆
    filled i2 A (schedule sha512 M) s.i.toNat ⋆ unmetered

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

/-! ### The rounds

The translation cuts the 80 unrolled rounds into tail calls (`part…`). The specification of each is the rest
of the function: from the array after `t` rounds to the sum at `d.s`. Once proved, a part is irreducible: a
call whose state does not fit the specification fails there, and is not walked into the rounds that follow. -/

abbrev FromRound (c : Ptr → Ptr → Ptr → MM Locals Exit) (t : Nat) : Prop :=
  ∀ (p0 i2 v : Ptr) (s : Locals) (W : Nat → BitVec 64) (H H' : Vector (BitVec 64) 8), 0 ≤ p0.off →
    FTotalTriple (up (pts (p0.add 16) 8 H') ⋆ up (pts v 8 (Sha2.state sha512 W H t)) ⋆ up (pts i2 8 (words 80 W)) ⋆
        unmetered)
      ((c p0 i2 v).run s)
      (fun r => ⟪r.1 = .ret⟫ ⋆ up (pts (p0.add 16) 8 (Vector.zipWith (· + ·) H' (Sha2.state sha512 W H 80))) ⋆
        (FAssn.ex fun x : Vector (BitVec 64) 8 => up (pts v 8 x)) ⋆ up (pts i2 8 (words 80 W)) ⋆ unmetered)

theorem part4004_spec : FromRound part4004 74 := by
  intro p0 i2 v s W H H' hp
  have h0 : Added H' (Sha2.state sha512 W H 80) H' 0 := .zero rfl
  unfold part4004
  fsym [rotr, words_get, round_store, round_store0, FTotalTriple.encField_loadElem, Added.sum]

attribute [local irreducible] part4004

theorem part3692_spec : FromRound part3692 68 := by
  intro p0 i2 v s W H H' hp
  unfold part3692
  fsym [rotr, words_get, round_store, round_store0, FTotalTriple.encField_loadElem, (part4004_spec _ _ _ _ _ _ _)]

attribute [local irreducible] part3692

theorem part3380_spec : FromRound part3380 62 := by
  intro p0 i2 v s W H H' hp
  unfold part3380
  fsym [rotr, words_get, round_store, round_store0, FTotalTriple.encField_loadElem, (part3692_spec _ _ _ _ _ _ _)]

attribute [local irreducible] part3380

theorem part3068_spec : FromRound part3068 56 := by
  intro p0 i2 v s W H H' hp
  unfold part3068
  fsym [rotr, words_get, round_store, round_store0, FTotalTriple.encField_loadElem, (part3380_spec _ _ _ _ _ _ _)]

attribute [local irreducible] part3068

theorem part2756_spec : FromRound part2756 50 := by
  intro p0 i2 v s W H H' hp
  unfold part2756
  fsym [rotr, words_get, round_store, round_store0, FTotalTriple.encField_loadElem, (part3068_spec _ _ _ _ _ _ _)]

attribute [local irreducible] part2756

theorem part2444_spec : FromRound part2444 44 := by
  intro p0 i2 v s W H H' hp
  unfold part2444
  fsym [rotr, words_get, round_store, round_store0, FTotalTriple.encField_loadElem, (part2756_spec _ _ _ _ _ _ _)]

attribute [local irreducible] part2444

theorem part2132_spec : FromRound part2132 38 := by
  intro p0 i2 v s W H H' hp
  unfold part2132
  fsym [rotr, words_get, round_store, round_store0, FTotalTriple.encField_loadElem, (part2444_spec _ _ _ _ _ _ _)]

attribute [local irreducible] part2132

theorem part1820_spec : FromRound part1820 32 := by
  intro p0 i2 v s W H H' hp
  unfold part1820
  fsym [rotr, words_get, round_store, round_store0, FTotalTriple.encField_loadElem, (part2132_spec _ _ _ _ _ _ _)]

attribute [local irreducible] part1820

theorem part1508_spec : FromRound part1508 26 := by
  intro p0 i2 v s W H H' hp
  unfold part1508
  fsym [rotr, words_get, round_store, round_store0, FTotalTriple.encField_loadElem, (part1820_spec _ _ _ _ _ _ _)]

attribute [local irreducible] part1508

theorem part1196_spec : FromRound part1196 20 := by
  intro p0 i2 v s W H H' hp
  unfold part1196
  fsym [rotr, words_get, round_store, round_store0, FTotalTriple.encField_loadElem, (part1508_spec _ _ _ _ _ _ _)]

attribute [local irreducible] part1196

theorem part884_spec : FromRound part884 14 := by
  intro p0 i2 v s W H H' hp
  unfold part884
  fsym [rotr, words_get, round_store, round_store0, FTotalTriple.encField_loadElem, (part1196_spec _ _ _ _ _ _ _)]

attribute [local irreducible] part884

theorem part572_spec : FromRound part572 8 := by
  intro p0 i2 v s W H H' hp
  unfold part572
  fsym [rotr, words_get, round_store, round_store0, FTotalTriple.encField_loadElem, (part884_spec _ _ _ _ _ _ _)]

attribute [local irreducible] part572

theorem part260_spec : FromRound part260 2 := by
  intro p0 i2 v s W H H' hp
  unfold part260
  fsym [rotr, words_get, round_store, round_store0, FTotalTriple.encField_loadElem, (part572_spec _ _ _ _ _ _ _)]

attribute [local irreducible] part260


set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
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
  fsym [rotr, words_get, round_store, round_store0, FTotalTriple.encField_loadElem, (part260_spec _ _ _ _ _ _ _), bytes_word, words_done (N := 80), FTotalTriple.store_value]

end Sha512

end StdSha2
