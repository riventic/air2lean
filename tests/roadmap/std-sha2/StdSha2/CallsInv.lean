-- air2lean-invgen: {"contracts":["StdSha2.Sha256.rotr","StdSha2.Sha256.bytes_word","StdSha2.Sha256.word_bytes","StdSha2.Sha512.rotr","StdSha2.Sha512.bytes_word","StdSha2.Sha512.word_bytes"],"generator":{"lean":"4.34.0","modules":[["Air2Lean.InvGen","f9c6fd6d75cacd5bc109b79ce1c5ae2d08642af13a6d0d2446682f686173484c"],["Air2Lean.InvGenBranch","d112dd8efbc64a6d0e1e25aabcff21245a651a031e92df753fec399a988bdd7f"],["Air2Lean.InvGenConsume","9020c25450f0d7b40d1df5029457496c11237016d2263aeca15b6c3b382a09be"],["Air2Lean.InvGenIndexed","1c4e106f1d3d04051ee54092bb99ff8d4bffe506f5d53f6535dc839712e3e923"],["Air2Lean.InvGenKeep","ef6b1c02cbb7364c90814d8790524435b795d7c4dea1729c64ef1e845d8f7915"],["Air2Lean.InvGenMain","56b2b4f5adcc6a747f473de3afafa8c4dd27ebfe71d3d7665230c141fbf5851e"],["Air2Lean.InvGenOffer","747e9e07b9c17c81faa634e3b745673d77f3fbe114d8e0d50b7e519b1303e63c"],["Air2Lean.InvGenRetry","ab0b2b49b488f86595980f55453d3d7320b56b8e942b15c03d215378fc576f6e"],["Air2Lean.InvGenState","f8d28c56ab62ff5da1eb5ecf29ababce95994260cbf98de12d4d3f24aeced846"],["Air2Lean.InvGenSwap","2693bdc6f52d10172b6aa17a4bb5364e5087bd1205f8d8308d6d80033cecac5b"],["Air2Lean.InvGenSwept","f65c55e1211b5b4d770c75c37ed2482a39e330645964fe2b7674b079090eca97"],["Air2Lean.Names","ff001de88890760c80567d0faf573fc992039986507cc2e6eba9c2490f11bf61"],["Air2Lean.Revision","0abdb80bf11b8b7e1b0820755e2015f43cce91c00db65dd085b2a8afa6e65f8c"]],"revision":"0f357da5f854bca5595134b441ec09ffa9a263cefa57b1144621c83eeb856da1"},"inputs":[["tests/roadmap/std-sha2/StdSha2/Gen.lean","b52b9760b44f8a6da0efae0c90a729e3756c49f8ec3d5e11849b642461623a6f"],["tests/roadmap/std-sha2/StdSha2/Calls.lean","b2295c8632d0a4b0c760feab1c4a5ebb9be1fa12e6d5c2b0b9143a044a377188"]],"loops":[{"fingerprint":"0a59ea50eef7838d9af532fa812a517be9e3db65ac424f799ca5d6e0e47589e7","function":"crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_final","loop":"crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_final.loop111","none":"an unsupported lifted step: @Zig.mul"},{"fingerprint":"0a59ea50eef7838d9af532fa812a517be9e3db65ac424f799ca5d6e0e47589e7","function":"crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_final","loop":"crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_final.loop72","none":"the struct that parameter 0 of `crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_final` points to (fields [s,\n buf,\n buf_len,\n total_len]): it is 2 translated structures, not one"},{"fingerprint":"1df729efc6df2b5bc9d71138ac870edb27e4131bfe79c7b5978e8bc43777cac2","function":"crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round","loop":"crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round.loop3513","none":"a pointer projection of a parameter that is not an item at a literal index"},{"credits":{"none":"the contracts of the calls state no count of steps"},"family":"indexed","fingerprint":"1df729efc6df2b5bc9d71138ac870edb27e4131bfe79c7b5978e8bc43777cac2","function":"crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round","loop":"crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round.loop38","pruned":[]},{"fingerprint":"1df729efc6df2b5bc9d71138ac870edb27e4131bfe79c7b5978e8bc43777cac2","function":"crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round","loop":"crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round.loop8","none":"a pointer projection of a parameter that is not an item at a literal index"},{"fingerprint":"a905fbdc4193afd3588ad74ca90951554ad45ebf735dd6b1076e477880478119","function":"crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_update","loop":"crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_update.loop83","none":"the struct that parameter 0 of `crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_update` points to (fields [s,\n buf,\n buf_len,\n total_len]): it is 2 translated structures, not one"},{"fingerprint":"4383fc37f5748526387dadd68e07ae78841717e394f383ef0c0608c29bbcda4a","function":"crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_final","loop":"crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_final.loop117","none":"an unsupported lifted step: @Zig.mul"},{"fingerprint":"4383fc37f5748526387dadd68e07ae78841717e394f383ef0c0608c29bbcda4a","function":"crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_final","loop":"crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_final.loop75","none":"the struct that parameter 0 of `crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_final` points to (fields [s,\n buf,\n buf_len,\n total_len]): it is 2 translated structures, not one"},{"fingerprint":"8c728012e3beaf941fdec933236babd2d6f7d3863d1ae6c5e1a3de815fd17463","function":"crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round","loop":"crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round.loop4321","none":"a pointer projection of a parameter that is not an item at a literal index"},{"credits":{"none":"the contracts of the calls state no count of steps"},"family":"indexed","fingerprint":"8c728012e3beaf941fdec933236babd2d6f7d3863d1ae6c5e1a3de815fd17463","function":"crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round","loop":"crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round.loop46","pruned":[]},{"fingerprint":"8c728012e3beaf941fdec933236babd2d6f7d3863d1ae6c5e1a3de815fd17463","function":"crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round","loop":"crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round.loop7","none":"a pointer projection of a parameter that is not an item at a literal index"},{"fingerprint":"3f4ce1ab4825a8b3fd5e3b01f31c40637bc0de49f7d7ddd63166d67cd0d3b434","function":"crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_update","loop":"crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_update.loop83","none":"the struct that parameter 0 of `crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_update` points to (fields [s,\n buf,\n buf_len,\n total_len]): it is 2 translated structures, not one"}],"module":"StdSha2.Gen","namespace":"StdSha2","output":"f1d3d9a2e3e5121bacaf70031b0d981c633226d3302dfc23ac306437db1926a2","specs":["StdSha2.Calls"],"version":3}
import StdSha2.Gen
import StdSha2.Calls
import ZigLean.Sep.Inv.Fill
import ZigLean.Sep.Core.Ghost
import ZigLean.Sep.Fsym.AutoAttr
import ZigLean.Sep.Inv.ListSeg

/-!
Generated by `air2lean-invgen` (`docs/invariant-synthesis.md`) from `StdSha2.Gen`: do not edit.
Untrusted: the proofs that use these definitions are checked by the kernel.
-/

set_option linter.unusedVariables false

namespace StdSha2
open Zig Zig Zig.FAssn

/-- The invariant of `crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round.loop38`, a loop that writes item `i` of `i2`. `s0` holds the locals at loop entry. -/
@[fsym_inv] def crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round.loop38.inv (i2 : Ptr) (A0 S0 : Nat) (K0 : BlockKind) (a0 : Nat) (h0 : Array Byte) (s0 s : crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals) : FAssn :=
  FAssn.ex fun w0 : Array Byte =>
  ⟪4 ∣ a0 ∧
      4 * 64 ≤ h0.size ∧
      w0.size = h0.size ∧
      16 ≤ s0.i.toNat ∧
      7 ≤ s0.i.toNat ∧
      15 ≤ s0.i.toNat ∧
      2 ≤ s0.i.toNat ∧
      s0.i.toNat ≤ s.i.toNat ∧
      s.i.toNat ≤ 64 ∧
      FirstItems (fillUp (T := BitVec 32) (fun u f => addWrap (addWrap (addWrap (f (u - (16 : Nat))) (f (u - (7 : Nat)))) ((f (u - (15 : Nat))).rotateRight (7 : Nat) ^^^ (f (u - (15 : Nat))).rotateRight (18 : Nat) ^^^ shr false (f (u - (15 : Nat))) (3 : BitVec (5 : Nat)))) ((f (u - (2 : Nat))).rotateRight (17 : Nat) ^^^ (f (u - (2 : Nat))).rotateRight (19 : Nat) ^^^ shr false (f (u - (2 : Nat))) (10 : BitVec (5 : Nat)))) s0.i.toNat s.i.toNat (itemAt (BitVec 32) h0)) w0 s.i.toNat ∧
      s.s = s0.s ∧
      s.local4 = s0.local4 ∧
      s.v = s0.v ∧
      s.local3508 = s0.local3508⟫ ⋆
    up (regionIn i2 A0 S0 K0 a0 w0) ⋆
    unmetered

/-- The exit of `crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round.loop38`: every item written. -/
@[fsym_inv] def crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round.loop38.post (i2 : Ptr) (A0 S0 : Nat) (K0 : BlockKind) (a0 : Nat) (h0 : Array Byte) (s0 : crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals) (r : crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit × crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals) : FAssn :=
  FAssn.ex fun w0 : Array Byte =>
  ⟪r.1 = crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit.br37 ∧
      r.2.i.toNat = 64 ∧
      4 ∣ a0 ∧
      4 * 64 ≤ h0.size ∧
      w0.size = h0.size ∧
      16 ≤ s0.i.toNat ∧
      7 ≤ s0.i.toNat ∧
      15 ≤ s0.i.toNat ∧
      2 ≤ s0.i.toNat ∧
      FirstItems (fillUp (T := BitVec 32) (fun u f => addWrap (addWrap (addWrap (f (u - (16 : Nat))) (f (u - (7 : Nat)))) ((f (u - (15 : Nat))).rotateRight (7 : Nat) ^^^ (f (u - (15 : Nat))).rotateRight (18 : Nat) ^^^ shr false (f (u - (15 : Nat))) (3 : BitVec (5 : Nat)))) ((f (u - (2 : Nat))).rotateRight (17 : Nat) ^^^ (f (u - (2 : Nat))).rotateRight (19 : Nat) ^^^ shr false (f (u - (2 : Nat))) (10 : BitVec (5 : Nat)))) s0.i.toNat 64 (itemAt (BitVec 32) h0)) w0 64 ∧
      r.2.s = s0.s ∧
      r.2.local4 = s0.local4 ∧
      r.2.v = s0.v ∧
      r.2.local3508 = s0.local3508⟫ ⋆
    up (regionIn i2 A0 S0 K0 a0 w0) ⋆
    unmetered

/-- The measure of `crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round.loop38`: the items left. -/
@[fsym_inv] def crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round.loop38.meas (i2 : Ptr) (s : crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals) : Nat :=
  64 - s.i.toNat

/-- The invariant of `crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round.loop46`, a loop that writes item `i` of `i2`. `s0` holds the locals at loop entry. -/
@[fsym_inv] def crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round.loop46.inv (i2 : Ptr) (A0 S0 : Nat) (K0 : BlockKind) (a0 : Nat) (h0 : Array Byte) (s0 s : crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals) : FAssn :=
  FAssn.ex fun w0 : Array Byte =>
  ⟪8 ∣ a0 ∧
      8 * 80 ≤ h0.size ∧
      w0.size = h0.size ∧
      16 ≤ s0.i.toNat ∧
      7 ≤ s0.i.toNat ∧
      15 ≤ s0.i.toNat ∧
      2 ≤ s0.i.toNat ∧
      s0.i.toNat ≤ s.i.toNat ∧
      s.i.toNat ≤ 80 ∧
      FirstItems (fillUp (T := BitVec 64) (fun u f => addWrap (addWrap (addWrap (f (u - (16 : Nat))) (f (u - (7 : Nat)))) ((f (u - (15 : Nat))).rotateRight (1 : Nat) ^^^ (f (u - (15 : Nat))).rotateRight (8 : Nat) ^^^ shr false (f (u - (15 : Nat))) (7 : BitVec (6 : Nat)))) ((f (u - (2 : Nat))).rotateRight (19 : Nat) ^^^ (f (u - (2 : Nat))).rotateRight (61 : Nat) ^^^ shr false (f (u - (2 : Nat))) (6 : BitVec (6 : Nat)))) s0.i.toNat s.i.toNat (itemAt (BitVec 64) h0)) w0 s.i.toNat ∧
      s.s = s0.s ∧
      s.v = s0.v ∧
      s.local4316 = s0.local4316⟫ ⋆
    up (regionIn i2 A0 S0 K0 a0 w0) ⋆
    unmetered

/-- The exit of `crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round.loop46`: every item written. -/
@[fsym_inv] def crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round.loop46.post (i2 : Ptr) (A0 S0 : Nat) (K0 : BlockKind) (a0 : Nat) (h0 : Array Byte) (s0 : crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals) (r : crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit × crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals) : FAssn :=
  FAssn.ex fun w0 : Array Byte =>
  ⟪r.1 = crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit.br45 ∧
      r.2.i.toNat = 80 ∧
      8 ∣ a0 ∧
      8 * 80 ≤ h0.size ∧
      w0.size = h0.size ∧
      16 ≤ s0.i.toNat ∧
      7 ≤ s0.i.toNat ∧
      15 ≤ s0.i.toNat ∧
      2 ≤ s0.i.toNat ∧
      FirstItems (fillUp (T := BitVec 64) (fun u f => addWrap (addWrap (addWrap (f (u - (16 : Nat))) (f (u - (7 : Nat)))) ((f (u - (15 : Nat))).rotateRight (1 : Nat) ^^^ (f (u - (15 : Nat))).rotateRight (8 : Nat) ^^^ shr false (f (u - (15 : Nat))) (7 : BitVec (6 : Nat)))) ((f (u - (2 : Nat))).rotateRight (19 : Nat) ^^^ (f (u - (2 : Nat))).rotateRight (61 : Nat) ^^^ shr false (f (u - (2 : Nat))) (6 : BitVec (6 : Nat)))) s0.i.toNat 80 (itemAt (BitVec 64) h0)) w0 80 ∧
      r.2.s = s0.s ∧
      r.2.v = s0.v ∧
      r.2.local4316 = s0.local4316⟫ ⋆
    up (regionIn i2 A0 S0 K0 a0 w0) ⋆
    unmetered

/-- The measure of `crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round.loop46`: the items left. -/
@[fsym_inv] def crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round.loop46.meas (i2 : Ptr) (s : crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals) : Nat :=
  80 - s.i.toNat

end StdSha2
