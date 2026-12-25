import StdSha2.Proofs

/-!
# std's software SHA-2 `update` (A02)

`update256_spec` and `update512_spec`: from the state after any message, `update` with any bytes gives the state after the
message and those bytes, for every length of both. The generic part is in `Rules.lean`.
-/

open Zig Zig.FAssn Zig.Sha2

namespace StdSha2

/-! ## SHA-256 -/

namespace Sha256

local notation "round" => crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round
local notation "update" => crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_update
local notation "Locals" => crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_updateLocals
local notation "Exit" => crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_updateExit

/-- `round`'s contract as its callers use it. -/
theorem isRound {κ : StackPos} [κ.Budgeted] {k : Nat} (hk : stackCharge 256 16 + stackCharge 32 4 ≤ k) :
    IsRound sha256 16 (fun p => p) (room κ k ⋆ unmetered) round :=
  fun p0 p H bs _ h => round256_spec hk p0 p H bs h

attribute [local irreducible] crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round

/-- The state at `p0` after the message `msg`. -/
abbrev Hashing (p0 : Ptr) (H : Vector (BitVec 32) 8) (msg : List (BitVec 8)) : FAssn :=
  HashState sha256 16 64 8 p0 (p0.add 32) (p0.add 40) (p0.add 104) H msg

@[fsym_inv] def _root_.StdSha2.crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_update.loop83.inv (p0 : Ptr) (p1 : Slice) (H : Vector (BitVec 32) 8)
    (xs bs : List (BitVec 8)) (κ : StackPos) (k : Nat) (s : Locals) : FAssn :=
  FAssn.ex fun v : Vector (BitVec 32) 8 => ⟪s.off.toNat ≤ bs.length ∧ Upto sha256 H xs bs s.off.toNat v⟫ ⋆
    up (pts p0 16 v) ⋆ up (arr p1.ptr bs) ⋆ room κ k ⋆ unmetered

@[fsym_inv] def _root_.StdSha2.crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_update.loop83.meas (bs : List (BitVec 8)) (s : Locals) : Nat :=
  bs.length - s.off.toNat

@[fsym_inv] def _root_.StdSha2.crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_update.loop83.post (p0 : Ptr) (p1 : Slice) (H : Vector (BitVec 32) 8)
    (xs bs : List (BitVec 8)) (κ : StackPos) (k : Nat) (r : Exit × Locals) : FAssn :=
  FAssn.ex fun v : Vector (BitVec 32) 8 =>
    ⟪r.1 = .br82 ∧ r.2.off.toNat ≤ bs.length ∧ bs.length < r.2.off.toNat + 64 ∧ Upto sha256 H xs bs r.2.off.toNat v⟫ ⋆
    up (pts p0 16 v) ⋆ up (arr p1.ptr bs) ⋆ room κ k ⋆ unmetered

set_option maxHeartbeats 1000000 in
/-- **std's software SHA-256 `update`** adds the bytes `bs` to the message, however many they are and however full the
buffer is. The address of the message's block is a premise: std compares it with the buffer's also when `bs` is empty.
std adds the lengths with overflow checks, so they are premises too. -/
theorem _root_.StdSha2.update256_spec {κ : StackPos} [κ.Budgeted] {k : Nat} (hk : stackCharge 256 16 + stackCharge 32 4 ≤ k)
    (p0 : Ptr) (p1 : Slice) (H : Vector (BitVec 32) 8) (msg bs : List (BitVec 8)) {b : BlockId} {A : Nat}
    (hb : p1.ptr.block = some b) (hl : bs.length = p1.len.toNat) (hfit : bs.length + 64 < 2 ^ 64)
    (htot : msg.length + bs.length < 2 ^ 64) :
    FTotalTriple (known b A ⋆ Hashing p0 H msg ⋆ up (arr p1.ptr bs) ⋆ room κ k ⋆ unmetered) (update p0 p1)
      (fun _ => Hashing p0 H (msg ++ bs) ⋆ up (arr p1.ptr bs) ⋆ room κ k ⋆ unmetered) := by
  refine HashState.elim (B := 64) rfl (by decide) hb fun xs ys v total len bd A' S K b0 hm hc hf hs hy hlen ht hb0 hap => ?_
  subst hm
  rw [List.length_append] at ht htot
  by_cases h0 : ys = []
  · subst h0
    unfold crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_update
    fsym [(isRound (κ := κ) hk).slice (B := 64) rfl, FTotalTriple.memcpyFill, FTotalTriple.ptrLe_of]
  have h0 : 0 < ys.length := List.length_pos_iff.mpr h0
  by_cases h1 : ys.length + bs.length < 64
  · unfold crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_update
    fsym [(isRound (κ := κ) hk).slice (B := 64) rfl, FTotalTriple.memcpyFill, FTotalTriple.ptrLe_of]
  · unfold crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_update
    fsym [(isRound (κ := κ) hk).buffer (B := 64) rfl, (isRound (κ := κ) hk).slice (B := 64) rfl,
      FTotalTriple.memcpyFill, FTotalTriple.ptrLe_of]

end Sha256

/-! ## SHA-512 -/

namespace Sha512

local notation "round" => crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round
local notation "update" => crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_update
local notation "Locals" => crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_updateLocals
local notation "Exit" => crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_updateExit

/-- `round`'s contract as its callers use it. -/
theorem isRound {κ : StackPos} [κ.Budgeted] {k : Nat} (hk : stackCharge 640 8 + stackCharge 64 8 ≤ k) :
    IsRound sha512 8 (fun p => p.add 16) (room κ k ⋆ unmetered) round :=
  fun p0 p H bs h0 h => round512_spec hk p0 p H bs h h0

attribute [local irreducible] crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round

/-- The state at `p0` after the message `msg`. -/
abbrev Hashing (p0 : Ptr) (H : Vector (BitVec 64) 8) (msg : List (BitVec 8)) : FAssn :=
  HashState sha512 8 128 16 (p0.add 16) p0 (p0.add 80) (p0.add 208) H msg

@[fsym_inv] def _root_.StdSha2.crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_update.loop83.inv (p0 : Ptr) (p1 : Slice) (H : Vector (BitVec 64) 8)
    (xs bs : List (BitVec 8)) (κ : StackPos) (k : Nat) (s : Locals) : FAssn :=
  FAssn.ex fun v : Vector (BitVec 64) 8 => ⟪s.off.toNat ≤ bs.length ∧ Upto sha512 H xs bs s.off.toNat v⟫ ⋆
    up (pts (p0.add 16) 8 v) ⋆ up (arr p1.ptr bs) ⋆ room κ k ⋆ unmetered

@[fsym_inv] def _root_.StdSha2.crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_update.loop83.meas (bs : List (BitVec 8)) (s : Locals) : Nat :=
  bs.length - s.off.toNat

@[fsym_inv] def _root_.StdSha2.crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_update.loop83.post (p0 : Ptr) (p1 : Slice) (H : Vector (BitVec 64) 8)
    (xs bs : List (BitVec 8)) (κ : StackPos) (k : Nat) (r : Exit × Locals) : FAssn :=
  FAssn.ex fun v : Vector (BitVec 64) 8 =>
    ⟪r.1 = .br82 ∧ r.2.off.toNat ≤ bs.length ∧ bs.length < r.2.off.toNat + 128 ∧ Upto sha512 H xs bs r.2.off.toNat v⟫ ⋆
    up (pts (p0.add 16) 8 v) ⋆ up (arr p1.ptr bs) ⋆ room κ k ⋆ unmetered

set_option maxHeartbeats 1000000 in
/-- **std's software SHA-512 `update`** adds the bytes `bs` to the message, however many they are and however full the
buffer is. The address of the message's block is a premise: std compares it with the buffer's also when `bs` is empty.
std adds the lengths with overflow checks, so they are premises too. -/
theorem _root_.StdSha2.update512_spec {κ : StackPos} [κ.Budgeted] {k : Nat} (hk : stackCharge 640 8 + stackCharge 64 8 ≤ k)
    (p0 : Ptr) (p1 : Slice) (H : Vector (BitVec 64) 8) (msg bs : List (BitVec 8)) {b : BlockId} {A : Nat}
    (hb : p1.ptr.block = some b) (hl : bs.length = p1.len.toNat) (hfit : bs.length + 128 < 2 ^ 64)
    (htot : msg.length + bs.length < 2 ^ 128) :
    FTotalTriple (known b A ⋆ Hashing p0 H msg ⋆ up (arr p1.ptr bs) ⋆ room κ k ⋆ unmetered) (update p0 p1)
      (fun _ => Hashing p0 H (msg ++ bs) ⋆ up (arr p1.ptr bs) ⋆ room κ k ⋆ unmetered) := by
  refine HashState.elim (B := 128) rfl (by decide) hb fun xs ys v total len bd A' S K b0 hm hc hf hs hy hlen ht hb0 hap => ?_
  subst hm
  rw [List.length_append] at ht htot
  by_cases h0 : ys = []
  · subst h0
    unfold crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_update
    fsym [(isRound (κ := κ) hk).slice (B := 128) rfl, FTotalTriple.memcpyFill, FTotalTriple.ptrLe_of]
  have h0 : 0 < ys.length := List.length_pos_iff.mpr h0
  by_cases h1 : ys.length + bs.length < 128
  · unfold crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_update
    fsym [(isRound (κ := κ) hk).slice (B := 128) rfl, FTotalTriple.memcpyFill, FTotalTriple.ptrLe_of]
  · unfold crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_update
    fsym [(isRound (κ := κ) hk).buffer (B := 128) rfl, (isRound (κ := κ) hk).slice (B := 128) rfl,
      FTotalTriple.memcpyFill, FTotalTriple.ptrLe_of]

end Sha512

end StdSha2
