import StdSha2.Proofs

/-!
# std's software SHA-2 `update` and `final` (A02)

For SHA-256 and SHA-512, and a message of any length:
* `update256_spec`, `update512_spec`: from the state after a message, `update` with any bytes gives the state after the
  message and those bytes;
* `final256_spec`, `final512_spec`: `final` writes the digest of the message (FIPS 180-4 padding, one or two last blocks);
* `digest256_spec`, `digest512_spec`: `update` and then `final`, from the state that std's `init` makes, write the digest
  of the bytes. This is the body of std's `hash`. `hash` itself is not translated: `init` returns an undefined buffer by
  value, and the translator rejects that.

The generic part is in `Rules.lean`; the FIPS examples of `digest` are in `ZigLean/Sha2Vectors.lean`.
-/

open Zig Zig.FAssn Zig.Sha2

namespace StdSha2

/-! ## SHA-256 -/

namespace Sha256

local notation "round" => crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round
local notation "update" => crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_update
local notation "Locals" => crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_updateLocals
local notation "Exit" => crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_updateExit

/-- `round`'s contract in the form that `round_slice` and `round_buffer` take. -/
theorem round_block {κ : StackPos} [κ.Budgeted] {k : Nat} (hk : stackCharge 256 16 + stackCharge 32 4 ≤ k)
    (p0 p : Ptr) (H : Vector (BitVec 32) 8) (bs : List (BitVec 8)) (_ : 0 ≤ p0.off) (h : bs.length = 64) :
    FTotalTriple (up (pts p0 16 H) ⋆ up (arr p bs) ⋆ room κ k ⋆ unmetered) (round p0 p)
      (fun _ => up (pts p0 16 (compress sha256 H (blockWord 32 bs))) ⋆ up (arr p bs) ⋆ room κ k ⋆ unmetered) :=
  round256_spec hk p0 p H bs h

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
  refine HashState.elim_arr (B := 64) rfl (by decide) hb fun xs ys v total len bd A' S K b' hm hc hf hs hy hlen ht hb' hap => ?_
  subst hm
  rw [List.length_append] at ht htot
  by_cases h0 : ys = []
  · subst h0
    unfold crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_update
    fsym [round_slice (round_block (κ := κ) hk) (B := 64) rfl, FTotalTriple.memcpyFill, FTotalTriple.ptrLe_of]
  have h0 : 0 < ys.length := List.length_pos_iff.mpr h0
  by_cases h1 : ys.length + bs.length < 64
  · unfold crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_update
    fsym [round_slice (round_block (κ := κ) hk) (B := 64) rfl, FTotalTriple.memcpyFill, FTotalTriple.ptrLe_of]
  · unfold crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_update
    fsym [round_buffer (round_block (κ := κ) hk) (B := 64) rfl, round_slice (round_block (κ := κ) hk) (B := 64) rfl,
      FTotalTriple.memcpyFill, FTotalTriple.ptrLe_of]

/-! ### `final` -/

local notation "final" => crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_final
local notation "FLocals" => crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_finalLocals
local notation "FExit" => crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_finalExit

/-- Up to Zig 0.16 a word is cast to its bytes through memory. -/
theorem word_bytes (x : BitVec 32) : reprCast (Vector (BitVec 8) 4) x = pure (BitCast.toLanes x) :=
  reprCast_int_array 1 4 rfl rfl x

/-- `Digested.step` at the word size. -/
@[fsym] theorem digest_word {V : Vector (BitVec 32) 8} {bo : Array Byte} {i j m o : Nat} {hj : j < 8} (h : Digested V bo i)
    (hi : j = i) (ho : o = 4 * i) (hs : o + 4 ≤ bo.size) (hm : m = i + 1) :
    Digested V (writeBytes bo o (Enc.encode (BitCast.toLanes (w := 8) (n := 4) (byteSwap V[j])))) m :=
  Digested.step (l := 4) h hi ho hs hm

@[fsym_inv] def _root_.StdSha2.crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_final.loop72.inv (p0 : Ptr) (msg pre : List (BitVec 8)) (A S : Nat) (K : BlockKind)
    (s : FLocals) : FAssn :=
  FAssn.ex fun bd : Array Byte =>
    ⟪1 ≤ s.i.toNat ∧ s.i.toNat ≤ 8 ∧ bd.size = 64 ∧ LengthFrom 32 pre msg bd s.i.toNat s.len.toNat⟫ ⋆
    up (regionIn (p0.add 40) A S K 1 bd) ⋆ unmetered

@[fsym_inv] def _root_.StdSha2.crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_final.loop72.meas (s : FLocals) : Nat := 8 - s.i.toNat

@[fsym_inv] def _root_.StdSha2.crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_final.loop72.post (p0 : Ptr) (msg pre : List (BitVec 8)) (A S : Nat) (K : BlockKind)
    (r : FExit × FLocals) : FAssn :=
  FAssn.ex fun bd : Array Byte => ⟪r.1 = .br71 ∧ bd.size = 64 ∧ Filled bd (pre ++ lengthBytes 32 msg.length)⟫ ⋆
    up (regionIn (p0.add 40) A S K 1 bd) ⋆ unmetered

@[fsym_inv] def _root_.StdSha2.crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_final.loop111.inv (p1 i107 : Ptr) (V : Vector (BitVec 32) 8) (A S : Nat)
    (K : BlockKind) (s : FLocals) : FAssn :=
  FAssn.ex fun bo : Array Byte => ⟪s.local108.toNat ≤ 8 ∧ bo.size = 32 ∧ Digested V bo s.local108.toNat⟫ ⋆
    up (pts i107 16 V) ⋆ up (regionIn p1 A S K 1 bo) ⋆ unmetered

@[fsym_inv] def _root_.StdSha2.crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_final.loop111.meas (s : FLocals) : Nat := 8 - s.local108.toNat

@[fsym_inv] def _root_.StdSha2.crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_final.loop111.post (p1 i107 : Ptr) (V : Vector (BitVec 32) 8) (A S : Nat)
    (K : BlockKind) (r : FExit × FLocals) : FAssn :=
  FAssn.ex fun bo : Array Byte => ⟪r.1 = .br110 ∧ bo.size = 32 ∧ Digested V bo 8⟫ ⋆
    up (pts i107 16 V) ⋆ up (regionIn p1 A S K 1 bo) ⋆ unmetered

set_option maxHeartbeats 1000000 in
/-- **std's software SHA-256 `final`** writes the digest of the message, however long it is. The output may be undefined
before. What is left in the state is not said. -/
theorem _root_.StdSha2.final256_spec {κ : StackPos} [κ.Budgeted] {k : Nat} (hk : stackCharge 256 16 + stackCharge 32 4 ≤ k)
    (p0 p1 : Ptr) (H : Vector (BitVec 32) 8) (msg : List (BitVec 8)) {A S : Nat} {K : BlockKind} {bo : Array Byte}
    (ho : bo.size = 32) :
    FTotalTriple (Hashing p0 H msg ⋆ up (regionIn p1 A S K 1 bo) ⋆ room κ k ⋆ unmetered) (final p0 p1)
      (fun _ => Cells (w := 32) 16 64 8 p0 (p0.add 32) (p0.add 40) (p0.add 104) (fun _ _ _ bd => bd.size = 64) ⋆
        up (arr p1 (digest sha256 H 32 msg)) ⋆ room κ k ⋆ unmetered) := by
  refine HashState.elim (B := 64) rfl (by decide) fun xs ys v total len bd A' S' K' b' hm hc hf hs hy hlen ht hb' => ?_
  have := lawfulEnc_vector (α := BitVec 8) 4
  by_cases h0 : ys.length ≤ 55
  · have hl := hc.lastOne (l := 4) (ys := ys) (z := 55 - ys.length) (by decide) (by omega)
    rw [← hm] at hl
    unfold crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_final
    fsym [round_buffer (round_block (κ := κ) hk) (B := 64) rfl (xs := (ys ++ 0x80 :: List.replicate (55 - ys.length) 0) ++ lengthBytes 32 msg.length)
        (by simp [lengthBytes_length]; omega), FTotalTriple.memsetFill, Digested.done, word_bytes]
  · have hl := hc.lastTwo (l := 4) (ys := ys) (y := 63 - ys.length) (by decide) (by omega) (by omega)
    rw [← hm] at hl
    generalize hp : List.replicate (14 * 4) (0 : BitVec 8) = pre at hl
    have hz : Zeros pre := hp ▸ .replicate _
    have hn : pre.length = 56 := by rw [← hp]; rfl
    clear hp
    unfold crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_final
    fsym [round_buffer (round_block (κ := κ) hk) (B := 64) rfl (xs := ys ++ 0x80 :: List.replicate (63 - ys.length) 0)
        (by simp; omega),
      round_buffer (round_block (κ := κ) hk) (B := 64) rfl (xs := pre ++ lengthBytes 32 msg.length)
        (by simp [lengthBytes_length]; omega), FTotalTriple.memsetFill, Digested.done, word_bytes]

/-- **The digest of a message**, from the state that std's `init` makes: `update` with the message, then `final` (the body
of std's `hash`). A message in more parts has one `update256_spec` for each. -/
theorem _root_.StdSha2.digest256_spec {κ : StackPos} [κ.Budgeted] {k : Nat} (hk : stackCharge 256 16 + stackCharge 32 4 ≤ k)
    (p0 p2 : Ptr) (p1 : Slice) (bs : List (BitVec 8)) {b : BlockId} {A Ao So : Nat} {Ko : BlockKind} {bo : Array Byte}
    (hb : p1.ptr.block = some b) (hl : bs.length = p1.len.toNat) (hfit : bs.length + 64 < 2 ^ 64) (ho : bo.size = 32) :
    FTotalTriple (known b A ⋆
        Cells (w := 32) 16 64 8 p0 (p0.add 32) (p0.add 40) (p0.add 104) (fun v total len bd =>
          v = iv256 ∧ total = 0 ∧ len = 0 ∧ bd.size = 64) ⋆
        up (arr p1.ptr bs) ⋆ up (regionIn p2 Ao So Ko 1 bo) ⋆ room κ k ⋆ unmetered)
      (do update p0 p1; final p0 p2)
      (fun _ => Cells (w := 32) 16 64 8 p0 (p0.add 32) (p0.add 40) (p0.add 104) (fun _ _ _ bd => bd.size = 64) ⋆
        up (arr p1.ptr bs) ⋆ up (arr p2 (digest sha256 iv256 32 bs)) ⋆ room κ k ⋆ unmetered) := by
  have u := (update256_spec (κ := κ) (A := A) hk p0 p1 iv256 [] bs hb hl hfit (by rw [List.length_nil]; omega)).frame
    (R := up (regionIn p2 Ao So Ko 1 bo))
  have f := (final256_spec (κ := κ) (A := Ao) (S := So) (K := Ko) hk p0 p2 iv256 bs ho).frame (R := up (arr p1.ptr bs))
  refine ((u.pre fun _ h => ?_).bind fun _ => f.pre fun _ h => of_eq (by ac_rfl) h).post fun _ _ h => of_eq (by ac_rfl) h
  have h := sep_mono_right (R := Hashing p0 iv256 [] ⋆ up (arr p1.ptr bs) ⋆ up (regionIn p2 Ao So Ko 1 bo) ⋆ room κ k ⋆
    unmetered) (fun _ => sep_mono_left (HashState.init (B := 64) rfl (by decide))) h
  exact of_eq (by ac_rfl) h
end Sha256

/-! ## SHA-512 -/

namespace Sha512

local notation "round" => crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round
local notation "update" => crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_update
local notation "Locals" => crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_updateLocals
local notation "Exit" => crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_updateExit

/-- `round`'s contract in the form that `round_slice` and `round_buffer` take. -/
theorem round_block {κ : StackPos} [κ.Budgeted] {k : Nat} (hk : stackCharge 640 8 + stackCharge 64 8 ≤ k)
    (p0 p : Ptr) (H : Vector (BitVec 64) 8) (bs : List (BitVec 8)) (h0 : 0 ≤ p0.off) (h : bs.length = 128) :
    FTotalTriple (up (pts (p0.add 16) 8 H) ⋆ up (arr p bs) ⋆ room κ k ⋆ unmetered) (round p0 p)
      (fun _ => up (pts (p0.add 16) 8 (compress sha512 H (blockWord 64 bs))) ⋆ up (arr p bs) ⋆ room κ k ⋆ unmetered) :=
  round512_spec hk p0 p H bs h h0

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
  refine HashState.elim_arr (B := 128) rfl (by decide) hb fun xs ys v total len bd A' S K b' hm hc hf hs hy hlen ht hb' hap => ?_
  subst hm
  rw [List.length_append] at ht htot
  by_cases h0 : ys = []
  · subst h0
    unfold crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_update
    fsym [round_slice (round_block (κ := κ) hk) (B := 128) rfl, FTotalTriple.memcpyFill, FTotalTriple.ptrLe_of]
  have h0 : 0 < ys.length := List.length_pos_iff.mpr h0
  by_cases h1 : ys.length + bs.length < 128
  · unfold crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_update
    fsym [round_slice (round_block (κ := κ) hk) (B := 128) rfl, FTotalTriple.memcpyFill, FTotalTriple.ptrLe_of]
  · unfold crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_update
    fsym [round_buffer (round_block (κ := κ) hk) (B := 128) rfl, round_slice (round_block (κ := κ) hk) (B := 128) rfl,
      FTotalTriple.memcpyFill, FTotalTriple.ptrLe_of]

/-! ### `final` -/

local notation "final" => crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_final
local notation "FLocals" => crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_finalLocals
local notation "FExit" => crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_finalExit

/-- Up to Zig 0.16 a word is cast to its bytes through memory. -/
theorem word_bytes (x : BitVec 64) : reprCast (Vector (BitVec 8) 8) x = pure (BitCast.toLanes x) :=
  reprCast_int_array 1 8 rfl rfl x

/-- `Digested.step` at the word size. -/
@[fsym] theorem digest_word {V : Vector (BitVec 64) 8} {bo : Array Byte} {i j m o : Nat} {hj : j < 8} (h : Digested V bo i)
    (hi : j = i) (ho : o = 8 * i) (hs : o + 8 ≤ bo.size) (hm : m = i + 1) :
    Digested V (writeBytes bo o (Enc.encode (BitCast.toLanes (w := 8) (n := 8) (byteSwap V[j])))) m :=
  Digested.step (l := 8) h hi ho hs hm

@[fsym_inv] def _root_.StdSha2.crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_final.loop75.inv (p0 : Ptr) (msg pre : List (BitVec 8)) (A S : Nat) (K : BlockKind)
    (s : FLocals) : FAssn :=
  FAssn.ex fun bd : Array Byte =>
    ⟪1 ≤ s.i.toNat ∧ s.i.toNat ≤ 16 ∧ bd.size = 128 ∧ LengthFrom 64 pre msg bd s.i.toNat s.len.toNat⟫ ⋆
    up (regionIn (p0.add 80) A S K 1 bd) ⋆ unmetered

@[fsym_inv] def _root_.StdSha2.crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_final.loop75.meas (s : FLocals) : Nat := 16 - s.i.toNat

@[fsym_inv] def _root_.StdSha2.crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_final.loop75.post (p0 : Ptr) (msg pre : List (BitVec 8)) (A S : Nat) (K : BlockKind)
    (r : FExit × FLocals) : FAssn :=
  FAssn.ex fun bd : Array Byte => ⟪r.1 = .br74 ∧ bd.size = 128 ∧ Filled bd (pre ++ lengthBytes 64 msg.length)⟫ ⋆
    up (regionIn (p0.add 80) A S K 1 bd) ⋆ unmetered

@[fsym_inv] def _root_.StdSha2.crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_final.loop117.inv (p1 i113 : Ptr) (V : Vector (BitVec 64) 8) (A S : Nat)
    (K : BlockKind) (s : FLocals) : FAssn :=
  FAssn.ex fun bo : Array Byte => ⟪s.local114.toNat ≤ 8 ∧ bo.size = 64 ∧ Digested V bo s.local114.toNat⟫ ⋆
    up (pts i113 8 V) ⋆ up (regionIn p1 A S K 1 bo) ⋆ unmetered

@[fsym_inv] def _root_.StdSha2.crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_final.loop117.meas (s : FLocals) : Nat := 8 - s.local114.toNat

@[fsym_inv] def _root_.StdSha2.crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_final.loop117.post (p1 i113 : Ptr) (V : Vector (BitVec 64) 8) (A S : Nat)
    (K : BlockKind) (r : FExit × FLocals) : FAssn :=
  FAssn.ex fun bo : Array Byte => ⟪r.1 = .br116 ∧ bo.size = 64 ∧ Digested V bo 8⟫ ⋆
    up (pts i113 8 V) ⋆ up (regionIn p1 A S K 1 bo) ⋆ unmetered

set_option maxHeartbeats 1000000 in
/-- **std's software SHA-512 `final`** writes the digest of the message, however long it is. The output may be undefined
before. What is left in the state is not said. -/
theorem _root_.StdSha2.final512_spec {κ : StackPos} [κ.Budgeted] {k : Nat} (hk : stackCharge 640 8 + stackCharge 64 8 ≤ k)
    (p0 p1 : Ptr) (H : Vector (BitVec 64) 8) (msg : List (BitVec 8)) {A S : Nat} {K : BlockKind} {bo : Array Byte}
    (ho : bo.size = 64) :
    FTotalTriple (Hashing p0 H msg ⋆ up (regionIn p1 A S K 1 bo) ⋆ room κ k ⋆ unmetered) (final p0 p1)
      (fun _ => Cells (w := 64) 8 128 16 (p0.add 16) p0 (p0.add 80) (p0.add 208) (fun _ _ _ bd => bd.size = 128) ⋆
        up (arr p1 (digest sha512 H 64 msg)) ⋆ room κ k ⋆ unmetered) := by
  refine HashState.elim (B := 128) rfl (by decide) fun xs ys v total len bd A' S' K' b' hm hc hf hs hy hlen ht hb' => ?_
  have := lawfulEnc_vector (α := BitVec 8) 8
  by_cases h0 : ys.length ≤ 111
  · have hl := hc.lastOne (l := 8) (ys := ys) (z := 111 - ys.length) (by decide) (by omega)
    rw [← hm] at hl
    unfold crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_final
    fsym [round_buffer (round_block (κ := κ) hk) (B := 128) rfl (xs := (ys ++ 0x80 :: List.replicate (111 - ys.length) 0) ++ lengthBytes 64 msg.length)
        (by simp [lengthBytes_length]; omega), FTotalTriple.memsetFill, Digested.done, word_bytes]
  · have hl := hc.lastTwo (l := 8) (ys := ys) (y := 127 - ys.length) (by decide) (by omega) (by omega)
    rw [← hm] at hl
    generalize hp : List.replicate (14 * 8) (0 : BitVec 8) = pre at hl
    have hz : Zeros pre := hp ▸ .replicate _
    have hn : pre.length = 112 := by rw [← hp]; rfl
    clear hp
    unfold crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_final
    fsym [round_buffer (round_block (κ := κ) hk) (B := 128) rfl (xs := ys ++ 0x80 :: List.replicate (127 - ys.length) 0)
        (by simp; omega),
      round_buffer (round_block (κ := κ) hk) (B := 128) rfl (xs := pre ++ lengthBytes 64 msg.length)
        (by simp [lengthBytes_length]; omega), FTotalTriple.memsetFill, Digested.done, word_bytes]

/-- **The digest of a message**, from the state that std's `init` makes: `update` with the message, then `final` (the body
of std's `hash`). A message in more parts has one `update512_spec` for each. -/
theorem _root_.StdSha2.digest512_spec {κ : StackPos} [κ.Budgeted] {k : Nat} (hk : stackCharge 640 8 + stackCharge 64 8 ≤ k)
    (p0 p2 : Ptr) (p1 : Slice) (bs : List (BitVec 8)) {b : BlockId} {A Ao So : Nat} {Ko : BlockKind} {bo : Array Byte}
    (hb : p1.ptr.block = some b) (hl : bs.length = p1.len.toNat) (hfit : bs.length + 128 < 2 ^ 64) (ho : bo.size = 64) :
    FTotalTriple (known b A ⋆
        Cells (w := 64) 8 128 16 (p0.add 16) p0 (p0.add 80) (p0.add 208) (fun v total len bd =>
          v = iv512 ∧ total = 0 ∧ len = 0 ∧ bd.size = 128) ⋆
        up (arr p1.ptr bs) ⋆ up (regionIn p2 Ao So Ko 1 bo) ⋆ room κ k ⋆ unmetered)
      (do update p0 p1; final p0 p2)
      (fun _ => Cells (w := 64) 8 128 16 (p0.add 16) p0 (p0.add 80) (p0.add 208) (fun _ _ _ bd => bd.size = 128) ⋆
        up (arr p1.ptr bs) ⋆ up (arr p2 (digest sha512 iv512 64 bs)) ⋆ room κ k ⋆ unmetered) := by
  have u := (update512_spec (κ := κ) (A := A) hk p0 p1 iv512 [] bs hb hl hfit (by rw [List.length_nil]; omega)).frame
    (R := up (regionIn p2 Ao So Ko 1 bo))
  have f := (final512_spec (κ := κ) (A := Ao) (S := So) (K := Ko) hk p0 p2 iv512 bs ho).frame (R := up (arr p1.ptr bs))
  refine ((u.pre fun _ h => ?_).bind fun _ => f.pre fun _ h => of_eq (by ac_rfl) h).post fun _ _ h => of_eq (by ac_rfl) h
  have h := sep_mono_right (R := Hashing p0 iv512 [] ⋆ up (arr p1.ptr bs) ⋆ up (regionIn p2 Ao So Ko 1 bo) ⋆ room κ k ⋆
    unmetered) (fun _ => sep_mono_left (HashState.init (B := 128) rfl (by decide))) h
  exact of_eq (by ac_rfl) h
end Sha512

end StdSha2
