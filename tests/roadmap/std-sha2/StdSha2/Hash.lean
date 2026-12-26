import StdSha2.Stream
import ZigLean.Sep.Mem.Fields

/-!
# std's software SHA-2 `hash` writes the digest (A02)

`hash256_spec`, `hash512_spec`: `hash` makes a state with `init`, gives it the message with `update` and writes the digest
with `final`. `init` returns the state with an undefined buffer, so the translation returns its bytes (`Zig.Bytes`,
docs/generated-code.md, "Values with undefined parts"), and `hash` stores them to its local. The proofs are clients of
`update256_spec` and `final256_spec` (Stream.lean). What is new here is the local's block: the bytes of `init` are the
state after no message (`start_state`), in the pieces that the library splits bytes into (`EUpd.split_pieces`: the undefined
buffer is a gap), and `free` takes the pieces back (`FTotalTriple.free_room_pieces`).
-/

open Zig Zig.FAssn Zig.Sha2

namespace StdSha2

/-! ## SHA-256 -/

namespace Sha256

local notation "State" => crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256
local notation "init" => crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_init
local notation "update" => crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_update
local notation "final" => crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_final
local notation "hash" => crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_hash

attribute [local irreducible] crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_update crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_final

/-- The bytes that `init` returns: the buffer is undefined. -/
def start : Array Byte :=
  writeBytes (Enc.encode ({ s := iv256, buf := default, buf_len := 0, total_len := 0 } : State)) 40 (.replicate 64 .undef)

theorem init256_eq (o : crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_Options) : init o = pure start := rfl

/-- The state, field by field, with its buffer and its padding as gaps. -/
def pieces (v : Vector (BitVec 32) 8) (total : BitVec 64) (len : BitVec 8) : List SPiece :=
  [.field ⟨_, inferInstance, 0, 16, v⟩, .field ⟨_, inferInstance, 32, 8, total⟩, .gap 40 64,
    .field ⟨_, inferInstance, 104, 1, len⟩, .gap 105 7]

theorem start_holds : All (·.Dec start) (pieces iv256 0 0) :=
  All.imp (fun _ => SPiece.dec_of_encd) ⟨⟨by decide +kernel, lawfulEnc_vector _⟩, ⟨by decide +kernel, inferInstance⟩, trivial, ⟨by decide +kernel, inferInstance⟩, trivial, trivial⟩

/-- `init`'s bytes are the state after no message, and the padding behind it. -/
theorem start_state {p : Ptr} {A S : Nat} {K : BlockKind} {bs : Array Byte} (he : bs = start) :
    EUpd (up (regionIn p A S K 16 bs)) (Hashing p iv256 [] ⋆ up (padBytes (p.add 105) 7)) := by
  subst he
  have hs : start.size = 112 := by decide +kernel
  refine (EUpd.split_pieces (by rw [hs]; rfl) rfl start_holds).trans (EUpd.of_imp fun r h => ?_)
  have h : ((up (pts p 16 iv256) ⋆ up (pts (p.add 32) 8 (0 : BitVec 64)) ⋆ up (padBytes (p.add 40) 64) ⋆ up (pts (p.add 104) 1 (0 : BitVec 8))) ⋆
      up (padBytes (p.add 105) 7)) r :=
    of_eq (by ac_rfl) (show (up (pts p 16 iv256) ⋆ up (pts (p.add 32) 8 (0 : BitVec 64)) ⋆ up (padBytes (p.add 40) 64) ⋆ up (pts (p.add 104) 1 (0 : BitVec 8)) ⋆ up (padBytes (p.add 105) 7)) r from h)
  refine sep_mono_left (fun r h => HashState.init (P := sha256) (H := iv256) (B := 64) rfl (by decide) r ?_) h
  simpa only [and_assoc] using
    (cells_gap (φ := fun v total len => v = iv256 ∧ total = 0 ∧ len = 0)).mpr ⟨iv256, 0, 0, ⟨rfl, rfl, rfl⟩, h⟩

/-- `update` on `init`'s bytes. -/
theorem update_start {κ : StackPos} [κ.Budgeted] {k : Nat} (hk : stackCharge 256 16 + stackCharge 32 4 ≤ k)
    (p0 : Ptr) (p1 : Slice) (bs : List (BitVec 8)) {b : BlockId} {A A' S : Nat} {K : BlockKind} {bs' : Array Byte}
    (he : bs' = start) (hb : p1.ptr.block = some b) (hl : bs.length = p1.len.toNat) (hfit : bs.length + 64 < 2 ^ 64) :
    FTotalTriple (up (regionIn p0 A' S K 16 bs') ⋆ known b A ⋆ up (arr p1.ptr bs) ⋆ room κ k ⋆ unmetered) (update p0 p1)
      (fun _ => (Hashing p0 iv256 bs ⋆ up (padBytes (p0.add 105) 7)) ⋆ up (arr p1.ptr bs) ⋆ room κ k ⋆ unmetered) :=
  .eupd (.frame (start_state he)) <|
    ((update256_spec (κ := κ) (A := A) hk p0 p1 iv256 [] bs hb hl hfit (by rw [List.length_nil]; omega)).frame
      (R := up (padBytes (p0.add 105) 7))).conseq (fun _ h => of_eq (by ac_rfl) h) fun _ _ h => of_eq (by ac_rfl) h

/-- `free` of the state's block after `final`. -/
theorem free_state {κ κ' : StackPos} {c k k' : Nat} {p : Ptr} {b : BlockId} (hpb : p.block = some b) (h0 : p.off = 0)
    (hκ : κ' = κ.push c) (hk : k' + c = k) :
    FTotalTriple (((Cells (w := 32) 16 64 8 p (p.add 32) (p.add 40) (p.add 104) (fun _ _ _ bd => bd.size = 64) ⋆
        up (padBytes (p.add 105) 7)) ⋆ bext b 112 .stack) ⋆ (taken κ (some b) c k ⋆ room κ' k'))
      (Zig.free p) (fun _ => room κ k) := by
  refine .of_cases fun r h => ?_
  obtain ⟨_, _, hd, rfl, ⟨_, _, hd', rfl, h1, h2⟩, h3⟩ := h
  obtain ⟨_, _, hd'', rfl, h0', h1⟩ := h1
  obtain ⟨v, total, len, -, h0'⟩ := (cells_gap (φ := fun _ _ _ => True)).mp (by simpa only [true_and] using h0')
  have h : ((up (pts p 16 v) ⋆ up (pts (p.add 32) 8 total) ⋆ up (padBytes (p.add 40) 64) ⋆ up (pts (p.add 104) 1 len)) ⋆
      up (padBytes (p.add 105) 7)) _ := ⟨_, _, hd'', rfl, h0', h1⟩
  have h : (up (pts p 16 v) ⋆ up (pts (p.add 32) 8 total) ⋆ up (padBytes (p.add 40) 64) ⋆ up (pts (p.add 104) 1 len) ⋆ up (padBytes (p.add 105) 7)) _ := of_eq (by ac_rfl) h
  exact ⟨_, _, FTotalTriple.free_room_pieces (ps := pieces v total len) hpb h0 (by decide) rfl hκ hk,
    ⟨_, _, hd, rfl, ⟨_, _, hd', rfl, h, h2⟩, h3⟩, fun _ _ h => h⟩

/-- **std's software SHA-256 `hash`** writes the digest of the message, however long it is: it terminates without
illegal behaviour from `room` for its state and for `round`'s locals, and gives that room back. The output may be
undefined before. `init` leaves the buffer undefined, and no byte of it is read before it is written. -/
theorem _root_.StdSha2.hash256_spec {κ : StackPos} [κ.Budgeted] {k : Nat}
    (hk : stackCharge 112 16 + (stackCharge 256 16 + stackCharge 32 4) ≤ k)
    (p0 : Slice) (p1 : Ptr) (o : crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_Options) (bs : List (BitVec 8)) {b : BlockId} {A Ao So : Nat} {Ko : BlockKind}
    {bo : Array Byte} (hb : p0.ptr.block = some b) (hl : bs.length = p0.len.toNat) (hfit : bs.length + 64 < 2 ^ 64)
    (ho : bo.size = 32) :
    FTotalTriple (known b A ⋆ up (arr p0.ptr bs) ⋆ up (regionIn p1 Ao So Ko 1 bo) ⋆ room κ k ⋆ unmetered) (hash p0 p1 o)
      (fun _ => up (arr p0.ptr bs) ⋆ up (arr p1 (digest sha256 iv256 32 bs)) ⋆ room κ k ⋆ unmetered) := by
  unfold crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_hash
  fsym [init256_eq, update_start (κ := κ.push (stackCharge 112 16)) (k := k - stackCharge 112 16) (by omega) _ _ bs,
    final256_spec (κ := κ.push (stackCharge 112 16)) (k := k - stackCharge 112 16) (by omega) _ _ iv256 bs ho, free_state]

end Sha256

/-! ## SHA-512 -/

namespace Sha512

local notation "State" => crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512
local notation "init" => crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_init
local notation "update" => crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_update
local notation "final" => crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_final
local notation "hash" => crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_hash

attribute [local irreducible] crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_update crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_final

/-- The bytes that `init` returns: the buffer is undefined. -/
def start : Array Byte :=
  writeBytes (Enc.encode ({ s := iv512, buf := default, buf_len := 0, total_len := 0 } : State)) 80 (.replicate 128 .undef)

theorem init512_eq (o : crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_Options) : init o = pure start := rfl

/-- The state, field by field, with its buffer and its padding as gaps. -/
def pieces (v : Vector (BitVec 64) 8) (total : BitVec 128) (len : BitVec 8) : List SPiece :=
  [.field ⟨_, inferInstance, 0, 16, total⟩, .field ⟨_, inferInstance, 16, 8, v⟩, .gap 80 128,
    .field ⟨_, inferInstance, 208, 1, len⟩, .gap 209 15]

theorem start_holds : All (·.Dec start) (pieces iv512 0 0) :=
  All.imp (fun _ => SPiece.dec_of_encd) ⟨⟨by decide +kernel, inferInstance⟩, ⟨by decide +kernel, lawfulEnc_vector _⟩, trivial, ⟨by decide +kernel, inferInstance⟩, trivial, trivial⟩

/-- `init`'s bytes are the state after no message, and the padding behind it. -/
theorem start_state {p : Ptr} {A S : Nat} {K : BlockKind} {bs : Array Byte} (he : bs = start) :
    EUpd (up (regionIn p A S K 16 bs)) (Hashing p iv512 [] ⋆ up (padBytes (p.add 209) 15)) := by
  subst he
  have hs : start.size = 224 := by decide +kernel
  refine (EUpd.split_pieces (by rw [hs]; rfl) rfl start_holds).trans (EUpd.of_imp fun r h => ?_)
  have h : ((up (pts (p.add 16) 8 iv512) ⋆ up (pts p 16 (0 : BitVec 128)) ⋆ up (padBytes (p.add 80) 128) ⋆ up (pts (p.add 208) 1 (0 : BitVec 8))) ⋆
      up (padBytes (p.add 209) 15)) r :=
    of_eq (by ac_rfl) (show (up (pts p 16 (0 : BitVec 128)) ⋆ up (pts (p.add 16) 8 iv512) ⋆ up (padBytes (p.add 80) 128) ⋆ up (pts (p.add 208) 1 (0 : BitVec 8)) ⋆ up (padBytes (p.add 209) 15)) r from h)
  refine sep_mono_left (fun r h => HashState.init (P := sha512) (H := iv512) (B := 128) rfl (by decide) r ?_) h
  simpa only [and_assoc] using
    (cells_gap (φ := fun v total len => v = iv512 ∧ total = 0 ∧ len = 0)).mpr ⟨iv512, 0, 0, ⟨rfl, rfl, rfl⟩, h⟩

/-- `update` on `init`'s bytes. -/
theorem update_start {κ : StackPos} [κ.Budgeted] {k : Nat} (hk : stackCharge 640 8 + stackCharge 64 8 ≤ k)
    (p0 : Ptr) (p1 : Slice) (bs : List (BitVec 8)) {b : BlockId} {A A' S : Nat} {K : BlockKind} {bs' : Array Byte}
    (he : bs' = start) (hb : p1.ptr.block = some b) (hl : bs.length = p1.len.toNat) (hfit : bs.length + 128 < 2 ^ 64) :
    FTotalTriple (up (regionIn p0 A' S K 16 bs') ⋆ known b A ⋆ up (arr p1.ptr bs) ⋆ room κ k ⋆ unmetered) (update p0 p1)
      (fun _ => (Hashing p0 iv512 bs ⋆ up (padBytes (p0.add 209) 15)) ⋆ up (arr p1.ptr bs) ⋆ room κ k ⋆ unmetered) :=
  .eupd (.frame (start_state he)) <|
    ((update512_spec (κ := κ) (A := A) hk p0 p1 iv512 [] bs hb hl hfit (by rw [List.length_nil]; omega)).frame
      (R := up (padBytes (p0.add 209) 15))).conseq (fun _ h => of_eq (by ac_rfl) h) fun _ _ h => of_eq (by ac_rfl) h

/-- `free` of the state's block after `final`. -/
theorem free_state {κ κ' : StackPos} {c k k' : Nat} {p : Ptr} {b : BlockId} (hpb : p.block = some b) (h0 : p.off = 0)
    (hκ : κ' = κ.push c) (hk : k' + c = k) :
    FTotalTriple (((Cells (w := 64) 8 128 16 (p.add 16) p (p.add 80) (p.add 208) (fun _ _ _ bd => bd.size = 128) ⋆
        up (padBytes (p.add 209) 15)) ⋆ bext b 224 .stack) ⋆ (taken κ (some b) c k ⋆ room κ' k'))
      (Zig.free p) (fun _ => room κ k) := by
  refine .of_cases fun r h => ?_
  obtain ⟨_, _, hd, rfl, ⟨_, _, hd', rfl, h1, h2⟩, h3⟩ := h
  obtain ⟨_, _, hd'', rfl, h0', h1⟩ := h1
  obtain ⟨v, total, len, -, h0'⟩ := (cells_gap (φ := fun _ _ _ => True)).mp (by simpa only [true_and] using h0')
  have h : ((up (pts (p.add 16) 8 v) ⋆ up (pts p 16 total) ⋆ up (padBytes (p.add 80) 128) ⋆ up (pts (p.add 208) 1 len)) ⋆
      up (padBytes (p.add 209) 15)) _ := ⟨_, _, hd'', rfl, h0', h1⟩
  have h : (up (pts p 16 total) ⋆ up (pts (p.add 16) 8 v) ⋆ up (padBytes (p.add 80) 128) ⋆ up (pts (p.add 208) 1 len) ⋆ up (padBytes (p.add 209) 15)) _ := of_eq (by ac_rfl) h
  exact ⟨_, _, FTotalTriple.free_room_pieces (ps := pieces v total len) hpb h0 (by decide) rfl hκ hk,
    ⟨_, _, hd, rfl, ⟨_, _, hd', rfl, h, h2⟩, h3⟩, fun _ _ h => h⟩

/-- **std's software SHA-512 `hash`** writes the digest of the message, however long it is: it terminates without
illegal behaviour from `room` for its state and for `round`'s locals, and gives that room back. The output may be
undefined before. `init` leaves the buffer undefined, and no byte of it is read before it is written. -/
theorem _root_.StdSha2.hash512_spec {κ : StackPos} [κ.Budgeted] {k : Nat}
    (hk : stackCharge 224 16 + (stackCharge 640 8 + stackCharge 64 8) ≤ k)
    (p0 : Slice) (p1 : Ptr) (o : crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_Options) (bs : List (BitVec 8)) {b : BlockId} {A Ao So : Nat} {Ko : BlockKind}
    {bo : Array Byte} (hb : p0.ptr.block = some b) (hl : bs.length = p0.len.toNat) (hfit : bs.length + 128 < 2 ^ 64)
    (ho : bo.size = 64) :
    FTotalTriple (known b A ⋆ up (arr p0.ptr bs) ⋆ up (regionIn p1 Ao So Ko 1 bo) ⋆ room κ k ⋆ unmetered) (hash p0 p1 o)
      (fun _ => up (arr p0.ptr bs) ⋆ up (arr p1 (digest sha512 iv512 64 bs)) ⋆ room κ k ⋆ unmetered) := by
  unfold crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_hash
  fsym [init512_eq, update_start (κ := κ.push (stackCharge 224 16)) (k := k - stackCharge 224 16) (by omega) _ _ bs,
    final512_spec (κ := κ.push (stackCharge 224 16)) (k := k - stackCharge 224 16) (by omega) _ _ iv512 bs ho, free_state]

end Sha512

end StdSha2
