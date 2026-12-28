import StdSha2.Proofs

/-!
# `round` on the blocks of a message (A02)

The contracts of `round` that the walks of `update` and `final` use, and `BlocksInv.lean` is generated with
(`scripts/invgen.py`): the block is a part of an array (`round_blocks`).
-/

open Zig Zig.FAssn Zig.Sha2

namespace StdSha2

namespace Sha256

local notation "round" => crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round

/-- `round`'s contract in the form that `round_slice` and `round_buffer` take. -/
theorem round_block {κ : StackPos} [κ.Budgeted] {k : Nat} (hk : stackCharge 256 16 + stackCharge 32 4 ≤ k)
    (p0 p : Ptr) (H : Vector (BitVec 32) 8) (bs : List (BitVec 8)) (_ : 0 ≤ p0.off) (h : bs.length = 64) :
    FTotalTriple (up (pts p0 16 H) ⋆ up (arr p bs) ⋆ room κ k ⋆ unmetered) (round p0 p)
      (fun _ => up (pts p0 16 (compress sha256 H (blockWord 32 bs))) ⋆ up (arr p bs) ⋆ room κ k ⋆ unmetered) :=
  round256_spec hk p0 p H bs h

/-- `round` on a block of the array `bs`. -/
theorem round_blocks {κ : StackPos} [κ.Budgeted] {k : Nat} (hk : stackCharge 256 16 + stackCharge 32 4 ≤ k)
    (p0 p q : Ptr) (H : Vector (BitVec 32) 8) (bs : List (BitVec 8)) (hp0 : 0 ≤ p0.off) (hq : q.block = p.block)
    (h0 : p.off ≤ q.off) (h : (q.off - p.off).toNat + 64 ≤ bs.length) :
    FTotalTriple (up (pts p0 16 H) ⋆ up (arr p bs) ⋆ room κ k ⋆ unmetered) (round p0 q)
      (fun _ => up (pts p0 16 (compress sha256 H (blockWord 32 ((bs.drop (q.off - p.off).toNat).take 64)))) ⋆
        up (arr p bs) ⋆ room κ k ⋆ unmetered) :=
  round_slice (d := id) (round_block hk) rfl hp0 hq h0 h

end Sha256

namespace Sha512

local notation "round" => crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round

/-- `round`'s contract in the form that `round_slice` and `round_buffer` take. -/
theorem round_block {κ : StackPos} [κ.Budgeted] {k : Nat} (hk : stackCharge 640 8 + stackCharge 64 8 ≤ k)
    (p0 p : Ptr) (H : Vector (BitVec 64) 8) (bs : List (BitVec 8)) (h0 : 0 ≤ p0.off) (h : bs.length = 128) :
    FTotalTriple (up (pts (p0.add 16) 8 H) ⋆ up (arr p bs) ⋆ room κ k ⋆ unmetered) (round p0 p)
      (fun _ => up (pts (p0.add 16) 8 (compress sha512 H (blockWord 64 bs))) ⋆ up (arr p bs) ⋆ room κ k ⋆ unmetered) :=
  round512_spec hk p0 p H bs h h0

/-- `round` on a block of the array `bs`. -/
theorem round_blocks {κ : StackPos} [κ.Budgeted] {k : Nat} (hk : stackCharge 640 8 + stackCharge 64 8 ≤ k)
    (p0 p q : Ptr) (H : Vector (BitVec 64) 8) (bs : List (BitVec 8)) (hp0 : 0 ≤ p0.off) (hq : q.block = p.block)
    (h0 : p.off ≤ q.off) (h : (q.off - p.off).toNat + 128 ≤ bs.length) :
    FTotalTriple (up (pts (p0.add 16) 8 H) ⋆ up (arr p bs) ⋆ room κ k ⋆ unmetered) (round p0 q)
      (fun _ => up (pts (p0.add 16) 8 (compress sha512 H (blockWord 64 ((bs.drop (q.off - p.off).toNat).take 128)))) ⋆
        up (arr p bs) ⋆ room κ k ⋆ unmetered) :=
  round_slice (d := (·.add 16)) (round_block hk) rfl hp0 hq h0 h

end Sha512

end StdSha2
