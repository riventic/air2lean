import StdSha2.Gen
import ZigLean.Range
import ZigLean.VecCast
import ZigLean.Sha2Lemmas

/-!
# What the calls of the SHA-2 loops compute (A02)

`std.math.rotr`, and the casts between a word and its bytes. The equations that `CallsInv.lean` is generated with (`scripts/invgen.py`) and that the walks of `round` use.
-/

open Zig Zig.Sha2

namespace StdSha2

namespace Sha256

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

/-- Up to Zig 0.16 a word is cast to its bytes through memory. -/
theorem word_bytes (x : BitVec 32) : reprCast (Vector (BitVec 8) 4) x = pure (BitCast.toLanes x) :=
  reprCast_int_array 1 4 rfl rfl x

end Sha256

namespace Sha512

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

/-- Up to Zig 0.16 a word is cast to its bytes through memory. -/
theorem word_bytes (x : BitVec 64) : reprCast (Vector (BitVec 8) 8) x = pure (BitCast.toLanes x) :=
  reprCast_int_array 1 8 rfl rfl x

end Sha512

end StdSha2
