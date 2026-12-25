import ZigLean.Sha2Lemmas

/-!
# Published values of the SHA-2 compression function (A02)

What ties `ZigLean/Sha2.lean` to FIPS 180-4, kernel-checked: the constants are what the standard says they
are (the first bits of the fractional parts of the cube roots of the first primes, §4.2.2 and §4.2.3, and
of the square roots, §5.3.3 and §5.3.5), and the compression function gives the published digests of the
one-block message `abc` and of the two-block examples of NIST ("Examples with Intermediate Values"),
with the padding of §5.1 written out.
-/

namespace Zig.Sha2

/-! ## The constants -/

/-- The first eighty primes. -/
def primes : List Nat :=
  (List.range 410).filter fun n => 2 ≤ n && (List.range 21).all fun d => d < 2 || d ≥ n || n % d != 0

theorem primes_length : primes.length = 80 := by decide +kernel

/-- `k` is the first `w` bits of the fractional part of the `e`-th root of `p`, whose integer part is `q`. -/
def isRootBits (e p : Nat) (k : BitVec w) : Bool :=
  (List.range 20).any fun q =>
    (q * 2 ^ w + k.toNat) ^ e ≤ p * 2 ^ (e * w) && p * 2 ^ (e * w) < (q * 2 ^ w + k.toNat + 1) ^ e

theorem sha256_K : sha256.K.length = 64 ∧
    (List.zipWith (isRootBits 3) primes sha256.K).all id = true := by decide +kernel

theorem sha512_K : sha512.K.length = 80 ∧
    (List.zipWith (isRootBits 3) primes sha512.K).all id = true := by decide +kernel

theorem iv256_roots : (List.zipWith (isRootBits 2) primes iv256.toList).all id = true := by decide +kernel

theorem iv512_roots : (List.zipWith (isRootBits 2) primes iv512.toList).all id = true := by decide +kernel

/-! ## The examples -/

/-- The bytes of an ASCII text. -/
def ascii (s : String) : List (BitVec 8) := s.toList.map fun c => BitVec.ofNat 8 c.toNat

/-- The rounds with the constants `ks`, on a schedule of the next sixteen words only. -/
def run (P : Params w) : List (BitVec w) → List (BitVec w) → Vector (BitVec w) 8 → Vector (BitVec w) 8
  | [], _, v => v
  | k :: ks, W, v =>
    run P ks (W.tail ++ [smallSigma P.sigma1 (W.getD 14 0) + W.getD 9 0 + smallSigma P.sigma0 (W.getD 1 0) +
      W.getD 0 0]) (round P k (W.getD 0 0) v)

theorem run_eq (P : Params w) (M : Nat → BitVec w) (H : Vector (BitVec w) 8) (t : Nat)
    (ht : t ≤ P.K.length) :
    run P (P.K.drop t) ((List.range 16).map fun j => schedule P M (t + j)) (rounds P (schedule P M) H t) =
      rounds P (schedule P M) H P.K.length := by
  obtain ⟨n, hn⟩ : ∃ n, P.K.length - t = n := ⟨_, rfl⟩
  induction n generalizing t with
  | zero => rw [List.drop_eq_nil_of_le (by omega), run, show t = P.K.length by omega]
  | succ n ih =>
    rw [← ih (t + 1) (by omega) (by omega), List.drop_eq_getElem_cons (by omega), run, rounds_succ]
    congr 1
    · have h := schedule_ge (P := P) (M := M) (t := t + 16) (by omega)
      simp [List.range_succ_eq_map, Nat.add_assoc] at h ⊢
      exact h.symm
    · simp [List.getD_eq_getElem?_getD, show t < P.K.length by omega]

/-- The compression function, by `run`. -/
theorem compress_eq_run (P : Params w) (H : Vector (BitVec w) 8) (M : Nat → BitVec w) :
    compress P H M = Vector.zipWith (· + ·) H (run P P.K ((List.range 16).map M) H) := by
  rw [compress, ← run_eq P M H 0 (Nat.zero_le _), rounds_zero, List.drop_zero]
  congr 2
  exact List.map_congr_left fun j hj => by rw [Nat.zero_add, schedule_lt (List.mem_range.mp hj)]

theorem sha256_abc : blocks sha256 (pad 32 (ascii
      "abc")) 1 iv256 = #v[
      0xba7816bf, 0x8f01cfea, 0x414140de, 0x5dae2223, 0xb00361a3, 0x96177a9c, 0xb410ff61, 0xf20015ad] := by
  simp only [blocks, compress_eq_run]
  decide +kernel

theorem sha256_two_blocks : blocks sha256 (pad 32 (ascii
      "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq")) 2 iv256 = #v[
      0x248d6a61, 0xd20638b8, 0xe5c02693, 0x0c3e6039, 0xa33ce459, 0x64ff2167, 0xf6ecedd4, 0x19db06c1] := by
  simp only [blocks, compress_eq_run]
  decide +kernel

theorem sha512_abc : blocks sha512 (pad 64 (ascii
      "abc")) 1 iv512 = #v[
      0xddaf35a193617aba, 0xcc417349ae204131, 0x12e6fa4e89a97ea2, 0x0a9eeee64b55d39a,
      0x2192992a274fc1a8, 0x36ba3c23a3feebbd, 0x454d4423643ce80e, 0x2a9ac94fa54ca49f] := by
  simp only [blocks, compress_eq_run]
  decide +kernel

theorem sha512_two_blocks : blocks sha512 (pad 64 (ascii
      "abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu")) 2 iv512 = #v[
      0x8e959b75dae313da, 0x8cf4f72814fc143f, 0x8f7779c6eb9f7fa1, 0x7299aeadb6889018,
      0x501d289e4900f7e4, 0x331b99dec4b5433a, 0xc7d329eeb6dd2654, 0x5e96e55b874be909] := by
  simp only [blocks, compress_eq_run]
  decide +kernel

theorem sha256_empty : blocks sha256 (pad 32 []) 1 iv256 = #v[
      0xe3b0c442, 0x98fc1c14, 0x9afbf4c8, 0x996fb924, 0x27ae41e4, 0x649b934c, 0xa495991b, 0x7852b855] := by
  simp only [blocks, compress_eq_run]
  decide +kernel

/-- A digest as the standard prints it: `n` bytes, the most significant first. -/
def hexBytes (n x : Nat) : List (BitVec 8) := (List.range n).reverse.map fun i => BitVec.ofNat 8 (x / 256 ^ i)

theorem digest_of_blocks {P : Params w} {H v : Vector (BitVec w) 8} {msg : List (BitVec 8)} {n N : Nat}
    (hb : blocks P (pad w msg) n H = v) (hn : (pad w msg).length / blockBytes w = n) :
    digest P H N msg = (v.toList.flatMap wordBytes).take N := by
  rw [digest, hashValue, hn, hb]

/-- The published digests, for no block of the message before the last one or two: the empty message, `abc`, and the
examples whose length does not fit after the message. -/
theorem digest256_empty : digest sha256 iv256 32 [] =
    hexBytes 32 0xe3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 := by
  rw [digest_of_blocks sha256_empty (by decide +kernel)]; decide +kernel

theorem digest256_abc : digest sha256 iv256 32 (ascii "abc") =
    hexBytes 32 0xba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad := by
  rw [digest_of_blocks sha256_abc (by decide +kernel)]; decide +kernel

theorem digest256_two_blocks : digest sha256 iv256 32 (ascii
      "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq") =
    hexBytes 32 0x248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1 := by
  rw [digest_of_blocks sha256_two_blocks (by decide +kernel)]; decide +kernel

theorem digest512_abc : digest sha512 iv512 64 (ascii "abc") =
    hexBytes 64 0xddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f := by
  rw [digest_of_blocks sha512_abc (by decide +kernel)]; decide +kernel

theorem digest512_two_blocks : digest sha512 iv512 64 (ascii
      "abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu") =
    hexBytes 64 0x8e959b75dae313da8cf4f72814fc143f8f7779c6eb9f7fa17299aeadb6889018501d289e4900f7e4331b99dec4b5433ac7d329eeb6dd26545e96e55b874be909 := by
  rw [digest_of_blocks sha512_two_blocks (by decide +kernel)]; decide +kernel

end Zig.Sha2
