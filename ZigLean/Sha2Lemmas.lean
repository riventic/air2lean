import ZigLean.BitCast
import ZigLean.Permutation
import ZigLean.Sha2

/-!
# Laws of the SHA-2 compression function (A02)

For every member of the family: the equations of the message schedule (`schedule_lt`, `schedule_ge`)
and of the rounds (`rounds_succ`), the other forms in which implementations write `Ch` and `Maj`, a rotation
by two shifts (`rotateRight_shifts`), and a big-endian load of a word (`byteSwap_ofLanes`).
-/

namespace Zig.Sha2

variable {w : Nat} {P : Params w}

theorem schedule_lt {M : Nat → BitVec w} {t : Nat} (h : t < 16) : schedule P M t = M t := by
  rw [schedule, ite_eq_left h]

theorem schedule_ge {M : Nat → BitVec w} {t : Nat} (h : 16 ≤ t) :
    schedule P M t = smallSigma P.sigma1 (schedule P M (t - 2)) + schedule P M (t - 7) +
      smallSigma P.sigma0 (schedule P M (t - 15)) + schedule P M (t - 16) := by
  rw [schedule, ite_eq_right (by omega)]

/-- `Ch` with one `and`. -/
theorem ch_eq (x y z : BitVec w) : z ^^^ (x &&& (y ^^^ z)) = ch x y z := by
  ext i hi
  simp only [ch, BitVec.getElem_xor, BitVec.getElem_and, BitVec.getElem_not]
  cases x[i] <;> cases y[i] <;> cases z[i] <;> rfl

/-- `Maj` with `and` and `or`. -/
theorem maj_eq (x y z : BitVec w) : x &&& (y ||| z) ||| y &&& z = maj x y z := by
  ext i hi
  simp only [maj, BitVec.getElem_xor, BitVec.getElem_and, BitVec.getElem_or]
  cases x[i] <;> cases y[i] <;> cases z[i] <;> rfl

/-- A rotation by two shifts, as `std.math.rotr` computes it: the count to the left is `1 + ~r`, which is
`w - r` modulo the width, so a count of `0` shifts neither side. -/
theorem rotateRight_shifts {k : Nat} (hw : w = 2 ^ k) (x : BitVec w) (r : BitVec k) :
    x >>> r.toNat ||| x <<< (1 + ~~~r).toNat = x.rotateRight r.toNat := by
  subst hw
  have hr := r.isLt
  have e : (1 + ~~~r).toNat = (2 ^ k - r.toNat) % 2 ^ k := by
    rw [BitVec.toNat_add, BitVec.toNat_not, show (1 : BitVec k) = BitVec.ofNat k 1 from rfl, BitVec.toNat_ofNat, Nat.mod_add_mod]
    congr 1; omega
  rw [e, BitVec.rotateRight_def, Nat.mod_eq_of_lt hr]
  by_cases h : r.toNat = 0
  · simp [h]
  · rw [Nat.mod_eq_of_lt (by omega)]

theorem rounds_zero (W : Nat → BitVec w) (H : Vector (BitVec w) 8) : rounds P W H 0 = H := rfl

theorem rounds_succ (W : Nat → BitVec w) (H : Vector (BitVec w) 8) (t : Nat) :
    rounds P W H (t + 1) = round P (P.K.getD t 0) (W t) (rounds P W H t) := rfl

/-! ## Rounds in place

An implementation does not move the eight working variables: a round writes two of them, and the variable
`j` of round `t` is at `place t j`. `inPlace` is that round on the array, the places as arguments, in the
form that std computes; `placed t v` is the array that holds the variables `v` of round `t`. -/

/-- The array that holds the working variables `v` of round `t`. -/
def placed (t : Nat) (v : Vector (BitVec w) 8) : Vector (BitVec w) 8 :=
  Vector.ofFn fun i => v[(i.val + t) % 8]'(Nat.mod_lt _ (by decide))

/-- One round on the array `m` whose places `a … h` hold the working variables. -/
def inPlace (P : Params w) (k x : BitVec w) (m : Vector (BitVec w) 8) (a b c d e f g h : Nat)
    (ha : a < 8) (hb : b < 8) (hc : c < 8) (hd : d < 8) (he : e < 8) (hf : f < 8) (hg : g < 8) (hh : h < 8) :
    Vector (BitVec w) 8 :=
  let T₁ := m[h] + bigSigma P.Sigma1 m[e] + (m[g] ^^^ (m[e] &&& (m[f] ^^^ m[g]))) + k + x
  ((m.set h T₁).set d (m[d] + T₁)).set h (T₁ + bigSigma P.Sigma0 m[a] + (m[a] &&& (m[b] ||| m[c]) ||| m[b] &&& m[c]))

theorem placed_zero (v : Vector (BitVec w) 8) : placed 0 v = v := by
  ext i hi; simp [placed, Nat.mod_eq_of_lt hi]

/-- Two places of round `t` are one if they hold the same variable. -/
private theorem place_eq {i j t q r : Nat} (hi : i < 8) (hj : j < 8) (h : (j + t) % 8 = r)
    (hq : (i + t) % 8 = q) : j = i ↔ q = r := by omega

private theorem lt_eight {q : Nat} (h : q < 8) :
    q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 := by omega

/-- The place of the variable `j` of round `t`. -/
def place (t j : Nat) : Nat := (j + 7 * t) % 8

theorem place_lt (t j : Nat) : place t j < 8 := Nat.mod_lt _ (by decide)

private theorem place_add (t : Nat) {j : Nat} (hj : j < 8) : (place t j + t) % 8 = j := by
  unfold place; omega

/-- Round `t` on the array. -/
def stepAt (P : Params w) (W : Nat → BitVec w) (t : Nat) (m : Vector (BitVec w) 8) : Vector (BitVec w) 8 :=
  inPlace P (P.K.getD t 0) (W t) m (place t 0) (place t 1) (place t 2) (place t 3) (place t 4) (place t 5)
    (place t 6) (place t 7) (place_lt ..) (place_lt ..) (place_lt ..) (place_lt ..) (place_lt ..)
    (place_lt ..) (place_lt ..) (place_lt ..)

/-- **A round in place is a round.** -/
theorem stepAt_placed (W : Nat → BitVec w) (t : Nat) (v : Vector (BitVec w) 8) :
    stepAt P W t (placed t v) = placed (t + 1) (round P (P.K.getD t 0) (W t) v) := by
  have at_ : ∀ {j : Nat} (hj : j < 8), (placed t v)[place t j]'(place_lt ..) = v[j] := by
    intro j hj
    simp only [placed, Vector.getElem_ofFn, place_add t hj]
  simp only [stepAt, inPlace, at_ (show 0 < 8 by decide), at_ (show 1 < 8 by decide), at_ (show 2 < 8 by decide),
    at_ (show 3 < 8 by decide), at_ (show 4 < 8 by decide), at_ (show 5 < 8 by decide),
    at_ (show 6 < 8 by decide), at_ (show 7 < 8 by decide), ch_eq, maj_eq]
  ext1 i hi
  obtain ⟨q, hq⟩ : ∃ q, (i + t) % 8 = q := ⟨_, rfl⟩
  have hr : q < 8 := hq ▸ Nat.mod_lt _ (by decide)
  have hs : (i + (t + 1)) % 8 = ((i + t) % 8 + 1) % 8 := by rw [Nat.mod_add_mod, Nat.add_assoc]
  have hx : ∀ u : Vector (BitVec w) 8, (placed (t + 1) u)[i] = u[((i + t) % 8 + 1) % 8] := by
    intro u; simp only [placed, Vector.getElem_ofFn, hs]
  have hy : (placed t v)[i] = v[(i + t) % 8] := by simp only [placed, Vector.getElem_ofFn]
  rw [hx]
  simp only [Vector.getElem_set, hy, hq, place_eq hi (place_lt t 7) (place_add t (by decide)) hq,
    place_eq hi (place_lt t 3) (place_add t (by decide)) hq]
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl := lt_eight hr <;> simp [round, BitVec.add_assoc]

/-- **The array after `t` rounds** from the hash value `H`. Irreducible: a proof steps it by `inPlace_state`
and never evaluates its rounds. -/
@[irreducible] def state (P : Params w) (W : Nat → BitVec w) (H : Vector (BitVec w) 8) (t : Nat) : Vector (BitVec w) 8 :=
  placed t (rounds P W H t)

theorem state_zero (W : Nat → BitVec w) (H : Vector (BitVec w) 8) : state P W H 0 = H := by
  rw [state]; exact placed_zero H

theorem state_succ (W : Nat → BitVec w) (H : Vector (BitVec w) 8) (t : Nat) :
    stepAt P W t (state P W H t) = state P W H (t + 1) := by
  rw [state, state]; exact stepAt_placed W t _

/-- **The compression function by the array of an implementation**: after a multiple of 8 rounds every
variable is back at its place. -/
theorem compress_eq {n : Nat} (hn : P.K.length = n) (h8 : n % 8 = 0) (H : Vector (BitVec w) 8) (M : Nat → BitVec w) :
    compress P H M = Vector.zipWith (· + ·) (state P (schedule P M) H 0) (state P (schedule P M) H n) := by
  have e : ∀ v : Vector (BitVec w) 8, placed n v = v := by
    intro v; ext i hi; simp [placed, show (i + n) % 8 = i by omega]
  rw [compress, state_zero, hn, state, e]

/-- `inPlace` at the places and with the constant of round `t`, in the form of the code: `a … h` are
numerals there. -/
theorem inPlace_state {W : Nat → BitVec w} {H : Vector (BitVec w) 8} {t a b c d e f g h : Nat} {k : BitVec w}
    (hk : P.K.getD t 0 = k) (ea : 7 * t % 8 = a) (eb : (7 * t + 1) % 8 = b) (ec : (7 * t + 2) % 8 = c)
    (ed : (7 * t + 3) % 8 = d) (ee : (7 * t + 4) % 8 = e) (ef : (7 * t + 5) % 8 = f)
    (eg : (7 * t + 6) % 8 = g) (eh : (7 * t + 7) % 8 = h) (ha hb hc hd he hf hg hh) :
    inPlace P k (W t) (state P W H t) a b c d e f g h ha hb hc hd he hf hg hh = state P W H (t + 1) := by
  subst hk ea eb ec ed ee ef eg eh
  rw [← state_succ]
  simp only [stepAt, place, Nat.zero_add, Nat.add_comm]

/-- The first `n` words of `W` as an array, the schedule in memory. Irreducible: a proof reads its items
(`words_get`) and never evaluates it. -/
@[irreducible] def words (n : Nat) (W : Nat → BitVec w) : Vector (BitVec w) n := Vector.ofFn fun i => W i

theorem words_get {n i : Nat} {W : Nat → BitVec w} (hi : i < n) : (words n W)[i] = W i := by
  simp [words]

/-- The byte `j` (from the top) of a big-endian word. -/
theorem getLsbD_word {n : Nat} (bs : List (BitVec 8)) (hw : bs.length * 8 ≤ n) {j k : Nat}
    (hj : j < bs.length) (hk : k < 8) :
    (word n bs).getLsbD (8 * (bs.length - 1 - j) + k) = bs[j].getLsbD k := by
  suffices aux : ∀ (bs : List (BitVec 8)) (acc : BitVec n), bs.length * 8 ≤ n → ∀ i, i < n →
      (bs.foldl (fun (acc : BitVec n) b => acc <<< 8 ||| b.setWidth n) acc).getLsbD i =
        if h : i < 8 * bs.length then (bs[bs.length - 1 - i / 8]'(by omega)).getLsbD (i % 8)
        else acc.getLsbD (i - 8 * bs.length) by
    rw [word, aux bs 0 hw _ (by omega), dite_eq_left (by omega)]
    have e1 : bs.length - 1 - (8 * (bs.length - 1 - j) + k) / 8 = j := by omega
    have e2 : (8 * (bs.length - 1 - j) + k) % 8 = k := by omega
    simp only [e1, e2]
  intro bs
  induction bs with
  | nil => intro acc _ i _; simp
  | cons b bs ih =>
    intro acc h i hi
    simp only [List.length_cons] at h ⊢
    rw [List.foldl_cons, ih _ (by omega) i hi]
    by_cases h1 : i < 8 * bs.length
    · rw [dite_eq_left h1, dite_eq_left (by omega)]
      have e : bs.length + 1 - 1 - i / 8 = (bs.length - 1 - i / 8) + 1 := by omega
      simp only [e, List.getElem_cons_succ]
    · rw [dite_eq_right h1, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
      by_cases h2 : i < 8 * (bs.length + 1)
      · have e : bs.length - i / 8 = 0 := by omega
        have e' : i - 8 * bs.length = i % 8 := by omega
        have l : i % 8 < 8 := Nat.mod_lt _ (by decide)
        have l' : i % 8 < n := by omega
        simp [h2, e, e', l, l']
      · rw [dite_eq_right h2, BitVec.getLsbD_of_ge b _ (by omega)]
        have e : i - 8 * bs.length - 8 = i - 8 * (bs.length + 1) := by omega
        simp [show ¬ i - 8 * bs.length < 8 by omega, show i - 8 * bs.length < n by omega, e]

/-- **A big-endian load of a word**, as `std.mem.readInt` computes it: the bytes in memory order as an
integer, swapped. -/
theorem byteSwap_ofLanes {n : Nat} (v : Vector (BitVec 8) n) :
    byteSwap (BitCast.ofLanes v) = word (n * 8) v.toList := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hl : v.toList.length = n := v.length_toList
  rw [byteSwap_bit _ _ hi, byteSwapIndex, Nat.mul_div_cancel _ (by decide), Nat.mul_comm (n - 1 - i / 8) 8,
    BitCast.getLsbD_ofLanes _ _ _ (by omega) (Nat.mod_lt _ (by decide))]
  have := getLsbD_word (n := n * 8) v.toList (by omega) (j := n - 1 - i / 8) (k := i % 8) (by omega)
    (Nat.mod_lt _ (by decide))
  rw [show 8 * (v.toList.length - 1 - (n - 1 - i / 8)) + i % 8 = i by omega] at this
  rw [this]; simp

/-! ## Messages -/

/-- A block word reads its own block only. -/
theorem blockWord_append {a b : List (BitVec 8)} (ha : blockBytes w ≤ a.length) {t : Nat} (ht : t < 16) :
    blockWord w (a ++ b) t = blockWord w a t := by
  have h : w / 8 * t + w / 8 ≤ a.length :=
    Nat.le_trans (by rw [← Nat.mul_succ, Nat.mul_comm]; exact Nat.mul_le_mul_right _ ht) ha
  rw [blockWord, blockWord, List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by rw [List.length_drop]; omega)]

theorem schedule_congr {M N : Nat → BitVec w} (h : ∀ t, t < 16 → M t = N t) (t : Nat) :
    schedule P M t = schedule P N t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases ht : t < 16
    · rw [schedule_lt ht, schedule_lt ht, h t ht]
    · have ht := Nat.le_of_not_lt ht
      rw [schedule_ge ht, schedule_ge ht, ih (t - 2) (by omega), ih (t - 7) (by omega), ih (t - 15) (by omega),
        ih (t - 16) (by omega)]

theorem compress_congr {M N : Nat → BitVec w} (h : ∀ t, t < 16 → M t = N t) (H : Vector (BitVec w) 8) :
    compress P H M = compress P H N := by
  rw [compress, compress, funext (schedule_congr (P := P) h)]

/-- The blocks of a text, then those of the next one. -/
theorem blocks_append {a b : List (BitVec 8)} {m n : Nat} (ha : a.length = m * blockBytes w) (H : Vector (BitVec w) 8) :
    blocks P (a ++ b) (m + n) H = blocks P b n (blocks P a m H) := by
  induction m generalizing a H with
  | zero => rw [Nat.zero_mul] at ha; rw [List.eq_nil_of_length_eq_zero ha, Nat.zero_add]; rfl
  | succ m ih =>
    have hl : blockBytes w ≤ a.length := ha ▸ Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    rw [Nat.succ_add_eq_add_succ, Nat.add_succ, blocks, blocks, List.drop_append_of_le_length hl,
      compress_congr (fun t ht => blockWord_append hl ht)]
    exact ih (by rw [List.length_drop, ha, Nat.succ_mul]; exact Nat.add_sub_cancel ..) _

/-- The length in bits, as the last two words of the padded message (§5.1), for a message of `n` bytes. -/
def lengthBytes (w n : Nat) : List (BitVec 8) :=
  (List.range (2 * (w / 8))).reverse.map fun i => BitVec.ofNat 8 (8 * n / 256 ^ i)

theorem lengthBytes_length (w n : Nat) : (lengthBytes w n).length = 2 * (w / 8) := by simp [lengthBytes]

/-- **The last block or two.** A message is whole blocks `a` and a rest `t` of less than a block. The bit `1` and
zeros fill the block of the rest up to the length, if the length still fits (`v = []`); else they fill the
block (`u`), and a block `v` of zeros and the length follows. -/
theorem hashValue_split {l : Nat} (h0 : 0 < l) {a t : List (BitVec 8)} {m : Nat}
    (ha : a.length = m * blockBytes (l * 8)) (P : Params (l * 8)) (H : Vector (BitVec (l * 8)) 8) :
    (∀ z, t.length + 1 + z + 2 * l = 16 * l →
      hashValue P H (a ++ t) = compress P (blocks P a m H)
        (blockWord (l * 8) (t ++ 0x80 :: List.replicate z 0 ++ lengthBytes (l * 8) (a ++ t).length))) ∧
    (∀ y, t.length + 1 + y = 16 * l → 16 * l < t.length + 1 + 2 * l →
      hashValue P H (a ++ t) = compress P (compress P (blocks P a m H)
          (blockWord (l * 8) (t ++ 0x80 :: List.replicate y 0)))
        (blockWord (l * 8) (List.replicate (14 * l) 0 ++ lengthBytes (l * 8) (a ++ t).length))) := by
  have hw : l * 8 / 8 = l := Nat.mul_div_cancel _ (by decide)
  have hB : blockBytes (l * 8) = 16 * l := by rw [blockBytes, hw]
  have hL : ∀ n, (lengthBytes (l * 8) n).length = 2 * l := fun n => by rw [lengthBytes_length, hw]
  have hpos : 0 < 16 * l := by omega
  have hr : t.length < 16 * l → (a ++ t).length % (16 * l) = t.length := fun h => by
    rw [List.length_append, ha, hB, Nat.mul_comm m, Nat.mul_add_mod, Nat.mod_eq_of_lt h]
  have hp : pad (l * 8) (a ++ t) = a ++ (t ++ 0x80 :: List.replicate
      ((2 * (16 * l) - 1 - 2 * l - (a ++ t).length % (16 * l)) % (16 * l)) 0 ++ lengthBytes (l * 8) (a ++ t).length) := by
    simp only [pad, hw, lengthBytes, List.append_assoc, List.cons_append]
  have key : ∀ (n : Nat) (X : List (BitVec 8)), pad (l * 8) (a ++ t) = a ++ X → X.length = n * (16 * l) →
      hashValue P H (a ++ t) = blocks P X n (blocks P a m H) := fun n X e hX => by
    rw [hashValue, e, show (a ++ X).length / blockBytes (l * 8) = m + n by
      rw [List.length_append, ha, hB, hX, ← Nat.add_mul, Nat.mul_div_cancel _ hpos], blocks_append ha]
  refine ⟨fun z hz => ?_, fun y hy hlt => ?_⟩
  · rw [hr (by omega), show (2 * (16 * l) - 1 - 2 * l - t.length) % (16 * l) = z by
      rw [show 2 * (16 * l) - 1 - 2 * l - t.length = z + 16 * l by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]] at hp
    rw [key 1 _ hp (by simp only [List.length_append, List.length_cons, List.length_replicate, hL]; omega)]
    rfl
  · rw [hr (by omega), show (2 * (16 * l) - 1 - 2 * l - t.length) % (16 * l) = y + 14 * l by
      rw [show 2 * (16 * l) - 1 - 2 * l - t.length = y + 14 * l by omega, Nat.mod_eq_of_lt (by omega)]] at hp
    have e : t ++ 0x80 :: List.replicate (y + 14 * l) 0 ++ lengthBytes (l * 8) (a ++ t).length =
        (t ++ 0x80 :: List.replicate y 0) ++ (List.replicate (14 * l) 0 ++ lengthBytes (l * 8) (a ++ t).length) := by
      simp [← List.replicate_append_replicate]
    rw [e] at hp
    have h1 : (t ++ 0x80 :: List.replicate y (0 : BitVec 8)).length = 1 * blockBytes (l * 8) := by
      rw [hB]; simp only [List.length_append, List.length_cons, List.length_replicate]; omega
    rw [key 2 _ hp (by simp only [List.length_append, List.length_cons, List.length_replicate, hL]; omega),
      blocks_append (m := 1) (n := 1) h1]
    rfl

/-- **A big-endian store of a word**: std casts the swapped word to its bytes. -/
theorem toLanes_byteSwap {n : Nat} (x : BitVec (n * 8)) :
    (BitCast.toLanes (w := 8) (n := n) (byteSwap x)).toList = wordBytes x := by
  have hn : n * 8 / 8 = n := Nat.mul_div_cancel _ (by decide)
  refine List.ext_getElem (by simp [wordBytes, hn]) fun j h1 h2 => ?_
  have hj : j < n := by simpa using h1
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have e : (BitCast.toLanes (w := 8) (n := n) (byteSwap x))[j].getLsbD k = (byteSwap x).getLsbD (8 * j + k) := by
    rw [← BitCast.getLsbD_ofLanes _ _ _ hj hk, BitCast.ofLanes_toLanes]
  simp only [Vector.getElem_toList, e, wordBytes, hn, List.getElem_map, List.getElem_reverse, List.length_range,
    List.getElem_range, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hk, decide_true, Bool.true_and]
  rw [byteSwap_bit _ _ (by omega), byteSwapIndex, hn]
  congr 1; omega

theorem wordBytes_length (x : BitVec w) : (wordBytes x).length = w / 8 := by simp [wordBytes]

/-- The last `i + 1` bytes of the length are byte `i` and the last `i`. -/
theorem lengthBytes_drop {n i : Nat} (hi : i < 2 * (w / 8)) :
    (lengthBytes w n).drop (2 * (w / 8) - (i + 1)) =
      BitVec.ofNat 8 (8 * n / 256 ^ i) :: (lengthBytes w n).drop (2 * (w / 8) - i) := by
  have hl := lengthBytes_length w n
  rw [List.drop_eq_getElem_cons (by omega), show 2 * (w / 8) - (i + 1) + 1 = 2 * (w / 8) - i by omega]
  congr 1
  simp only [lengthBytes, List.getElem_map, List.getElem_reverse, List.length_range, List.getElem_range]
  congr 3; omega

/-! ## A message in parts

A client that hashes a message in parts keeps the hash value of its whole blocks and the bytes after them. -/

variable {H v : Vector (BitVec w) 8} {xs ys zs bs : List (BitVec 8)}

/-- `xs` is whole blocks, and `v` is their hash value from `H`. -/
structure Chain (P : Params w) (H : Vector (BitVec w) 8) (xs : List (BitVec 8)) (v : Vector (BitVec w) 8) : Prop where
  run : ∃ m, xs.length = m * blockBytes w ∧ v = blocks P xs m H

theorem Chain.nil : Chain P H [] H := ⟨0, by simp, rfl⟩

/-- One more block. -/
theorem Chain.step (h : Chain P H xs v) (hy : ys.length = blockBytes w) (hz : zs = xs ++ ys) :
    Chain P H zs (compress P v (blockWord w ys)) := by
  obtain ⟨m, hm, rfl⟩ := h
  subst hz
  exact ⟨m + 1, by rw [List.length_append, hm, hy, Nat.succ_mul], by rw [blocks_append hm]; rfl⟩

/-- `xs` and the first `i` bytes of `bs` are whole blocks, and `v` is their hash value. -/
structure Upto (P : Params w) (H : Vector (BitVec w) 8) (xs bs : List (BitVec 8)) (i : Nat) (v : Vector (BitVec w) 8) :
    Prop where
  chain : Chain P H (xs ++ bs.take i) v

/-- Nothing of `bs` is read. -/
theorem Upto.start {i : Nat} (h : Chain P H xs v) (hi : i = 0) : Upto P H xs bs i v :=
  ⟨by rw [hi, List.take_zero, List.append_nil]; exact h⟩

/-- The next block of `bs`. -/
theorem Upto.step {i j n l : Nat} (h : Upto P H xs bs i v) (hj : j = i) (hb : l = blockBytes w) (hl : i + l ≤ bs.length)
    (hn : n = i + l) : Upto P H xs bs n (compress P v (blockWord w ((bs.drop j).take l))) := by
  subst hj hn
  exact ⟨h.chain.step (by rw [List.length_take, List.length_drop, ← hb]; omega)
    (by rw [List.take_add, List.append_assoc])⟩

/-- The first `n` bytes of `bs` close the block that `ys` starts. -/
theorem Upto.filled {i j n l : Nat} (h : Chain P H xs v) (hj : j = 0) (hb : l = blockBytes w) (hl : ys.length + n = l)
    (hn : j + n ≤ bs.length) (hi : i = n) :
    Upto P H (xs ++ ys) bs i (compress P v (blockWord w (ys ++ (bs.drop j).take n))) := by
  subst hj hi hb
  exact ⟨h.step (by rw [List.length_append, List.length_take, List.length_drop, Nat.min_eq_left (by omega)]; exact hl)
    (by rw [List.append_assoc, List.drop_zero])⟩

/-- **The last block of the padded message**: `pre` is what stands in it before the length, and `v` the hash value of
the blocks before it. -/
structure LastBlock (P : Params w) (H : Vector (BitVec w) 8) (msg pre : List (BitVec 8)) (v : Vector (BitVec w) 8) :
    Prop where
  len : pre.length + 2 * (w / 8) = blockBytes w
  hash : hashValue P H msg = compress P v (blockWord w (pre ++ lengthBytes w msg.length))

/-- The rest `ys` of the message is in the last block, if the length fits after it. -/
theorem Chain.lastOne {l z : Nat} {P : Params (l * 8)} {H v : Vector (BitVec (l * 8)) 8} (h0 : 0 < l) (h : Chain P H xs v)
    (hz : ys.length + 1 + z + 2 * l = 16 * l) : LastBlock P H (xs ++ ys) (ys ++ 0x80 :: List.replicate z 0) v := by
  obtain ⟨m, hm, rfl⟩ := h
  have hw : l * 8 / 8 = l := Nat.mul_div_cancel _ (by decide)
  exact ⟨by simp only [List.length_append, List.length_cons, List.length_replicate, blockBytes, hw]; omega,
    (hashValue_split h0 hm P H).1 z hz⟩

/-- Else `ys` closes one block more, and the last one starts with zeros. -/
theorem Chain.lastTwo {l y : Nat} {P : Params (l * 8)} {H v : Vector (BitVec (l * 8)) 8} (h0 : 0 < l) (h : Chain P H xs v)
    (hy : ys.length + 1 + y = 16 * l) (hl : 16 * l < ys.length + 1 + 2 * l) :
    LastBlock P H (xs ++ ys) (List.replicate (14 * l) 0)
      (compress P v (blockWord (l * 8) (ys ++ 0x80 :: List.replicate y 0))) := by
  obtain ⟨m, hm, rfl⟩ := h
  have hw : l * 8 / 8 = l := Nat.mul_div_cancel _ (by decide)
  exact ⟨by simp only [List.length_replicate, blockBytes, hw]; omega, (hashValue_split h0 hm P H).2 y hy hl⟩

end Zig.Sha2
