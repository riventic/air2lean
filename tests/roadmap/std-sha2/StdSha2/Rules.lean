import ZigLean.Sha2Lemmas
import ZigLean.VecCast
import ZigLean.Sep.Fsym.AutoAll
import ZigLean.Sep.Mem.ArrRegion
import ZigLean.Sep.Inv.Fill

/-!
# Rules for std's software SHA-2 (A02)

What the walks of `crypto.hash.sha2` need, once for the family (word size `w`, parameters `P`). For `round`:
the last store of a round completes the array of the working variables (`round_store`), the two loops that fill
the schedule leave it as an array (`schedule_done`), and the last one the sums (`sums_done`); `Proofs.lean` has the
theorems. For `update` and `final` (`Stream.lean`): the
state after a message (`HashState`), the buffer (`Buffered`), `round` on a part of an array and on the buffer
(`round_slice`, `round_buffer`), and the padding, the length and the digest byte by byte.
-/

open Zig Zig.FAssn Zig.Sha2

namespace StdSha2

variable {w : Nat} {P : Params w} {p : Ptr} {al b : Nat}

/-! ## The rounds -/

section Round

variable {W : Nat → BitVec w} {H : Vector (BitVec w) 8} {t a b' c d e f g h : Nat} {k : BitVec w} {ha : a < 8} {hb : b' < 8}
  {hc : c < 8} {he : e < 8} {hf : f < 8} {hg : g < 8} {r₁ r₂ r₃ q₁ q₂ q₃ : Nat}

set_option quotPrecheck false in
/-- The first new value of a round as std computes it: `h + Σ₁(e) + Ch(e, f, g) + k + W[t]`. -/
local notation "new[" m "; " e ", " f ", " g ", " h "; " k ", " x "; " q₁ ", " q₂ ", " q₃ "]" =>
  addWrap (addWrap (addWrap (addWrap m[h] (m[e].rotateRight q₁ ^^^ m[e].rotateRight q₂ ^^^ m[e].rotateRight q₃))
    (m[g] ^^^ m[e] &&& (m[f] ^^^ m[g]))) k) x

set_option quotPrecheck false in
/-- The second one, from the first: `+ Σ₀(a) + Maj(a, b, c)`. -/
local notation "sum[" m "; " T "; " a ", " b ", " c "; " r₁ ", " r₂ ", " r₃ "]" =>
  addWrap (addWrap T (m[a].rotateRight r₁ ^^^ m[a].rotateRight r₂ ^^^ m[a].rotateRight r₃))
    (m[a] &&& (m[b] ||| m[c]) ||| m[b] &&& m[c])

/-- **The last store of round `t`**. std writes the round in place: `h` becomes the first new value, `d += h`,
and `h` the second one. The array is then that after `t + 1` rounds. The walk reads the places and the amounts
off the code; that they are those of round `t` are the premises. -/
theorem round_store {i : BitVec 64} {hh : h < 8} {h1 h2} (h0 : P.Sigma0 = (r₁, r₂, r₃)) (h1' : P.Sigma1 = (q₁, q₂, q₃))
    (hi : i.toNat = h) (hal : b ∣ al) (hsz : b ∣ Enc.size (BitVec w)) (hpos : 0 < Enc.size (BitVec w))
    (hk : P.K.getD t 0 = k) (ea : 7 * t % 8 = a) (eb : (7 * t + 1) % 8 = b') (ec : (7 * t + 2) % 8 = c)
    (ed : (7 * t + 3) % 8 = d) (ee : (7 * t + 4) % 8 = e) (ef : (7 * t + 5) % 8 = f) (eg : (7 * t + 6) % 8 = g)
    (eh : (7 * t + 7) % 8 = h) :
    FTotalTriple (up (pts p al (((Sha2.state P W H t).set h
        new[(Sha2.state P W H t); e, f, g, h; k, W t; q₁, q₂, q₃] h1).set d
        (addWrap (Sha2.state P W H t)[d] new[(Sha2.state P W H t); e, f, g, h; k, W t; q₁, q₂, q₃]) h2)))
      (Zig.store b (p.elem (Enc.size (BitVec w)) i)
        sum[(Sha2.state P W H t); new[(Sha2.state P W H t); e, f, g, h; k, W t; q₁, q₂, q₃]; a, b', c; r₁, r₂, r₃])
      (fun _ => up (pts p al (Sha2.state P W H (t + 1)))) := by
  have := lawfulEnc_bitVec w
  have hr := inPlace_state (P := P) (W := W) (H := H) hk ea eb ec ed ee ef eg eh ha hb hc h2 he hf hg hh
  simp only [inPlace, bigSigma, h0, h1'] at hr
  subst hi
  rw [← hr]
  exact FTotalTriple.vector_storeElem _ hh hpos hal (Nat.dvd_mul_right_of_dvd hsz _)

/-- `round_store` at place 0, where the code uses the array's own pointer. -/
theorem round_store0 {h1 h2} (h0 : P.Sigma0 = (r₁, r₂, r₃)) (h1' : P.Sigma1 = (q₁, q₂, q₃)) (hal : b ∣ al)
    (hsz : b ∣ Enc.size (BitVec w)) (hpos : 0 < Enc.size (BitVec w))
    (hk : P.K.getD t 0 = k) (ea : 7 * t % 8 = a) (eb : (7 * t + 1) % 8 = b') (ec : (7 * t + 2) % 8 = c)
    (ed : (7 * t + 3) % 8 = d) (ee : (7 * t + 4) % 8 = e) (ef : (7 * t + 5) % 8 = f) (eg : (7 * t + 6) % 8 = g)
    (eh : (7 * t + 7) % 8 = 0) :
    FTotalTriple (up (pts p al (((Sha2.state P W H t).set 0
        new[(Sha2.state P W H t); e, f, g, 0; k, W t; q₁, q₂, q₃] h1).set d
        (addWrap (Sha2.state P W H t)[d] new[(Sha2.state P W H t); e, f, g, 0; k, W t; q₁, q₂, q₃]) h2)))
      (Zig.store b p
        sum[(Sha2.state P W H t); new[(Sha2.state P W H t); e, f, g, 0; k, W t; q₁, q₂, q₃]; a, b', c; r₁, r₂, r₃])
      (fun _ => up (pts p al (Sha2.state P W H (t + 1)))) := by
  have t := round_store (p := p) (i := 0) (hh := h1) (ha := ha) (hb := hb) (hc := hc) (he := he) (hf := hf) (hg := hg)
    (h1 := h1) (h2 := h2) (H := H) (W := W) h0 h1' rfl hal hsz hpos hk ea eb ec ed ee ef eg eh
  rwa [Norm.elem_zero] at t

end Round

/-! ## The schedule

`round` fills an `undefined` array with it in two loops. The generated invariants (`Inv.lean`, `CallsInv.lean`) say that the
first loop's items are the words that it loads, and that the second one computes each from earlier items (`fillUp`). -/

section Schedule

variable {M : Nat → BitVec w}

/-- **The next word of the schedule** as std computes it from the earlier ones:
`W[n-16] + W[n-7] + σ₀(W[n-15]) + σ₁(W[n-2])`. -/
theorem next_word {j r₁ r₂ q₁ q₂ : Nat} {r₃ q₃ : BitVec j} (h0 : P.sigma0 = (r₁, r₂, r₃.toNat))
    (h1 : P.sigma1 = (q₁, q₂, q₃.toNat)) (n : Nat) (f : Nat → BitVec w) (hn : 16 ≤ n)
    (hf : ∀ k, k < n → f k = schedule P M k) :
    addWrap (addWrap (addWrap (f (n - 16)) (f (n - 7)))
        ((f (n - 15)).rotateRight r₁ ^^^ (f (n - 15)).rotateRight r₂ ^^^ shr false (f (n - 15)) r₃))
      ((f (n - 2)).rotateRight q₁ ^^^ (f (n - 2)).rotateRight q₂ ^^^ shr false (f (n - 2)) q₃) = schedule P M n := by
  rw [hf _ (by omega), hf _ (by omega), hf _ (by omega), hf _ (by omega), schedule_ge hn, smallSigma, smallSigma, h0, h1]
  simp only [addWrap, shr, Bool.false_eq_true, ite_false]
  ac_rfl

/-- **Word `n` of the block** is the big-endian load of its bytes. The word size is a product here, so a member of the
family uses it at its own word size. -/
theorem block_word (l : Nat) (bs : List (BitVec 8)) (h : 16 * l ≤ bs.length) (n : Nat) (hn : n < 16) :
    byteSwap (BitCast.ofLanes (vectorFrom bs (l * n) l)) = blockWord (l * 8) bs n := by
  have hl : l * n + l ≤ bs.length := by
    have := Nat.mul_le_mul_left l (Nat.succ_le_of_lt hn)
    rw [Nat.mul_succ, Nat.mul_comm l 16] at this; omega
  rw [← itemsAt_eq_vectorFrom hl, byteSwap_ofLanes, itemsAt_toList, blockWord, Nat.mul_div_cancel _ (by decide)]

variable {t : Nat → (Nat → BitVec w) → BitVec w} {ws₀ ws : Array Byte} {lo hi n : Nat}

/-- **The first loop leaves the first 16 words of the schedule**, those of the block. -/
theorem block_done {f₀ : Nat → BitVec w} (e : ∀ u, u < 16 → ∀ f, t u f = M u)
    (h : FirstItems (fillUp t lo hi f₀) ws n) (h0 : lo = 0) (h1 : hi = 16) (hn : n = 16) :
    FirstItems (schedule P M) ws n := by
  subst h0 h1 hn
  exact h.of_fillUp _ (fun u _ hu f _ => (e u hu f).trans (schedule_lt hu).symm) (fun k hk => absurd hk (Nat.not_lt_zero k)) rfl

/-- **The second loop leaves the whole schedule**, an array value. The loop owns it at the alignment of a word (`al`), and
its address has the alignment `b` that the code names. -/
theorem schedule_done {q : Ptr} {A S al N : Nat} {K : BlockKind}
    (e : ∀ u f, 16 ≤ u → (∀ k, k < u → f k = schedule P M k) → t u f = schedule P M u)
    (h₀ : FirstItems (schedule P M) ws₀ 16) (h : FirstItems (fillUp t lo hi (itemAt (BitVec w) ws₀)) ws n)
    (hl : lo = 16) (hh : hi = n) (hn : n = N) (hs : ws.size = Enc.size (BitVec w) * N) (ha : (A + q.off.toNat) % b = 0) :
    EUpd (up (regionIn q A S K al ws)) (up (pts q b (words N (schedule P M)))) := by
  subst hl hh hn
  exact (Zig.Auto.up_region_realign ha).trans <| .region_firstItems
    (h.of_fillUp _ (fun u hu _ f hf => e u f hu hf) (fun _ hk => h₀.itemAt_eq hk) rfl) hs (by rw [words])

end Schedule

/-! ## The sums -/

/-- After all eight additions. -/
theorem sums_done {H v u : Vector (BitVec w) 8} {lo n : Nat}
    (h : Folded (fun k (y : Vector (BitVec w) 8) => y.setIfInBounds k (addWrap y[k]! v[k]!)) lo H n u) (h0 : lo = 0)
    (hn : n = 8) : EUpd (up (pts p al u)) (up (pts p al (Vector.zipWith (· + ·) H v))) :=
  .folded_zipWith (g := addWrap) h h0 hn

/-! ## Contracts

The contract that `round`'s tail calls share, for every member of the family. -/

section Contracts

/-- **The rest of `round` after `t` of its `N` rounds**, for any code `c` of it: from the array after `t`
rounds, `c` ends (at the exit `ret`) with the sum of the hash value and the array after all rounds. The
translation cuts the unrolled rounds into tail calls, and this is the contract of each. The hash value is at
`d p0`, `dal`, `val` and `wal` are the alignments of the hash value, the array and the schedule. -/
abbrev FromRound (P : Params w) (N : Nat) (d : Ptr → Ptr) (dal val wal : Nat) {L X : Type} (ret : X)
    (c : Ptr → Ptr → Ptr → MM L X) (t : Nat) : Prop :=
  ∀ (p0 i2 v : Ptr) (s : L) (W : Nat → BitVec w) (H H' : Vector (BitVec w) 8), 0 ≤ p0.off →
    FTotalTriple (up (pts (d p0) dal H') ⋆ up (pts v val (Sha2.state P W H t)) ⋆ up (pts i2 wal (words N W)) ⋆
        unmetered)
      ((c p0 i2 v).run s)
      (fun r => ⟪r.1 = ret⟫ ⋆ up (pts (d p0) dal (Vector.zipWith (· + ·) H' (Sha2.state P W H N))) ⋆
        (FAssn.ex fun x : Vector (BitVec w) 8 => up (pts v val x)) ⋆ up (pts i2 wal (words N W)) ⋆ unmetered)

end Contracts

/-! ## Messages in parts

`update` hashes a message in parts: the whole blocks from the message itself or from the state's buffer, and the rest
goes to the buffer. The facts of the walk are `Chain` (`ZigLean/Sha2Lemmas.lean`), `Filled`, and the hash value folded
over the blocks by the loop of `update` (`BlocksInv.lean`). -/

section Stream

variable {H v : Vector (BitVec w) 8} {R : FAssn}

section Round

/- `round`'s contract, for any code `c` of it: the block is an array, and `R` is what else it needs. -/
variable {d : Ptr → Ptr} {c : Ptr → Ptr → MemM Unit}
  (hc : ∀ (p0 p : Ptr) (H : Vector (BitVec w) 8) (bs : List (BitVec 8)), 0 ≤ p0.off → bs.length = blockBytes w →
    FTotalTriple (up (pts (d p0) al H) ⋆ up (arr p bs) ⋆ R) (c p0 p)
      (fun _ => up (pts (d p0) al (compress P H (blockWord w bs))) ⋆ up (arr p bs) ⋆ R))
include hc

/-- `round` on a block inside an array. -/
theorem round_slice {B : Nat} (hB : B = blockBytes w)
    {p0 p q : Ptr} {vs : List (BitVec 8)} (hp0 : 0 ≤ p0.off) (hqb : q.block = p.block) (h0 : p.off ≤ q.off)
    (h : (q.off - p.off).toNat + B ≤ vs.length) :
    FTotalTriple (up (pts (d p0) al H) ⋆ up (arr p vs) ⋆ R) (c p0 q)
      (fun _ => up (pts (d p0) al (compress P H (blockWord w ((vs.drop (q.off - p.off).toNat).take B)))) ⋆
        up (arr p vs) ⋆ R) := by
  subst hB
  have e := Ptr.eq_add_items (n := 1) hqb h0 (Nat.mod_one _)
  rw [Nat.div_one] at e
  generalize (q.off - p.off).toNat = j at h e ⊢
  subst e
  have perm : ∀ {A B C : FAssn} r, (A ⋆ B ⋆ C) r → ((A ⋆ C) ⋆ B) r := fun _ h => of_eq (by ac_rfl) h
  have back : ∀ {A B C : FAssn} r, ((A ⋆ C) ⋆ B) r → (A ⋆ B ⋆ C) r := fun _ h => of_eq (by ac_rfl) h
  exact (FTotalTriple.arr_slice (T := BitVec 8) (k := j) (n := blockBytes w) (by decide) (by decide) h
    (((hc p0 _ H ((vs.drop j).take (blockBytes w)) hp0 (by rw [List.length_take, List.length_drop]; omega)).pre back).post
      fun _ => perm)).pre perm |>.post fun _ => back

/-- `round` on a buffer that is full, in a block `b` whose address the caller knows. The caller writes the buffer before
it reads it again, so what it holds is not kept: nothing is written (`Filled bt []`). -/
theorem round_buffer {B : Nat} (hB : B = blockBytes w)
    {p0 p : Ptr} {A S a : Nat} {K : BlockKind} {b : BlockId} {bd : Array Byte} {xs : List (BitVec 8)}
    (hx : xs.length = B) (hp0 : 0 ≤ p0.off) (hp : p.block = some b) (hf : Filled bd xs) (hs : bd.size = B) (hpos : 0 < B) :
    FTotalTriple (known b A ⋆ up (regionIn p A S K a bd) ⋆ up (pts (d p0) al H) ⋆ R) (c p0 p)
      (fun _ => (known b A ⋆ FAssn.ex fun S' : Nat => FAssn.ex fun K' : BlockKind => FAssn.ex fun bt : Array Byte =>
        ⟪bt.size = B ∧ Filled bt ([] : List (BitVec 8))⟫ ⋆ up (regionIn p A S' K' 1 bt)) ⋆
          up (pts (d p0) al (compress P H (blockWord w xs))) ⋆ R) := by
  subst hB
  refine ((((hc p0 p H xs hp0 hx).eupd (EUpd.frameL (EUpd.frame
    (EUpd.region_items (A := A) (S := S) (K := K) ⟨by rw [hs, hx]; exact (Nat.one_mul _).symm, hf.item⟩ (Nat.one_dvd a))))).frame
      (R := known b A)).pre fun _ h => ?_).eupd_post fun _ => ?_
  · exact of_eq (by ac_rfl) h
  · refine (EUpd.of_imp fun _ h => ?_).trans (EUpd.frame (P := known b A ⋆ up (arr p xs)) ?_)
    · exact of_eq (by ac_rfl) h
    · rintro m _ rF hh ⟨r₁, r₂, hd, rfl, h1, h2⟩ hs
      obtain ⟨A', S', K', bt, hi, h2⟩ := arr_region h2
      have hz : bt.size = blockBytes w := by rw [hi.size, hx]; exact Nat.one_mul _
      obtain ⟨r', hh', h'⟩ := EUpd.known_region hp (hz ▸ hpos) m _ rF hh ⟨r₁, r₂, hd, rfl, h1, h2⟩ hs
      exact ⟨r', hh', sep_mono_right (fun _ h => ⟨S', K', bt, sep_lift.mpr ⟨⟨hz, .nil⟩, h⟩⟩) h'⟩

end Round

/-- **The state after the message `msg`**: the hash value `v` of its whole blocks, the rest of it in the buffer `bd`,
the lengths of both (`len`, `total`). -/
structure Buffered (P : Params w) (H : Vector (BitVec w) 8) (msg : List (BitVec 8)) (v : Vector (BitVec w) 8)
    (bd : Array Byte) (len total : Nat) : Prop where
  size : bd.size = blockBytes w
  fits : len < blockBytes w
  total : total = msg.length
  parts : ∃ xs ys, msg = xs ++ ys ∧ Chain P H xs v ∧ Filled bd ys ∧ len = ys.length

/-- Before any message. The buffer may be undefined. -/
theorem Buffered.init {bd : Array Byte} (hs : bd.size = blockBytes w) (hw : 0 < blockBytes w) : Buffered P H [] H bd 0 0 :=
  ⟨hs, hw, rfl, [], [], rfl, .nil, .nil, rfl⟩

/-- **The blocks of `bs`** from `lo` on, `m` of them: the loop of `update` folds them into the hash value. -/
theorem Upto.folded {u : Vector (BitVec w) 8} {xs bs : List (BitVec 8)} {lo m B : Nat} (hB : B = blockBytes w)
    (h : Upto P H xs bs lo u)
    (hf : Folded (fun k y => compress P y (blockWord w ((bs.drop (lo + B * k)).take B))) 0 u m v)
    (hm : lo + B * m ≤ bs.length) : Upto P H xs bs (lo + B * m) v := by
  rw [folded_iff] at hf
  subst hf
  induction m with
  | zero => simpa [foldUp_of_le] using h
  | succ m ih =>
    rw [Nat.mul_succ] at hm ⊢
    rw [foldUp_succ (Nat.zero_le m)]
    exact (ih (by omega)).step rfl hB (by omega) (by omega)

/-- The rest of `bs` is in the buffer: the message is hashed (`Buffered.done`, `Buffered.full`). -/
theorem Buffered.rest {msg xs ys bs : List (BitVec 8)} {bd : Array Byte} {i j n len total B : Nat}
    (hB : B = blockBytes w) (h : Upto P H xs bs i v) (hf : Filled bd (ys ++ (bs.drop j).take n)) (hy : ys = []) (hj : j = i)
    (hm : msg = xs ++ bs) (hn : j + n = bs.length) (hs : bd.size = B)
    (hlen : len = n) (hfit : n < B) (ht : total = msg.length) : Buffered P H msg v bd len total := by
  subst hj hy hB
  have e : (bs.drop j).take n = bs.drop j := List.take_of_length_le (by rw [List.length_drop]; omega)
  refine ⟨hs, by omega, ht, _, _, ?_, h.chain, hf, ?_⟩
  · rw [List.nil_append, e, hm, List.append_assoc, List.take_append_drop]
  · rw [hlen, List.nil_append, List.length_take, List.length_drop]; omega

/-- Nothing was in the buffer, and the blocks of `bs` are hashed from its start on. -/
@[fsym] theorem Buffered.done {u : Vector (BitVec w) 8} {msg xs ys bs : List (BitVec 8)} {bd : Array Byte}
    {lo m j n len total B : Nat}
    (hv : Folded (fun k y => compress P y (blockWord w ((bs.drop (lo + B * k)).take B))) 0 u m v) (hx : Chain P H xs u)
    (hf : Filled bd (ys ++ (bs.drop j).take n)) (hB : B = blockBytes w) (hlo : lo = 0) (hy : ys = []) (hj : j = lo + B * m)
    (hm : msg = xs ++ bs) (hn : j + n = bs.length) (hs : bd.size = B)
    (hlen : len = n) (hfit : n < B) (ht : total = msg.length) : Buffered P H msg v bd len total :=
  .rest hB (Upto.folded hB (.start hx hlo) hv (by omega)) hf hy hj hm hn hs hlen hfit ht

/-- The first `l` bytes of `bs` filled the block that `ys` started, and the blocks after them are hashed. -/
@[fsym] theorem Buffered.full {u : Vector (BitVec w) 8} {msg xs ys zs bs : List (BitVec 8)} {bd : Array Byte}
    {lo m i l j n len total B : Nat}
    (hv : Folded (fun k y => compress P y (blockWord w ((bs.drop (lo + B * k)).take B))) 0
      (compress P u (blockWord w (ys ++ (bs.drop i).take l))) m v)
    (hx : Chain P H xs u) (hf : Filled bd (zs ++ (bs.drop j).take n)) (hB : B = blockBytes w) (hi : i = 0) (hlo : lo = l)
    (hl : ys.length + l = B) (hz : zs = []) (hj : j = lo + B * m) (hm : msg = xs ++ ys ++ bs) (hn : j + n = bs.length)
    (hs : bd.size = B) (hlen : len = n) (hfit : n < B) (ht : total = msg.length) : Buffered P H msg v bd len total :=
  .rest hB (Upto.folded hB (.filled hx hi hB hl (by omega) hlo) hv (by omega)) hf hz hj hm hn hs hlen hfit ht

/-- The bytes `ys` of the buffer and all of `bs` are less than a block. -/
@[fsym] theorem Buffered.short {u : Vector (BitVec w) 8} {msg xs ys bs : List (BitVec 8)} {bd : Array Byte}
    {lo m j n len total B : Nat}
    (hv : Folded (fun k y => compress P y (blockWord w ((bs.drop (lo + B * k)).take B))) 0 u m v) (hx : Chain P H xs u)
    (hf : Filled bd (ys ++ (bs.drop j).take n)) (hB : B = blockBytes w) (hj : j = lo + B * m) (hlo : lo = 0)
    (hm : msg = xs ++ ys ++ bs) (hn : j + n = bs.length) (hs : bd.size = B)
    (hlen : len = ys.length + n) (hfit : ys.length + bs.length < B) (ht : total = msg.length) :
    Buffered P H msg v bd len total := by
  have h0 : m = 0 := Nat.eq_zero_of_not_pos fun h => by have := Nat.le_mul_of_pos_right B h; omega
  subst hlo h0 hB
  obtain rfl : j = 0 := by omega
  rw [folded_iff, foldUp_of_le (Nat.le_refl _)] at hv
  subst hv
  refine ⟨hs, by omega, ht, xs, _, ?_, hx, hf, ?_⟩
  · rw [List.drop_zero, List.take_of_length_le (by omega), hm, List.append_assoc]
  · rw [hlen, List.length_append, List.length_take, List.length_drop]; omega

/-- **The state's memory**: the hash value at `ps`, the message's length at `pt`, the buffer at `pb` and its length at
`pl`, with the fact `φ` about their values. -/
abbrev Cells {w : Nat} (al tw tal : Nat) (ps pt pb pl : Ptr)
    (φ : Vector (BitVec w) 8 → BitVec tw → BitVec 8 → Array Byte → Prop) : FAssn :=
  FAssn.ex fun v : Vector (BitVec w) 8 => FAssn.ex fun total : BitVec tw => FAssn.ex fun len : BitVec 8 =>
  FAssn.ex fun bd : Array Byte => FAssn.ex fun A : Nat => FAssn.ex fun S : Nat => FAssn.ex fun K : BlockKind =>
    ⟪φ v total len bd⟫ ⋆ up (pts ps al v) ⋆ up (pts pt tal total) ⋆ up (regionIn pb A S K 1 bd) ⋆ up (pts pl 1 len)

/-- **The state after the message `msg`**. The bytes of the buffer after its length are not known. -/
abbrev HashState (P : Params w) (al tw tal : Nat) (ps pt pb pl : Ptr) (H : Vector (BitVec w) 8) (msg : List (BitVec 8)) :
    FAssn :=
  Cells al tw tal ps pt pb pl fun v total len bd => Buffered P H msg v bd len.toNat total.toNat

/-- The state that `init` makes is the one after no message. -/
theorem HashState.init {tw tal B : Nat} {ps pt pb pl : Ptr} (hB : B = blockBytes w) (hw : 0 < B) (r : Res)
    (h : Cells al tw tal ps pt pb pl (fun v total len bd => v = H ∧ total = 0 ∧ len = 0 ∧ bd.size = B) r) :
    HashState P al tw tal ps pt pb pl H [] r := by
  subst hB
  obtain ⟨v, total, len, bd, A, S, K, h⟩ := h
  obtain ⟨⟨e1, e2, e3, hs⟩, h⟩ := sep_lift.mp h
  refine ⟨v, total, len, bd, A, S, K, sep_lift.mpr ⟨?_, h⟩⟩
  subst e1 e2 e3
  simpa using Buffered.init hs hw

/-- The cells of a state of whose buffer only the size `n` is known: the buffer is a gap. -/
theorem cells_gap {w al tw tal n : Nat} {ps pt pb pl : Ptr} {φ : Vector (BitVec w) 8 → BitVec tw → BitVec 8 → Prop} {r : Res} :
    Cells al tw tal ps pt pb pl (fun v total len bd => φ v total len ∧ bd.size = n) r ↔
      ∃ v total len, φ v total len ∧
        (up (pts ps al v) ⋆ up (pts pt tal total) ⋆ up (padBytes pb n) ⋆ up (pts pl 1 len)) r := by
  constructor
  · rintro ⟨v, total, len, bd, A, S, K, h⟩
    obtain ⟨⟨hφ, hn⟩, h⟩ := sep_lift.mp h
    exact ⟨v, total, len, hφ, sep_mono_right (fun _ => sep_mono_right fun _ => sep_mono_left fun _ h =>
      up_padBytes_iff.mpr ⟨A, S, K, bd, hn, h⟩) h⟩
  · rintro ⟨v, total, len, hφ, h⟩
    have h := of_eq (Q := up (padBytes pb n) ⋆ up (pts ps al v) ⋆ up (pts pt tal total) ⋆ up (pts pl 1 len)) (by ac_rfl) h
    obtain ⟨r₁, r₂, hd, rfl, h1, h⟩ := h
    obtain ⟨A, S, K, bd, hn, h1⟩ := up_padBytes_iff.mp h1
    refine ⟨v, total, len, bd, A, S, K, sep_lift.mpr ⟨⟨hφ, hn⟩, ?_⟩⟩
    exact of_eq (P := up (regionIn pb A S K 1 bd) ⋆ up (pts ps al v) ⋆ up (pts pt tal total) ⋆ up (pts pl 1 len)) (by ac_rfl)
      ⟨r₁, r₂, hd, rfl, h1, h⟩

/-- **A triple from the state after `msg`**, from one for each hash value `v` of whole blocks `xs` and each rest `ys` in
the buffer. The address of the state's block is known. -/
theorem HashState.elim {α : Type} {c : MemM α} {Q : α → FAssn} {tw tal B : Nat} {ps pt pb pl : Ptr} {msg : List (BitVec 8)}
    (hB : B = blockBytes w) (hw : 0 < B)
    (key : ∀ (xs ys : List (BitVec 8)) (v : Vector (BitVec w) 8) (total : BitVec tw) (len : BitVec 8) (bd : Array Byte)
      (A S : Nat) (K : BlockKind) (b : BlockId), msg = xs ++ ys → Chain P H xs v → Filled bd ys → bd.size = B →
      ys.length < B → len.toNat = ys.length → total.toNat = msg.length → pb.block = some b →
      FTotalTriple (known b A ⋆ up (pts ps al v) ⋆ up (pts pt tal total) ⋆ up (regionIn pb A S K 1 bd) ⋆
        up (pts pl 1 len) ⋆ R) c Q) :
    FTotalTriple (HashState P al tw tal ps pt pb pl H msg ⋆ R) c Q := by
  subst hB
  refine .of_cases fun r h => ?_
  obtain ⟨r₁, r₂, hd, rfl, ⟨v, total, len, bd, A, S, K, h1⟩, h2⟩ := h
  obtain ⟨⟨hs, hfit, ht, xs, ys, hm, hc, hf, hlen⟩, h1⟩ := sep_lift.mp h1
  have hb : ∃ b, pb.block = some b := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h3, _⟩ := h1
    exact h3.1.2.2.imp fun _ h => h.1
  obtain ⟨b, hb⟩ := hb
  have t := key xs ys v total len bd A S K b hm hc hf hs (hlen ▸ hfit) hlen ht hb
  refine ⟨up (regionIn pb A S K 1 bd) ⋆ up (pts ps al v) ⋆ up (pts pt tal total) ⋆ up (pts pl 1 len) ⋆ R, Q,
    (t.pre fun _ h => of_eq (by ac_rfl) h).eupd (EUpd.frame (Auto.known_of_region hb (hs ▸ hw))), ?_, fun _ _ h => h⟩
  exact of_eq (by ac_rfl) (show ((up (pts ps al v) ⋆ up (pts pt tal total) ⋆ up (regionIn pb A S K 1 bd) ⋆
    up (pts pl 1 len)) ⋆ R) _ from ⟨r₁, r₂, hd, rfl, h1, h2⟩)

/-- `HashState.elim` with an array `bs` in a block of known address: it lies apart from the buffer. -/
theorem HashState.elim_arr {α : Type} {c : MemM α} {Q : α → FAssn} {tw tal B : Nat} {ps pt pb pl p : Ptr}
    {msg bs : List (BitVec 8)} {b' : BlockId} {A' : Nat} (hB : B = blockBytes w) (hw : 0 < B) (hb : p.block = some b')
    (key : ∀ (xs ys : List (BitVec 8)) (v : Vector (BitVec w) 8) (total : BitVec tw) (len : BitVec 8) (bd : Array Byte)
      (A S : Nat) (K : BlockKind) (b : BlockId), msg = xs ++ ys → Chain P H xs v → Filled bd ys → bd.size = B →
      ys.length < B → len.toNat = ys.length → total.toNat = msg.length → pb.block = some b →
      (bs.length = 0 ∨ (A' : Int) + p.off + bs.length ≤ (A : Int) + pb.off ∨ (A : Int) + pb.off + B ≤ (A' : Int) + p.off) →
      FTotalTriple (known b A ⋆ known b' A' ⋆ up (pts ps al v) ⋆ up (pts pt tal total) ⋆ up (regionIn pb A S K 1 bd) ⋆
        up (pts pl 1 len) ⋆ up (arr p bs) ⋆ R) c Q) :
    FTotalTriple (known b' A' ⋆ HashState P al tw tal ps pt pb pl H msg ⋆ up (arr p bs) ⋆ R) c Q := by
  refine (HashState.elim (R := known b' A' ⋆ up (arr p bs) ⋆ R) hB hw fun xs ys v total len bd A S K b hm hc hf hs hy hlen ht
    hq => ?_).pre fun _ h => of_eq (by ac_rfl) h
  have t : FTotalTriple ((⟪Enc.size (BitVec 8) * bs.length = 0 ∨
      (A' : Int) + p.off + (Enc.size (BitVec 8) * bs.length : Nat) ≤ (A : Int) + pb.off ∨
      (A : Int) + pb.off + bd.size ≤ (A' : Int) + p.off⟫ ⋆ known b' A' ⋆ up (arr p bs) ⋆ up (regionIn pb A S K 1 bd)) ⋆
      known b A ⋆ up (pts ps al v) ⋆ up (pts pt tal total) ⋆ up (pts pl 1 len) ⋆ R) c Q := by
    refine .of_cases fun r h => ?_
    obtain ⟨hap, h⟩ := sep_lift.mp (sep_assoc h)
    refine ⟨_, Q, key xs ys v total len bd A S K b hm hc hf hs hy hlen ht hq ?_, of_eq (by ac_rfl) h, fun _ _ h => h⟩
    rwa [hs, show Enc.size (BitVec 8) * bs.length = bs.length from Nat.one_mul _] at hap
  exact (t.eupd (EUpd.frame (EUpd.arr_apart hb (hs ▸ hw)))).pre fun _ h => of_eq (by ac_rfl) h

end Stream

/-! ## The end of a message

`final` closes the message in the buffer (the bit `1`, zeros, the length) and writes the hash value's bytes. What the last
block holds before the length, `pre`, is chosen before the walk (`LastBlock`); it depends on whether the length fits. -/

section Final

variable {H v : Vector (BitVec w) 8} {msg pre ys : List (BitVec 8)} {bd : Array Byte} {i j n o m z : Nat} {u : BitVec 8}

/-- The bit `1` after the message, over the first of the zeros that fill the buffer. -/
@[fsym] theorem Filled.mark (h : Filled bd (ys ++ List.replicate n (0 : BitVec 8))) (ho : o = ys.length) (hn : n = z + 1)
    (hs : o + n ≤ bd.size) :
    Filled (writeBytes bd o (Enc.encode (0x80 : BitVec 8))) (ys ++ 0x80 :: List.replicate z 0) := by
  subst hn
  rw [List.replicate_succ] at h
  exact h.over (ho.trans (Nat.one_mul _).symm) (by rw [List.length_replicate, show Enc.size (BitVec 8) = 1 from rfl]; omega)

/-- `Filled.mark` in the last block: the last `m` zeros are the room of the length. -/
@[fsym] theorem Filled.markLast (h : Filled bd (ys ++ List.replicate n (0 : BitVec 8))) (ho : o = ys.length)
    (hn : n = z + m + 1) (hs : o + n ≤ bd.size) :
    Filled (writeBytes bd o (Enc.encode (0x80 : BitVec 8))) (ys ++ 0x80 :: List.replicate z 0 ++ List.replicate m 0) := by
  simpa [List.replicate_append_replicate] using Filled.mark h ho hn hs

/-- Zeros only. A structure over the items: `fsym` neither unfolds the list nor computes it. -/
structure Zeros (l : List (BitVec 8)) : Prop where
  zero : ∀ x ∈ l, x = 0

theorem Zeros.replicate (n : Nat) : Zeros (List.replicate n 0) := ⟨fun _ h => List.eq_of_mem_replicate h⟩

/-- A last block without bytes of the message: zeros up to the length. -/
@[fsym] theorem Filled.zeros (hp : Zeros pre) (h : Filled bd ([] ++ List.replicate z (0 : BitVec 8))) (hz : z = pre.length + m) :
    Filled bd (pre ++ List.replicate m 0) := by
  subst hz
  rw [List.eq_replicate_of_mem hp.zero, List.replicate_append_replicate]
  exact h

/-- **The last `i` bytes of the length are written**, and `m` is the rest of it. -/
structure LengthFrom (w : Nat) (pre msg : List (BitVec 8)) (bd : Array Byte) (i m : Nat) : Prop where
  rest : m = 8 * msg.length / 256 ^ i
  filled : Filled bd (pre ++ (List.replicate (2 * (w / 8) - i) 0 ++ (lengthBytes w msg.length).drop (2 * (w / 8) - i)))

theorem LengthFrom.store {m' k : Nat} (h : LengthFrom w pre msg bd i m) (hi : i < 2 * (w / 8))
    (ho : o + (i + 1) = pre.length + 2 * (w / 8)) (hs : o + (i + 1) ≤ bd.size) (hu : u.toNat = m % 256) (hm : m' = m / 256)
    (hk : k = i + 1) : LengthFrom w pre msg (writeBytes bd o (Enc.encode u)) k m' := by
  subst hk hm
  have hl := lengthBytes_length w msg.length
  refine ⟨by rw [h.rest, Nat.div_div_eq_div_mul, Nat.pow_succ], ?_⟩
  have e : u = BitVec.ofNat 8 (8 * msg.length / 256 ^ i) := BitVec.eq_of_toNat_eq (by rw [hu, h.rest, BitVec.toNat_ofNat])
  have g := h.filled
  rw [show 2 * (w / 8) - i = 2 * (w / 8) - (i + 1) + 1 by omega, List.replicate_succ', List.append_assoc,
    ← List.append_assoc] at g
  rw [lengthBytes_drop hi, ← e, ← List.append_assoc]
  refine Filled.over (u := 0) (by simpa [show 2 * (w / 8) - (i + 1) + 1 = 2 * (w / 8) - i by omega] using g) ?_ ?_
  · rw [List.length_append, List.length_replicate, show Enc.size (BitVec 8) = 1 from rfl]; omega
  · rw [List.length_drop, hl, show Enc.size (BitVec 8) = 1 from rfl]; omega

/-- The first byte, the low one: std stores `(n % 32) * 8`. (The sizes are written out: the walk solves them at the word size.) -/
@[fsym] theorem LengthFrom.first (hl : LastBlock P H msg pre v) (h : Filled bd (pre ++ List.replicate (2 * (w / 8)) 0))
    (hs : bd.size = 16 * (w / 8)) (h0 : 0 < 2 * (w / 8)) (ho : o + 1 = 16 * (w / 8)) (hu : u.toNat = 8 * msg.length % 256)
    (hm : m = msg.length / 32) (hi : i = 1) : LengthFrom w pre msg (writeBytes bd o (Enc.encode u)) i m := by
  have : pre.length + 2 * (w / 8) = 16 * (w / 8) := hl.len
  exact LengthFrom.store (i := 0) (m := 8 * msg.length)
    ⟨by simp, by rwa [Nat.sub_zero, List.drop_of_length_le (by rw [lengthBytes_length]; exact Nat.le_refl _), List.append_nil]⟩
    h0 (by omega) (by omega) hu (by omega) hi

variable {N k : Nat} {x : BitVec N} {c : BitVec k}

/-- A word shifted down by a byte in each iteration. -/
theorem foldUp_shr (hc : c.toNat = 8) {lo n : Nat} :
    (foldUp (fun _ y => shr false y c) lo n x).toNat = x.toNat / 256 ^ (n - lo) := by
  induction n with
  | zero => simp [foldUp_of_le (Nat.zero_le lo)]
  | succ n ih =>
    by_cases h : lo ≤ n
    · rw [foldUp_succ h, Nat.succ_sub h, Nat.pow_succ, ← Nat.div_div_eq_div_mul, ← ih]
      simp [shr, hc, Nat.shiftRight_eq_div_pow]
    · rw [foldUp_of_le (by omega), show n + 1 - lo = 0 by omega]; simp

/-- std's `@intCast(x & 255)`. -/
theorem low_byte {x : BitVec (N + 8)} : BitVec.ofNat 8 (x &&& 255).toNat = trunc 8 x := by
  have h : (255 : BitVec (N + 8)).toNat = 2 ^ 8 - 1 :=
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by decide : 255 < 2 ^ 8) (Nat.pow_le_pow_right (by decide) (Nat.le_add_left 8 N)))
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, trunc, BitVec.toNat_setWidth, BitVec.toNat_and, h, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]

/-- **The other bytes**: the loop of `final` (`Inv.lean`) stores the low byte of the length `x` at `a - u`, from the block's
end on, and shifts the length down in each iteration. Then the last block is complete. -/
@[fsym] theorem LengthFrom.done {x : BitVec (N + 8)} {bd' : Array Byte} {a lo : Nat} (hl : LastBlock P H msg pre v)
    (hf : Folded (fun u y => writeBytes y (a - u)
      (Enc.encode (BitVec.ofNat 8 (foldUp (fun _ z => shr false z c) lo u x &&& 255).toNat))) lo bd n bd')
    (h : LengthFrom w pre msg bd lo x.toNat) (hc : c.toNat = 8) (ha : a + 1 = 16 * (w / 8))
    (hs : bd.size = 16 * (w / 8)) (hlo : lo ≤ n) (hn : n = 2 * (w / 8)) :
    Filled bd' (pre ++ lengthBytes w msg.length) := by
  have hp : pre.length + 2 * (w / 8) = 16 * (w / 8) := hl.len
  rw [folded_iff] at hf
  generalize hg : (fun u y => writeBytes y (a - u) _) = g at hf
  have key : ∀ n, lo ≤ n → n ≤ 2 * (w / 8) →
      LengthFrom w pre msg (foldUp g lo n bd) n (x.toNat / 256 ^ (n - lo)) ∧ (foldUp g lo n bd).size = bd.size := by
    intro n h1 h2
    induction n with
    | zero =>
      obtain rfl := Nat.le_zero.mp h1
      rw [foldUp_of_le (Nat.le_refl _)]; simpa using h
    | succ n ih =>
      by_cases e : lo = n + 1
      · subst e; rw [foldUp_of_le (Nat.le_refl _)]; simpa using h
      · obtain ⟨i1, i2⟩ := ih (by omega) (by omega)
        rw [foldUp_succ (by omega), ← hg] at *
        refine ⟨i1.store (by omega) (by omega) (by omega) ?_ ?_ rfl, ?_⟩
        · rw [low_byte, trunc, BitVec.toNat_setWidth, foldUp_shr hc]
        · rw [Nat.succ_sub (by omega), Nat.pow_succ, Nat.div_div_eq_div_mul]
        · rw [size_writeBytes, i2, LawfulEnc.size_encode, show Enc.size (BitVec 8) = 1 from rfl]; omega
  obtain ⟨k, -⟩ := key n hlo (Nat.le_of_eq hn)
  subst hf hn
  simpa using k.filled

/-- **The digest is written**: the last loop of `final` (`Inv.lean`) stores the words of the hash value `V` of the message
big-endian (`e`), so the output is the message's digest. -/
theorem digest_done {l lo N : Nat} {t : Vector (BitVec w) 8 → Nat → (Nat → Vector (BitVec 8) l) → Vector (BitVec 8) l}
    {f₀ : Nat → Vector (BitVec 8) l} {p : Ptr} {A S a : Nat} {K : BlockKind}
    (e : ∀ V u, u < 8 → ∀ f, (t V u f).toList = wordBytes V[u]!) (hl : LastBlock P H msg pre v)
    (h : FirstItems (fillUp (t (compress P v (blockWord w (pre ++ lengthBytes w msg.length)))) lo m f₀) bd n) (h0 : lo = 0)
    (hm : m = n) (hn : n = 8) (hN : N = 8 * (w / 8)) (hs : bd.size = N) :
    EUpd (up (regionIn p A S K a bd)) (up (arr p (digest P H N msg))) := by
  subst h0 hm hn hN
  rw [← hl.hash] at h
  have hw : ∀ u : Nat, (wordBytes (hashValue P H msg)[u]!).length = w / 8 := fun _ => wordBytes_length _
  have sum8 : ((List.range 8).map fun _ => w / 8).sum = 8 * (w / 8) := by
    show w / 8 + (w / 8 + (w / 8 + (w / 8 + (w / 8 + (w / 8 + (w / 8 + (w / 8 + 0))))))) = _
    omega
  have g := (h.congr (g := fun u => t (hashValue P H msg) u (fillUp (t (hashValue P H msg)) 0 u f₀)) fun k hk =>
    fillUp_get (Nat.zero_le k) hk).filled
  rw [List.flatMap_def, List.map_congr_left (g := fun u => wordBytes (hashValue P H msg)[u]!) fun u hu =>
    e _ u (List.mem_range.mp hu) _, ← List.flatMap_def] at g
  have d : digest P H (8 * (w / 8)) msg = (List.range 8).flatMap fun u => wordBytes (hashValue P H msg)[u]! := by
    have hv : (hashValue P H msg).toList = (List.range 8).map fun u => (hashValue P H msg)[u]! :=
      List.ext_getElem (by simp) fun i h1 h2 => by simp at h1; simp [getElem!_pos, h1]
    have hd : ((hashValue P H msg).toList.flatMap wordBytes).length = 8 * (w / 8) := by
      rw [hv, List.flatMap_map, List.length_flatMap]; simp only [hw]; exact sum8
    rw [digest, List.take_of_length_le (Nat.le_of_eq hd), hv, List.flatMap_map]
  rw [d]
  exact EUpd.region_items ⟨by
    rw [hs, List.length_flatMap]; simp only [hw]; rw [sum8]; exact (Nat.one_mul _).symm, g.item⟩ (Nat.one_dvd a)

end Final

end StdSha2
