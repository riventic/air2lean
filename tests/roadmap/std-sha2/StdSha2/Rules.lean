import ZigLean.Sha2Lemmas
import ZigLean.VecCast
import ZigLean.Sep.Fsym.AutoAll
import ZigLean.Sep.Mem.ArrRegion

/-!
# Rules for std's software SHA-2 (A02)

What the walks of `crypto.hash.sha2` need, once for the family (word size `w`, parameters `P`). For `round`:
the last store of a round completes the array of the working variables (`round_store`), the stores of the
schedule's words (`store_word`, `next_word`), the schedule as an array (`words_done`), and the final sums
(`Added`); `Proofs.lean` has the invariants and the theorems. For `update` and `final` (`Stream.lean`): the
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

/-! ## The schedule -/

section Schedule

variable {M : Nat → BitVec w} {ws : Array Byte} {n m o : Nat}

/-- **The next word of the schedule, stored**: `W[n-16] + W[n-7] + σ₀(W[n-15]) + σ₁(W[n-2])`. std loads the
words of `σ₀` and `σ₁` once for each use, each at an index of its own. -/
@[fsym] theorem next_word {j a b c c' c'' d d' d'' r₁ r₂ q₁ q₂ : Nat} {r₃ q₃ : BitVec j}
    (h : FirstItems (schedule P M) ws n) (h0 : P.sigma0 = (r₁, r₂, r₃.toNat)) (h1 : P.sigma1 = (q₁, q₂, q₃.toNat))
    (hn : 16 ≤ n) (ha : a = n - 16) (hb : b = n - 7) (hc : c = n - 15) (hc' : c' = n - 15) (hc'' : c'' = n - 15)
    (hd : d = n - 2) (hd' : d' = n - 2) (hd'' : d'' = n - 2) (ho : o = Enc.size (BitVec w) * n)
    (hfit : o + Enc.size (BitVec w) ≤ ws.size) (hm : m = n + 1) :
    FirstItems (schedule P M) (writeBytes ws o (Enc.encode
      (addWrap (addWrap (addWrap (schedule P M a) (schedule P M b))
        ((schedule P M c).rotateRight r₁ ^^^ (schedule P M c').rotateRight r₂ ^^^ shr false (schedule P M c'') r₃))
        ((schedule P M d).rotateRight q₁ ^^^ (schedule P M d').rotateRight q₂ ^^^ shr false (schedule P M d'') q₃)))) m := by
  have := lawfulEnc_bitVec w
  refine h.store hm ho hfit ?_
  subst ha hb hc hc' hc'' hd hd' hd''
  rw [schedule_ge hn, smallSigma, smallSigma, h0, h1]
  simp only [addWrap, shr, Bool.false_eq_true, ite_false]
  ac_rfl

/-- **Word `n` of the block, stored** (`n < 16`): the big-endian load of its bytes, which start at `k`. The word
size is a product here, so the walk uses it at each member's own word size (`load_word`). -/
theorem store_word {l : Nat} {P : Params (l * 8)} {bs : List (BitVec 8)} {n m k o : Nat} {hl : k + l ≤ bs.length}
    (h : FirstItems (schedule P (blockWord (l * 8) bs)) ws n) (hn : n < 16) (hk : k = l * n)
    (ho : o = Enc.size (BitVec (l * 8)) * n) (hfit : o + Enc.size (BitVec (l * 8)) ≤ ws.size) (hm : m = n + 1) :
    FirstItems (schedule P (blockWord (l * 8) bs))
      (writeBytes ws o (Enc.encode (byteSwap (BitCast.ofLanes (itemsAt bs k l hl))))) m := by
  have := lawfulEnc_bitVec (l * 8)
  refine h.store hm ho hfit ?_
  rw [schedule_lt hn, byteSwap_ofLanes, itemsAt_toList, blockWord, Nat.mul_div_cancel _ (by decide), hk]

/-- The whole schedule is an array value. -/
theorem words_done {f : Nat → BitVec w} {q : Ptr} {A S N : Nat} {K : BlockKind} (h : FirstItems f ws n) (hn : n = N)
    (hs : ws.size = Enc.size (BitVec w) * N) :
    EUpd (up (regionIn q A S K al ws)) (up (pts q al (words N f))) := by
  subst hn
  exact .region_firstItems h hs (by rw [words])

end Schedule

/-! ## The sums -/

section Sums

variable {H v u : Vector (BitVec w) 8} {n m i : Nat}

/-- The first `n` words of `u` are the sums of `H` and `v`, the others are those of `H`. -/
structure Added (H v u : Vector (BitVec w) 8) (n : Nat) : Prop where
  item : ∀ j (hj : j < 8), u[j] = if j < n then H[j] + v[j] else H[j]

@[fsym] theorem Added.zero (h0 : n = 0) : Added H v H n :=
  ⟨fun _ _ => by rw [h0, ite_eq_right (Nat.not_lt_zero _)]⟩

@[fsym] theorem Added.store {hi : i < 8} (h : Added H v u n) (e : i = n) (hm : m = n + 1) :
    Added H v (u.set i (addWrap u[i] v[i]) hi) m := by
  subst e hm
  refine ⟨fun j hj => ?_⟩
  rw [Vector.getElem_set]
  split
  · next e => subst e; rw [ite_eq_left (by omega), h.item i hi, ite_eq_right (by omega)]; rfl
  · next e => rw [h.item j hj]; exact ite_congr (propext (by omega)) (fun _ => rfl) (fun _ => rfl)

/-- After all eight additions. -/
theorem Added.sum (h : Added H v u 8) :
    EUpd (up (pts p al u)) (up (pts p al (Vector.zipWith (· + ·) H v))) := by
  have e : u = Vector.zipWith (· + ·) H v := by
    ext1 j hj; rw [h.item j hj, ite_eq_left hj, Vector.getElem_zipWith]
  exact e ▸ .of_imp fun _ h => h

end Sums

/-! ## Contracts

The two assertions that the contracts of `round`'s loops and tail calls share, for every member of the family. -/

section Contracts

/-- The schedule in memory, an array of `S` bytes: its first `n` words are those of `f`. -/
abbrev filled (S al : Nat) (q : Ptr) (A : Nat) (f : Nat → BitVec w) (n : Nat) : FAssn :=
  FAssn.ex fun ws : Array Byte => ⟪ws.size = S ∧ FirstItems f ws n⟫ ⋆ up (regionIn q A S .stack al ws)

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
goes to the buffer. The facts of the walk are `Chain` and `Upto` (`ZigLean/Sha2Lemmas.lean`) and `Filled`. -/

section Stream

attribute [fsym] Upto.start Upto.step Upto.filled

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

/-- The rest of `bs` is in the buffer after `ys`: the message is hashed. Either all before `bs` was hashed, or no
block of `bs` was (`Buffered.short`). -/
@[fsym] theorem Buffered.done {msg xs ys bs : List (BitVec 8)} {bd : Array Byte} {i j n len total B : Nat}
    (hB : B = blockBytes w) (h : Upto P H xs bs i v) (hf : Filled bd (ys ++ (bs.drop j).take n)) (hy : ys = []) (hj : j = i)
    (hm : msg = xs ++ bs) (hn : j + n = bs.length) (hs : bd.size = B)
    (hlen : len = n) (hfit : n < B) (ht : total = msg.length) : Buffered P H msg v bd len total := by
  subst hj hy hB
  have e : (bs.drop j).take n = bs.drop j := List.take_of_length_le (by rw [List.length_drop]; omega)
  refine ⟨hs, by omega, ht, _, _, ?_, h.chain, hf, ?_⟩
  · rw [List.nil_append, e, hm, List.append_assoc, List.take_append_drop]
  · rw [hlen, List.nil_append, List.length_take, List.length_drop]; omega

/-- The bytes `ys` of the buffer and all of `bs` are less than a block. -/
@[fsym] theorem Buffered.short {u : Vector (BitVec w) 8} {msg xs ys bs : List (BitVec 8)} {bd : Array Byte}
    {i j n len total B : Nat} (hB : B = blockBytes w) (h : Upto P H xs bs i v) (hx : Chain P H xs u) (hf : Filled bd (ys ++ (bs.drop j).take n))
    (hj : j = i) (hm : msg = xs ++ ys ++ bs) (hn : j + n = bs.length) (hs : bd.size = B)
    (hlen : len = ys.length + n) (hfit : ys.length + bs.length < B) (ht : total = msg.length) :
    Buffered P H msg v bd len total := by
  subst hj hB
  have h0 : j = 0 := by
    obtain ⟨a, ha, -⟩ := hx.run
    obtain ⟨b, hb, -⟩ := h.chain.run
    rw [List.length_append, List.length_take, Nat.min_eq_left (by omega), ha] at hb
    have e := congrArg (· % blockBytes w) hb
    simp only [Nat.mul_add_mod_self_right, Nat.mul_mod_left] at e
    rwa [Nat.mod_eq_of_lt (by omega)] at e
  subst h0
  refine ⟨hs, by omega, ht, xs, _, ?_, ?_, hf, ?_⟩
  · rw [List.drop_zero, List.take_of_length_le (by omega), hm, List.append_assoc]
  · simpa using h.chain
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

/-- The next one. -/
@[fsym] theorem LengthFrom.step {m' k : Nat} (h : LengthFrom w pre msg bd i m) (hl : LastBlock P H msg pre v)
    (hi : i < 2 * (w / 8)) (hs : bd.size = 16 * (w / 8)) (ho : o + (i + 1) = 16 * (w / 8)) (hu : u.toNat = m % 256)
    (hm : m' = m / 256) (hk : k = i + 1) : LengthFrom w pre msg (writeBytes bd o (Enc.encode u)) k m' := by
  have : pre.length + 2 * (w / 8) = 16 * (w / 8) := hl.len
  exact h.store hi (by omega) (by omega) hu hm hk

/-- The last block is complete. -/
@[fsym] theorem LengthFrom.done (h : LengthFrom w pre msg bd i m) (hi : i = 2 * (w / 8)) :
    Filled bd (pre ++ lengthBytes w msg.length) := by
  subst hi
  simpa using h.filled

/-- The bytes of the first `i` words of `V` are written. -/
structure Digested (V : Vector (BitVec w) 8) (bd : Array Byte) (i : Nat) : Prop where
  filled : Filled bd ((V.toList.take i).flatMap wordBytes)

@[fsym] theorem Digested.zero (h0 : i = 0) : Digested v bd i := ⟨by subst h0; exact .nil⟩

theorem Digested.length (V : Vector (BitVec w) 8) {i : Nat} (h : i ≤ 8) :
    ((V.toList.take i).flatMap wordBytes).length = w / 8 * i := by
  have : ∀ l : List (BitVec w), (l.flatMap wordBytes).length = w / 8 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih => rw [List.flatMap_cons, List.length_append, ih, wordBytes_length, List.length_cons, Nat.mul_succ]; omega
  rw [this, List.length_take, Vector.length_toList, Nat.min_eq_left h]

/-- The next word, stored big-endian. The word size is a product, as in `store_word`. -/
theorem Digested.step {l : Nat} {V : Vector (BitVec (l * 8)) 8} {hj : j < 8} (h : Digested V bd i) (hi : j = i)
    (ho : o = l * i) (hs : o + l ≤ bd.size) (hm : m = i + 1) :
    Digested V (writeBytes bd o (Enc.encode (BitCast.toLanes (w := 8) (n := l) (byteSwap V[j])))) m := by
  subst hi hm
  refine ⟨?_⟩
  have g := Filled.pushAll (u := BitCast.toLanes (w := 8) (n := l) (byteSwap V[j])) h.filled (o := o)
    (by rw [Digested.length _ (Nat.le_of_lt hj), Nat.mul_div_cancel _ (by decide), ho]; exact (Nat.one_mul _).symm)
    (by rw [show Enc.size (BitVec 8) = 1 from rfl, Nat.mul_one]; exact hs)
  rw [toLanes_byteSwap] at g
  rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hj), List.flatMap_append]
  simpa using g

/-- **The digest is written**: the output is the bytes of the hash value of the message. -/
theorem Digested.done {p : Ptr} {A S a N : Nat} {K : BlockKind} (hl : LastBlock P H msg pre v)
    (h : Digested (compress P v (blockWord w (pre ++ lengthBytes w msg.length))) bd i) (hi : i = 8) (hN : N = 8 * (w / 8))
    (hs : bd.size = N) : EUpd (up (regionIn p A S K a bd)) (up (arr p (digest P H N msg))) := by
  subst hi hN
  have g := h.filled
  have e := Digested.length (compress P v (blockWord w (pre ++ lengthBytes w msg.length))) (Nat.le_refl 8)
  rw [← hl.hash] at g e
  rw [List.take_of_length_le (Nat.le_of_eq Vector.length_toList)] at g e
  have d : digest P H (8 * (w / 8)) msg = (hashValue P H msg).toList.flatMap wordBytes := by
    rw [digest, List.take_of_length_le (by omega)]
  rw [d]
  exact EUpd.region_items ⟨by rw [hs, e]; show _ = 1 * _; omega, g.item⟩ (Nat.one_dvd a)

end Final

end StdSha2
