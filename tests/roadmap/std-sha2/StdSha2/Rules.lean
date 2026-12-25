import ZigLean.Sha2Lemmas
import ZigLean.VecCast
import ZigLean.Sep.Fsym.AutoAll

/-!
# Rules for std's software SHA-2 `round` (A02)

What the walk of `crypto.hash.sha2`'s `round` needs, once for the family (word size `w`, parameters `P`):
the last store of a round completes the array of the working variables (`round_store`), the stores of the
schedule's words (`store_word`, `next_word`), the schedule as an array (`words_done`), and the final sums
(`Added`). `Proofs.lean` has the invariants and the theorems.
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

end StdSha2
