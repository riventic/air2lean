import Digest.Gen
import Digest.Inv
import ZigLean.Sep.Fsym.AutoAll

/-!
# Values folded over the items passed: the clients of `Digest/Inv.lean` (P09)

Each theorem is one `fsym` walk, which applies the loop's generated invariant, measure and exit post. What the fold of the
generated step is, a lemma says of the function's own specification (`Folded.foldl`, `foldUp_pair`, `foldUp_succ`:
ZigLean/Sep/Inv/Fold.lean). The items have any number. No step is counted (`unmetered`).
-/

open Zig Zig.FAssn

namespace Digest

/-- One byte of FNV-1a. -/
def fnvStep (h : BitVec 32) (b : BitVec 8) : BitVec 32 := mulWrap (h ^^^ b.setWidth 32) 16777619

/-- One byte of Pearson's hash, over 16 values. -/
def pearsonStep (h b : BitVec 8) : BitVec 8 := steps[((h ^^^ b) &&& 15).toNat]!
where steps : Vector (BitVec 8) 16 := #v[7, 12, 1, 9, 0, 4, 15, 2, 11, 6, 13, 8, 3, 14, 5, 10]

/-- One item of the two sums. -/
def sumsStep (s : BitVec 32 × BitVec 32) (x : BitVec 16) : BitVec 32 × BitVec 32 :=
  (s.1 + x.setWidth 32, s.2 + (s.1 + x.setWidth 32))

/-- One word of `front`'s hash. -/
def frontStep (h x : BitVec 32) : BitVec 32 := mulWrap (h ^^^ x) 31

/-- `triples`' hash of the first `n` groups of three. -/
def triplesOf (xs : List (BitVec 16)) : Nat → BitVec 16
  | 0 => 0
  | n + 1 => ((triplesOf xs n ^^^ xs[3 * n]!) + xs[3 * n + 1]!) * xs[3 * n + 2]!

/-- The two folds of `sums` are the fold of the pair. -/
theorem sums_fold {xs : List (BitVec 16)} {a b : BitVec 32} {lo n : Nat}
    (ha : Folded (fun u x => addWrap x (BitVec.ofNat 32 xs[u]!.toNat)) lo 1 n a)
    (hb : Folded (fun u x => addWrap x (addWrap (foldUp (fun u x => addWrap x (BitVec.ofNat 32 xs[u]!.toNat)) lo u 1)
      (BitVec.ofNat 32 xs[u]!.toNat))) lo 0 n b) (hlo : lo = 0) (hn : n = xs.length) :
    (a, b) = xs.foldl sumsStep (1, 0) := by
  rw [folded_iff] at ha hb
  subst hlo hn ha hb
  rw [← foldUp_pair (g := fun u a b => addWrap b (addWrap a (BitVec.ofNat 32 xs[u]!.toNat)))]
  exact Folded.foldl (f := fun u p => (addWrap p.1 (BitVec.ofNat 32 xs[u]!.toNat),
    addWrap p.2 (addWrap p.1 (BitVec.ofNat 32 xs[u]!.toNat)))) (by rw [folded_iff])
    (fun u p => by simp [sumsStep, addWrap]) rfl rfl

theorem triples_fold {xs : List (BitVec 16)} {h : BitVec 16} {n k : Nat}
    (hh : Folded (fun u x => mulWrap (addWrap (x ^^^ xs[3 * u]!) xs[3 * u + 1]!) xs[3 * u + 2]!) 0 0 n h) (hn : n = k) :
    h = triplesOf xs k := by
  rw [folded_iff] at hh
  subst hn hh
  induction n with
  | zero => rfl
  | succ n ih => rw [foldUp_succ (Nat.zero_le n), ih]; rfl

/-- `fnv` hashes the bytes into the value in memory. -/
theorem fnv_total (s p : Ptr) (n : BitVec 64) (h : BitVec 32) (xs : List (BitVec 8)) (hl : xs.length = n.toNat) :
    FTotalTriple (up (pts s 4 h) ⋆ up (arr p xs) ⋆ unmetered) (fnv s p n)
      (fun _ => up (pts s 4 (xs.foldl fnvStep h)) ⋆ up (arr p xs) ⋆ unmetered) := by
  unfold fnv
  fsym
  rename_i hc
  obtain rfl := hc.foldl (g := fnvStep) (xs := xs) (fun u x => by simp [fnvStep]) rfl (by fsym_arith)
  exact .of_imp fun _ h => h

/-- `pearson` hashes the bytes into the value in memory, by its table. -/
theorem pearson_total (s p : Ptr) (n : BitVec 64) (h : BitVec 8) (xs : List (BitVec 8)) (hl : xs.length = n.toNat) :
    FTotalTriple (up (pts s 1 h) ⋆ up (arr p xs) ⋆ unmetered) (pearson s p n)
      (fun _ => up (pts s 1 (xs.foldl pearsonStep h)) ⋆ up (arr p xs) ⋆ unmetered) := by
  unfold pearson
  fsym
  rename_i hc
  obtain rfl := hc.foldl (g := pearsonStep) (xs := xs) (fun u x => rfl) rfl (by fsym_arith)
  exact .of_imp fun _ h => h

/-- `sums` returns the two sums of the words, mixed. -/
theorem sums_total (p : Ptr) (n : BitVec 64) (xs : List (BitVec 16)) (hl : xs.length = n.toNat) :
    FTotalTriple (up (arr p xs) ⋆ unmetered) (sums p n)
      (fun r => ⟪r = (xs.foldl sumsStep (1, 0)).1 ^^^ (xs.foldl sumsStep (1, 0)).2 <<< 16⟫ ⋆ up (arr p xs) ⋆ unmetered) := by
  unfold sums
  fsym
  rename_i hb
  rw [← sums_fold ‹_› hb rfl (by fsym_arith)]
  rfl

/-- `front` hashes the words. -/
theorem front_total (p : Ptr) (n : BitVec 64) (xs : List (BitVec 32)) (hl : xs.length = n.toNat) :
    FTotalTriple (up (arr p xs) ⋆ unmetered) (front p n)
      (fun r => ⟪r = xs.foldl frontStep 0⟫ ⋆ up (arr p xs) ⋆ unmetered) := by
  unfold front
  fsym
  exact Folded.foldl ‹_› (fun u x => rfl) rfl (by fsym_arith)

/-- `triples` hashes the groups of three words; one or two words at the end do not count. -/
theorem triples_total (p : Ptr) (n : BitVec 64) (xs : List (BitVec 16)) (hl : xs.length = n.toNat) :
    FTotalTriple (up (arr p xs) ⋆ unmetered) (triples p n)
      (fun r => ⟪r = triplesOf xs (xs.length / 3)⟫ ⋆ up (arr p xs) ⋆ unmetered) := by
  unfold triples
  fsym
  exact triples_fold ‹_› (by fsym_arith)

variable {A S a : Nat} {K : BlockKind} {ws : Array Byte}

/-- The byte `u` of `x`, the lowest one first. -/
def digit (x : BitVec 64) (u : Nat) : BitVec 8 := (x >>> (8 * u)).setWidth 8

theorem digits_step (x : BitVec 64) (u : Nat) :
    Zig.trunc 8 (foldUp (fun _ y => Zig.shr false y (8 : BitVec 6)) 0 u x) = digit x u := by
  have h : foldUp (fun _ y => Zig.shr false y (8 : BitVec 6)) 0 u x = x >>> (8 * u) := by
    induction u with
    | zero => simp [foldUp_of_le]
    | succ u ih => rw [foldUp_succ (Nat.zero_le u), ih, Nat.mul_succ, BitVec.shiftRight_add]; rfl
  rw [h]; rfl

/-- `digits` stores the lowest bytes of `x`, the last one at the array's end (big-endian), into undefined memory. -/
theorem digits_total (p : Ptr) (n x : BitVec 64) (hs : ws.size = n.toNat) :
    FTotalTriple (up (regionIn p A S K a ws) ⋆ unmetered) (digits p n x)
      (fun _ => up (arr p ((List.range n.toNat).map fun k => digit x (n.toNat - 1 - k))) ⋆ unmetered) := by
  unfold digits
  fsym [EUpd.region_writes (ha := Nat.one_dvd a) (lo := (0 : BitVec 64).toNat) (hi := n.toNat) (o := fun u => n.toNat - 1 - u)
    (pl := fun u => n.toNat - 1 - u)
    (v := fun u => Zig.trunc 8 (foldUp (fun _ y => Zig.shr false y (8 : BitVec 6)) (0 : BitVec 64).toNat u x))
    (fun k => digit x (n.toNat - 1 - k)) (fun k => n.toNat - 1 - k) (ho := fun _ _ _ => (Nat.one_mul _).symm)
    (hs := hs.trans (Nat.one_mul _).symm) (hl := fun _ _ _ => by omega) (hd := fun _ _ _ _ _ => by omega)
    (hk := fun k h => ⟨Nat.zero_le _, by omega, by omega, digits_step x _⟩)]

/-- `reversed` copies the items in reverse order, into undefined memory. -/
theorem reversed_total (p q : Ptr) (n : BitVec 64) (xs : List (BitVec 32)) (ha : 4 ∣ a) (hs : ws.size = 4 * n.toNat)
    (hl : xs.length = n.toNat) :
    FTotalTriple (up (regionIn p A S K a ws) ⋆ up (arr q xs) ⋆ unmetered) (reversed p q n)
      (fun _ => up (arr p ((List.range n.toNat).map fun k => xs[n.toNat - 1 - k]!)) ⋆ up (arr q xs) ⋆ unmetered) := by
  unfold reversed
  fsym [EUpd.region_writes (ha := ha) (lo := (0 : BitVec 64).toNat) (hi := n.toNat) (o := fun u => 4 * (n.toNat - 1 - u))
    (pl := fun u => n.toNat - 1 - u) (v := fun u => xs[u]!) (fun k => xs[n.toNat - 1 - k]!) (fun k => n.toNat - 1 - k)
    (ho := fun _ _ _ => rfl) (hs := hs) (hl := fun _ _ _ => by omega) (hd := fun _ _ _ _ _ => by omega)
    (hk := fun k h => ⟨Nat.zero_le _, by omega, by omega, rfl⟩)]

end Digest
