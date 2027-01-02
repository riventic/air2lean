import ZigLean.Sep.Atomic.AtomicPlain
import ZigLean.Sep.Fsym.AutoThread
import ZigLean.ByteViews
import ZigLean.PackedLemmas

/-!
# Plain loads of a packed field of an owned word

`loadBits` reads one field of a packed struct through a bit-pointer: the whole host integer is read and
the field's bits are cut out of it. Over an owned 64-bit word the field is the word's bits there, one rule for
every field type, offset and tag constraint of the word (`tptsE`), with the instances of `AtomicPlain.lean`.
The load is local to its thread (`ThreadLocal.loadBits`), and a word's block is live at the word (`Live.wpts`).
-/

namespace Zig
open FAssn

/-- A bit of a wholly defined byte. -/
theorem hostBit_of_wholeAt {bs : Array Byte} {i j : Nat} {x : BitVec 8} (h : wholeAt bs i = some x) (hj : j < 8) :
    hostBit bs (8 * i + j) = some (x.getLsbD j) := by
  unfold wholeAt at h
  obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.mp h
  unfold hostBit
  rw [show (8 * i + j) / 8 = i by omega, show (8 * i + j) % 8 = j by omega, hc]
  cases c <;> simp only [Byte.whole, reduceCtorEq, Option.some.injEq, Option.ite_none_right_eq_some] at h
  · subst h; simp [Byte.bit, Byte.defBits, -BitVec.reduceAllOnes, hj]
  · obtain ⟨rfl, rfl⟩ := h; simp [Byte.bit, Byte.defBits, -BitVec.reduceAllOnes, hj]

/-- **The bits of an integer's bytes are the integer's.** -/
theorem readBits_of_intOfBytes {N n o w : Nat} {bs : Array Byte} {v : BitVec w} (hw : 8 * N = w) (hs : N ≤ bs.size)
    (h : intOfBytes w bs = pure v) (ho : o + n ≤ w) : readBits bs o n = some (v.extractLsb' o n) := by
  refine readBits_eq_some.mpr fun k hk => ?_
  have hb := (intOfBytes_iff hw hs).mp h ((o + k) / 8) (by omega)
  have h1 := hostBit_of_wholeAt hb (Nat.mod_lt (o + k) (by decide))
  rw [Nat.div_add_mod] at h1
  rw [h1, BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', Nat.div_add_mod]
  simp [hk, Nat.mod_lt]

namespace FTotalTriple

variable {p : Ptr} {tg : Option (Nat × Nat)} {al off n : Nat}

/-- **Plain load of a packed field** of a word: the word's bits at the field's offset. -/
theorem tptsE_loadBits {T : Type} [Packed T n] {v : BitVec 64} (ho : off + n ≤ 64)
    (hval : Packed.valid (α := T) (v.extractLsb' off n) = true) (hal : al ∣ 8) :
    FTotalTriple (tptsE p tg v) (Zig.loadBits T 8 al off p)
      (fun x => ⟪x = Packed.ofBits (v.extractLsb' off n)⟫ ⋆ tptsE p tg v) :=
  of_cases fun _ ⟨A, S, K, bs, ha, hK, hsz, hv, hab⟩ => by
    have hv : intOfBytes 64 bs = pure v := hv
    have t := loadBytes_abytesAt (q := p) (k := 0) (n := 8) (al := al) (A := A) (S := S) (K := K) (bs := bs) (tg := tg)
      (by omega) (by omega) (mod_add_dvd ha hal (Nat.dvd_zero al))
    simp only [Int.natCast_zero, Ptr.add_zero, Nat.zero_add] at t
    refine ⟨_, fun x => ⟪x = Packed.ofBits (v.extractLsb' off n)⟫ ⋆ abytesAt p A S K bs tg, ?_, hab, fun x _ h => ?_⟩
    · unfold Zig.loadBits
      refine bind t fun x => FTotalTriple.lift fun hx => ?_
      rw [hx, show bs.extract 0 8 = bs by rw [← hsz, Array.extract_size],
        readBits_of_intOfBytes (N := 8) rfl (by omega) hv ho]
      simp only [Packed.ofBits?_of_valid hval]
      exact (FTotalTriple.ret _).pre fun _ h => sep_lift.mpr ⟨rfl, h⟩
    · obtain ⟨hx, hab'⟩ := sep_lift.mp h
      exact sep_lift.mpr ⟨hx, A, S, K, bs, ha, hK, hsz, hv, hab'⟩

@[fsym] theorem apts_loadBits {T : Type} [Packed T n] {v : BitVec 64} (ho : off + n ≤ 64)
    (hval : Packed.valid (α := T) (v.extractLsb' off n) = true) (hal : al ∣ 8) :
    FTotalTriple (apts p v) (Zig.loadBits T 8 al off p)
      (fun x => ⟪x = Packed.ofBits (v.extractLsb' off n)⟫ ⋆ apts p v) :=
  tptsE_loadBits ho hval hal

@[fsym] theorem wpts_loadBits {T : Type} [Packed T n] {v : BitVec 64} (ho : off + n ≤ 64)
    (hval : Packed.valid (α := T) (v.extractLsb' off n) = true) (hal : al ∣ 8) :
    FTotalTriple (wpts p v) (Zig.loadBits T 8 al off p)
      (fun x => ⟪x = Packed.ofBits (v.extractLsb' off n)⟫ ⋆ wpts p v) :=
  wptsE_of fun _ => (tptsE_loadBits ho hval hal).post fun _ _ => sep_mono_right fun _ => wptsE_of_tpts

end FTotalTriple

/-- **An owned load of a packed field** is local to its thread: a read of the host integer's bytes. -/
@[fsym_provider] theorem ThreadLocal.loadBits {T : Type} {n N al off : Nat} [Packed T n] {P : FAssn} {p : Ptr}
    (hown : OwnsPtr P p N) : ThreadLocal P (Zig.loadBits T N al off p) := by
  unfold Zig.loadBits
  refine ThreadLocal.loadBytes_bind (ReadsPtr.of_owns hown) fun bs => ?_
  cases readBits bs off n with
  | none => exact ThreadLocal.throw _
  | some b => exact ThreadLocal.liftR _

/-! ## The block of a word -/

/-- **Owned bytes from `lo` on**, whatever holds them: their block is live from `lo` on and reaches their end. -/
theorem Live.of_ownsList {P : FAssn} {b : BlockId} {lo n : Nat} (h : OwnsList (locRange b lo n) P) (hn : 0 < n) :
    Live b lo (lo + n) P := fun m r rF hh hp => by
  have cell : ∀ x, lo ≤ x → x < lo + n → ∃ blk, m.blocks[b]? = some blk ∧ blk.live = true ∧ x < blk.bytes.size ∧
      blk.kind.mappedLo ≤ x := fun x h1 h2 => by
    obtain ⟨fc, hfc, -⟩ := (h r hp).2 (b, x) (mem_locRange.mpr ⟨rfl, h1, h2⟩)
    obtain ⟨blk, hb, hl, hs, hlo, -⟩ := hh.block hfc
    exact ⟨blk, hb, hl, hs, hlo⟩
  obtain ⟨blk, hb, hl, -, hlo⟩ := cell lo (Nat.le_refl _) (by omega)
  obtain ⟨blk', hb', -, hs, -⟩ := cell (lo + n - 1) (by omega) (by omega)
  cases hb.symm.trans hb'
  exact ⟨blk, hb, hl, hlo, by omega⟩

/-- A word: its block is live from the word on and reaches the word's end (`Live.region`). -/
theorem Live.wptsE {α : Type} [Enc α] {p : Ptr} {v : α} {b : BlockId} (hpb : p.block = some b) :
    Live b p.off.toNat (p.off.toNat + 8) (wptsE p v) := fun m r rF hh h =>
  let ⟨_, h⟩ := wptsE_tpts h
  Live.of_ownsList (OwnsList.tptsE hpb) (by decide) m r rF hh h

theorem Live.wpts {p : Ptr} {v : BitVec 64} {b : BlockId} (hpb : p.block = some b) :
    Live b p.off.toNat (p.off.toNat + 8) (wpts p v) :=
  Live.wptsE (α := BitVec 64) hpb

theorem Live.aptsE {α : Type} [Enc α] {p : Ptr} {v : α} {b : BlockId} (hpb : p.block = some b) :
    Live b p.off.toNat (p.off.toNat + 8) (aptsE p v) :=
  fun m r rF hh h => Live.wptsE hpb m r rF hh (aptsE_wptsE h)

theorem Live.apts {p : Ptr} {v : BitVec 64} {b : BlockId} (hpb : p.block = some b) :
    Live b p.off.toNat (p.off.toNat + 8) (apts p v) :=
  Live.aptsE (α := BitVec 64) hpb

attribute [fsym_provider] Live.wpts Live.wptsE Live.apts Live.aptsE

/-- Bytes that an `OwnsList` names are in a block that is no read-only global. -/
theorem Mutable.of_ownsList {P : FAssn} {b : BlockId} {lo n : Nat} (h : OwnsList (locRange b lo n) P) (hn : 0 < n) :
    Mutable b P := fun m r rF hh hp => by
  obtain ⟨fc, hfc, hK⟩ := (h r hp).2 (b, lo) (mem_locRange.mpr ⟨rfl, Nat.le_refl _, by omega⟩)
  obtain ⟨blk, hb, -, -, -, -, hn⟩ := hh.block hfc
  exact ⟨blk, hb, norm_ne_constGlobal hn.symm hK⟩

/-- A word's block is no read-only global. -/
@[fsym_provider] theorem Mutable.wptsE {α : Type} [Enc α] {p : Ptr} {v : α} {b : BlockId}
    (hpb : p.block = some b) : Mutable b (wptsE p v) := fun m r rF hh h =>
  let ⟨_, h⟩ := wptsE_tpts h
  Mutable.of_ownsList (OwnsList.tptsE hpb) (by decide) m r rF hh h

@[fsym_provider] theorem Mutable.wpts {p : Ptr} {v : BitVec 64} {b : BlockId} (hpb : p.block = some b) :
    Mutable b (wpts p v) :=
  Mutable.wptsE (α := BitVec 64) hpb

@[fsym_provider] theorem Mutable.aptsE {α : Type} [Enc α] {p : Ptr} {v : α} {b : BlockId}
    (hpb : p.block = some b) : Mutable b (aptsE p v) :=
  fun m r rF hh h => Mutable.wptsE hpb m r rF hh (aptsE_wptsE h)

@[fsym_provider] theorem Mutable.apts {p : Ptr} {v : BitVec 64} {b : BlockId} (hpb : p.block = some b) :
    Mutable b (apts p v) :=
  Mutable.aptsE (α := BitVec 64) hpb

/-! ## Read-modify-write values -/

@[simp, fsym_arith] theorem RmwOp.apply_add {n : Nat} {s : Bool} (a b : BitVec n) : RmwOp.add.apply s a b = a + b := rfl
@[simp, fsym_arith] theorem RmwOp.apply_sub {n : Nat} {s : Bool} (a b : BitVec n) : RmwOp.sub.apply s a b = a - b := rfl

/-- **A strong `cmpxchg` whose expected value the solver proves equal to the word's** (`FTTriple.cmpxchgHit` asks for
the same term): a word that an RMW has changed, compared with the sum that the code computes for itself. -/
@[fsym] theorem FTTriple.cmpxchgHit_of {p : Ptr} {v exp new : BitVec 64} {succ fail : AtomicOrder} (h : v.toNat = exp.toNat) :
    FTTriple (apts p v) (cmpxchgAt 0 succ fail 8 p exp new) (fun r => ⟪r = none⟫ ⋆ apts p new) := by
  obtain rfl := BitVec.eq_of_toNat_eq h
  exact FTTriple.cmpxchgHit p v new succ fail

@[fsym] theorem FTTriple.cmpxchgHitW_of {p : Ptr} {v exp new : BitVec 64} {succ fail : AtomicOrder} (h : v.toNat = exp.toNat) :
    FTTriple (wpts p v) (cmpxchgAt 0 succ fail 8 p exp new) (fun r => ⟪r = none⟫ ⋆ apts p new) := by
  obtain rfl := BitVec.eq_of_toNat_eq h
  exact FTTriple.cmpxchgHitW p v new succ fail

end Zig
