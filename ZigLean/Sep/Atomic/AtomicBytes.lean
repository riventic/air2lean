import ZigLean.Sep.Atomic.AtomicPlain
import ZigLean.Sep.Atomic.AtomicRules
import ZigLean.Sep.Os.FutexOwned
import ZigLean.Sep.Alloc.AllocSpec
import ZigLean.Sep.Fsym.AutoRules

/-!
# Atomic loads and stores at plain owned bytes, of any width

A thread may use an atomic op on bytes that it owns as plain bytes: a word of an object that it
allocated and has not published, say. The rules of `Atomic.lean` and `AtomicRules.lean` are about
the 64-bit words `apts` and `wpts`, which say the word's tag constraint; the rules here are about
owned bytes (`up (bytesAt …)`) and regions (`up (regionIn …)`), for an integer of any width `n`
(`intSize n` bytes), any alignment of the op and any order:

- `FTTriple.atomicStore_own`, `FTTriple.atomicLoad_own` (`FutexOwned.lean`): the op at owned bytes
  of its size. A store leaves the bytes of the stored value.
- `regionAtomicStoreAdd`, `regionAtomicLoadAdd` and the forms at the region's start
  (`regionAtomicStore0`, `regionAtomicLoad0`): the op at byte `k` of a region, which stays one
  region. These are the `@[fsym]` rules, in a thread (`FTTriple`) and sequential (`FTriple`).
- `CTriple.pick_regionStoreAdd` and its companions: the oracle's pick of such an op is the choice
  `0` (one option, the newest message: `storeCount_le`, `loadCount_le`).

An op at a part of a region is the op at the part's bytes, framed by the rest of the region
(`region_open`, `region_close`).
-/

namespace Zig

open FAssn

section Own

variable {n al : Nat} {p : Ptr} {A S : Nat} {K : BlockKind} {bs : Array Byte}

/-- Plain owned bytes are owned bytes without a tag constraint (`Holds.untag`). -/
theorem EUpd.untag_bytes : EUpd (up (bytesAt p A S K bs)) (abytesAt p A S K bs none) :=
  fun _ r _ hh hp _ => ⟨r.untag, hh.untag, abytesAt_untag hp⟩

/-- `EUpd.relabel` for plain owned bytes. -/
theorem EUpd.relabel_bytes {S' : Nat} {K' : BlockKind} (hK : K'.norm = K.norm)
    (hc : K ≠ .constGlobal) :
    EUpd (up (bytesAt p A S K bs)) (up (bytesAt p A S' K' bs)) :=
  fun m r rF hh hp hs =>
    let ⟨r', hh', hp'⟩ := EUpd.relabel (a := 1) hK m r rF hh
      ⟨⟨Nat.mod_one _, hc, hp.1⟩, hp.2⟩ hs
    ⟨r', hh', ⟨hp'.1.2.2, hp'.2⟩⟩

/-- **An atomic store at plain owned bytes** (choice 0: the write goes at the end), of any width
and order: it does not throw, and the bytes are the value's. -/
theorem FTTriple.atomicStore_own [LawfulEnc (BitVec n)] (w : BitVec n) (ord : AtomicOrder)
    (hn : bs.size = intSize n) (h0 : 0 < intSize n) (hal : (A + p.off.toNat) % al = 0)
    (hK : K ≠ .constGlobal) :
    FTTriple (up (bytesAt p A S K bs)) (Zig.atomicStoreAt 0 ord al p w)
      (fun _ => up (bytesAt p A S K (Enc.encode w))) := by
  -- the labels of the bytes are the block's in the memory that the op runs on
  let L (cs : Array Byte) (tg : Option (Nat × Nat)) : FAssn := fun r =>
    ∃ S' K', K'.norm = K.norm ∧ abytesAt p A S' K' cs tg r
  have ht : FTTriple (L bs none) (Zig.atomicStoreAt 0 ord al p w)
      (fun _ => L (Enc.encode w) (some (p.off.toNat, intSize n))) := by
    refine FTTriple.of_step (fun m r rF hh hp => ?_) fun m r rF hh hxr _ hp hc ho hw hl => ?_
    · obtain ⟨S₁, K₁, hK₁, hab⟩ := hp
      obtain ⟨S₂, K₂, hK₂, hab'⟩ := abytesAt_fix hh hab (by omega)
      exact ⟨S₂, K₂, hK₂.trans hK₁, hab'⟩
    · obtain ⟨S₁, K₁, hK₁, hab⟩ := hp
      obtain ⟨hne, hok⟩ := atomicStore_own_run w ord hn h0 hal (norm_ne_constGlobal hK₁ hK) hh hxr
        hab hc ho hw hl
      exact ⟨hne, fun u m' e => let ⟨r', hh', hab', h⟩ := hok u m' e
        ⟨r', hh', ⟨S₁, K₁, hK₁, hab'⟩, h⟩⟩
  refine FTTriple.eupd_post (FTTriple.eupd EUpd.untag_bytes (ht.pre fun _ h => ⟨S, K, rfl, h⟩))
    fun _ m r rF hh hp hs => ?_
  obtain ⟨S₁, K₁, hK₁, hab⟩ := hp
  exact EUpd.relabel_bytes hK₁.symm (norm_ne_constGlobal hK₁ hK) m r rF hh (up_of_abytesAt hab) hs

/-- `FTTriple.atomicLoad_own` as a step on the bytes alone. -/
theorem FTTriple.atomicLoad_bytes {v : BitVec n} (ord : AtomicOrder) (hn : bs.size = intSize n)
    (h0 : 0 < intSize n) (hal : (A + p.off.toNat) % al = 0) (hK : K ≠ .constGlobal)
    (hv : intOfBytes n bs = pure v) :
    FTTriple (up (bytesAt p A S K bs)) (Zig.atomicLoadAt (n := n) 0 ord al p)
      (fun w => ⟪w = v⟫ ⋆ up (bytesAt p A S K bs)) :=
  fun m r rF hh hp hc ho =>
    ((FTTriple.atomicLoad_own ord hn.symm (by omega) hal hK hv hp).post fun _ _ h =>
      sep_mono_right (fun _ e => e ▸ up_untag hp) h) m r rF hh rfl hc ho

/-- The oracle's pick of an atomic op at plain owned bytes that has one option (`storeCount_le`,
`loadCount_le`, `rmwCount_le`, `casCount_le`): the choice `0`. -/
theorem CTriple.pick_bytes {Tgt : Type} {count : Mem → Nat} (hn : bs.size = intSize n)
    (h0 : 0 < intSize n)
    (hle : ∀ m r rF, Holds m r rF → OwnedWord n p r → m.FConc → m.OwnsRes m.current r →
      m.MsgCov → count m ≤ 1) :
    CTriple (up (bytesAt p A S K bs)) (ConcM.sync (.pick count) : ConcM Tgt Nat)
      (fun c : Nat => ⟪c = 0⟫ ⋆ up (bytesAt p A S K bs)) :=
  CTriple.eupd EUpd.untag_bytes
    ((CTriple.pick_one fun m r rF hh hp hc ho hmc =>
      hle m r rF hh ⟨h0, A, S, K, bs, none, hn, hp⟩ hc ho hmc).post fun _ _ h =>
        sep_mono_right (fun _ => up_of_abytesAt) h)

end Own

/-! ## At a part of a region -/

section Part

variable {p : Ptr} {A S : Nat} {K : BlockKind} {a : Nat} {bs : Array Byte} {k len : Nat}

theorem size_extract_part (hk : k + len ≤ bs.size) : (bs.extract k (k + len)).size = len := by
  simp only [Array.size_extract]; omega

/-- The region without its bytes `k .. k + len`. -/
def regionRest (p : Ptr) (A S : Nat) (K : BlockKind) (a : Nat) (bs : Array Byte) (k len : Nat) :
    FAssn :=
  up (regionIn p A S K a (bs.extract 0 k)) ⋆
    up (regionIn (p.add (k + len : Nat)) A S K 1 (bs.extract (k + len) bs.size))

private theorem sep_left_comm {P Q R : FAssn} {r : Res} (h : (P ⋆ Q ⋆ R) r) : (Q ⋆ P ⋆ R) r :=
  sep_assoc (sep_mono_left (fun _ => sep_comm) (sep_assoc' h))

/-- A region is its bytes `k .. k + len` and the rest. -/
theorem region_open (hk : k + len ≤ bs.size) {r : Res} (h : up (regionIn p A S K a bs) r) :
    (up (bytesAt (p.add k) A S K (bs.extract k (k + len))) ⋆ regionRest p A S K a bs k len) r := by
  have h1 := up_regionIn_split (k := k) (a' := 1) (by omega) (Nat.mod_one _) h
  have h2 := sep_mono_right (fun _ => up_regionIn_split (k := len) (a' := 1)
    (by simp only [Array.size_extract]; omega) (Nat.mod_one _)) h1
  have e1 : (bs.extract k bs.size).extract 0 len = bs.extract k (k + len) := by
    rw [Array.extract_extract]; congr 1; omega
  have e2 : (bs.extract k bs.size).extract len (bs.extract k bs.size).size =
      bs.extract (k + len) bs.size := by
    rw [Array.extract_extract, Array.size_extract]; congr 1; omega
  rw [e1, e2, Ptr.add_add, ← Int.natCast_add] at h2
  exact sep_mono_left (fun _ => up_imp fun _ h => h.2.2) (sep_left_comm h2)

/-- The rest and new bytes `cs` for the part are the region with `cs` written there. -/
theorem region_close {cs : Array Byte} (hk : k + len ≤ bs.size) (hc : cs.size = len) {r : Res}
    (h : (up (bytesAt (p.add k) A S K cs) ⋆ regionRest p A S K a bs k len) r) :
    up (regionIn p A S K a (writeBytes bs k cs)) r := by
  have hs : (bs.extract 0 k).size = k := by simp only [Array.size_extract]; omega
  obtain ⟨r₁, r₂, hd, rfl, h1, r₃, r₄, hd', rfl, h3, h4⟩ := h
  have hK : K ≠ .constGlobal := h3.1.2.1
  have h' : (up (regionIn p A S K a (bs.extract 0 k)) ⋆ up (regionIn (p.add k) A S K 1 cs) ⋆
      up (regionIn (p.add (k + len : Nat)) A S K 1 (bs.extract (k + len) bs.size))) _ :=
    sep_left_comm ⟨r₁, _, hd, rfl, ⟨⟨Nat.mod_one _, hK, h1.1⟩, h1.2⟩, r₃, r₄, hd', rfl, h3, h4⟩
  have h2 := up_regionIn_join (by rw [hs]) (sep_mono_right (fun _ => up_regionIn_join
    (by rw [hc, Ptr.add_add, Int.natCast_add])) h')
  rwa [← Array.append_assoc, ← hc, ← writeBytes_eq] at h2

/-- Writing the bytes that are there changes nothing. -/
theorem writeBytes_extract_self (hk : k + len ≤ bs.size) :
    writeBytes bs k (bs.extract k (k + len)) = bs := by
  rw [writeBytes_eq, size_extract_part hk, Array.extract_append_extract]
  rw [Nat.min_eq_left (Nat.zero_le _), Nat.max_eq_right (Nat.le_add_right k len)]
  rw [Array.extract_append_extract, Nat.min_eq_left (Nat.zero_le _), Nat.max_eq_right hk]
  exact Array.extract_size

/-- `region_close` with the part's bytes as they were. -/
theorem region_close_self (hk : k + len ≤ bs.size) {r : Res}
    (h : (up (bytesAt (p.add k) A S K (bs.extract k (k + len))) ⋆
      regionRest p A S K a bs k len) r) : up (regionIn p A S K a bs) r := by
  have := region_close hk (size_extract_part hk) h
  rwa [writeBytes_extract_self hk] at this

/-- The address of byte `k` of a region, for an op of an alignment that divides the region's. -/
theorem region_part_aligned {al : Nat} {r : Res} (h : up (regionIn p A S K a bs) r) (hal : al ∣ a)
    (halo : al ∣ k) : (A + (p.add k).off.toNat) % al = 0 := by
  rw [Region.add_off_toNat p k (Region.bytesAt_pos_off h.1.2.2), ← Nat.add_assoc]
  exact mod_add_dvd h.1.1 hal halo

end Part

/-! ## The rules at a region -/

section Region

variable {n al : Nat} {p : Ptr} {A S : Nat} {K : BlockKind} {a : Nat} {bs : Array Byte} {k : Int}

/-- A pointer formed at a non-negative byte `k`. -/
theorem Ptr.add_toNat (hk : 0 ≤ k) : p.add k = p.add (k.toNat : Int) := by
  rw [Int.toNat_of_nonneg hk]

/-- **An atomic store at byte `k` of a region** in a thread (choice 0). -/
theorem FTTriple.regionAtomicStoreAdd [LawfulEnc (BitVec n)] (w : BitVec n) (ord : AtomicOrder)
    (h0 : 0 < Enc.size (BitVec n)) (hk : 0 ≤ k) (hfit : k.toNat + Enc.size (BitVec n) ≤ bs.size) (hal : al ∣ a)
    (halo : al ∣ k.toNat) :
    FTTriple (up (regionIn p A S K a bs)) (Zig.atomicStoreAt 0 ord al (p.add k) w)
      (fun _ => up (regionIn p A S K a (writeBytes bs k.toNat (Enc.encode w)))) := by
  intro m r rF hh hp
  rw [Ptr.add_toNat hk]
  exact ((FTTriple.atomicStore_own w ord (size_extract_part hfit) h0
    (region_part_aligned hp hal halo) hp.1.2.1).frame.conseq (fun _ => region_open hfit)
    fun _ _ => region_close hfit (LawfulEnc.size_encode w)) m r rF hh hp

/-- **An atomic load at byte `k` of a region** in a thread (choice 0): the value `v` of its
bytes. -/
theorem FTTriple.regionAtomicLoadAdd {v : BitVec n} (ord : AtomicOrder) (h0 : 0 < Enc.size (BitVec n))
    (hk : 0 ≤ k) (hfit : k.toNat + Enc.size (BitVec n) ≤ bs.size) (hal : al ∣ a) (halo : al ∣ k.toNat)
    (hv : (Enc.decode (bs.extract k.toNat (k.toNat + Enc.size (BitVec n))) : Result (BitVec n)) = pure v) :
    FTTriple (up (regionIn p A S K a bs)) (Zig.atomicLoadAt (n := n) 0 ord al (p.add k))
      (fun w => ⟪w = v⟫ ⋆ up (regionIn p A S K a bs)) := by
  intro m r rF hh hp
  rw [Ptr.add_toNat hk]
  exact ((FTTriple.atomicLoad_bytes ord (size_extract_part hfit) h0
    (region_part_aligned hp hal halo) hp.1.2.1 hv).frame.conseq (fun _ => region_open hfit)
    fun _ _ h => sep_mono_right (fun _ => region_close_self hfit) (sep_assoc h)) m r rF hh hp

/-- The pick of an atomic op with one option at byte `k` of a region. -/
theorem CTriple.pick_region {Tgt : Type} {count : Mem → Nat} (h0 : 0 < Enc.size (BitVec n)) (hk : 0 ≤ k)
    (hfit : k.toNat + Enc.size (BitVec n) ≤ bs.size)
    (hle : ∀ m r rF, Holds m r rF → OwnedWord n (p.add k) r → m.FConc → m.OwnsRes m.current r →
      m.MsgCov → count m ≤ 1) :
    CTriple (up (regionIn p A S K a bs)) (ConcM.sync (.pick count) : ConcM Tgt Nat)
      (fun c : Nat => ⟪c = 0⟫ ⋆ up (regionIn p A S K a bs)) := by
  rw [Ptr.add_toNat hk] at hle
  exact ((CTriple.pick_bytes (size_extract_part hfit) h0 hle).frame.pre
    fun _ => region_open hfit).post fun _ _ h =>
      sep_mono_right (fun _ => region_close_self hfit) (sep_assoc h)

theorem CTriple.pick_regionStoreAdd {Tgt : Type} (ord : AtomicOrder) (h0 : 0 < Enc.size (BitVec n))
    (hk : 0 ≤ k) (hfit : k.toNat + Enc.size (BitVec n) ≤ bs.size) :
    CTriple (up (regionIn p A S K a bs))
      (ConcM.sync (.pick (storeCount n ord al (p.add k))) : ConcM Tgt Nat)
      (fun c : Nat => ⟪c = 0⟫ ⋆ up (regionIn p A S K a bs)) :=
  pick_region h0 hk hfit fun _ _ _ hh hw hc ho hmc => storeCount_le hh hc ho hmc hw ord

theorem CTriple.pick_regionLoadAdd {Tgt : Type} (ord : AtomicOrder) (h0 : 0 < Enc.size (BitVec n))
    (hk : 0 ≤ k) (hfit : k.toNat + Enc.size (BitVec n) ≤ bs.size) :
    CTriple (up (regionIn p A S K a bs))
      (ConcM.sync (.pick (loadCount n ord al (p.add k))) : ConcM Tgt Nat)
      (fun c : Nat => ⟪c = 0⟫ ⋆ up (regionIn p A S K a bs)) :=
  pick_region h0 hk hfit fun _ _ _ hh hw hc ho hmc => loadCount_le hh hc ho hmc hw ord

/-! ### At the region's start -/

theorem FTTriple.regionAtomicStore0 [LawfulEnc (BitVec n)] (w : BitVec n) (ord : AtomicOrder)
    (h0 : 0 < Enc.size (BitVec n)) (hfit : Enc.size (BitVec n) ≤ bs.size) (hal : al ∣ a) :
    FTTriple (up (regionIn p A S K a bs)) (Zig.atomicStoreAt 0 ord al p w)
      (fun _ => up (regionIn p A S K a (writeBytes bs 0 (Enc.encode w)))) := by
  simpa only [Ptr.add_zero, Int.toNat_zero] using regionAtomicStoreAdd (p := p) (A := A) (S := S)
    (K := K) (k := 0) w ord h0 (Int.le_refl 0) (by simpa using hfit) hal (Nat.dvd_zero al)

theorem FTTriple.regionAtomicLoad0 {v : BitVec n} (ord : AtomicOrder) (h0 : 0 < Enc.size (BitVec n))
    (hfit : Enc.size (BitVec n) ≤ bs.size) (hal : al ∣ a)
    (hv : (Enc.decode (bs.extract 0 (Enc.size (BitVec n))) : Result (BitVec n)) = pure v) :
    FTTriple (up (regionIn p A S K a bs)) (Zig.atomicLoadAt (n := n) 0 ord al p)
      (fun w => ⟪w = v⟫ ⋆ up (regionIn p A S K a bs)) := by
  simpa only [Ptr.add_zero] using regionAtomicLoadAdd (p := p) (A := A) (S := S) (K := K) (k := 0)
    ord h0 (Int.le_refl 0) (by simpa using hfit) hal (Nat.dvd_zero al) (by simpa using hv)

theorem CTriple.pick_regionStore0 {Tgt : Type} (ord : AtomicOrder) (h0 : 0 < Enc.size (BitVec n))
    (hfit : Enc.size (BitVec n) ≤ bs.size) :
    CTriple (up (regionIn p A S K a bs))
      (ConcM.sync (.pick (storeCount n ord al p)) : ConcM Tgt Nat)
      (fun c : Nat => ⟪c = 0⟫ ⋆ up (regionIn p A S K a bs)) := by
  have t := pick_regionStoreAdd (p := p) (A := A) (S := S) (K := K) (a := a) (bs := bs) (al := al)
    (k := 0) (Tgt := Tgt) ord h0 (Int.le_refl 0) (by simpa using hfit)
  rwa [Ptr.add_zero] at t

theorem CTriple.pick_regionLoad0 {Tgt : Type} (ord : AtomicOrder) (h0 : 0 < Enc.size (BitVec n))
    (hfit : Enc.size (BitVec n) ≤ bs.size) :
    CTriple (up (regionIn p A S K a bs))
      (ConcM.sync (.pick (loadCount n ord al p)) : ConcM Tgt Nat)
      (fun c : Nat => ⟪c = 0⟫ ⋆ up (regionIn p A S K a bs)) := by
  have t := pick_regionLoadAdd (p := p) (A := A) (S := S) (K := K) (a := a) (bs := bs) (al := al)
    (k := 0) (Tgt := Tgt) ord h0 (Int.le_refl 0) (by simpa using hfit)
  rwa [Ptr.add_zero] at t

/-! ### Sequentially -/

theorem FTriple.regionAtomicStoreAdd [LawfulEnc (BitVec n)] (w : BitVec n) (ord : AtomicOrder)
    (h0 : 0 < Enc.size (BitVec n)) (hk : 0 ≤ k) (hfit : k.toNat + Enc.size (BitVec n) ≤ bs.size) (hal : al ∣ a)
    (halo : al ∣ k.toNat) :
    FTriple (up (regionIn p A S K a bs)) (Zig.atomicStoreAt 0 ord al (p.add k) w)
      (fun _ => up (regionIn p A S K a (writeBytes bs k.toNat (Enc.encode w)))) :=
  (FTTriple.regionAtomicStoreAdd w ord h0 hk hfit hal halo).toFTriple

theorem FTriple.regionAtomicLoadAdd {v : BitVec n} (ord : AtomicOrder) (h0 : 0 < Enc.size (BitVec n))
    (hk : 0 ≤ k) (hfit : k.toNat + Enc.size (BitVec n) ≤ bs.size) (hal : al ∣ a) (halo : al ∣ k.toNat)
    (hv : (Enc.decode (bs.extract k.toNat (k.toNat + Enc.size (BitVec n))) : Result (BitVec n)) = pure v) :
    FTriple (up (regionIn p A S K a bs)) (Zig.atomicLoadAt (n := n) 0 ord al (p.add k))
      (fun w => ⟪w = v⟫ ⋆ up (regionIn p A S K a bs)) :=
  (FTTriple.regionAtomicLoadAdd ord h0 hk hfit hal halo hv).toFTriple

theorem FTriple.regionAtomicStore0 [LawfulEnc (BitVec n)] (w : BitVec n) (ord : AtomicOrder)
    (h0 : 0 < Enc.size (BitVec n)) (hfit : Enc.size (BitVec n) ≤ bs.size) (hal : al ∣ a) :
    FTriple (up (regionIn p A S K a bs)) (Zig.atomicStoreAt 0 ord al p w)
      (fun _ => up (regionIn p A S K a (writeBytes bs 0 (Enc.encode w)))) :=
  (FTTriple.regionAtomicStore0 w ord h0 hfit hal).toFTriple

theorem FTriple.regionAtomicLoad0 {v : BitVec n} (ord : AtomicOrder) (h0 : 0 < Enc.size (BitVec n))
    (hfit : Enc.size (BitVec n) ≤ bs.size) (hal : al ∣ a)
    (hv : (Enc.decode (bs.extract 0 (Enc.size (BitVec n))) : Result (BitVec n)) = pure v) :
    FTriple (up (regionIn p A S K a bs)) (Zig.atomicLoadAt (n := n) 0 ord al p)
      (fun w => ⟪w = v⟫ ⋆ up (regionIn p A S K a bs)) :=
  (FTTriple.regionAtomicLoad0 ord h0 hfit hal hv).toFTriple

end Region

attribute [fsym] FTTriple.regionAtomicStoreAdd FTTriple.regionAtomicLoadAdd
  FTTriple.regionAtomicStore0 FTTriple.regionAtomicLoad0 FTriple.regionAtomicStoreAdd
  FTriple.regionAtomicLoadAdd FTriple.regionAtomicStore0 FTriple.regionAtomicLoad0
  CTriple.pick_regionStoreAdd CTriple.pick_regionLoadAdd CTriple.pick_regionStore0
  CTriple.pick_regionLoad0

end Zig
