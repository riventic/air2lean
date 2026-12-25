import ZigLean.Sep.Alloc.TryRegion

/-!
# More reads of an owned region

* `regionReadSlice`: a pure Zig function with a `[]const T` parameter takes the items, so its caller reads
  them at once (`Zig.readSlice`): from a region that holds the encodings of the items `vs`
  (`itemsBytes vs`), for every lawful encoding, zero-sized ones included, the result is `vs`.
  `readSlice_empty`: an empty slice reads nothing, whatever its pointer is.
* `LawfulEnc (Vector T n)`: an array `[n]T` reads back what it wrote (its bytes are `itemsBytes`).
* `regionLoadBelow0`: the first field of a struct whose later field was stored last.
* `ptrLe_int_left`, `ptrLe_int_right`: the order of a pointer into a block and an integer address
  (a pointer without a block, as the constant pointer of an empty allocation): the aliasing check
  of `Allocator.dupe` of an empty slice.

Proof-only: not reachable from `ZigLean.lean`.
-/

namespace Zig

open FAssn

section Items

variable {T : Type} [Enc T]

/-- The bytes of the items `vs`, one after the other. Irreducible: a rule for the bytes of one encoding that is
tried on them fails at once instead of running the encodings. -/
@[irreducible] def itemsBytes (vs : Array T) : Array Byte := vs.flatMap Enc.encode

private theorem flatMap_window {α β : Type} (f : α → List β) (k : Nat) :
    ∀ (l : List α), (∀ x ∈ l, (f x).length = k) → ∀ i (hi : i < l.length),
      ((l.flatMap f).drop (i * k)).take k = f l[i]
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | x :: l, h, 0, _ => by
    simp [← h x (by simp)]
  | x :: l, h, i + 1, hi => by
    have hx := h x (by simp)
    have e : (i + 1) * k = (f x).length + i * k := by rw [hx, Nat.succ_mul, Nat.add_comm]
    rw [List.flatMap_cons, e, List.drop_length_add_append]
    simpa using flatMap_window f k l (fun y hy => h y (by simp [hy])) i (by simpa using hi)

variable [LawfulEnc T]

@[fsym_arith] theorem itemsBytes_size (vs : Array T) :
    (itemsBytes vs).size = vs.size * Enc.size T := by
  rcases vs with ⟨l⟩
  simp only [itemsBytes, List.flatMap_toArray, List.size_toArray]
  induction l with
  | nil => simp
  | cons x l ih =>
    have := LawfulEnc.size_encode x
    simp only [List.flatMap_cons, List.length_append, ih, List.length_cons, Nat.succ_mul,
      Array.length_toList]
    omega

/-- The bytes of item `i`. -/
theorem itemsBytes_extract (vs : Array T) {i : Nat} (hi : i < vs.size) :
    (itemsBytes vs).extract (i * Enc.size T) ((i + 1) * Enc.size T) = Enc.encode vs[i] := by
  rcases vs with ⟨l⟩
  apply Array.toList_inj.mp
  have := flatMap_window (fun v : T => (Enc.encode v).toList) (Enc.size T) l
    (fun x _ => by simpa using LawfulEnc.size_encode x) i (by simpa using hi)
  simp only [itemsBytes, List.flatMap_toArray, Array.toList_extract, List.extract_eq_take_drop,
    Nat.succ_mul, Nat.add_sub_cancel_left]
  simpa using this

private theorem mapM_pure_of {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type} {f : α → m β} {g : α → β} :
    ∀ l : List α, (∀ x ∈ l, f x = pure (g x)) → l.mapM f = pure (l.map g)
  | [], _ => by simp
  | x :: l, h => by
    rw [List.mapM_cons, h x (by simp), mapM_pure_of l fun y hy => h y (by simp [hy])]
    simp

private theorem range_mapM {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type} (vs : Array α) {f : Nat → m α}
    (hf : ∀ i (hi : i < vs.size), f i = pure vs[i]) : (Array.range vs.size).mapM f = pure vs := by
  rw [Array.mapM_eq_mapM_toList]
  rcases hv : vs.size with _ | n
  · have : vs = #[] := Array.eq_empty_of_size_eq_zero hv
    subst this; simp
  · have : Inhabited α := ⟨vs[0]'(by omega)⟩
    rw [← hv, mapM_pure_of (g := fun i => vs[i]!)]
    · simp only [map_pure]
      congr 1
      apply Array.ext (by simp)
      intro i h1 h2
      simp [getElem!_pos vs i h2]
    · intro i hi
      have hi : i < vs.size := by simpa using hi
      rw [hf i hi, getElem!_pos vs i hi]

/-- Decoding the items of `itemsBytes vs` one by one gives `vs`. -/
theorem itemsBytes_decode (vs : Array T) :
    ((Array.range vs.size).mapM fun i =>
      (liftM (Enc.decode ((itemsBytes vs).extract (i * Enc.size T) ((i + 1) * Enc.size T)) : Result T) : MemM T)) =
      pure vs :=
  range_mapM vs fun i hi => by rw [itemsBytes_extract vs hi, LawfulEnc.decode_encode]; rfl

/-- **`[n]T` reads back what it wrote** when `T` does. -/
instance {n : Nat} : LawfulEnc (Vector T n) where
  size_encode v := by
    have h : Enc.encode v = itemsBytes v.toArray := by simp [Enc.encode, itemsBytes, Array.flatMap_def]
    rw [h, itemsBytes_size]; simp [Enc.size]
  decode_encode v := by
    have h : Enc.encode v = itemsBytes v.toArray := by simp [Enc.encode, itemsBytes, Array.flatMap_def]
    have e := range_mapM (m := Result) v.toArray (f := fun i =>
      Enc.decode ((itemsBytes v.toArray).extract (i * Enc.size T) ((i + 1) * Enc.size T)))
      fun i hi => by rw [itemsBytes_extract _ hi, LawfulEnc.decode_encode]
    rw [Vector.size_toArray] at e
    rw [h]
    simp only [Enc.decode] at e ⊢
    rw [e]
    simp

end Items

namespace FTotalTriple

/-- **The items of a slice** (`readSlice`) from the region that holds their encodings. -/
@[fsym] theorem regionReadSlice {T : Type} [Enc T] [LawfulEnc T] {s : Slice} {vs : Array T}
    {A S : Nat} {K : BlockKind} {a al : Nat} (hlen : s.len.toNat = vs.size) (hal : al ∣ a) :
    FTotalTriple (up (regionIn s.ptr A S K a (itemsBytes vs))) (Zig.readSlice T al s)
      (fun r => ⟪r = vs⟫ ⋆ up (regionIn s.ptr A S K a (itemsBytes vs))) := by
  unfold Zig.readSlice
  by_cases h0 : s.len.toNat = 0
  · rw [ite_eq_left h0]
    exact FTotalTriple.pure_read (Array.eq_empty_of_size_eq_zero (by omega)).symm
  rw [ite_eq_right h0]
  simp only [hlen]
  by_cases hz : Enc.size T = 0
  · rw [ite_eq_left hz, pure_bind]
    have e : (#[] : Array Byte) = itemsBytes vs :=
      (Array.eq_empty_of_size_eq_zero (by rw [itemsBytes_size, hz, Nat.mul_zero])).symm
    rw [e]
    exact (itemsBytes_decode vs).symm ▸ FTotalTriple.pure_read rfl
  rw [ite_eq_right hz]
  have hpos : 0 < vs.size * Enc.size T := Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hz)
  have hr : ReadAt s.ptr al (itemsBytes vs) (up (regionIn s.ptr A S K a (itemsBytes vs))) :=
    fun m r rF hh ⟨⟨hA, _, hb⟩, hk, hg⟩ =>
      ReadAt.bytesAt (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hal (Nat.dvd_of_mod_eq_zero hA)))
        (by rw [itemsBytes_size]; exact hpos) m r rF hh ⟨hb, hk, hg⟩
  refine (FTotalTriple.loadBytes_of hr hpos (itemsBytes_size vs)).bind fun x =>
    FTotalTriple.lift fun hx => ?_
  subst hx
  exact (itemsBytes_decode vs).symm ▸ FTotalTriple.pure_read rfl

/-- **An empty slice** has no items to read. -/
@[fsym] theorem readSlice_empty {P : FAssn} {T : Type} [Enc T] {s : Slice} {al : Nat}
    (hlen : s.len.toNat = 0) : FTotalTriple P (Zig.readSlice T al s) (fun r => ⟪r = #[]⟫ ⋆ P) := by
  unfold Zig.readSlice
  rw [ite_eq_left hlen]; exact FTotalTriple.pure_read rfl

/-- **Load of the item at the start of a region** below a later write of other bytes: a struct's
first field after its later field was stored. Not a default rule: it matches the bytes of every region at
every typed load, so a proof that needs it makes it `local fsym` (as `regionStore0`, `Alloc/Region.lean`). -/
theorem regionLoadBelow0 {T : Type} [Enc T] [LawfulEnc T] {p : Ptr} {A S : Nat}
    {K : BlockKind} {a al o : Nat} {bs cs : Array Byte} {v : T} (hpos : 0 < Enc.size T)
    (ho : Enc.size T ≤ o) (hfit : o + cs.size ≤ bs.size) (hal : al ∣ a) :
    FTotalTriple (up (regionIn p A S K a (writeBytes (writeBytes bs 0 (Enc.encode v)) o cs)))
      (Zig.load T al p)
      (fun r => ⟪r = v⟫ ⋆ up (regionIn p A S K a (writeBytes (writeBytes bs 0 (Enc.encode v)) o cs))) := by
  have hw := LawfulEnc.size_encode v
  have h1 : (writeBytes bs 0 (Enc.encode v)).size = bs.size := writeBytes_size _ _ _ (by omega)
  have h2 : (writeBytes (writeBytes bs 0 (Enc.encode v)) o cs).size = bs.size := by
    rw [writeBytes_size _ _ _ (by omega), h1]
  refine region_of fun hA _ => ?_
  have t := load_bytesAt (T := T) (q := p) (k := 0) (A := A) (S := S) (K := K) (al := al) (v := v)
    (bs := writeBytes (writeBytes bs 0 (Enc.encode v)) o cs) hpos (by omega)
    (mod_add_dvd hA hal (Nat.dvd_zero al)) (by
      rw [Zig.extract_writeBytes_other (by omega) (by omega) (by omega) (by omega),
        Zig.extract_writeBytes_written (by omega) rfl (by omega)]
      exact LawfulEnc.decode_encode v)
  simpa only [Int.natCast_zero, Ptr.add_zero] using t

end FTotalTriple

namespace ThreadLocal

private theorem mapM_lift {α β : Type} (f : α → Result β) :
    ∀ l : List α, l.mapM (fun x => (liftM (f x) : MemM β)) = StateT.lift (l.mapM f)
  | [] => rfl
  | x :: l => by
    simp only [List.mapM_cons, mapM_lift f l]
    funext m
    show ((f x >>= fun a => Pure.pure (a, m)) >>= fun a => _) = _
    simp only [bind_assoc, pure_bind]
    show (f x >>= fun a => ((l.mapM f >>= fun as => Pure.pure (as, m)) >>= fun as => Pure.pure (a :: as.1, as.2))) =
      ((f x >>= fun a => l.mapM f >>= fun as => Pure.pure (a :: as)) >>= fun as => Pure.pure (as, m))
    simp only [bind_assoc, pure_bind]

/-- **The read of a whole slice** whose bytes the precondition owns is local. -/
theorem readSlice {P : FAssn} {T : Type} [Enc T] {al : Nat} {s : Slice}
    (hown : OwnsPtr P s.ptr (s.len.toNat * Enc.size T)) : ThreadLocal P (Zig.readSlice T al s) := by
  have hm : ∀ bs : Array Byte, ThreadLocal P ((Array.range s.len.toNat).mapM fun i =>
      (liftM (Enc.decode (bs.extract (i * Enc.size T) ((i + 1) * Enc.size T)) : Result T) : MemM T)) := by
    intro bs
    rw [Array.mapM_eq_mapM_toList, mapM_lift]
    exact liftR_bind fun _ => ThreadLocal.pure _
  unfold Zig.readSlice
  refine ite (fun _ => ThreadLocal.pure _) fun _ => ?_
  by_cases hz : Enc.size T = 0
  · rw [ite_eq_left hz, pure_bind]; exact hm _
  · rw [ite_eq_right hz]; exact loadBytes_bind (ReadsPtr.of_owns hown) hm

end ThreadLocal

attribute [fsym_provider] ThreadLocal.readSlice

/-! ## Pointer order with an integer address

As `FTTotalTriple.ptrLe_of`: the thread rules are the proofs, the sequential ones are read from
them. -/

namespace FTTotalTriple

variable {P : FAssn} {p q : Ptr} {b : BlockId} {A : Nat}

private theorem pure_read {β : Type} {v w : β} (h : v = w) :
    FTTotalTriple P (pure v : MemM β) (fun r => ⟪r = w⟫ ⋆ P) :=
  conseq (ret (Q := fun r => ⟪r = w⟫ ⋆ P) v) (fun _ hp => sep_lift.mpr ⟨h, hp⟩) fun _ _ h => h

/-- `ptrAddr` of an integer address. -/
private theorem ptrAddr_int (hq : q.block = none) (h0 : 0 ≤ q.off) :
    FTTotalTriple P (ptrAddr q) (fun x => ⟪x = q.off⟫ ⋆ P) := by
  unfold Zig.ptrAddr
  rw [hq]; simp only [h0, ↓reduceIte]
  exact pure_read rfl

/-- **Pointer `<=`** of a pointer into a block and an integer address. -/
@[fsym] theorem ptrLe_int_right (hp : p.block = some b) (hq : q.block = none) (h0 : 0 ≤ q.off)
    (h : AddrOf b A P) :
    FTTotalTriple P (Zig.ptrLe p q) (fun r => ⟪r = decide ((A : Int) + p.off ≤ q.off)⟫ ⋆ P) := by
  unfold Zig.ptrLe
  refine bind (ptrAddr_of hp h) fun x => lift fun hx => ?_
  refine bind (ptrAddr_int hq h0) fun y => lift fun hy => ?_
  subst hx hy
  exact pure_read rfl

/-- **Pointer `<=`** of an integer address and a pointer into a block. -/
@[fsym] theorem ptrLe_int_left (hp : p.block = some b) (hq : q.block = none) (h0 : 0 ≤ q.off)
    (h : AddrOf b A P) :
    FTTotalTriple P (Zig.ptrLe q p) (fun r => ⟪r = decide (q.off ≤ (A : Int) + p.off)⟫ ⋆ P) := by
  unfold Zig.ptrLe
  refine bind (ptrAddr_int hq h0) fun y => lift fun hy => ?_
  refine bind (ptrAddr_of hp h) fun x => lift fun hx => ?_
  subst hx hy
  exact pure_read rfl

end FTTotalTriple

namespace FTotalTriple

variable {P : FAssn} {p q : Ptr} {b : BlockId} {A : Nat}

@[fsym] theorem ptrLe_int_right (hp : p.block = some b) (hq : q.block = none) (h0 : 0 ≤ q.off)
    (h : AddrOf b A P) :
    FTotalTriple P (Zig.ptrLe p q) (fun r => ⟪r = decide ((A : Int) + p.off ≤ q.off)⟫ ⋆ P) :=
  (FTTotalTriple.ptrLe_int_right hp hq h0 h).toFTotalTriple

@[fsym] theorem ptrLe_int_left (hp : p.block = some b) (hq : q.block = none) (h0 : 0 ≤ q.off)
    (h : AddrOf b A P) :
    FTotalTriple P (Zig.ptrLe q p) (fun r => ⟪r = decide (q.off ≤ (A : Int) + p.off)⟫ ⋆ P) :=
  (FTTotalTriple.ptrLe_int_left hp hq h0 h).toFTotalTriple

end FTotalTriple

end Zig
