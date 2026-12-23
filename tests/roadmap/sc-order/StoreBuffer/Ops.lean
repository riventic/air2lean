import StoreBuffer.Protocol
import ZigLean.Sep.Mem.BytesCut

/-!
# The steps of `storeBuffer`

The client's steps as rules of its protocol (`StoreBuffer/Protocol.lean`), each an instance of a rule
of `ScWords`: the four `seq_cst` ops, the store of a thread's result, the start, the spawn, the
child's end and the join. After its join `main` owns the whole `Shared`.
-/

namespace Zig
namespace StoreBufferClient

open Conc Conc.Proto Zig Zig.FAssn

variable {Tgt σ : Type} {wOf : Tgt → Option Ptr} {s : σ} {G : ThreadId → Gh} {m m' : Mem} {r : Res}
  {n : Nat} {v : BitVec 32}

/-- The `Shared` as a struct on the stack. -/
def lo : StructLo where
  size := 16
  align := 4
  io := 0
  W _ := False
  dec _ := instDecidableFalse
  w_in _ h := h.elim

theorem blk_of (hi : (proto wOf).inv G m) : lo.BlkOk m :=
  isP.blk (fun _ hr => Res.Pins.of_bauth (R := emp) (sep_emp.mpr hr)) hi

/-- A field pointer of the `Shared` is formed (`ptrProject`, MM-3). -/
theorem projI (hi : (proto wOf).inv G m) {k : Nat} (hk : k ≤ 16) :
    (ptrProject sPtr (·.add k)).run m = pure (sPtr.add k, m) :=
  StructLo.proj (S := lo) (blk_of hi) hk

/-! ## The `seq_cst` ops -/

/-- `main`'s store of 1 to `y`. -/
theorem wp_storeY (hi : (proto wOf).inv (upd G 0 (r, .go)) m)
    {Q : Unit × σ → (ThreadId → Gh) → Mem → Nat → Prop}
    (h : ∀ k G₁ m', n = k + 1 → m'.current = 0 → (proto wOf).inv (upd G₁ 0 (r, .stored)) m' →
      Q ((), s) G₁ m' k) :
    (proto wOf).WP 0 ((atomicStoreC .seqCst 4 (sPtr.add 4) (1 : BitVec 32) : CM Tgt σ Unit).run s)
      Q G m n :=
  isP.store_wp true rfl rfl .stored (by rintro (h | ⟨_, h⟩) <;> cases h) hi
    (fun _ _ _ => R_store0) h

/-- `main`'s load of `x`. -/
theorem wp_loadX (hi : (proto wOf).inv (upd G 0 (r, .stored)) m)
    {Q : BitVec 32 × σ → (ThreadId → Gh) → Mem → Nat → Prop}
    (h : ∀ k G₁ m' v, n = k + 1 → m'.current = 0 → (proto wOf).inv (upd G₁ 0 (r, .got v)) m' →
      Q (v, s) G₁ m' k) :
    (proto wOf).WP 0 ((atomicLoadC .seqCst 4 sPtr : CM Tgt σ (BitVec 32)).run s) Q G m n :=
  isP.load_wp false rfl rfl .got (by rintro (h | ⟨_, h⟩) <;> cases h) hi (fun _ _ _ => R_load0) h

/-- The child's store of 1 to `x`. -/
theorem wp_storeX (hi : (proto wOf).inv (upd G 1 (r, .go)) m)
    {Q : Unit × σ → (ThreadId → Gh) → Mem → Nat → Prop}
    (h : ∀ k G₁ m', n = k + 1 → m'.current = 1 → (proto wOf).inv (upd G₁ 1 (r, .stored)) m' →
      Q ((), s) G₁ m' k) :
    (proto wOf).WP 1 ((atomicStoreC .seqCst 4 sPtr (1 : BitVec 32) : CM Tgt σ Unit).run s) Q G m n :=
  isP.store_wp false rfl rfl .stored (by rintro (h | ⟨_, h⟩) <;> cases h) hi
    (fun _ _ _ => R_store1) h

/-- The child's load of `y`. -/
theorem wp_loadY (hi : (proto wOf).inv (upd G 1 (r, .stored)) m)
    {Q : BitVec 32 × σ → (ThreadId → Gh) → Mem → Nat → Prop}
    (h : ∀ k G₁ m' v, n = k + 1 → m'.current = 1 → (proto wOf).inv (upd G₁ 1 (r, .got v)) m' →
      Q (v, s) G₁ m' k) :
    (proto wOf).WP 1 ((atomicLoadC .seqCst 4 (sPtr.add 4) : CM Tgt σ (BitVec 32)).run s) Q G m n :=
  isP.load_wp true rfl rfl .got (by rintro (h | ⟨_, h⟩) <;> cases h) hi (fun _ _ _ => R_load1) h

/-! ## A thread's result -/

theorem slot_intro {Al o : Nat} (hAl : Al % 4 = 0)
    (h : (up (bytesAt (sPtr.add o) Al 16 .stack (Enc.encode v)) ⋆ plain) r) : Slot o v r :=
  ⟨Al, _, hAl, LawfulEnc.size_encode _, LawfulEnc.decode_encode _, h⟩

/-- MOVE -/
theorem loadBytesAt {T : Type} [Enc T] {v : T} {p : Ptr} {A S al : Nat} {K : BlockKind}
    {bs : Array Byte} {k : Int} (h0 : 0 ≤ k) (hn : 0 < Enc.size T)
    (hk : k.toNat + Enc.size T ≤ bs.size)
    (hv : Enc.decode (bs.extract k.toNat (k.toNat + Enc.size T)) = pure v)
    (ha : (A + p.off.toNat + k.toNat) % al = 0) :
    FTotalTriple (up (bytesAt p A S K bs)) (Zig.load T al (p.add k))
      (fun x => ⟪x = v⟫ ⋆ up (bytesAt p A S K bs)) := by
  have t := FTotalTriple.load_bytesAt (q := p) (k := k.toNat) (al := al) (bs := bs) (A := A)
    (S := S) (K := K) hn hk ha hv
  rwa [Int.toNat_of_nonneg h0] at t

/-- **A block that the running thread owns whole may be freed**: every access to its bytes happened
before (`FOwned.owns`), whatever the other threads do. -/
theorem _root_.Zig.Mem.Freeable.of_fowned {own : ThreadId → Res} {r rO : Res} {m : Mem}
    {t : ThreadId} {A S : Nat} {K : BlockKind} {bs : Array Byte} {b : BlockId} {R : FAssn}
    (ho : FOwned (upd own t r) rO m)
    (hp : (up (bytesAt ⟨some b, 0⟩ A S K bs) ⋆ (bext b S K ⋆ R)) r)
    (hc : m.current = t) (ht : t < m.threads.size)
    (hS : bs.size = S) (hK : K ≠ .constGlobal) : m.Freeable b := by
  subst hc
  obtain ⟨rR, -, -, hh⟩ := ho.part ht
  have hown := (ho.owns _ ht).cells
  rw [upd_self] at hh hown
  obtain ⟨blk, hb, hl, hsz, hk, -⟩ := hh.bauth (b := b) (S := S) (K := K)
    (R := up (bytesAt ⟨some b, 0⟩ A S K bs) ⋆ R) (by
      rw [show ∀ x y z : FAssn, (y ⋆ (x ⋆ z)) = (x ⋆ (y ⋆ z)) by intros; ac_rfl]; exact hp)
  refine .intro hb hl (hk ▸ hK) (freeRaces_of_clock fun e he heb hlen hoff =>
    hown e he (.inl ⟨e.off, Nat.le_refl _, by omega, ?_⟩))
  obtain ⟨r₁, r₂, hd, rfl, h₁, -⟩ := hp
  obtain ⟨fc, hfc, -⟩ := up_bytesAt_cell h₁ rfl (j := e.off) (by omega)
  have hfc : r₁.heap (b, e.off) = some fc := by simpa using hfc
  rw [heb]
  simp [FHeap.erase, FHeap.union_apply, hfc]

/-- A store of a word over the four bytes at `p`. -/
theorem store_word {p : Ptr} {Al : Nat} {bs : Array Byte} {w : BitVec 32}
    (hal : (Al + p.off.toNat) % 4 = 0) (hs : bs.size = 4) :
    FTTriple (up (bytesAt p Al 16 .stack bs) ⋆ plain) (store 4 p w)
      (fun _ => up (bytesAt p Al 16 .stack (writeBytes bs 0 (Enc.encode w))) ⋆ plain) := by
  have h : FTTriple (up (bytesAt p Al 16 .stack bs) ⋆ plain) (store 4 (p.add 0) w)
      (fun _ => up (bytesAt p Al 16 .stack (writeBytes bs 0 (Enc.encode w))) ⋆ plain) := by fsym
  rwa [Ptr.add_zero] at h

/-- **A thread's store of its result.** -/
theorem wp_result {t : ThreadId} {p : Ptr} {o : Nat} {w : BitVec 32} (hp : p = sPtr.add o)
    (ho : o % 4 = 0) (hi : (proto wOf).inv (upd G t (r, .got w)) m) (hc : m.current = t)
    (hr : Slot o 0 r)
    {Q : Unit → (ThreadId → Gh) → Mem → Nat → Prop}
    (h : ∀ m' r', m'.current = t → Slot o w r' → (proto wOf).inv (upd G t (r', .got w)) m' →
      Q () G m' n) :
    (proto wOf).WP t (ConcM.liftMem (store (α := BitVec 32) 4 p w) : ConcM Tgt Unit) Q G m n := by
  subst hp
  obtain ⟨Al, _, hAl, hs, -, hp⟩ := hr
  exact isP.step_wp (by rintro (h | ⟨_, h⟩) <;> cases h) hi hc
    (store_word (by rw [StructLo.off_add]; omega) hs) hp (fun _ _ => store_allOnSc)
    fun _ m' r' _ hq hc' _ hi' => h m' r' hc' (slot_intro hAl (by
      rwa [writeBytes_all (by rw [hs]; exact LawfulEnc.size_encode _)] at hq)) hi'

/-! ## The start and the spawn -/

/-- No thread at the start. -/
def G0 : ThreadId → Gh := fun _ => (rnil, .none)

/-- `main`'s part before its spawn: both results. -/
structure Pre (r : Res) : Prop where
  bytes : ∃ Al, Al % 4 = 0 ∧
    ((up (bytesAt (sPtr.add 8) Al 16 .stack (Enc.encode (0 : BitVec 32))) ⋆
      up (bytesAt (sPtr.add 12) Al 16 .stack (Enc.encode (0 : BitVec 32)))) ⋆ plain) r

/-- `main` keeps `r2`; the child gets `r1`. -/
theorem pre_split : EUpd Pre (Slot 12 0 ⋆ Slot 8 0) :=
  (EUpd.plain_split fun r ⟨_, _, h⟩ => Res.plain_of_sep h).trans <|
    .of_imp fun r h => by
      obtain ⟨_, _, hd, rfl, ⟨Al, hAl, h⟩, hp⟩ := h
      have h' : (((up (bytesAt (sPtr.add 8) Al 16 .stack (Enc.encode (0 : BitVec 32))) ⋆
        up (bytesAt (sPtr.add 12) Al 16 .stack (Enc.encode (0 : BitVec 32)))) ⋆ plain) ⋆ plain) _ :=
        ⟨_, _, hd, rfl, h, hp⟩
      have reg : ∀ a b p : FAssn, (((a ⋆ b) ⋆ p) ⋆ p) = ((b ⋆ p) ⋆ (a ⋆ p)) := by intros; ac_rfl
      rw [reg] at h'
      exact sep_mono_right (fun _ => slot_intro hAl) (sep_mono_left (fun _ => slot_intro hAl) h')

/-- The child has a start value: what `main` splits off at the fork. -/
theorem p_init {tgt : Tgt} {rM : Res} (hp : Pre rM) (hw : wOf tgt = some sPtr) :
    ∃ g, (proto wOf).init tgt g := by
  obtain ⟨Al, hAl, h⟩ := hp
  rw [show ∀ a b p : FAssn, ((a ⋆ b) ⋆ p) = ((a ⋆ p) ⋆ b) by intros; ac_rfl] at h
  obtain ⟨r, _, -, -, h, -⟩ := h
  exact ⟨(r, .go), hw, slot_intro hAl h, rfl⟩

/-- **Before the spawn**: `main` owns the `Shared` after its stores (`bs`: all 0), its extent and the
plain mode; the invariant holds with `main` at `pre`. -/
theorem inv_start {r : Res} {Al : Nat} {bs : Array Byte}
    (ho : FOwned (upd (fun _ => rnil) 0 r) rnil m)
    (hF : ((up (bytesAt sPtr Al 16 .stack bs) ⋆ bext 0 16 .stack) ⋆ plain) r)
    (hs : bs.size = 16) (hX : bs.extract 0 4 = Enc.encode (0 : BitVec 32))
    (hY : bs.extract 4 8 = Enc.encode (0 : BitVec 32))
    (h1 : bs.extract 8 12 = Enc.encode (0 : BitVec 32))
    (h2 : bs.extract 12 16 = Enc.encode (0 : BitVec 32))
    (hAl : Al % 4 = 0) (hth : m.threads = #[{ spawner := 0, joined := true }])
    (hat : m.atomics = #[]) (hon : m.AllOnSc) :
    ∃ rM, Pre rM ∧ (proto wOf).inv (upd G0 0 (rM, .pre)) m := by
  have hF' := sep_mono_left (fun _ h => sep_mono_left (fun _ h => up_bytesAt_cuts0
    (l := [4, 8, 12]) h (by rw [hs]; simp [Cuts])) h) hF
  simp only [bytesCut, hs, hX, hY, h1, h2] at hF'
  have reg : ∀ x y a b e p : FAssn, (((x ⋆ (y ⋆ (a ⋆ b))) ⋆ e) ⋆ p) =
      (((a ⋆ b) ⋆ p) ⋆ ((x ⋆ (y ⋆ emp)) ⋆ e)) := by
    intros; simp only [sep_emp_eq]; ac_rfl
  rw [reg] at hF'
  have h0 : ∀ u, 1 ≤ u → upd (fun _ : ThreadId => Ph.none) 0 .pre u = .none := fun u hu =>
    upd_ne _ _ (by unfold ThreadId at *; omega)
  obtain ⟨rM, hp, hi⟩ := ScWords.start (S := S) (x := .pre) (xn := .none) (A := fun _ => Al)
    (Sz := fun _ => 16) (K := fun _ => .stack) (V := fun _ => (0 : BitVec 32)) (is := [false, true])
    (Q := (up (bytesAt (sPtr.add 8) Al 16 .stack (Enc.encode (0 : BitVec 32))) ⋆
      up (bytesAt (sPtr.add 12) Al 16 .stack (Enc.encode (0 : BitVec 32)))) ⋆ plain) ho hF'
    (by intro i; cases i <;> simp) (by intro i; cases i <;> simp [S] <;> omega) (fun _ => nofun)
    hth hat hon ⟨⟨by rw [hth]; rfl, .inl ⟨by rw [hth]; rfl, upd_self _ _ _, h0⟩⟩,
      rfl, rfl, nofun, nofun, nofun⟩
  exact ⟨rM, ⟨Al, hAl, hp⟩, hi⟩

/-- **`main`'s spawn of the child**. -/
theorem inv_spawn {k : ThreadId} {rM : Res} (hp : Pre rM) (hi : (proto wOf).inv G m)
    (hg : G 0 = (rM, .pre))
    (hf : (Thread.fork.run { m with current := 0 }).run = some (.ok (k, m'))) :
    k = 1 ∧ m'.current = 0 ∧ ∃ r₁ r₂, Slot 12 0 r₁ ∧ Slot 8 0 r₂ ∧
      (proto wOf).inv (upd (upd G 1 (r₂, .go)) 0 (r₁, .go)) m' := by
  obtain ⟨V, -, hR⟩ := isP.rel hi
  have h1 := (R_spawn (by show (G 0).2 = _; rw [hg]) hR).1
  obtain ⟨rfl, hc, r₁, r₂, ha, hb, hi'⟩ := isP.spawn .go .go
    (by rintro (h | ⟨_, h⟩) <;> cases h) hi hg hp pre_split hf
    fun Y V h0 h => (R_spawn h0 h).2
  rw [h1] at hi'
  exact ⟨h1, hc, r₁, r₂, ha, hb, hi'⟩

/-! ## The child's end and `main`'s join -/

/-- The invariant reads no current thread. -/
theorem inv_stop (hi : (proto wOf).inv G m) (t : ThreadId) :
    (proto wOf).inv G { m with current := t } := ScWords.Inv.stop hi t

/-- A spawned thread that starts is the child. -/
theorem kid_id (hi : (proto wOf).inv G m) {u : ThreadId} (hu : 0 < u) (hg : (G u).2 = .go) :
    u = 1 := by
  obtain ⟨_, -, hR⟩ := isP.rel hi
  exact hR.1.kid_id hu hg

theorem slot_unshared {o : Nat} : FAssn.Unshared (Slot o v) := fun r ⟨_, _, _, _, _, h⟩ =>
  (FAssn.Unshared.up _).sep .plain r h

/-- **The child's end** (`QKid`). -/
theorem kid_end (hi : (proto wOf).inv (upd G 1 (r, .got v)) m) (hr : Slot 8 v r) :
    (proto wOf).QKid 1 () G m n := by
  have hi' := isP.move (.fin v) hi fun _ _ => R_fin
  obtain ⟨_, -, hR⟩ := isP.rel hi'
  exact ⟨_, hi', ⟨v, rfl, hr⟩, fun _ => joinedAll_of_main hR.1.spawners (by decide)⟩

private theorem ext_left {a b : Array Byte} {i j : Nat} (h : j ≤ a.size) :
    (a ++ b).extract i j = a.extract i j := by
  rw [Array.extract_append]; simp [Nat.sub_eq_zero_of_le h]

private theorem ext_right {a b : Array Byte} {i j : Nat} (h : a.size ≤ i) :
    (a ++ b).extract i j = b.extract (i - a.size) (j - a.size) := by
  rw [Array.extract_append, Array.extract_eq_empty_of_le (Nat.le_trans (Nat.min_le_right _ _) h),
    Array.empty_append]

/-- The words' cells are the first 8 bytes of the struct. -/
theorem words_bytes {blk : Block} (hb : m.blocks[0]? = some blk) (hl : blk.live = true)
    (hsz : blk.bytes.size = 16) (hK : blk.kind = .stack) :
    up (bytesAt sPtr blk.addr 16 .stack (blk.bytes.extract 0 8)) (cellsAt S.In m) := by
  have := up_bytesAt_cellsAt (p := sPtr) (n := 8) rfl (by decide) hb hl
    (by rw [hsz]; decide) (by rw [hK]; decide)
  rw [hsz, hK] at this
  have hin : ∀ l : Zig.Loc, S.In l ↔ l.1 = 0 ∧ sPtr.off.toNat ≤ l.2 ∧ l.2 < sPtr.off.toNat + 8 :=
    fun l => by
      simp only [ScWords.In, S, Conc.Word.In, sPtr]
      constructor
      · rintro ⟨i, h1, h2, h3⟩; cases i <;> simp_all <;> omega
      · rintro ⟨h1, h2, h3⟩
        by_cases h : l.2 < 4
        · exact ⟨false, h1, Nat.zero_le _, by simpa using h⟩
        · exact ⟨true, h1, by simpa using h, by simpa using h3⟩
  have e : cellsAt S.In m = cellsAt (fun l => l.1 = 0 ∧ sPtr.off.toNat ≤ l.2 ∧
      l.2 < sPtr.off.toNat + 8) m := by simp only [cellsAt, hin]
  rw [e]; exact this

/-- Two runs of the struct's bytes, one after the other, are one. -/
theorem bytes_append {p : Ptr} {A k : Nat} {b₁ b₂ : Array Byte} (hk : b₁.size = k)
    (h : (up (bytesAt p A 16 .stack b₁) ⋆ up (bytesAt (p.add k) A 16 .stack b₂)) r) :
    up (bytesAt p A 16 .stack (b₁ ++ b₂)) r := by
  subst hk; have := sep_up h; exact ⟨bytesAt_append this.1, this.2⟩

theorem word_decode {W : Conc.Word 32 4} {blk : Block} (hb : m.blocks[W.b]? = some blk)
    (hv : W.Holds m v) : Enc.decode (blk.bytes.extract W.o (W.o + 4)) = pure v :=
  (Conc.Word.holds_bytes hb).mp hv

/-- **The whole `Shared`**: the two results' parts, the words' cells and the extent are its 16 bytes,
with the fields `x`, `y`, `a` and `b`. -/
theorem whole {a b x y : BitVec 32} (ho : FOwned (upd (fun _ => rnil) 0 r) rnil m)
    (ht : 0 < m.threads.size) (hb : lo.BlkOk m) (hx : (S.W false).Holds m x)
    (hy : (S.W true).Holds m y)
    (hE : ((Slot 12 b ⋆ Slot 8 a) ⋆ ((fun r => r = cellsAt S.In m) ⋆ bext 0 16 .stack)) r) :
    ∃ Al bs, ((up (bytesAt sPtr Al 16 .stack bs) ⋆ bext 0 16 .stack) ⋆ (plain ⋆ plain)) r ∧
      Al % 4 = 0 ∧ bs.size = 16 ∧ Enc.decode (bs.extract 0 4) = pure x ∧
      Enc.decode (bs.extract 4 8) = pure y ∧ Enc.decode (bs.extract 8 12) = pure a ∧
      Enc.decode (bs.extract 12 16) = pure b := by
  obtain ⟨blk, hb, hl, hsz, hK⟩ := hb
  replace hsz : blk.bytes.size = 16 := hsz
  replace hx : Enc.decode (α := BitVec 32) (blk.bytes.extract 0 4) = pure x :=
    word_decode (W := { b := 0, o := 0 }) hb hx
  replace hy : Enc.decode (α := BitVec 32) (blk.bytes.extract 4 8) = pure y :=
    word_decode (W := { b := 0, o := 4 }) hb hy
  have h8 : (blk.bytes.extract 0 8).size = 8 := by simp [hsz]
  obtain ⟨_, _, hd, e, ⟨_, _, hd', e', ⟨Al₂, bs₂, -, hs₂, hd₂, hr⟩,
    ⟨Al₁, bs₁, hAl, hs₁, hd₁, ha⟩⟩, hc⟩ := hE
  have hE : (((up (bytesAt (sPtr.add 12) Al₂ 16 .stack bs₂) ⋆ plain) ⋆
      (up (bytesAt (sPtr.add 8) Al₁ 16 .stack bs₁) ⋆ plain)) ⋆
        (up (bytesAt sPtr blk.addr 16 .stack (blk.bytes.extract 0 8)) ⋆ bext 0 16 .stack)) r :=
    ⟨_, _, hd, e, ⟨_, _, hd', e', hr, ha⟩,
      sep_mono_left (fun _ e => by subst e; exact words_bytes hb hl hsz hK) hc⟩
  clear hr ha hc
  -- the parts are at one address: that of the block
  obtain ⟨rR, -, -, hh⟩ := ho.part ht
  rw [upd_self] at hh
  have haddr : ∀ {o : Nat} {A : Nat} {bs : Array Byte} {F : FAssn}, bs.size = 4 →
      (up (bytesAt (sPtr.add o) A 16 .stack bs) ⋆ F) r → A = blk.addr := by
    rintro o A bs F hs ⟨r₁, r₂, hd, e, h1, -⟩
    rw [e] at hh
    obtain ⟨b', blk', hb', hblk, -, -, -, -, h, -⟩ :=
      (Holds.split hd hh).bytesAt_block h1 (by rw [hs]; decide)
    cases hb'
    rw [hb] at hblk; cases hblk; exact h.symm
  have reg₁ : ∀ a b c e p : FAssn, (((a ⋆ p) ⋆ (b ⋆ p)) ⋆ (c ⋆ e)) =
      (b ⋆ (a ⋆ ((c ⋆ e) ⋆ (p ⋆ p)))) := by intros; ac_rfl
  have reg₂ : ∀ a b c : FAssn, (b ⋆ (a ⋆ c)) = (a ⋆ (b ⋆ c)) := by intros; ac_rfl
  have reg₃ : ∀ a b c e p : FAssn, (a ⋆ (b ⋆ ((c ⋆ e) ⋆ p))) = (((c ⋆ (b ⋆ a)) ⋆ e) ⋆ p) := by
    intros; ac_rfl
  rw [reg₁] at hE
  obtain rfl : Al₁ = blk.addr := haddr (o := 8) hs₁ hE
  rw [reg₂] at hE
  obtain rfl : Al₂ = blk.addr := haddr (o := 12) hs₂ hE
  rw [reg₃] at hE
  have hw : ∀ r, (up (bytesAt sPtr blk.addr 16 .stack (blk.bytes.extract 0 8)) ⋆
      (up (bytesAt (sPtr.add 8) blk.addr 16 .stack bs₁) ⋆
        up (bytesAt (sPtr.add 12) blk.addr 16 .stack bs₂))) r →
      up (bytesAt sPtr blk.addr 16 .stack (blk.bytes.extract 0 8 ++ (bs₁ ++ bs₂))) r := fun r h =>
    bytes_append (k := 8) h8
      (sep_mono_right (fun r h => bytes_append (p := sPtr.add 8) (k := 4) hs₁ h) h)
  refine ⟨blk.addr, _, sep_mono_left (fun _ h => sep_mono_left hw h) hE, hAl, ?_, ?_, ?_, ?_, ?_⟩
  · simp [h8, hs₁, hs₂]
  · rw [ext_left (by rw [h8]; decide)]; simpa [Array.extract_extract] using hx
  · rw [ext_left (by rw [h8]; decide)]; simpa [Array.extract_extract] using hy
  · rw [ext_right (by rw [h8]; decide), h8, ext_left (by rw [hs₁]; decide), ← hd₁]
    simp [hs₁, Array.extract_eq_self_of_le]
  · rw [ext_right (by rw [h8]; decide), h8, ext_right (by rw [hs₁]; decide), hs₁, ← hd₂]
    simp [hs₂, Array.extract_eq_self_of_le]

/-- **`main`'s join of the child**: `main` has the whole `Shared` again, as one thread's memory: the
two results `a` (the child's) and `b`, not both 0. -/
theorem wp_join {b : BitVec 32} (hr : Slot 12 b r)
    (hi : (proto wOf).inv (upd G 0 (r, .got b)) m)
    {Q : Unit × σ → (ThreadId → Gh) → Mem → Nat → Prop}
    (h : ∀ k G₁ m' r' Al bs (x y a : BitVec 32), n = k + 1 → m'.current = 0 →
      FOwned (upd (fun _ => rnil) 0 r') rnil m' →
      ((up (bytesAt sPtr Al 16 .stack bs) ⋆ bext 0 16 .stack) ⋆ (plain ⋆ plain)) r' → Al % 4 = 0 →
      bs.size = 16 → Enc.decode (bs.extract 0 4) = pure x → Enc.decode (bs.extract 4 8) = pure y →
      Enc.decode (bs.extract 8 12) = pure a → Enc.decode (bs.extract 12 16) = pure b →
      (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) → ¬ (a = 0 ∧ b = 0) → 0 < m'.threads.size →
      joinedAll 0 m' → Q ((), s) G₁ m' k) :
    (proto wOf).WP 0 ((joinC 1 : CM Tgt σ Unit).run s) Q G m n := by
  refine isP.join_wp (fun _ ⟨_, _, h⟩ => slot_unshared _ h) (.joined b)
    (by rintro (h | ⟨_, h⟩) <;> cases h) (by decide) (by decide)
    (by show (0 : Nat) < 1; decide) ⟨b, rfl⟩ hi
    (fun Y V T hR h0 => (hR.1.of_run (h0 ▸ .inr (.inr ⟨_, rfl⟩))).2.2.2.1)
    (fun Y V T g ⟨w, hg, _⟩ h1 h0 => R_join h0 (h1.trans hg)) fun k G₁ m' hk hfin hd hc hi' => ?_
  obtain ⟨a, hga, ha⟩ := hfin
  obtain ⟨-, V, rE, hV, ⟨hT, -, -, h1, h2, h3⟩, hE, ho⟩ := isP.finish (fun r hr l => by
    rw [bauth_eq hr]; simp [Res.owned, FHeap.empty, Ghost.atExt, SCell.cell_zero])
    (by rintro (h | ⟨_, h⟩) <;> cases h) hi' hc fun Y V h0 h => h.1.joined h0
  have hj : (upd (fun u => (G₁ u).2) 0 (Ph.joined b)) 1 = .fin a := hga
  rw [hj] at h2 h3
  have ht : 0 < m'.threads.size := (Array.getElem?_eq_some_iff.mp hT.1).1
  obtain ⟨Al, bs, hE, hAl, hs, f1, f2, f3, f4⟩ := whole ho ht (blk_of hi') (hV false) (hV true)
    (sep_mono_left (fun _ e => by subst e; exact ⟨_, _, hd, rfl, hr, ha⟩) hE)
  exact h k G₁ m' rE Al bs _ _ a hk hc ho hE hAl hs f1 f2 f3 f4 (h2 a rfl) (h1 b rfl)
    (fun ⟨ha, hb⟩ => h3 ⟨by rw [hb]; rfl, by rw [ha]; rfl⟩) ht (hT.joinedAll (upd_self _ _ _))

end StoreBufferClient
end Zig
