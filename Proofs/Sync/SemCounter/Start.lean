import Proofs.Sync.SemCounter.Ops
import ZigLean.Sep.Mem.Local
import ZigLean.Sep.Thread.WPSteps

/-!
# The start and the end of `semaphoreCounter`'s protocol

- **The start** (`inv_start`): `main`, before its spawn, owns the `SemCounter` after its stores. It
  gives `io` and the extent and the condition's two words (as their cells, `Rest`) to the
  protocol's rest, next to the globals (`Rest.start`), and the count with `n` (`R`: no thread has
  the permit, so the pool owns `n = 0`) and the mutex's word to the lock (`FLock.Inv.make`). The
  condition and the semaphore start with every thread out of their code (`FCond.Inv.start`,
  `FSem.Inv.start`).
- **The spawn** (`inv_spawn`): `main` copies its plain mode for the kid; both threads go to
  `semWork` with no increment and no permit (`gW rp 0 false 0`). The fork keeps the condition's
  and the semaphore's facts (`FLock.HB.fork`, `FSem.Inv.grow`: a write that happened before every
  live thread happened before the kid, whose clock is its parent's).
- **The ends** (`inv_end`): after `semWork` (two increments, no permit) `main` goes to its join
  and the kid ends (`gone`). **`main`'s join** (`wp_join`) takes `n`, then 4, back from the lock
  (`FLock.Inv.take`), and **`main`'s free** (the library's `WP.liftMem_free`) ends the
  `SemCounter`.
-/

namespace Zig
namespace SemCounter

open Conc Conc.Proto Zig Zig.FAssn Zig.StructLo Counted

variable {Tgt : Type} {semOf : Tgt → Option Ptr}

/-- No thread at the start. -/
def G0 : ThreadId → Gh := fun _ => (⟨.gone, rnil, rnil⟩, {})

/-- A thread out of the lock's code with its part `r` and its places `x`. -/
def gO (r : Res) (x : X) : Gh := (⟨.out, r, rnil⟩, x)

/-! ## Bytes -/

variable [Site]

theorem sPtr_off (k : Nat) : (sPtr.add k).off.toNat = k := by simp [sPtr, Ptr.add]

/-- The bytes `i .. j` of the `SemCounter`, whose bytes are `bs`. -/
private abbrev piece (A : Nat) (bs : Array Byte) (i j : Nat) : FAssn :=
  up (bytesAt (sPtr.add i) A (Site.so + 32) .stack (bs.extract i j))

/-- **The `SemCounter`'s bytes** in its pieces: `io`, the count, the mutex, the condition's two
words, the semaphore's padding, `n`, the padding. -/
theorem box_split {r : Res} {A : Nat} {bs : Array Byte} (hs : bs.size = Site.so + 32)
    (h : up (bytesAt sPtr A (Site.so + 32) .stack bs) r) :
    (piece A bs 0 Site.so ⋆
      (piece A bs Site.so (Site.so + 8) ⋆
      (piece A bs (Site.so + 8) (Site.so + 12) ⋆
      (piece A bs (Site.so + 12) (Site.so + 20) ⋆
      (piece A bs (Site.so + 20) (Site.so + 24) ⋆
      (piece A bs (Site.so + 24) (Site.so + 28) ⋆
       piece A bs (Site.so + 28) (Site.so + 32))))))) r := by
  have h' : up (bytesAt (sPtr.add (0 : Nat)) A (Site.so + 32) .stack (bs.extract 0 (Site.so + 32)))
    r := by
    have e : sPtr.add ((0 : Nat) : Int) = sPtr := rfl
    rw [e, show bs.extract 0 (Site.so + 32) = bs by rw [← hs]; exact Array.extract_size]; exact h
  refine sep_mono_right (fun _ hr => ?_)
    (split_at (a := 0) (b := Site.so) (c := Site.so + 32) h' (by omega) (by omega) (by omega))
  refine sep_mono_right (fun _ hr => ?_)
    (split_at (a := Site.so) (b := Site.so + 8) (c := Site.so + 32) hr (by omega) (by omega)
    (by omega))
  refine sep_mono_right (fun _ hr => ?_)
    (split_at (a := Site.so + 8) (b := Site.so + 12) (c := Site.so + 32) hr (by omega) (by omega)
    (by omega))
  refine sep_mono_right (fun _ hr => ?_)
    (split_at (a := Site.so + 12) (b := Site.so + 20) (c := Site.so + 32) hr (by omega) (by omega)
    (by omega))
  refine sep_mono_right (fun _ hr => ?_)
    (split_at (a := Site.so + 20) (b := Site.so + 24) (c := Site.so + 32) hr (by omega) (by omega)
    (by omega))
  exact split_at (a := Site.so + 24) (b := Site.so + 28) (c := Site.so + 32) hr (by omega)
    (by omega) (by omega)

omit [Site] in
theorem sep_box {I C W B P1 N P2 b pl : FAssn} {r : Res}
    (h : (((I ⋆ (C ⋆ (W ⋆ (B ⋆ (P1 ⋆ (N ⋆ P2)))))) ⋆ b) ⋆ pl) r) :
    ((((P1 ⋆ P2) ⋆ pl) ⋆ ((C ⋆ N) ⋆ W)) ⋆ (B ⋆ (I ⋆ b))) r := by
  have e : (((I ⋆ (C ⋆ (W ⋆ (B ⋆ (P1 ⋆ (N ⋆ P2)))))) ⋆ b) ⋆ pl) =
      ((((P1 ⋆ P2) ⋆ pl) ⋆ ((C ⋆ N) ⋆ W)) ⋆ (B ⋆ (I ⋆ b))) := by
    ac_rfl
  rw [e] at h; exact h

/-! ## The start -/

/-- **Before the spawn**: `main` owns the `SemCounter` after its stores (the bytes `bs`: `io`, the
count 1, the mutex 0, the condition's words 0, `n = 0`), with its extent, and the plain mode
(module doc). The protocol's invariant holds with `main`'s part the paddings and the plain
mode. -/
theorem inv_start {o : Nat} (hso : Site.so = o) {m : Mem} {r rG : Res} {A : Nat} {bs : Array Byte}
    (hG : Backdrop StructSite.env rG) (ho : FOwned (upd (fun _ => rnil) 0 r) rG m)
    (hF : ((up (bytesAt sPtr A (o + 32) .stack bs) ⋆ bext StructSite.b (o + 32) .stack) ⋆ plain) r)
    (hs : bs.size = o + 32)
    (hIo : o = 16 → bs.extract 0 o = Enc.encode (⟨⟩ : Io))
    (hC : bs.extract o (o + 8) = Enc.encode (1 : BitVec 64))
    (hW : bs.extract (o + 8) (o + 12) = Enc.encode (0 : BitVec 32))
    (hS : bs.extract (o + 12) (o + 16) = Enc.encode (0 : BitVec 32))
    (hE : bs.extract (o + 16) (o + 20) = Enc.encode (0 : BitVec 32))
    (hN : bs.extract (o + 24) (o + 28) = Enc.encode (0 : BitVec 32))
    (hA : A % 8 = 0) (hth : m.threads = #[{ spawner := 0, joined := true }])
    (hat : m.atomics = #[]) (hq : m.waiters = #[]) :
    ∃ rM, rM.Plain ∧ (proto semOf).inv (upd G0 0 (gO rM { ph := .pre })) m := by
  subst hso
  have hmod := Site.so_mod
  obtain ⟨_, _, hd, rfl, ⟨rM, _, hdM, rfl, hpM, ⟨_, rW, hdLW, rfl, ⟨rCn, rN, hdCN, rfl, hCn, hN₁⟩,
    hW₁⟩⟩, ⟨rB, rIO, hdB, rfl, hB₁, hIO⟩⟩ :=
    sep_box (sep_mono_left (fun _ h => sep_mono_left (fun _ h => box_split hs h) h) hF)
  refine ⟨rM, Res.plain_of_sep hpM, ?_⟩
  unfold piece at hW₁ hCn hN₁ hB₁
  rw [hW] at hW₁; rw [hC] at hCn; rw [hN] at hN₁
  have h1 : m.threads.size = 1 := by rw [hth]; rfl
  have ht : 0 < m.threads.size := by rw [h1]; decide
  have hs4 : (Enc.encode (0 : BitVec 32)).size = 4 := LawfulEnc.size_encode _
  have hs8 : (bs.extract (Site.so + 12) (Site.so + 20)).size = 8 := by simp [hs]
  -- the block and its bytes
  have hP : ((((fun r => r = rM) ⋆ ((up (bytesAt (sPtr.add (Site.so : Nat)) A (Site.so + 32) .stack
      (Enc.encode (1 : BitVec 64))) ⋆ up (bytesAt (sPtr.add (Site.so + 24 : Nat)) A (Site.so + 32)
      .stack
      (Enc.encode (0 : BitVec 32)))) ⋆ up (bytesAt (sPtr.add (Site.so + 8 : Nat)) A (Site.so + 32)
      .stack
      (Enc.encode (0 : BitVec 32))))) ⋆ (piece A bs (Site.so + 12) (Site.so + 20) ⋆
      (piece A bs 0 Site.so ⋆
        bext StructSite.b (Site.so + 32) .stack))))
      (upd (fun _ => rnil) 0 (rsum (rsum rM (rsum (rsum rCn rN) rW)) (rsum rB rIO)) 0) := by
    rw [upd_self]
    obtain ⟨r₁, r₂, hd₁, rfl, h₁, h₂⟩ := hIO
    exact ⟨_, _, hd, rfl, ⟨_, _, hdM, rfl, rfl, ⟨_, _, hdLW, rfl, ⟨_, _, hdCN, rfl, hCn, hN₁⟩, hW₁⟩⟩,
      ⟨_, _, hdB, rfl, hB₁, ⟨r₁, r₂, hd₁, rfl, h₁, h₂⟩⟩⟩
  have eW : ∀ (Rm Cn N W B I b : FAssn), ((Rm ⋆ ((Cn ⋆ N) ⋆ W)) ⋆ (B ⋆ (I ⋆ b))) =
      ((W ⋆ b) ⋆ ((Rm ⋆ (Cn ⋆ N)) ⋆ (B ⋆ I))) := by intros; ac_rfl
  have eB : ∀ (Rm Cn N W B I b : FAssn), ((Rm ⋆ ((Cn ⋆ N) ⋆ W)) ⋆ (B ⋆ (I ⋆ b))) =
      ((B ⋆ b) ⋆ ((Rm ⋆ (Cn ⋆ N)) ⋆ (W ⋆ I))) := by intros; ac_rfl
  have hPW := hP; rw [eW] at hPW
  have hPB := hP; rw [eB] at hPB
  obtain ⟨blk, hblk, hl, hAd, hSz, hK, hxW⟩ :=
    ho.bytesOf ht (rfl : (sPtr.add (Site.so + 8 : Nat)).block = some StructSite.b)
      (by rw [hs4]; decide) hPW
  obtain ⟨blk', hblk', -, -, -, -, hxB⟩ :=
    ho.bytesOf ht (rfl : (sPtr.add (Site.so + 12 : Nat)).block = some StructSite.b)
      (by rw [hs8]; decide) hPB
  rw [hblk] at hblk'; cases hblk'
  rw [sPtr_off, hs4] at hxW
  rw [sPtr_off, hs8] at hxB
  -- each access to a byte of `main`'s part happened before `main`
  have hown0 : ∀ e ∈ m.footprint, e.Touches (upd (fun _ => rnil) 0 (rsum (rsum rM (rsum (rsum rCn rN)
      rW)) (rsum rB rIO)) 0).excl → AllLe m e.clock :=
    fun e he htc => allLe_of_one h1 ((ho.owns 0 ht).1 e he (.inl htc))
  have hBin : ∀ l, rB.heap l ≠ none ↔ BoxW l := fun l => by
    rw [up_bytesAt_some hB₁ rfl l, sPtr_off, hs8]; rfl
  -- the two words
  have hwi : ∀ W : Word 32 4, W.b = StructSite.b → Site.so + 12 ≤ W.o → W.o + 4 ≤ Site.so + 20 →
      W.o % 4 = 0 →
      bs.extract W.o (W.o + 4) = Enc.encode (0 : BitVec 32) →
      W.Ok m ∧ (W.hist m).size = 1 ∧ (W.hist m)[0]!.Val (0 : BitVec 32) ∧
        ∀ c, VClock.le (W.hist m)[0]!.clock c = true := fun W hb h1' h2' h4 he =>
    word_init hb (by rw [hAd]; omega) (by rw [hSz]; omega) hblk hl hK hat
      (by
        have e1 : ∀ as : Array Byte, (as.extract (Site.so + 12) (Site.so + 20)).extract
          (W.o - (Site.so + 12)) (W.o - (Site.so + 12) + 4) =
            as.extract W.o (W.o + 4) := fun as => by
          rw [Array.extract_extract]; congr 1 <;> omega
        rw [← e1, hxB, e1, he]; exact intOfBytes_rmw 0)
      (fun e he' hh => hown0 e he' (Word.touches_of hh fun x a b => by
        rw [hb, upd_self]
        exact Res.excl_of_heap (rsum_heap_ne_r (rsum_heap_ne_l ((hBin _).mpr ⟨rfl, by omega, by omega⟩)))))
  obtain ⟨hwsOk, hwsz, hwsv, -⟩ := hwi WS rfl (Nat.le_refl _) (by show Site.so + 12 + 4 ≤ _; omega)
    (by show (Site.so + 12) % 4 = 0; omega) hS
  obtain ⟨hweOk, hwez, hwev, hwec⟩ := hwi WE rfl (by show _ ≤ Site.so + 16; omega) (Nat.le_refl _)
    (by show (Site.so + 16) % 4 = 0; omega) hE
  -- the mutex holds 0
  have h0 : L.U32 m 0 := by
    show (intOfBytes 32 (curBytes m StructSite.b (Site.so + 8) 4)).run = _
    unfold curBytes; rw [hblk]
    simp only [Option.map_some, Option.getD_some]
    rw [hxW]; exact intOfBytes_rmw 0
  -- the rest: `rB` as the words' cells, `rIO` and the globals
  obtain ⟨rX, hrX, ho'⟩ := Rest.start (S := st) ht ho hd hdB hBin hB₁.2.1 hB₁.2.2
    ⟨A, bs.extract 0 Site.so, hA, by simp [hs, st],
      fun e => by
        rw [hIo ((show (bs.extract 0 Site.so).size = Site.so by simp [hs]).symm.trans e)];
          exact LawfulEnc.decode_encode _,
      by rw [show st.ptr = sPtr.add 0 from rfl]; exact hIO⟩ hG
  -- the ghost values
  have hGu : ∀ u, u ≠ 0 → upd G0 0 (gO rM { ph := .pre }) u = G0 u := fun u h => upd_ne _ _ h
  have hX0 : (upd G0 0 (gO rM { ph := .pre }) 0).2 = { ph := .pre } := by rw [upd_self]; rfl
  have hXu : ∀ u, u ≠ 0 → (upd G0 0 (gO rM { ph := .pre }) u).2 = {} := fun u h => by
    rw [hGu u h]; rfl
  have hc : ∀ u, (upd G0 0 (gO rM { ph := .pre }) u).2.c = .out := fun u => by
    by_cases h : u = 0
    · subst h; rw [hX0]
    · rw [hXu u h]
  have hsp : ∀ u, (upd G0 0 (gO rM { ph := .pre }) u).2.sp = .out := fun u => by
    by_cases h : u = 0
    · subst h; rw [hX0]
    · rw [hXu u h]
  have hp1 : (upd G0 0 (gO rM { ph := .pre }) 1).2.ph = .none := by rw [hXu 1 (by decide)]
  have hp0 : (upd G0 0 (gO rM { ph := .pre }) 0).2.ph = .pre := by rw [hX0]
  have hnw : ∀ u k b s, (upd G0 0 (gO rM { ph := .pre }) u).2.ph ≠ .work k b s := fun u k b s h => by
    by_cases e : u = 0
    · subst e; rw [hp0] at h; cases h
    · rw [hXu u e] at h; cases h
  have hheld : held (xs (upd G0 0 (gO rM { ph := .pre }))) = false := by
    show (((upd G0 0 _ 0).2.ph).holds || ((upd G0 0 _ 1).2.ph).holds) = false
    rw [hp0, hp1]; rfl
  have hsum : sum (xs (upd G0 0 (gO rM { ph := .pre }))) = 0 := by
    show ((upd G0 0 _ 0).2.ph).count + ((upd G0 0 _ 1).2.ph).count = 0
    rw [hp0, hp1]; rfl
  refine ⟨rX, FLock.Inv.make (t := 0) (rL := rsum rCn rN) (rW := rW) ho'
    (by simp [joinedB, hth]) ht (fun u hu => ?_) (by rw [upd_self, upd_self]; rfl)
    (by rw [upd_self]; exact hdM) hdLW
    (fun l => ?_) hW₁.2.1 hW₁.2.2 (fun u => ?_) (fun u => ?_) ?_
    ⟨blk, hblk, hl, by rw [hSz]; show Site.so + 8 + 4 ≤ Site.so + 32; omega,
      by show (blk.addr + (Site.so + 8)) % 4 = 0; rw [hAd]; omega, by rw [hK]; decide,
      by rw [hK]; simp [BlockKind.mappedLo]⟩
    h0 (by rw [hat]; simp) (LockWord.waiters_empty hq)
    ((allLe_of_one h1 (VClock.le_refl _)).on _), ?_⟩
  · rw [upd_ne _ _ hu]
    unfold FLock.own; rw [hGu u hu]; split <;> simp [G0, FLock.prod, rnil_rsum]
  · rw [up_bytesAt_some hW₁ rfl l, sPtr_off, hs4]
    show _ ↔ l.1 = StructSite.b ∧ Site.so + 8 ≤ l.2 ∧ l.2 < Site.so + 8 + 4
    rfl
  · by_cases hu : u = 0
    · subst hu; rw [upd_self]; exact .inl ⟨.inl rfl, ht, by simp [joinedB, hth]⟩
    · rw [hGu u hu]; exact .inr rfl
  · by_cases hu : u = 0
    · subst hu; rw [upd_self]; rfl
    · rw [hGu u hu]; rfl
  · -- the count 1, the pool `n = 0`
    show R (fun u => (upd G0 0 (gO rM { ph := .pre }) u).2) (rsum rCn rN)
    unfold R
    have hpv : pv (fun u => ((fun u => (upd G0 0 (gO rM { ph := .pre }) u).2) u).ph) = 1 := by
      unfold pv; rw [show held _ = false from hheld]; rfl
    have hpool : Pool (fun u => ((fun u => (upd G0 0 (gO rM { ph := .pre }) u).2) u).ph) =
        up (pts nPtr 4 (BitVec.ofNat 32 0)) := by
      unfold Pool; rw [show held _ = false from hheld, show sum _ = 0 from hsum]; rfl
    rw [hpv, hpool]
    exact ⟨rCn, rN, hdCN, rfl,
      ⟨⟨A, Site.so + 32, .stack, Enc.encode (1 : BitVec 64), by
        rw [show (sPtr.add (Site.so : Int)).off.toNat = Site.so from sPtr_off _]; omega,
        LawfulEnc.size_encode _, LawfulEnc.decode_encode _, hCn.1, by decide⟩, hCn.2.1, hCn.2.2⟩,
      ⟨⟨A, Site.so + 32, .stack, Enc.encode (0 : BitVec 32), by
        rw [show nPtr.off.toNat = Site.so + 24 from sPtr_off _]; omega,
        LawfulEnc.size_encode _, LawfulEnc.decode_encode _, hN₁.1, by decide⟩, hN₁.2.1, hN₁.2.2⟩⟩
  · -- the rest
    have hio : ReadShared st.IoR m := fun e he hr => .inr fun u hu => by
      obtain rfl : u = 0 := by rw [h1] at hu; omega
      have hx : rIO.heap (e.block, e.off) ≠ none := by
        obtain ⟨r₁, r₂, hd₁, rfl, h₁, -⟩ := hIO
        have hsz16 : (bs.extract 0 Site.so).size = Site.so := by simp [hs]
        exact rsum_heap_ne_l (b := r₂) ((up_bytesAt_some h₁ rfl (e.block, e.off)).mpr
          ⟨hr.1, by simp [sPtr, Ptr.add], by rw [hsz16]; simp [sPtr, Ptr.add]; exact hr.2.2⟩)
      refine (ho.owns 0 ht).1 e he (.inl ⟨e.off, Nat.le_refl _, by have := hr.2.1; omega, ?_⟩)
      rw [upd_self]
      exact Res.excl_of_heap (rsum_heap_ne_r (rsum_heap_ne_r hx))
    refine ⟨⟨⟨by rw [hth]; rfl, .inl ⟨h1, hp0, fun u hu => ?_⟩⟩, hio, hrX,
        ⟨blk, hblk, hl, hSz, hK⟩, hwsOk, hweOk, fun w hw => by simp [hq] at hw⟩,
      FCond.Inv.start hwsz hwsv hwez hwev hc (LockWord.waiters_empty hq),
      FSem.Inv.start (S := S) hwsz hwsv hc hsp,
      ⟨.inr (by rw [hp1]; rfl), fun u k s h => absurd h (hnw u k true s),
        fun u h => (by rw [hsp u] at h; cases h),
        fun k hk => .inr (.inr fun u _ _ => by
          obtain rfl : k = 0 := by rw [hwez] at hk; omega
          exact hwec _),
        fun u i e h => (by rw [hc u] at h; cases h),
        fun u _ hr _ => absurd hr (by rw [hc u]; decide),
        fun u i jr sn e h => (by rw [hc u] at h; cases h),
        fun u i jr sn e v q n h' h => (by rw [hc u] at h; cases h),
        fun u i jr sn e h => (by rw [hc u] at h; cases h),
        fun v q n h' h => (by rw [hc v] at h; cases h)⟩⟩
    show (upd G0 0 _ u).2.ph = _; rw [hXu u (by unfold ThreadId at *; omega)]

/-! ## Field pointers and `io` -/

/-- A field pointer of the `SemCounter` from the protocol's invariant (`StructLo.proj`). -/
theorem projI {G : ThreadId → Gh} {m : Mem} (hi : (proto semOf).inv G m) {k : Nat}
    (hk : k ≤ Site.so + 32) : (ptrProject sPtr (·.add k)).run m = pure (sPtr.add k, m) := by
  obtain ⟨rX, -, hu⟩ := hi
  exact StructLo.proj hu.um.blk hk

/-- **A read of `n` bytes of `io`** (`n ≤ so`) by the current thread keeps `U`: `io` is
read-shared, the condition's words, the places and the futex queue stay. -/
theorem U_rec {G : ThreadId → Gh} {rX : Res} {m : Mem} {t : ThreadId} {n : Nat}
    (hu : U G rX m) (hcs : m.clocks.size = m.threads.size) (hc : m.current = t)
    (ht : t < m.threads.size) (hio : n ≤ Site.so) :
    U G rX (m.recordAt StructSite.b 0 n .read) := by
  have hclk := Conc.recordAt_le m StructSite.b 0 n .read
  obtain ⟨hwS, hhS⟩ := hu.um.ws.record_apart_native (b := StructSite.b) (o := 0) (len := n)
    (k := .read) (.inr (.inl (by show 0 + n ≤ Site.so + 12; omega)))
  obtain ⟨hwE, hhE⟩ := hu.um.we.record_apart_native (b := StructSite.b) (o := 0) (len := n)
    (k := .read) (.inr (.inl (by show 0 + n ≤ Site.so + 16; omega)))
  exact ⟨⟨hu.um.shape, hu.um.io.read (hc ▸ ht) hcs StructSite.b 0 n, hu.um.rest.congr fun _ _ => rfl,
      hu.um.blk, hwS, hwE, hu.um.q⟩,
    hu.cinv.stay hhS hhE rfl rfl rfl (fun _ hw _ => hw) (fun _ _ h => h) (Nat.le_refl _) hclk,
    hu.sinv.mono (fun _ => rfl) (fun _ => rfl) rfl hu.sinv.pst (fun _ h => .inl h) hclk
      (fun _ h => h) rfl (fun _ h => h) (fun _ h => .inl h) rfl hhS,
    hu.lg.congr (fun _ => rfl) (fun _ => rfl) hhS hhE hu.lg.wtx
      (fun j hj => by
        rw [hhE] at hj ⊢
        exact (hu.lg.ehb j hj).mono (fun _ h => .inl h) hclk (fun _ h => h) rfl (fun _ h => h))⟩

/-- `R` reads only whether a thread has the permit and the increments. -/
theorem R_eq_of {Y Y' : ThreadId → X} (hh : held (fun u => (Y' u).ph) = held (fun u => (Y u).ph))
    (hs : sum (fun u => (Y' u).ph) = sum (fun u => (Y u).ph)) : R Y' = R Y := by
  unfold R pv Pool; rw [hh, hs]

/-- **A change of `t`'s part keeps `U`**, at the same memory: the places stay. -/
theorem U_part {G : ThreadId → Gh} {rX : Res} {m : Mem} {t : ThreadId} {r : Res} (hu : U G rX m) :
    U (upd G t (L.setPart (G t) r)) rX m := by
  have hX : ∀ u, (upd G t (L.setPart (G t) r) u).2 = (G u).2 := fun u => by
    by_cases e : u = t
    · subst e; rw [upd_self]; rfl
    · rw [upd_ne _ _ e]
  have hP : ∀ u, (upd G t (L.setPart (G t) r) u).1.ph = (G u).1.ph := fun u => by
    by_cases e : u = t
    · subst e; rw [upd_self]; rfl
    · rw [upd_ne _ _ e]
  have hxs : xs (upd G t (L.setPart (G t) r)) = xs G := funext fun u => congrArg X.ph (hX u)
  have hcnt : S.cnt (upd G t (L.setPart (G t) r)) = S.cnt G := by
    show pv (xs _) = pv (xs _); rw [hxs]
  refine ⟨⟨by rw [hxs]; exact hu.um.shape, hu.um.io, hu.um.rest, hu.um.blk, hu.um.ws, hu.um.we,
      hu.um.q⟩,
    hu.cinv.other rfl (fun _ => rfl) (fun _ h => h) id rfl rfl rfl rfl rfl (fun w hw _ => .inl hw)
      (fun _ _ _ h => h) (Nat.le_refl _) (fun _ => VClock.le_refl _),
    hu.sinv.mono (fun u => congrArg X.sp (hX u)) (fun u => congrArg X.c (hX u)) hcnt
      (fun u h => by show (upd G t _ u).1.ph = _; rw [hP u]; exact hu.sinv.pst u h)
      (fun u h => .inl (by show ((upd G t _ u).1.ph).held = _; rw [hP u]; exact h))
      (fun _ => VClock.le_refl _) (fun _ h => h) rfl
      (fun u h => by show (G u).1.ph ≠ _; rw [← hP u]; exact h) (fun _ h => .inl h) rfl rfl,
    hu.lg.congr (fun u => congrArg X.ph (hX u)) (fun u => congrArg X.c (hX u)) rfl rfl
      (fun u h => by rw [hX u] at h ⊢; exact hu.lg.wtx u h)
      (fun j hj => hb_same hP (hu.lg.ehb j hj))⟩

/-! ## The spawn -/

/-- Spawn after the parent's caller part has been split: the kid gets the copied plain part, and
both threads go to `semWork` with no increment and no permit. -/
theorem inv_spawnParts {G : ThreadId → Gh} {m m' : Mem} {c : ThreadId} {rM rP : Res}
    (hP : plain rP) (hi : (proto semOf).inv G m) (hg : G 0 = gO (rsum rM rP) { ph := .pre })
    (hf : (Thread.fork.run { m with current := 0 }).run = some (.ok (c, m'))) :
    c = 1 ∧ m'.current = 0 ∧
      (proto semOf).inv (upd (upd G 1 (gW rP 0 false 0)) 0 (gW rM 0 false 0)) m' := by
  obtain ⟨rX, hL, hu⟩ := hi
  obtain ⟨h00, ⟨hs1, -, hnone⟩ | ⟨-, -, h0, -⟩⟩ := hu.um.shape
  rotate_left
  · exfalso
    have e : (G 0).2.ph = .pre := by rw [hg]; rfl
    rcases h0 with h0 | ⟨_, _, _, _, h0⟩ <;> (change (G 0).2.ph = _ at h0; rw [e] at h0; cases h0)
  have hcs : m.clocks.size = m.threads.size := hL.w.csize
  have hG1 : (G 1).2.ph = .none := hnone 1 (Nat.le_refl _)
  have hG1c : (G 1).2.c = .out := Classical.byContradiction fun hne => by
    have := hu.cinv.ex 1 hne; rw [hs1] at this; exact Nat.lt_irrefl _ this
  have hG1s : (G 1).2.sp = .out := Classical.byContradiction fun hne => by
    have := hu.sinv.ex 1 hne; rw [hs1] at this; exact Nat.lt_irrefl _ this
  have hG1L : L.ph (G 1) = .gone := Classical.byContradiction fun hne => by
    have := (hL.w.live 1 hne).1; rw [hs1] at this; exact Nat.lt_irrefl _ this
  have hG0c : (G 0).2.c = .out := by rw [hg]; rfl
  have hG0s : (G 0).2.sp = .out := by rw [hg]; rfl
  have hG0L : L.ph (G 0) = .out := by rw [hg]; rfl
  obtain ⟨hwS, hhS⟩ := hu.um.ws.fork_native (t := 0) (gt := false) (by rw [hs1]; decide) hcs hf
  obtain ⟨hwE, hhE⟩ := hu.um.we.fork_native (t := 0) (gt := false) (by rw [hs1]; decide) hcs hf
  have hfork := hf
  change ((Thread.forkWith false).run { m with current := 0 }).run = some (.ok (c, m')) at hfork
  rw [Proto.forkWith_run] at hfork
  simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at hfork
  -- the client parts: no permit, no increment, before and after
  have hheld0 : held (fun u => (G u).2.ph) = false := by
    show ((G 0).2.ph.holds || (G 1).2.ph.holds) = false
    rw [show (G 0).2.ph = .pre by rw [hg]; rfl, hG1]; rfl
  have hsum0 : sum (fun u => (G u).2.ph) = 0 := by
    show (G 0).2.ph.count + (G 1).2.ph.count = 0
    rw [show (G 0).2.ph = .pre by rw [hg]; rfl, hG1]; rfl
  have hL' := hL.fork (t := 0) (g₁ := gW rM 0 false 0) (g₀ := gW rP 0 false 0)
    hG0L hf (by rw [hg]; rfl)
    (by show rM.heap.Disjoint rP.heap; rw [(plain_ghost hP).1]; exact FHeap.disjoint_empty _)
    rfl rfl rfl rfl fun r hR => by
      rw [← hfork.1, hs1]
      have hR' : R (fun u => (G u).2) r := hR
      show R (fun u => (upd (upd G 1 (gW rP 0 false 0)) 0 (gW rM 0 false 0) u).2) r
      rw [R_eq_of (Y := fun u => (G u).2) (by
          show (((upd (upd G 1 _) 0 _ 0).2.ph).holds || ((upd (upd G 1 _) 0 _ 1).2.ph).holds) = _
          rw [upd_self, upd0_1, upd_self, hheld0]; rfl)
        (by
          show ((upd (upd G 1 _) 0 _ 0).2.ph).count + ((upd (upd G 1 _) 0 _ 1).2.ph).count = _
          rw [upd_self, upd0_1, upd_self, hsum0]; rfl)]
      exact hR'
  obtain ⟨rfl, rfl⟩ := hfork
  have hclk := clk_fork (cs := m.clocks) (t := 0) (by rw [hcs, hs1]; decide)
  obtain ⟨hcl, hcn, -⟩ := Conc.fork_clocks (cs := m.clocks) (t := 0) (by rw [hcs, hs1]; decide)
  -- the new ghost values
  have hX0 : (upd (upd G 1 (gW rP 0 false 0)) 0 (gW rM 0 false 0) 0).2 = { ph := .work 0 false 0 } := by
    rw [upd_self]; rfl
  have hX1 : (upd (upd G 1 (gW rP 0 false 0)) 0 (gW rM 0 false 0) 1).2 = { ph := .work 0 false 0 } := by
    rw [upd0_1, upd_self]; rfl
  have hXu : ∀ u, 2 ≤ u → upd (upd G 1 (gW rP 0 false 0)) 0 (gW rM 0 false 0) u = G u := fun u hu' => by
    rw [upd_ne _ _ (by unfold ThreadId at *; omega), upd_ne _ _ (by unfold ThreadId at *; omega)]
  have h01 : ∀ u, u < 2 → u = 0 ∨ u = 1 := fun u hu' => by unfold ThreadId at *; omega
  have hcph : ∀ u, (upd (upd G 1 (gW rP 0 false 0)) 0 (gW rM 0 false 0) u).2.c = (G u).2.c := fun u => by
    by_cases hu' : u < 2
    · rcases h01 u hu' with rfl | rfl
      · rw [hX0, hG0c]
      · rw [hX1, hG1c]
    · rw [hXu u (by unfold ThreadId at *; omega)]
  have hsph : ∀ u, (upd (upd G 1 (gW rP 0 false 0)) 0 (gW rM 0 false 0) u).2.sp = (G u).2.sp := fun u => by
    by_cases hu' : u < 2
    · rcases h01 u hu' with rfl | rfl
      · rw [hX0, hG0s]
      · rw [hX1, hG1s]
    · rw [hXu u (by unfold ThreadId at *; omega)]
  have hheld1 : held (xs (upd (upd G 1 (gW rP 0 false 0)) 0 (gW rM 0 false 0))) = false := by
    show (((upd (upd G 1 _) 0 _ 0).2.ph).holds || ((upd (upd G 1 _) 0 _ 1).2.ph).holds) = false
    rw [hX0, hX1]; rfl
  have hcnt : S.cnt (upd (upd G 1 (gW rP 0 false 0)) 0 (gW rM 0 false 0)) = S.cnt G := by
    show pv (xs (upd (upd G 1 (gW rP 0 false 0)) 0 (gW rM 0 false 0))) = pv (xs G)
    unfold pv; rw [hheld1, show held (xs G) = false from hheld0]
  have hHB : ∀ so c, L.HB G m c → L.HB (upd (upd G 1 (gW rP 0 false 0)) 0 (gW rM 0 false 0))
      { m with
        current := 0,
        clocks := (m.clocks.set! 0 (VClock.bump (m.clocks[0]!) 0)).push (VClock.bump (m.clocks[0]!) 0),
        threads := m.threads.push { spawner := 0, joined := false, gated := false },
        born := m.born.push (VClock.bump (m.clocks[0]!) 0),
        scOff := so } c :=
    fun _ c h => h.fork (t := 0) hclk (by rw [← hcs]; exact hcn) (by simp) (fun _ h => h)
      (fun u hh => by
        by_cases hu' : u < 2
        · rcases h01 u hu' with rfl | rfl
          · rw [hG0L] at hh; cases hh
          · rw [hG1L] at hh; cases hh
        · rw [hXu u (by unfold ThreadId at *; omega)]; exact hh)
      (by rw [hs1]; decide) (by rw [hG0L]; decide)
      (fun u hu' _ => by
        rw [hs1] at hu'; obtain rfl : u = 0 := by unfold ThreadId at *; omega
        rw [hG0L]; decide)
  have hI := hu.cinv.stay hhS hhE rfl rfl rfl (fun _ hw _ => hw) (fun _ _ h => h) (by simp) hclk
  have hI' := FCond.Inv.out_upd (FCond.Inv.out_upd hI (t := 1) (g := gW rP 0 false 0) hG1c rfl)
    (t := 0) (g := gW rM 0 false 0) (by rw [upd1_0]; exact hG0c) rfl
  have hsat := FCond.Sated.congr (C := C) hhS
  rw [hs1] at hL' hwS hhS hwE hhE hI' hsat ⊢
  refine ⟨rfl, rfl, rX, hL', ⟨⟨⟨?_, .inr ⟨by simp [hs1], ?_,
      .inr ⟨0, by decide, false, 0, by show (upd (upd G 1 _) 0 _ 0).2.ph = _; rw [hX0]⟩,
      .inr ⟨0, by decide, false, 0, by show (upd (upd G 1 _) 0 _ 1).2.ph = _; rw [hX1]⟩,
      fun u hu' => by
        show (upd (upd G 1 _) 0 _ u).2.ph = _
        rw [hXu u hu']; exact hnone u (by unfold ThreadId at *; omega)⟩⟩, ?_,
      hu.um.rest.congr fun _ _ => rfl, hu.um.blk, hwS, hwE, fun w hw => hu.um.q w hw⟩,
    hI', hu.sinv.grow hsph hcph hcnt (fun u h => ?_) (hHB _) hclk (by simp) (fun w hw => .inl hw)
      rfl hhS, ⟨.inl (by rw [hX0]; rfl), fun u k s h => ?_, fun u h => ?_,
      fun k hk => by rw [hhE] at hk ⊢; exact hHB _ _ (hu.lg.ehb k hk),
      fun u i e h => by rw [hcph u] at h; rw [hhE]; exact hu.lg.f0 u i e h,
      fun u v hr hc' => by rw [hcph u] at hr; rw [hcph v] at hc'; exact hu.lg.rc u v hr hc',
      fun u i jr sn e h => by rw [hcph u] at h; rw [hhE]; exact hu.lg.f2 u i jr sn e h,
      fun u i jr sn e v q n h hu' hv => by
        rw [hcph u] at hu'; rw [hcph v] at hv; rw [hhE]; exact hu.lg.f3 u i jr sn e v q n h hu' hv,
      fun u i jr sn e h hs => by
        rw [hcph u] at h; rw [hhE] at hs; exact hsat.mpr (hu.lg.f4 u i jr sn e h hs),
      fun v q n h hv => by rw [hcph v] at hv; exact hsat.mpr (hu.lg.incS v q n h hv)⟩⟩⟩
  · simp only [Array.getElem?_push]; rw [ite_eq_right (by omega)]; exact h00
  · simp only [Array.getElem?_push, hs1, ↓reduceIte]; rfl
  · exact hu.um.io.fork (t := 0) (by rw [hs1]; decide) (by simp)
      (fun u hu' => hcl u (by rw [hcs]; exact hu')) (by rw [← hcs]; exact hcn) fun _ he _ => he
  · -- `pst`: no thread is in the semaphore's code
    by_cases hu' : u < 2
    · rcases h01 u hu' with rfl | rfl
      · rw [show S.ph (G 0) = (G 0).2.sp from rfl, hG0s] at h; cases h
      · rw [show S.ph (G 1) = (G 1).2.sp from rfl, hG1s] at h; cases h
    · show (upd (upd G 1 _) 0 _ u).1.ph = _; rw [hXu u (by unfold ThreadId at *; omega)]; exact hu.sinv.pst u h
  · by_cases hu' : u < 2
    · rcases h01 u hu' with rfl | rfl
      · rw [hX0] at h; cases h
      · rw [hX1] at h; cases h
    · rw [hXu u (by unfold ThreadId at *; omega),
        show (G u).2.ph = .none from hnone u (by unfold ThreadId at *; omega)] at h
      cases h
  · by_cases hu' : u < 2
    · rcases h01 u hu' with rfl | rfl
      · rw [hX0] at h; cases h
      · rw [hX1] at h; cases h
    · rw [hXu u (by unfold ThreadId at *; omega)] at h ⊢; exact hu.lg.wtx u h

/-- `main` copies its duplicable plain mode before spawning; both threads own their plain
parts. -/
theorem inv_spawn {G : ThreadId → Gh} {m m' : Mem} {c : ThreadId} {rM : Res}
    (hp : rM.Plain) (hi : (proto semOf).inv G m) (hg : G 0 = gO rM { ph := .pre })
    (hf : (Thread.fork.run { m with current := 0 }).run = some (.ok (c, m'))) :
    c = 1 ∧ m'.current = 0 ∧ ∃ rP, plain rP ∧
      (proto semOf).inv (upd (upd G 1 (gW rP 0 false 0)) 0 (gW rM 0 false 0)) m' := by
  obtain ⟨rX, hL, hU⟩ := hi
  have hL₀ : L.Inv (upd G 0 (G 0)) rX { m with current := 0 } := by
    rw [upd_same]
    exact hL.cur 0
  obtain ⟨r, ⟨r₁, rP, hd, rfl, hr₁, hpP⟩, hL'⟩ := hL₀.eupdPart (proto semOf) rfl
    (by rw [hg]; exact fun h => nomatch h) (EUpd.plain_split (P := fun r => r = L.part (G 0))
      fun r hr => by rw [hr, hg]; exact hp)
  have hrM : rM = r₁ := by rw [hr₁, hg]; rfl
  subst hrM
  have hU' := U_part (t := 0) (r := rsum rM rP) (atStop 0 hU)
  have hG' : upd G 0 (L.setPart (G 0) (rsum rM rP)) 0 = gO (rsum rM rP) { ph := .pre } := by
    rw [upd_self, hg]; rfl
  obtain ⟨hc, hcur, hi'⟩ := inv_spawnParts (semOf := semOf) hpP
    ⟨rX, by simpa only [upd_upd] using hL', hU'⟩ hG' hf
  refine ⟨hc, hcur, rP, hpP, ?_⟩
  have he : upd (upd (upd G 0 (L.setPart (G 0) (rsum rM rP))) 1 (gW rP 0 false 0))
      0 (gW rM 0 false 0) = upd (upd G 1 (gW rP 0 false 0)) 0 (gW rM 0 false 0) := by
    rw [upd_comm G _ _ (by decide : (0 : ThreadId) ≠ 1), upd_upd]
  rwa [he] at hi'

/-! ## The ends -/

/-- **A thread at the end of `semWork`** (two increments, no permit): `main` consumes the
kid's handle and waits, the kid goes to its end (`gone`). -/
theorem inv_end {G : ThreadId → Gh} {m m' : Mem} {t : ThreadId} {g : Gh} {rp : Res}
    (hi : (proto semOf).inv (upd G t (gW rp 2 false 0)) m)
    (hp : (t = 0 ∧ g = gO rp { ph := .joins }) ∨ (t = 1 ∧ g = (⟨.gone, rp, rnil⟩, { ph := .fin })))
    (hj : JoinCall 1 none g.2.ph.joiner m m') : (proto semOf).inv (upd G t g) m' := by
  obtain ⟨rX, hiL, hU⟩ := hi
  have hgc : g.2.c = .out := by rcases hp with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl
  have hgs : g.2.sp = .out := by rcases hp with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl
  have hgh : g.2.ph.holds = false := by rcases hp with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl
  have hgk : g.2.ph.count = 2 := by rcases hp with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl
  have hne : ∀ u, u ≠ t → upd G t g u = upd G t (gW rp 2 false 0) u := fun u e => by
    rw [upd_ne _ _ e, upd_ne _ _ e]
  have hheld : held (xs (upd G t g)) = held (xs (upd G t (gW rp 2 false 0))) := by
    unfold held xs
    by_cases h0 : t = 0
    · subst h0; rw [upd_self, upd_self, upd0_1, upd0_1, hgh]; rfl
    · rw [hne 0 (Ne.symm h0)]
      by_cases h1 : t = 1
      · subst h1; rw [upd_self, upd_self, hgh]; rfl
      · rw [hne 1 (Ne.symm h1)]
  have hsum : sum (xs (upd G t g)) = sum (xs (upd G t (gW rp 2 false 0))) := by
    unfold sum xs
    by_cases h0 : t = 0
    · subst h0; rw [upd_self, upd_self, upd0_1, upd0_1, hgk]; rfl
    · rw [hne 0 (Ne.symm h0)]
      by_cases h1 : t = 1
      · subst h1; rw [upd_self, upd_self, hgk]; rfl
      · rw [hne 1 (Ne.symm h1)]
  have hl := hiL.ghost (t := t) (g := g) (by rw [upd_self]; rfl)
    (by rcases hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
        · exact .inl rfl
        · exact .inr (.inl rfl))
    (by rw [upd_self]; rcases hp with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl)
    (by rcases hp with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl)
    (fun _ => hiL.ht (by rw [upd_self]; exact (by decide : LPh.out ≠ LPh.gone)))
    (fun r hR => by
      have hR' : R (fun u => (upd G t (gW rp 2 false 0) u).2) r := hR
      show R (fun u => (upd (upd G t (gW rp 2 false 0)) t g u).2) r
      rw [upd_upd, R_eq_of (Y := fun u => (upd G t (gW rp 2 false 0) u).2) hheld hsum]; exact hR')
  rw [upd_upd] at hl
  have hX : ∀ u, u ≠ t → (upd G t g u).2 = (upd G t (gW rp 2 false 0) u).2 := fun u e => by
    rw [hne u e]
  have hcph : ∀ u, (upd G t g u).2.c = (upd G t (gW rp 2 false 0) u).2.c := fun u => by
    by_cases e : u = t
    · subst e; rw [upd_self, upd_self, hgc]; rfl
    · rw [hX u e]
  have hsph : ∀ u, (upd G t g u).2.sp = (upd G t (gW rp 2 false 0) u).2.sp := fun u => by
    by_cases e : u = t
    · subst e; rw [upd_self, upd_self, hgs]; rfl
    · rw [hX u e]
  have hlph : ∀ u, (upd G t g u).1.ph ≠ .gone → (upd G t (gW rp 2 false 0) u).1.ph ≠ .gone :=
    fun u h => by
      by_cases e : u = t
      · subst e; rw [upd_self]; exact (by decide : LPh.out ≠ LPh.gone)
      · rw [hne u e] at h; exact h
  have hhold : ∀ u, (upd G t (gW rp 2 false 0) u).1.ph = .holds → (upd G t g u).1.ph = .holds :=
    fun u h => by
      by_cases e : u = t
      · subst e; rw [upd_self] at h; cases h
      · rw [hne u e]; exact h
  have hlheld : ∀ u, ((upd G t (gW rp 2 false 0) u).1.ph).held = true →
      ((upd G t g u).1.ph).held = true := fun u h => by
    by_cases e : u = t
    · subst e; rw [upd_self] at h; cases h
    · rw [hne u e]; exact h
  have hcnt : S.cnt (upd G t g) = S.cnt (upd G t (gW rp 2 false 0)) := by
    show pv (xs _) = pv (xs _); unfold pv; rw [hheld]
  have hshape := hU.um.shape
  have ht2 := (hshape.lt (u := t) (k := 2) (b := false) (s := 0)
    (by show (upd G t (gW rp 2 false 0) t).2.ph = _; rw [upd_self]; rfl))
  have hsh : Shape (xs (upd G t g)) m' := by
    obtain ⟨h0, ⟨hsz, hy0, -⟩ | ⟨hsz, h1, hm, hk, hyu⟩⟩ := hshape
    · exfalso; rw [ht2.2] at hsz; cases hsz
    refine ⟨(hj.ne (by decide)).trans h0, .inr ⟨hj.size.trans hsz, ?_, ?_, ?_, fun u hu => ?_⟩⟩
    · rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · unfold xs at h1 ⊢; rw [upd_self] at h1 ⊢; exact hj.row h1
      · rcases hj with ⟨rfl, -⟩ | ⟨h, -⟩
        · unfold xs at h1 ⊢; rw [upd1_0] at h1 ⊢; exact h1
        · cases h
    · rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inl (by show (upd G 0 _ 0).2.ph = _; rw [upd_self] <;> rfl)
      · show (upd G 1 _ 0).2.ph = .joins ∨ _
        rw [upd1_0]; have := hm; rwa [show xs (upd G 1 (gW rp 2 false 0)) 0 = (G 0).2.ph from by
          show (upd G 1 _ 0).2.ph = _; rw [upd1_0]] at this
    · rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · show (upd G 0 _ 1).2.ph = .fin ∨ _
        rw [upd0_1]; have := hk; rwa [show xs (upd G 0 (gW rp 2 false 0)) 1 = (G 1).2.ph from by
          show (upd G 0 _ 1).2.ph = _; rw [upd0_1]] at this
      · exact .inl (by show (upd G 1 _ 1).2.ph = _; rw [upd_self] <;> rfl)
    · have e : u ≠ t := by have := ht2.1; unfold ThreadId at *; omega
      show (upd G t g u).2.ph = _; rw [hne u e]; exact hyu u hu
  have hC : C.Inv L (upd G t g) m := by
    have := FCond.Inv.out_upd (t := t) (g := g) hU.cinv (by rw [upd_self]; rfl) hgc
    rwa [upd_upd] at this
  have hS : S.Inv (upd G t g) m := hU.sinv.mono hsph hcph hcnt
    (fun u h => hhold u (hU.sinv.pst u h)) (fun u h => .inl (hlheld u h))
    (fun _ => VClock.le_refl _) (fun _ h => h) rfl hlph (fun _ h => .inl h) rfl rfl
  have hLg : Lg (upd G t g) m := by
    refine hU.lg.relabel hcph rfl rfl ?_ ?_ ?_
      (fun j hj => (hU.lg.ehb j hj).mono (fun u h => .inl (hlheld u h)) (fun _ => VClock.le_refl _)
        (fun _ h => h) rfl hlph)
    · by_cases h0 : t = 0
      · subst h0; exact .inl (by rw [upd_self]; exact hgh)
      · have h1 : t = 1 := by have := ht2.1; unfold ThreadId at *; omega
        subst h1; exact .inr (by rw [upd_self]; exact hgh)
    · intro u k s h
      by_cases e : u = t
      · subst e; rw [upd_self] at h; rw [h] at hgh; cases hgh
      · rw [hne u e] at h; rw [hsum]; exact hU.lg.tot u k s h
    · intro u h
      by_cases e : u = t
      · subst e; rw [upd_self, hgs] at h; cases h
      · rw [hne u e] at h ⊢; exact hU.lg.wtx u h
  rcases hj with ⟨rfl, -⟩ | ⟨-, rec, hr, rfl⟩
  · exact ⟨rX, hl, ⟨hsh, hU.um.io, hU.um.rest, hU.um.blk, hU.um.ws, hU.um.we, hU.um.q⟩, hC, hS, hLg⟩
  · exact ⟨rX, hl.claim hr, ⟨hsh, hU.um.io.claim, hU.um.rest.claim, hU.um.blk.claim, hU.um.ws.claim,
      hU.um.we.claim, hU.um.q⟩, hC.claim, hS.claim, { hLg with ehb := hLg.ehb.claim }⟩

/-- **The kid's end** (`QKid`): it is `gone` at `fin` and spawned no thread. Its part holds no
read share (`hrp`), so `main`'s join gathers none (`FLock.Inv.join`). -/
theorem qkid {G : ThreadId → Gh} {m : Mem} {d : Nat} {rp : Res} (hrp : ∀ l, rp.shared l = none)
    (hi : (proto semOf).inv (upd G 1 (gW rp 2 false 0)) m) : (proto semOf).QKid 1 () G m d := by
  exact ⟨_, inv_end hi (.inr ⟨rfl, rfl⟩) (.same rfl), rfl, rfl, hrp⟩

/-- **`main`'s join of the kid** after `semWork`: then it takes the lock's resource back
(`FLock.Inv.take`): the count 1 and `n`, which is 4 (both threads did two increments); every
thread is joined, the `SemCounter` is block 0 and every clock is below `main`'s. -/
theorem wp_join {σ : Type} {s : σ} {G : ThreadId → Gh} {m : Mem} {n : Nat} {rp : Res}
    (hi : (proto semOf).inv (upd G 0 (gW rp 2 false 0)) m) (hcur : m.current = 0)
    {Q : Unit × σ → (ThreadId → Gh) → Mem → Nat → Prop}
    (h : ∀ k G₁ m' (own : ThreadId → Res) (rX r : Res), n = k + 1 → m'.current = 0 →
      FOwned (upd own 0 r) rX m' →
      ((fun r => r = own 0) ⋆ ((up (pts (sPtr.add (Site.so : Int)) 8 (1 : BitVec 64)) ⋆
        up (pts nPtr 4 (BitVec.ofNat 32 4))) ⋆ fun r => r = L.wordR m')) r →
      st.BlkOk m' → m'.ClocksLe → allConsumed m' → m'.threads.size = 2 → Q ((), s) G₁ m' k) :
    (proto semOf).WP 0 ((joinC 1 : CM Tgt σ Unit).run s) Q G m n := by
  have hr : m.threads[1]? = some { spawner := 0, joined := false } := by
    obtain ⟨_, -, hu⟩ := hi
    have hx : xs (upd G 0 (gW rp 2 false 0)) 0 = .work 2 false 0 := by unfold xs; rw [upd_self]; rfl
    obtain ⟨-, ⟨-, h, -⟩ | ⟨-, h, -⟩⟩ := hu.um.shape
    · rw [h] at hx; cases hx
    · rw [h, hx]; rfl
  refine WP.joinC hr (handleOpen_own hr hcur.symm rfl) (by rw [hcur]; decide) fun k hk =>
    ⟨gO rp { ph := .joins }, inv_end hi (.inl ⟨rfl, rfl⟩) (.call hr (by rw [hcur]; rfl)),
      fun G₁ m₁ hg hi₁ => ?_⟩
  obtain ⟨rX, hL, hu⟩ := hi₁
  obtain ⟨h00, ⟨-, h0, -⟩ | ⟨hs2, hr1, -⟩⟩ := hu.um.shape
  · exfalso; change (G₁ 0).2.ph = _ at h0; rw [hg] at h0; cases h0
  refine ⟨fun _ => ⟨by show (0 : Nat) < 1; decide, by rw [hs2]; decide, ⟨rfl, rfl⟩,
    joinValid_main h00 rfl (hr1.trans (by unfold xs; rw [hg]; rfl))⟩, fun hfin m' hj => ?_⟩
  have hcs : m₁.clocks.size = 2 := by rw [hL.w.csize, hs2]
  have hcl := Mem.ClocksLe.join2 hj hcs
  obtain ⟨rec, -, -, hm'⟩ := join_eq hj
  have hc' : m'.current = 0 := by rw [hm']
  have hth : m'.threads = m₁.threads.set! 1 { rec with joined := true } := by rw [hm']
  have hs2' : m'.threads.size = 2 := by rw [hth, Array.size_set!, hs2]
  -- `main` takes the kid's entire part, with its copied plain fragments
  let g := gO (rsum rp (L.own G₁ m₁ 1)) { ph := .joins }
  have hX : (fun u => (upd G₁ 0 g u).2) = fun u => (G₁ u).2 := by
    funext u
    by_cases e : u = 0
    · subst e; rw [upd_self, hg]; rfl
    · rw [upd_ne _ _ e]
  have hL' := hL.join (t := 0) (u := 1) (g := g) (by decide) (by decide) (by rw [hg]; rfl)
    hfin.1 hj (by rw [hg]; rfl) rfl rfl (fun r hR => by
      show R (fun u => (upd G₁ 0 g u).2) r
      rw [hX]; exact hR)
    (.none fun l => .inr (hL.own_unshared (by rw [show L.ph (G₁ 1) = .gone from hfin.1]; rfl)
      hfin.2.2 l))
  have hF : L.Free (upd G₁ 0 g) := by
    intro u hu'
    by_cases h0 : u = 0
    · subst h0; simp only [FLock.pl, upd_self] at hu'; cases hu'
    · by_cases h1 : u = 1
      · subst h1; simp only [FLock.pl, upd_ne _ _ (by decide : (1 : ThreadId) ≠ 0)] at hu'
        rw [show L.ph (G₁ 1) = .gone from hfin.1] at hu'; cases hu'
      · have := (hL'.w.live u (LPh.ne_gone_of_held hu')).1
        rw [hs2'] at this; unfold ThreadId at *; omega
  have hall : ∀ u < m'.threads.size, VClock.le (m'.clocks[u]!) (m'.clocks[0]!) = true :=
    fun u hu' => by
      have := hcl u (by rw [hL'.w.csize]; exact hu'); rwa [hc'] at this
  obtain ⟨rL, hR, hsep, ho⟩ := hL'.take (t := 0) hF
    (by rw [upd_self]; exact (by decide : LPh.out ≠ LPh.gone)) hall
    (.of_R fun _ => R_unshared _)
  have hR4 : (up (pts (sPtr.add (Site.so : Int)) 8 (1 : BitVec 64)) ⋆ up
    (pts nPtr 4 (BitVec.ofNat 32 4))) rL := by
    have hR' : R (fun u => (upd G₁ 0 g u).2) rL := hR
    rw [hX] at hR'
    have hh : held (fun u => (G₁ u).2.ph) = false := by
      show ((G₁ 0).2.ph.holds || (G₁ 1).2.ph.holds) = false
      rw [hg, hfin.2.1]; rfl
    have h4 : sum (fun u => (G₁ u).2.ph) = 4 := by
      show (G₁ 0).2.ph.count + (G₁ 1).2.ph.count = 4
      rw [hg, hfin.2.1]; rfl
    change (up (pts (sPtr.add (Site.so : Int)) 8 (pv fun u => (G₁ u).2.ph)) ⋆ Pool fun u =>
      (G₁ u).2.ph) rL at hR'
    unfold pv Pool at hR'; rw [hh, h4] at hR'; exact hR'
  refine h k G₁ m' _ rX _ hk hc' ho (sep_mono_right (fun _ h => sep_mono_left
    (fun r (h : r = rL) => by subst h; exact hR4) h) hsep) (blk_of hL' hu.um.rest) hcl
    (allConsumed_join hj fun i hi hne => ⟨_, by
      obtain rfl : i = 0 := by unfold ThreadId at *; omega
      exact h00, rfl⟩) hs2'

/-- The block before the start (`StructLo.BlkOk.of_fowned`), at the head's offset as `main` allocates
it. -/
theorem blk_start {o : Nat} (hso : Site.so = o) {own : ThreadId → Res} {r rO : Res} {m : Mem}
    {t : ThreadId} {P R : FAssn} (ho : FOwned (upd own t r) rO m) (hp : P r)
    (hu : EUpd P (R ⋆ bext StructSite.b (o + 32) .stack)) (hc : m.current = t)
    (ht : t < m.threads.size) : st.BlkOk m := by
  subst hso; exact StructLo.BlkOk.of_fowned ho hp hu hc ht

/-- A field pointer of the `SemCounter` from its live block alone (`main`, after the join). -/
theorem projB {m : Mem} (hb : st.BlkOk m) {k : Nat} (hk : k ≤ Site.so + 32) :
    (ptrProject sPtr (·.add k)).run m = pure (sPtr.add k, m) :=
  StructLo.proj hb hk

/-- The semaphore's pointer, as the code makes it (`objPtr`). -/
theorem objI {G : ThreadId → Gh} {m : Mem} (hi : (proto semOf).inv G m) :
    (objPtr Site.so sPtr).run m = pure (sPtr.add (Site.so : Int), m) :=
  objPtr_run (projI hi (Nat.le_add_right _ _))

/-- **The `io` of a call** by a thread in `semWork`: read from the `SemCounter`
(`FLock.Fits.wp_readIo`), or none (`ioOf`). -/
theorem wp_ioAt {G : ThreadId → Gh} {t : ThreadId} {rp : Res} {k s : Nat} {b : Bool} {m : Mem}
    {d : Nat} {Q : Io → (ThreadId → Gh) → Mem → Nat → Prop}
    (hi : (proto semOf).inv (upd G t (gW rp k b s)) m) (hc : m.current = t)
    (h : ∀ m', m'.current = t → (proto semOf).inv (upd G t (gW rp k b s)) m' → Q ⟨⟩ G m' d) :
    (proto semOf).WP t (ConcM.liftMem (ioOf Site.so sPtr) : ConcM Tgt Io) Q G m d := by
  rcases Site.so_ok with e | e
  · rw [ioOf_none e]
    exact WP.pure' (h m hc hi)
  rw [ioOf_some e]
  exact (fits (semOf := semOf)).wp_readIo st (a := 8) e (Nat.dvd_refl 8)
    (fun _ _ _ hu => hu.um.rest.ioPart) (fun _ _ _ hu => hu.um.io)
    (fun _ _ _ hu ht _ hcs => U_rec hu hcs rfl ht (Nat.le_of_eq e.symm)) (hi := hi)
    (hc := hc) (hg := by rw [upd_self]; nofun) (h := fun m' hc' _ hi' => h m' hc' hi')

end SemCounter
end Zig
