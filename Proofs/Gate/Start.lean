import Proofs.Gate.Ops

/-!
# The start of `gatePair`'s protocol

`main`, before its spawns, owns the `Gate` after its stores (`inv_start`, `inv_of_box`): it gives
`io` and the condition's two words to the protocol's rest (`FOwned.give`; the words' bytes are then
read as their cells, `StructLo.Rest`), and the mutex with `n` and `open` to the lock
(`FLock.Inv.make`). The condition starts with every thread out of its code (`FCond.Inv.start`).
`main`'s two spawns (`inv_spawn`) add waiter 1, then waiter 2, at `lk` with a copy of `main`'s
plain mode (`Shape`: one thread, two, three). Once for every layout.
-/

namespace Zig
namespace Gate

open Conc Conc.Proto Full Full.FAssn StructLo

variable {Lo : Layout} {Tgt : Type} {kidOf : Tgt → Option Ptr}

/-- No thread at the start. -/
def G0 : ThreadId → Gh := fun _ => (⟨.gone, rnil, rnil⟩, {})

/-- `A`, aligned for the `Gate`, is 4-aligned. -/
theorem mod4 {A : Nat} (hA : A % Lo.align = 0) : A % 4 = 0 := by
  have h := Nat.mod_mod_of_dvd A Lo.ok.2.2.2.2.2.2.2.2.2
  rw [hA] at h; omega

/-- `R` reads `main`'s `open` and the waiters' counts only. -/
theorem R_eqc {Y Y' : ThreadId → X} (h0 : (Y' 0).ph.hasOpen = (Y 0).ph.hasOpen)
    (h1 : (Y' 1).ph.counted = (Y 1).ph.counted) (h2 : (Y' 2).ph.counted = (Y 2).ph.counted) :
    R Lo Y' = R Lo Y := by
  unfold R nOf; rw [h0, h1, h2]

/-- **Before the spawns**: `main` owns the `Gate` after its stores: its part `rM`, `n = 0` (`rN`),
`open = false` (`rO`), the mutex `0` (`rW`), the condition's two words `0` (`rB`) and `io` with
the `Gate`'s extent (`rIO`). It gives `rB` and `rIO` to the protocol's rest and `rN`, `rO`, `rW`
to the lock, and keeps `rM`. -/
theorem inv_start {m : Mem} {own : ThreadId → Res} {A : Nat} {wb : Array Byte}
    {rM rN rO rW rB rIO : Res}
    (ho : FOwned (upd own 0 (rsum (rsum rM (rsum (rsum rN rO) rW)) (rsum rB rIO))) rnil m)
    (hown : ∀ u, u ≠ 0 → own u = rnil)
    (hd : FHeap.Disjoint (rsum rM (rsum (rsum rN rO) rW)).heap (rsum rB rIO).heap)
    (hdM : FHeap.Disjoint rM.heap (rsum (rsum rN rO) rW).heap)
    (hdRW : FHeap.Disjoint (rsum rN rO).heap rW.heap) (hdNO : FHeap.Disjoint rN.heap rO.heap)
    (hdB : FHeap.Disjoint rB.heap rIO.heap) (hIO : Lo.st.IoRest rIO)
    (hW : up (bytesAt (sPtr.add Lo.mo) A Lo.size .stack (Enc.encode (0 : BitVec 32))) rW)
    (hB : up (bytesAt (sPtr.add Lo.so) A Lo.size .stack wb) rB)
    (hN : up (bytesAt (sPtr.add Lo.no) A Lo.size .stack (Enc.encode (0 : BitVec 32))) rN)
    (hO : up (bytesAt (sPtr.add Lo.oo) A Lo.size .stack (Enc.encode false)) rO)
    (hwb : wb.size = 8) (hw0 : wb.extract 0 4 = Enc.encode (0 : BitVec 32))
    (hw1 : wb.extract 4 8 = Enc.encode (0 : BitVec 32))
    (hA : A % Lo.align = 0) (hth : m.threads = #[{ spawner := 0, joined := true }])
    (hat : m.atomics = #[]) (hq : m.waiters = #[]) :
    (proto Lo kidOf).inv (upd G0 0 (gO rM { ph := .pre })) m := by
  obtain ⟨hio, hmo, hso, hno, hoo, hm4, hs4', hn4, hal0, hal4⟩ := Lo.ok
  have h1 : m.threads.size = 1 := by rw [hth]; rfl
  have ht : 0 < m.threads.size := by rw [h1]; decide
  have hA4 := mod4 hA
  obtain ⟨A', bs, hA', hbs, hdec, hio'⟩ := hIO
  -- the `Gate`'s block and bytes
  have hP : (((fun r => r = rM) ⋆ ((up (bytesAt (sPtr.add Lo.no) A Lo.size .stack
      (Enc.encode (0 : BitVec 32))) ⋆ up (bytesAt (sPtr.add Lo.oo) A Lo.size .stack
      (Enc.encode false))) ⋆ up (bytesAt (sPtr.add Lo.mo) A Lo.size .stack
      (Enc.encode (0 : BitVec 32))))) ⋆ (up (bytesAt (sPtr.add Lo.so) A Lo.size .stack wb) ⋆
      (up (bytesAt sPtr A' Lo.size .stack bs) ⋆ bext 0 Lo.size .stack)))
      (upd own 0 (rsum (rsum rM (rsum (rsum rN rO) rW)) (rsum rB rIO)) 0) := by
    rw [upd_self]
    exact ⟨_, _, hd, rfl, ⟨_, _, hdM, rfl, rfl, ⟨_, _, hdRW, rfl, ⟨_, _, hdNO, rfl, hN, hO⟩, hW⟩⟩,
      ⟨_, _, hdB, rfl, hB, hio'⟩⟩
  have hPW := hP
  have hPB := hP
  have eW : (((fun r => r = rM) ⋆ ((up (bytesAt (sPtr.add Lo.no) A Lo.size .stack
      (Enc.encode (0 : BitVec 32))) ⋆ up (bytesAt (sPtr.add Lo.oo) A Lo.size .stack
      (Enc.encode false))) ⋆ up (bytesAt (sPtr.add Lo.mo) A Lo.size .stack
      (Enc.encode (0 : BitVec 32))))) ⋆ (up (bytesAt (sPtr.add Lo.so) A Lo.size .stack wb) ⋆
      (up (bytesAt sPtr A' Lo.size .stack bs) ⋆ bext 0 Lo.size .stack))) =
      ((up (bytesAt (sPtr.add Lo.mo) A Lo.size .stack (Enc.encode (0 : BitVec 32))) ⋆
        bext 0 Lo.size .stack) ⋆ (((fun r => r = rM) ⋆ (up (bytesAt (sPtr.add Lo.no) A Lo.size
        .stack (Enc.encode (0 : BitVec 32))) ⋆ up (bytesAt (sPtr.add Lo.oo) A Lo.size .stack
        (Enc.encode false)))) ⋆ (up (bytesAt (sPtr.add Lo.so) A Lo.size .stack wb) ⋆
        up (bytesAt sPtr A' Lo.size .stack bs)))) := by ac_rfl
  have eB : (((fun r => r = rM) ⋆ ((up (bytesAt (sPtr.add Lo.no) A Lo.size .stack
      (Enc.encode (0 : BitVec 32))) ⋆ up (bytesAt (sPtr.add Lo.oo) A Lo.size .stack
      (Enc.encode false))) ⋆ up (bytesAt (sPtr.add Lo.mo) A Lo.size .stack
      (Enc.encode (0 : BitVec 32))))) ⋆ (up (bytesAt (sPtr.add Lo.so) A Lo.size .stack wb) ⋆
      (up (bytesAt sPtr A' Lo.size .stack bs) ⋆ bext 0 Lo.size .stack))) =
      ((up (bytesAt (sPtr.add Lo.so) A Lo.size .stack wb) ⋆ bext 0 Lo.size .stack) ⋆
        (((fun r => r = rM) ⋆ (up (bytesAt (sPtr.add Lo.no) A Lo.size
        .stack (Enc.encode (0 : BitVec 32))) ⋆ up (bytesAt (sPtr.add Lo.oo) A Lo.size .stack
        (Enc.encode false)))) ⋆ (up (bytesAt (sPtr.add Lo.mo) A Lo.size .stack
        (Enc.encode (0 : BitVec 32))) ⋆ up (bytesAt sPtr A' Lo.size .stack bs)))) := by ac_rfl
  rw [eW] at hPW
  rw [eB] at hPB
  have hs4 : (Enc.encode (0 : BitVec 32)).size = 4 := LawfulEnc.size_encode _
  obtain ⟨blk, hblk, hl, hAd, hS, hK, hxW⟩ :=
    ho.bytesOf ht (rfl : (sPtr.add Lo.mo).block = some 0) (by rw [hs4]; decide) hPW
  obtain ⟨blk', hblk', -, -, -, -, hxB⟩ :=
    ho.bytesOf ht (rfl : (sPtr.add Lo.so).block = some 0) (by rw [hwb]; decide) hPB
  rw [hblk] at hblk'; cases hblk'
  rw [off_add, hs4] at hxW
  rw [off_add, hwb] at hxB
  -- each access to a byte of `main`'s part happened before `main`
  have hown0 : ∀ e ∈ m.footprint, e.Touches (upd own 0 (rsum (rsum rM (rsum (rsum rN rO) rW))
      (rsum rB rIO)) 0).excl → AllLe m e.clock :=
    fun e he htc => allLe_of_one h1 ((ho.owns 0 ht).1 e he (.inl htc))
  have hBin : ∀ l, rB.heap l ≠ none ↔ Lo.CW l := fun l => by
    rw [up_bytesAt_some hB rfl l, off_add, hwb]; rfl
  have hIOoff : ∀ l, Lo.CW l → rIO.heap l = none := fun l hl =>
    (hdB l).resolve_left ((hBin l).mpr hl)
  -- the two words
  have hword : ∀ k, k ≤ 4 → blk.bytes.extract (Lo.so + k) (Lo.so + k + 4) = wb.extract k (k + 4) :=
    fun k hk => by
      rw [← hxB, Array.extract_extract]; congr 1 <;> omega
  have hwi : ∀ W : Word 32 4, W.b = 0 → Lo.so ≤ W.o → W.o + 4 ≤ Lo.so + 8 → W.o % 4 = 0 →
      wb.extract (W.o - Lo.so) (W.o - Lo.so + 4) = Enc.encode (0 : BitVec 32) →
      W.Ok m ∧ (W.hist m).size = 1 ∧ (W.hist m)[0]!.Val (0 : BitVec 32) ∧
        ∀ c, VClock.le (W.hist m)[0]!.clock c = true := fun W hb h1' h2' h4 he =>
    word_init hb (by rw [hAd]; omega) (by rw [hS]; omega) hblk hl hK hat
      (by
        have := hword (W.o - Lo.so) (by omega)
        rw [show Lo.so + (W.o - Lo.so) = W.o by omega] at this
        rw [this, he]; exact intOfBytes_rmw 0)
      (fun e he' hh => hown0 e he' (Word.touches_of hh fun x a b => by
        rw [hb, upd_self]
        exact Res.excl_of_heap (rsum_heap_ne_r (rsum_heap_ne_l ((hBin _).mpr ⟨rfl, by omega, by omega⟩)))))
  obtain ⟨hwsOk, hwsz, hwsv, hwsc⟩ := hwi Lo.WS rfl (Nat.le_refl _) (by simp [Layout.WS])
    hs4' (by simp [Layout.WS]; exact hw0)
  obtain ⟨hweOk, hwez, hwev, -⟩ := hwi Lo.WE rfl (by simp [Layout.WE]) (by simp [Layout.WE])
    (by simp [Layout.WE]; omega) (by simp [Layout.WE]; exact hw1)
  -- the mutex holds 0
  have h0 : (L Lo).U32 m 0 := by
    show (intOfBytes 32 (curBytes m 0 Lo.mo 4)).run = _
    unfold curBytes; rw [hblk]
    simp only [Option.map_some, Option.getD_some]
    rw [hxW]; exact intOfBytes_rmw 0
  -- the rest: `rB` and `rIO`; read `rB` as the words' cells
  have ho' := ho.give (t := 0) ht (by rw [upd_self]) hd
  rw [upd_upd, rsum_rnil] at ho'
  have ho'' : FOwned (upd own 0 (rsum rM (rsum (rsum rN rO) rW)))
      (rsum (cellsAt Lo.CW m) rIO) m := by
    have hBoff : ∀ l, ¬ Lo.CW l → rB.heap l = none := fun l hb => by
      cases e : rB.heap l with
      | none => rfl
      | some _ => exact absurd ((hBin l).mp (by rw [e]; simp)) hb
    refine ho'.congrRestU (fun l => ?_) (fun l fc' hl => ?_) ?_ ?_
    · by_cases hb : Lo.CW l
      · obtain ⟨fc, hfc⟩ := Option.ne_none_iff_exists'.mp ((hBin l).mpr hb)
        have := ho'.rest_cell (l := l) (fc := fc) (by simp [FHeap.union_apply, hfc])
        simp only [FHeap.union_apply, cellsAt_of hb, hIOoff l hb, hfc, Option.or_none]
        cases e : m.heap l with
        | none => rw [e] at this; cases this
        | some c => rw [e] at this; simpa [Cell.norm] using this
      · simp [FHeap.union_apply, cellsAt_none hb, hBoff l hb]
    · by_cases hb : Lo.CW l
      · simp only [FHeap.union_apply, cellsAt_of hb, hIOoff l hb, Option.or_none,
          Option.map_eq_some_iff] at hl
        obtain ⟨c, -, rfl⟩ := hl
        exact .inl rfl
      · simp only [FHeap.union_apply, cellsAt_none hb, Option.none_or] at hl
        exact .inr ⟨fc', by simp [FHeap.union_apply, hBoff l hb, hl], rfl⟩
    · simp [cellsAt, hB.2.1, Know.none_union]
    · simp [cellsAt, hB.2.2]
  have hGu : ∀ u, u ≠ 0 → upd G0 0 (gO rM { ph := .pre }) u = G0 u := fun u h => upd_ne _ _ h
  have hX0 : (upd G0 0 (gO rM { ph := .pre }) 0).2 = { ph := .pre } := by rw [upd_self]; rfl
  have hXu : ∀ u, u ≠ 0 → (upd G0 0 (gO rM { ph := .pre }) u).2 = {} := fun u h => by
    rw [hGu u h]; rfl
  have hc : ∀ u, (upd G0 0 (gO rM { ph := .pre }) u).2.c = .out := fun u => by
    by_cases h : u = 0
    · subst h; rw [hX0]
    · rw [hXu u h]
  have hjf : ∀ u, joinedB m u = false := fun u => by
    unfold joinedB; rw [hth]; rcases u with _ | u <;> simp
  have hI := FCond.Inv.start (C := C Lo) (L := L Lo) hwsz hwsv hwez hwev hc hq
  have hBk : Lo.mo + 4 ≤ blk.bytes.size := by rw [hS]; omega
  refine ⟨rsum (cellsAt Lo.CW m) rIO, FLock.Inv.make (t := 0) (rL := rsum rN rO) (rW := rW) ho''
    rfl ht (fun u hu => ?_) (by rw [upd_self, upd_self]; rfl) (by rw [upd_self]; exact hdM) hdRW
    (fun l => ?_) hW.2.1 hW.2.2 (fun u => ?_) (fun u => ?_) ?_
    ⟨blk, hblk, hl, hBk, by show (blk.addr + Lo.mo) % 4 = 0; rw [hAd]; omega, by rw [hK]; decide,
      by rw [hK]; simp [BlockKind.mappedLo]⟩
    h0 (by rw [hat]; simp) (LockWord.waiters_empty hq)
    ((allLe_of_one h1 (VClock.le_refl _)).on _), ?_⟩
  · rw [upd_ne _ _ hu, hown u hu]
    unfold FLock.own; rw [hGu u hu]; split <;> simp [G0, FLock.prod, rnil_rsum]
  · rw [up_bytesAt_some hW rfl l, off_add, hs4]
    show _ ↔ l.1 = 0 ∧ Lo.mo ≤ l.2 ∧ l.2 < Lo.mo + 4
    rfl
  · by_cases hu : u = 0
    · subst hu; rw [upd_self]; exact .inl ⟨.inl rfl, ht, rfl⟩
    · rw [hGu u hu]; exact .inr rfl
  · by_cases hu : u = 0
    · subst hu; rw [upd_self]; rfl
    · rw [hGu u hu]; rfl
  · -- `n = 0`, `open = false`
    show R Lo (fun u => (upd G0 0 (gO rM { ph := .pre }) u).2) (rsum rN rO)
    have e : R Lo (fun u => (upd G0 0 (gO rM { ph := .pre }) u).2) =
        (up (pts (sPtr.add Lo.no) 4 (0 : BitVec 32)) ⋆ up (pts (sPtr.add Lo.oo) 1 false)) := by
      simp only [R, nOf, hX0, hXu 1 (by decide), hXu 2 (by decide)] <;> rfl
    rw [e]
    exact ⟨rN, rO, hdNO, rfl,
      ⟨⟨A, Lo.size, .stack, Enc.encode (0 : BitVec 32), by rw [off_add]; omega,
        LawfulEnc.size_encode _, LawfulEnc.decode_encode _, hN.1, by decide⟩, hN.2.1, hN.2.2⟩,
      ⟨⟨A, Lo.size, .stack, Enc.encode false, Nat.mod_one _, LawfulEnc.size_encode _,
        LawfulEnc.decode_encode _, hO.1, by decide⟩, hO.2.1, hO.2.2⟩⟩
  · refine ⟨⟨by rw [hth]; rfl, .inl ⟨h1, hX0, fun u hu => hXu u (by unfold ThreadId at *; omega)⟩⟩,
      fun e he hr => .inr fun u hu => ?_, ⟨rIO, ⟨A', bs, hA', hbs, hdec, hio'⟩, hIOoff, rfl⟩,
      ⟨blk, hblk, hl, hS, hK⟩, hwsOk, hweOk, hI, (by rw [hc]; rfl),
      fun h => (by rw [hX0] at h; cases h),
      fun _ => hwez, ?_, fun u h => (by rw [hc u] at h; cases h), fun _ j hj _ => .inl ?_,
      fun n h => (by rw [hX0] at h; cases h), fun h => (by rw [hX0] at h; cases h),
      fun w hw => by simp [hq] at hw, fun u h => absurd (hc u) h,
      fun u => iff_of_false (by rw [hjf u]; exact Bool.false_ne_true)
        (fun h => by
          rw [hX0] at h; exact absurd (Nat.le_trans h.1 h.2) (Nat.not_succ_le_zero 0)),
      fun u h => absurd h (by rw [hjf u]; exact Bool.false_ne_true)⟩
    · -- every access to `io` happened before `main`, which owned it
      obtain rfl : u = 0 := by rw [h1] at hu; omega
      have hx : rIO.heap (e.block, e.off) ≠ none := by
        obtain ⟨r₁, r₂, hd₁, rfl, h₁, -⟩ := hio'
        exact rsum_heap_ne_l (b := r₂) ((up_bytesAt_some h₁ rfl (e.block, e.off)).mpr
          ⟨hr.1, by simp [sPtr], by simp [sPtr, hbs]; exact hr.2.2⟩)
      refine (ho.owns 0 ht).1 e he (.inl ⟨e.off, Nat.le_refl _, by have := hr.2.1; omega, ?_⟩)
      rw [upd_self]
      exact Res.excl_of_heap (rsum_heap_ne_r (rsum_heap_ne_r hx))
    · -- the window: the epoch's one write, `main` out of the condition, no waiter
      obtain ⟨T, -, hw, -⟩ := hI.cnt
      have := nreg_le (Lo := Lo) (G := upd G0 0 (gO rM { ph := .pre }))
        (fun u hr => by rw [hc u] at hr; cases hr) T
      rw [hwez, hc 0]
      simp only [CPh.incQ, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      omega
    · -- the state's first write: at no clock
      have hj1 : j < 1 := by have h2 : j < (Lo.WS.hist m).size := hj; rwa [hwsz] at h2
      obtain rfl : j = 0 := by omega
      exact hwsc _

/-- The pieces of the `Gate`'s bytes after `main`'s stores (`inv_start`, `inv_of_box`). -/
theorem sep_gate {I W B N O P b pl : FAssn} {r : Res}
    (h : (((I ⋆ (W ⋆ (B ⋆ (N ⋆ (O ⋆ P))))) ⋆ b) ⋆ pl) r) :
    (((P ⋆ pl) ⋆ ((N ⋆ O) ⋆ W)) ⋆ (B ⋆ (I ⋆ b))) r := by
  have e : (((I ⋆ (W ⋆ (B ⋆ (N ⋆ (O ⋆ P))))) ⋆ b) ⋆ pl) =
      (((P ⋆ pl) ⋆ ((N ⋆ O) ⋆ W)) ⋆ (B ⋆ (I ⋆ b))) := by
    ac_rfl
  rw [e] at h; exact h

/-- **The `Gate`'s bytes after `main`'s stores**, in the pieces of `inv_start` (a layout whose
parts follow each other: `io`, the mutex, the two words, `n`, `open`, the padding). -/
theorem gate_split {r : Res} {A : Nat} {bs : Array Byte} (hs : bs.size = Lo.size)
    (hc : Lo.io = Lo.mo ∧ Lo.mo + 4 = Lo.so ∧ Lo.so + 8 = Lo.no ∧ Lo.no + 4 = Lo.oo)
    (h : up (bytesAt sPtr A Lo.size .stack bs) r) :
    (up (bytesAt sPtr A Lo.size .stack (bs.extract 0 Lo.io)) ⋆
      (up (bytesAt (sPtr.add Lo.mo) A Lo.size .stack (bs.extract Lo.mo (Lo.mo + 4))) ⋆
      (up (bytesAt (sPtr.add Lo.so) A Lo.size .stack (bs.extract Lo.so (Lo.so + 8))) ⋆
      (up (bytesAt (sPtr.add Lo.no) A Lo.size .stack (bs.extract Lo.no (Lo.no + 4))) ⋆
      (up (bytesAt (sPtr.add Lo.oo) A Lo.size .stack (bs.extract Lo.oo (Lo.oo + 1))) ⋆
       up (bytesAt (sPtr.add (Lo.oo + 1)) A Lo.size .stack
        (bs.extract (Lo.oo + 1) Lo.size))))))) r := by
  obtain ⟨h1, h2, h3, h4⟩ := hc
  have hok := Lo.ok
  have h0 := up_sep ⟨bytesAt_split h.1 (k := Lo.io) (by omega), h.2⟩
  rw [hs] at h0
  refine sep_mono_right (fun _ hr => ?_) h0
  rw [h1] at hr
  refine sep_mono_right (fun _ hr => ?_) (split_at hr (b := Lo.mo + 4) (by omega) (by omega)
    (by omega))
  rw [h2] at hr
  refine sep_mono_right (fun _ hr => ?_) (split_at hr (b := Lo.so + 8) (by omega) (by omega)
    (by omega))
  rw [h3] at hr
  refine sep_mono_right (fun _ hr => ?_) (split_at hr (b := Lo.no + 4) (by omega) (by omega)
    (by omega))
  rw [h4] at hr
  exact split_at hr (b := Lo.oo + 1) (by omega) (by omega) (by omega)

/-- **Before the spawns**: `main` owns the `Gate` after its stores (the bytes `bs`, whose mutex,
two words, `n` and `open` are 0 and `false`), with its extent, and the plain mode. The protocol's
invariant holds with `main`'s part the padding and the plain mode (`Res.Plain`: its sync waits may
use stack blocks, `CondImpl.wait_wp`). -/
theorem inv_of_box {m : Mem} {r : Res} {A : Nat} {bs : Array Byte}
    (ho : FOwned (upd (fun _ => rnil) 0 r) rnil m)
    (hF : ((up (bytesAt sPtr A Lo.size .stack bs) ⋆ bext 0 Lo.size .stack) ⋆ plain) r)
    (hs : bs.size = Lo.size)
    (hc : Lo.io = Lo.mo ∧ Lo.mo + 4 = Lo.so ∧ Lo.so + 8 = Lo.no ∧ Lo.no + 4 = Lo.oo)
    (hW : bs.extract Lo.mo (Lo.mo + 4) = Enc.encode (0 : BitVec 32))
    (hS : bs.extract Lo.so (Lo.so + 4) = Enc.encode (0 : BitVec 32))
    (hE : bs.extract (Lo.so + 4) (Lo.so + 8) = Enc.encode (0 : BitVec 32))
    (hN : bs.extract Lo.no (Lo.no + 4) = Enc.encode (0 : BitVec 32))
    (hO : bs.extract Lo.oo (Lo.oo + 1) = Enc.encode false)
    (hIo : Lo.io = Enc.size Io → bs.extract 0 Lo.io = Enc.encode (⟨⟩ : Io))
    (hA : A % Lo.align = 0) (hth : m.threads = #[{ spawner := 0, joined := true }])
    (hat : m.atomics = #[]) (hq : m.waiters = #[]) :
    ∃ rM, rM.Plain ∧ (proto Lo kidOf).inv (upd G0 0 (gO rM { ph := .pre })) m := by
  have hok := Lo.ok
  obtain ⟨_, _, hd, rfl, ⟨rM, _, hdM, rfl, hpM, ⟨_, rW, hdRW, rfl, ⟨rN, rO, hdNO, rfl, hN₁, hO₁⟩,
    hW₁⟩⟩, ⟨rB, rIO, hdB, rfl, hB₁, hIO⟩⟩ :=
    sep_gate (sep_mono_left (fun _ h => sep_mono_left (fun _ h => gate_split hs hc h) h) hF)
  refine ⟨rM, Res.plain_of_sep hpM, ?_⟩
  rw [hW] at hW₁; rw [hN] at hN₁; rw [hO] at hO₁
  have hsz : (bs.extract Lo.so (Lo.so + 8)).size = 8 := by simp; omega
  have hx : ∀ k, k ≤ 4 → (bs.extract Lo.so (Lo.so + 8)).extract k (k + 4) =
      bs.extract (Lo.so + k) (Lo.so + k + 4) := fun k hk => by
    rw [Array.extract_extract]; congr 1 <;> omega
  exact inv_start (own := fun _ => rnil) ho (fun _ _ => rfl) hd hdM hdRW hdNO hdB
    ⟨A, _, hA, by show _ = Lo.io; simp; omega, fun h => by rw [hIo h]; exact LawfulEnc.decode_encode _, hIO⟩
    hW₁ hB₁ hN₁ hO₁ hsz (by rw [hx 0 (by omega)]; exact hS)
    (by rw [hx 4 (by omega)]; exact hE) hA hth hat hq

/-! ## `main`'s spawns -/

/-- **A spawn after the parent's caller part has been split**: the first (`main` at `pre`, the
new thread 1, `main` to `one`) or the second (`main` at `one`, the new thread 2, `main` to
`run`). The child gets the copied plain resource; `main` keeps its part. -/
theorem inv_spawnParts {G : ThreadId → Gh} {m m' : Mem} {c k : ThreadId} {rM rP : Res}
    {p₀ p₁ : Ph} (hk : (k = 1 ∧ p₀ = .pre ∧ p₁ = .one) ∨ (k = 2 ∧ p₀ = .one ∧ p₁ = .run))
    (hP : plain rP) (hi : (proto Lo kidOf).inv G m) (hg : G 0 = gO (rsum rM rP) { ph := p₀ })
    (hf : (Thread.fork.run { m with current := 0 }).run = some (.ok (c, m'))) :
    c = k ∧ m'.current = 0 ∧
      (proto Lo kidOf).inv (upd (upd G k (gO rP { ph := .lk })) 0 (gO rM { ph := p₁ })) m' := by
  obtain ⟨rX, hL, hu⟩ := hi
  have hG0 : (G 0).2 = { ph := p₀ } := congrArg Prod.snd hg
  have hk1 : 1 ≤ k ∧ k ≤ 2 := by rcases hk with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
  have hp₀ : p₀.preLock = true ∧ p₀.bcd = false ∧ p₀.hasOpen = false := by
    rcases hk with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> decide
  have hp₁ : p₁.preLock = true ∧ p₁ ≠ .hl ∧ p₁ ≠ .jn ∧ p₁.hasOpen = false := by
    rcases hk with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> decide
  -- the shape before: `k` threads, none from `k` on
  have hsk : m.threads.size = k ∧ ∀ u, k ≤ u → (G u).2 = {} := by
    obtain ⟨-, ⟨hs, hy0, hy⟩ | ⟨hs, hy0, -, hy⟩ | ⟨-, -, h2, h3, -⟩⟩ := hu.shape
    · rcases hk with ⟨rfl, -, -⟩ | ⟨-, rfl, -⟩
      · exact ⟨hs, hy⟩
      · exfalso; change (G 0).2 = _ at hy0; rw [hG0] at hy0; cases hy0
    · rcases hk with ⟨-, rfl, -⟩ | ⟨rfl, -, -⟩
      · exfalso; change (G 0).2.ph = _ at hy0; rw [hG0] at hy0; cases hy0
      · exact ⟨hs, hy⟩
    · exfalso; rcases hk with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩
      · exact h2 (by change (G 0).2.ph = _; rw [hG0])
      · exact h3 (by change (G 0).2.ph = _; rw [hG0])
  obtain ⟨hsz, hnone⟩ := hsk
  have hcs : m.clocks.size = m.threads.size := hL.w.csize
  have hGk : (G k).2 = {} := hnone k (Nat.le_refl _)
  have ht0 : 0 < m.threads.size := by unfold ThreadId at *; omega
  obtain ⟨hwS, hhS⟩ := hu.ws.fork_native (t := 0) (gt := false) ht0 hcs hf
  obtain ⟨hwE, hhE⟩ := hu.we.fork_native (t := 0) (gt := false) ht0 hcs hf
  have hjB : joinedB m' = joinedB m := joinedB_fork (gt := false) hf
  have hfork := hf
  change ((Thread.forkWith false).run { m with current := 0 }).run = some (.ok (c, m')) at hfork
  rw [Proto.forkWith_run] at hfork
  simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at hfork
  have hL' := hL.fork (t := 0) (g₁ := gO rM { ph := p₁ }) (g₀ := gO rP { ph := .lk })
    (by rw [hg]; rfl) hf (by rw [hg]; rfl)
    (by rw [part_gO, part_gO, (plain_ghost hP).1]; exact FHeap.disjoint_empty _) rfl rfl
    rfl rfl fun r hR => by
      rw [← hfork.1]
      have hR' : R Lo (fun u => (G u).2) r := hR
      show R Lo (fun u => (upd (upd G m.threads.size (gO rP { ph := .lk })) 0
        (gO rM { ph := p₁ }) u).2) r
      rw [hsz, R_eqc (Y := fun u => (G u).2)]
      · exact hR'
      · show (upd (upd G k _) 0 (gO rM { ph := p₁ }) 0).2.ph.hasOpen = (G 0).2.ph.hasOpen
        rw [upd_self, hG0]; exact hp₁.2.2.2.trans hp₀.2.2.symm
      · show (upd (upd G k (gO rP { ph := .lk })) 0 _ 1).2.ph.counted = (G 1).2.ph.counted
        rw [upd_ne _ _ (by decide : (1 : ThreadId) ≠ 0)]
        by_cases e : (1 : ThreadId) = k
        · rw [← e, upd_self, show (G 1).2 = {} from e ▸ hGk]; rfl
        · rw [upd_ne _ _ e]
      · show (upd (upd G k (gO rP { ph := .lk })) 0 _ 2).2.ph.counted = (G 2).2.ph.counted
        rw [upd_ne _ _ (by decide : (2 : ThreadId) ≠ 0)]
        by_cases e : (2 : ThreadId) = k
        · rw [← e, upd_self, show (G 2).2 = {} from e ▸ hGk]; rfl
        · rw [upd_ne _ _ e]
  obtain ⟨rfl, rfl⟩ := hfork
  rw [hsz] at hL' ⊢
  refine ⟨rfl, rfl, ?_⟩
  have hclk := clk_fork (cs := m.clocks) (t := 0) (by rw [hcs]; exact ht0)
  -- the new ghost values
  have hGk0 : ∀ u, u ≠ 0 → upd (upd G k (gO rP { ph := .lk })) 0 (gO rM { ph := p₁ }) u =
      upd G k (gO rP { ph := .lk }) u := fun u h => upd_ne _ _ h
  have hX0 : (upd (upd G k (gO rP { ph := .lk })) 0 (gO rM { ph := p₁ }) 0).2 = { ph := p₁ } := by
    rw [upd_self]; rfl
  have hXk : (upd (upd G k (gO rP { ph := .lk })) 0 (gO rM { ph := p₁ }) k).2 = { ph := .lk } := by
    rw [hGk0 k (by unfold ThreadId at *; omega), upd_self]; rfl
  have hXo : ∀ u, u ≠ 0 → u ≠ k →
      upd (upd G k (gO rP { ph := .lk })) 0 (gO rM { ph := p₁ }) u = G u := fun u h0 hk' => by
    rw [hGk0 u h0, upd_ne _ _ hk']
  have hG0c : (G 0).2.c = .out := by rw [hG0]
  -- the condition's invariant
  have hI := hu.cinv.stay hhS hhE rfl rfl rfl (fun _ hw _ => hw) (fun _ _ h => h) (by simp) hclk
  have hI' := FCond.Inv.out_upd (FCond.Inv.out_upd hI (t := k) (g := gO rP { ph := .lk })
      (by show (G k).2.c = _; rw [hGk]) rfl)
    (t := 0) (g := gO rM { ph := p₁ })
    (by show (upd G k _ 0).2.c = _; rw [upd_ne _ _ (by unfold ThreadId at *; omega)]; exact hG0c) rfl
  have hS : (C Lo).S.hist _ = (C Lo).S.hist m := hhS
  -- the threads' shape after the spawn
  have hsh : Shape (fun u => (upd (upd G k (gO rP { ph := .lk })) 0 (gO rM { ph := p₁ }) u).2)
      { m with
        clocks := (m.clocks.set! 0 (VClock.bump (m.clocks[0]!) 0)).push (VClock.bump (m.clocks[0]!) 0)
        threads := m.threads.push { spawner := 0, joined := false, gated := false } } := by
    have hnew : (m.threads.push { spawner := 0, joined := false, gated := false })[k]? =
        some { spawner := 0, joined := false } := by
      simp only [Array.getElem?_push, hsz, ↓reduceIte]
    have hold : ∀ u, u < k → (m.threads.push { spawner := 0, joined := false, gated := false })[u]? =
        m.threads[u]? := fun u hu' => by
      simp only [Array.getElem?_push]; rw [ite_eq_right (by unfold ThreadId at *; omega)]
    have hKk : Kid (fun u => (upd (upd G k (gO rP { ph := .lk })) 0 (gO rM { ph := p₁ }) u).2)
        { m with threads := m.threads.push { spawner := 0, joined := false, gated := false } } k :=
      ⟨false, hnew, by simp only [hXk, Ph.isKid], nofun⟩
    have h00 := hu.shape.1
    have hzero : ∀ j, k < j → ∀ u, j ≤ u →
        (upd (upd G k (gO rP { ph := .lk })) 0 (gO rM { ph := p₁ }) u).2 = {} := fun j hj u hu' => by
      unfold ThreadId at *
      rw [hXo u (by omega) (by omega)]; exact hnone u (by omega)
    refine ⟨by rw [hold 0 (by unfold ThreadId at *; omega)]; exact h00, ?_⟩
    rcases hk with ⟨rfl, -, rfl⟩ | ⟨rfl, -, rfl⟩
    · exact .inr (.inl ⟨by simp [hsz], by simp only [hX0], hKk, fun u hu' => hzero 2 (by decide) u hu'⟩)
    · obtain ⟨-, ⟨hs, -⟩ | ⟨-, -, ⟨j1, hr1, hk1, hf1⟩, -⟩ | ⟨hs, -⟩⟩ := hu.shape
      · exact absurd (hsz.symm.trans hs) (by decide)
      · exact .inr (.inr ⟨by simp [hsz], by simp only [hX0]; rfl, by simp only [hX0]; nofun,
          by simp only [hX0]; nofun,
          ⟨j1, by rw [hold 1 (by decide)]; exact hr1,
            by simpa only [hXo 1 (by decide) (by decide)] using hk1,
            fun h => by simpa only [hXo 1 (by decide) (by decide)] using hf1 h⟩,
          hKk, fun u hu' => hzero 3 (by decide) u hu'⟩)
      · exact absurd (hsz.symm.trans hs) (by decide)
  refine ⟨rX, hL', ⟨hsh, ?_, hu.rest.congr fun _ _ => rfl, hu.blk, hwS, hwE, hI',
    by rw [hX0]; rfl, fun h => by rw [hX0] at h; exact absurd h hp₁.2.1,
    fun _ => by rw [hhE]; exact hu.ep1 (by rw [hG0]; exact hp₀.2.1),
    by have := hu.epB; rw [hG0] at this; rw [upd_self, hhE, FCond.lastS_congr hS]; exact this,
    fun _ _ => by rw [hX0]; exact hp₁.1, fun _ j hj hr => ?_,
    fun n h => (by rw [hX0] at h; cases h), fun h => by rw [hX0] at h; exact absurd h hp₁.2.2.1,
    fun w hw => hu.q w hw, fun u hu' => ?_,
    fun u => by
      rw [congrFun hjB u, hX0]; have := hu.jn u; rw [hG0] at this; exact this,
    fun u h => by
      rw [congrFun hjB u] at h
      have := (hu.jn u).mp h; rw [hG0] at this
      exact absurd (Nat.le_trans this.1 this.2) (Nat.not_succ_le_zero 0)⟩⟩
  · obtain ⟨hcl, hcn, -⟩ := Conc.fork_clocks (cs := m.clocks) (t := 0) (by rw [hcs]; exact ht0)
    exact hu.io.fork (t := 0) ht0 (by simp)
      (fun u hu => hcl u (by rw [hcs]; exact hu)) (by rw [← hcs]; exact hcn) fun _ he _ => he
  · -- a registration happened before `main`, a holder (not the new thread) or the release
    rw [hS] at hj hr ⊢
    rcases hu.reg (by rw [hG0]; exact hp₀.2.1) j hj hr with h' | ⟨-, ⟨u, hh, hle⟩ | hb⟩
    · exact .inl (VClock.le_trans h' (hclk 0))
    · refine .inr ⟨by rw [hX0]; exact hp₁.1, .inl ⟨u, ?_, VClock.le_trans hle (hclk u)⟩⟩
      have hu0 : u ≠ 0 := fun e => by subst e; rw [hg] at hh; cases hh
      have huk : u ≠ k := fun e => by
        subst e; have := (hL.ht (by rw [show (L Lo).ph (G u) = (G u).1.ph from rfl, hh]; decide)).1
        rw [hsz] at this; exact Nat.lt_irrefl _ this
      rw [hXo u hu0 huk]; exact hh
    · exact .inr ⟨by rw [hX0]; exact hp₁.1, .inr (LockWord.before_atomics rfl hb)⟩
  · by_cases e0 : u = 0
    · subst e0; rw [hX0] at hu'; exact absurd rfl hu'
    · by_cases ek : u = k
      · subst ek; rw [hXk] at hu'; exact absurd rfl hu'
      · rw [hXo u e0 ek] at hu' ⊢; exact hu.xc u hu'

/-- **`main`'s spawn** (the first or the second, `inv_spawnParts`): `main` copies its duplicable
plain mode for the new waiter. -/
theorem inv_spawn {G : ThreadId → Gh} {m m' : Mem} {c k : ThreadId} {rM : Res} {p₀ p₁ : Ph}
    (hk : (k = 1 ∧ p₀ = .pre ∧ p₁ = .one) ∨ (k = 2 ∧ p₀ = .one ∧ p₁ = .run))
    (hp : rM.Plain) (hi : (proto Lo kidOf).inv G m) (hg : G 0 = gO rM { ph := p₀ })
    (hf : (Thread.fork.run { m with current := 0 }).run = some (.ok (c, m'))) :
    c = k ∧ m'.current = 0 ∧ ∃ rP, plain rP ∧
      (proto Lo kidOf).inv (upd (upd G k (gO rP { ph := .lk })) 0 (gO rM { ph := p₁ })) m' := by
  obtain ⟨rX, hL, hU⟩ := hi
  have hL₀ : (L Lo).Inv (upd G 0 (G 0)) rX { m with current := 0 } := by
    rw [upd_same]
    exact hL.cur 0
  obtain ⟨r, ⟨r₁, rP, hd, rfl, hr₁, hpP⟩, hL'⟩ := hL₀.eupdPart (proto Lo kidOf) rfl
    (by rw [hg]; exact fun h => nomatch h) (EUpd.plain_split (P := fun r => r = (L Lo).part (G 0))
      fun r hr => by rw [hr, hg]; exact hp)
  have hrM : rM = r₁ := by rw [hr₁, hg]; rfl
  subst hrM
  have hU₀ := atStop 0 hU
  have hU' := U_part hU₀ (by simpa only [upd_same] using hL₀) (by
    simpa only [upd_upd] using hL')
  have hG' : upd G 0 ((L Lo).setPart (G 0) (rsum rM rP)) 0 =
      gO (rsum rM rP) { ph := p₀ } := by rw [upd_self, hg]; rfl
  obtain ⟨hc, hcur, hi'⟩ :=
    inv_spawnParts hk hpP ⟨rX, by simpa only [upd_upd] using hL', hU'⟩ hG' hf
  refine ⟨hc, hcur, rP, hpP, ?_⟩
  have hk0 : (0 : ThreadId) ≠ k := by rcases hk with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
  have he : upd (upd (upd G 0 ((L Lo).setPart (G 0) (rsum rM rP))) k (gO rP { ph := .lk }))
      0 (gO rM { ph := p₁ }) = upd (upd G k (gO rP { ph := .lk })) 0 (gO rM { ph := p₁ }) := by
    rw [upd_comm G _ _ hk0, upd_upd]
  rwa [he] at hi'

/-- **`main`'s first spawn** (`pre → one`): waiter 1 at `lk`. -/
theorem inv_spawn1 {G : ThreadId → Gh} {m m' : Mem} {c : ThreadId} {rM : Res} (hp : rM.Plain)
    (hi : (proto Lo kidOf).inv G m) (hg : G 0 = gO rM { ph := .pre })
    (hf : (Thread.fork.run { m with current := 0 }).run = some (.ok (c, m'))) :
    c = 1 ∧ m'.current = 0 ∧ ∃ rP, plain rP ∧
      (proto Lo kidOf).inv (upd (upd G 1 (gO rP { ph := .lk })) 0 (gO rM { ph := .one })) m' :=
  inv_spawn (.inl ⟨rfl, rfl, rfl⟩) hp hi hg hf

/-- **`main`'s second spawn** (`one → run`): waiter 2 at `lk`. -/
theorem inv_spawn2 {G : ThreadId → Gh} {m m' : Mem} {c : ThreadId} {rM : Res} (hp : rM.Plain)
    (hi : (proto Lo kidOf).inv G m) (hg : G 0 = gO rM { ph := .one })
    (hf : (Thread.fork.run { m with current := 0 }).run = some (.ok (c, m'))) :
    c = 2 ∧ m'.current = 0 ∧ ∃ rP, plain rP ∧
      (proto Lo kidOf).inv (upd (upd G 2 (gO rP { ph := .lk })) 0 (gO rM { ph := .run })) m' :=
  inv_spawn (.inr ⟨rfl, rfl, rfl⟩) hp hi hg hf

end Gate
end Zig
