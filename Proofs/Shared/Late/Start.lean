import Proofs.Shared.Late.Steps
import Proofs.Shared.Handoff.Ops

/-!
# The start of the second phase of `late`

After its join of the helper, `main` stores the `Box`; from these stores on the protocol of
`Proofs/Shared/Late/Protocol.lean` holds (`inv_start`, `inv_of_box`). The memory has two threads then,
and the helper, which is joined, saw none of the stores: the words are `Ok` for the live threads
(`Word.Ok.init` at `Alive`) and the lock starts with a thread that is `gone` (`FLock.Inv.make`). The
condition starts by `FCond.Inv.start`, the event by `FEvent.Inv.start`. `main` gives `io` and the shared
words to the protocol's rest and the mutex with `v` and `ready` to the lock, as in the hand-off
(`Proofs/Shared/Handoff/Start.lean`), and keeps the rest of its part.
-/

namespace Zig
namespace Late

open Zig.Handoff (Layout box_split sep_box timed timed_start)
open Conc Conc.Proto Zig Zig.FAssn Zig.StructLo

variable {Lo : Layout} {Tgt : Type} {kidOf : Tgt → Option (Bool × Ptr)}

/-- The ghost value of the joined helper, and of a thread that is not there yet. -/
def gE : Gh := (⟨.gone, rnil, rnil⟩, { ph := .jnd })
def gN : Gh := (⟨.gone, rnil, rnil⟩, {})

/-- The threads at the start of this phase: the helper is joined, no other one is there. -/
def G0 : ThreadId → Gh := fun u => if u < 2 then gE else gN

theorem fin_gE : (proto Lo kidOf).fin gE := ⟨rfl, .inl rfl, rfl, rfl, (Res.excl_eq_erase (r := rnil)).2⟩

/-- **After `main`'s stores**: `main` owns the `Box` (`Handoff.inv_start`'s pieces, with `v = 3`) and
`rM`; the helper is joined. -/
theorem inv_start {m : Mem} {A : Nat} {wb : Array Byte}
    {rM rV rRd rW rB rIO rG : Res} (hG : Backdrop Lo.env rG)
    (ho : FOwned (upd (fun _ => rnil) 0 (rsum (rsum rM (rsum (rsum rV rRd) rW)) (rsum rB rIO))) rG m)
    (hd : FHeap.Disjoint (rsum rM (rsum (rsum rV rRd) rW)).heap (rsum rB rIO).heap)
    (hdM : FHeap.Disjoint rM.heap (rsum (rsum rV rRd) rW).heap)
    (hdRW : FHeap.Disjoint (rsum rV rRd).heap rW.heap) (hdVR : FHeap.Disjoint rV.heap rRd.heap)
    (hdB : FHeap.Disjoint rB.heap rIO.heap) (hIO : Lo.st.IoExt rIO)
    (hW : up (bytesAt (Lo.st.ptr.add Lo.mo) A Lo.size .stack (Enc.encode (0 : BitVec 32))) rW)
    (hB : up (bytesAt (Lo.st.ptr.add Lo.so) A Lo.size .stack wb) rB)
    (hV : up (bytesAt (Lo.st.ptr.add Lo.xo) A Lo.size .stack (Enc.encode (3 : BitVec 32))) rV)
    (hRd : up (bytesAt (Lo.st.ptr.add Lo.ro) A Lo.size .stack (Lo.eb.enc.encode false)) rRd)
    (hwb : wb.size = 12) (hw0 : wb.extract 0 4 = Enc.encode (0 : BitVec 32))
    (hw1 : wb.extract 4 8 = Enc.encode (0 : BitVec 32))
    (hw2 : wb.extract 8 12 = Enc.encode (0 : BitVec 32))
    (hA : A % Lo.align = 0) (h2 : m.threads.size = 2)
    (ht0 : m.threads[0]? = some { spawner := 0, joined := true })
    (ht1 : m.threads[1]? = some { spawner := 0, joined := true, joiner := some 0 })
    (hat : m.atomics = #[]) (hq : m.waiters = #[]) :
    (proto Lo kidOf).inv (upd G0 0 (gO rM { ph := .pre })) m := by
  have hok := Lo.ok
  have hFresh : Lo.WV.Fresh m := by
    intro i l hl
    have hloc := hl.2
    simp [hat] at hloc
  have ht : 0 < m.threads.size := by rw [h2]; decide
  -- a clock before `main` is before every thread but the helper
  have hall : ∀ {c : VClock} {A : ThreadId → Prop}, (∀ u, A u → u ≠ 1) →
      VClock.le c (m.clocks[0]!) = true → AllLeOn A m c := fun hA h u hu hu1 => by
    rw [h2] at hu
    obtain rfl : u = 0 := by have := hA u hu1; unfold ThreadId at *; omega
    exact h
  have hA4 : A % 4 = 0 := mod_of_dvd (S := Lo.st) hok.2.2.2.2.2.2.2.2.2.2 hA
  obtain ⟨A', bs, hA', hbs, hdec, hio⟩ := hIO
  -- the `Box`'s block and bytes
  have hP : (((fun r => r = rM) ⋆ ((up (bytesAt (Lo.st.ptr.add Lo.xo) A Lo.size .stack
      (Enc.encode (3 : BitVec 32))) ⋆ up (bytesAt (Lo.st.ptr.add Lo.ro) A Lo.size .stack
      (Lo.eb.enc.encode false))) ⋆ up (bytesAt (Lo.st.ptr.add Lo.mo) A Lo.size .stack
      (Enc.encode (0 : BitVec 32))))) ⋆ (up (bytesAt (Lo.st.ptr.add Lo.so) A Lo.size .stack wb) ⋆
      (up (bytesAt Lo.st.ptr A' Lo.size .stack bs) ⋆ bext Lo.b Lo.size .stack)))
      (upd (fun _ => rnil) 0 (rsum (rsum rM (rsum (rsum rV rRd) rW)) (rsum rB rIO)) 0) := by
    rw [upd_self]
    exact ⟨_, _, hd, rfl, ⟨_, _, hdM, rfl, rfl, ⟨_, _, hdRW, rfl, ⟨_, _, hdVR, rfl, hV, hRd⟩, hW⟩⟩,
      ⟨_, _, hdB, rfl, hB, hio⟩⟩
  have hPW : ((up (bytesAt (Lo.st.ptr.add Lo.mo) A Lo.size .stack (Enc.encode (0 : BitVec 32))) ⋆
      bext Lo.b Lo.size .stack) ⋆ fun _ => True) _ :=
    sep_mono_right (Q := ((fun r => r = rM) ⋆ (up (bytesAt (Lo.st.ptr.add Lo.xo) A Lo.size
      .stack (Enc.encode (3 : BitVec 32))) ⋆ up (bytesAt (Lo.st.ptr.add Lo.ro) A Lo.size .stack
      (Lo.eb.enc.encode false)))) ⋆ (up (bytesAt (Lo.st.ptr.add Lo.so) A Lo.size .stack wb) ⋆
      up (bytesAt Lo.st.ptr A' Lo.size .stack bs))) (fun _ _ => trivial) (by
        refine Eq.mp (congrFun ?_ _) hP; ac_rfl)
  have hPB : ((up (bytesAt (Lo.st.ptr.add Lo.so) A Lo.size .stack wb) ⋆ bext Lo.b Lo.size .stack) ⋆
      fun _ => True) _ :=
    sep_mono_right (Q := ((fun r => r = rM) ⋆ (up (bytesAt (Lo.st.ptr.add Lo.xo) A Lo.size
      .stack (Enc.encode (3 : BitVec 32))) ⋆ up (bytesAt (Lo.st.ptr.add Lo.ro) A Lo.size .stack
      (Lo.eb.enc.encode false)))) ⋆ (up (bytesAt (Lo.st.ptr.add Lo.mo) A Lo.size .stack
      (Enc.encode (0 : BitVec 32))) ⋆ up (bytesAt Lo.st.ptr A' Lo.size .stack bs)))
      (fun _ _ => trivial) (by refine Eq.mp (congrFun ?_ _) hP; ac_rfl)
  have hs4 : (Enc.encode (0 : BitVec 32)).size = 4 := LawfulEnc.size_encode _
  obtain ⟨blk, hblk, hl, hAd, hS, hK, hxW⟩ :=
    ho.bytesOf ht (rfl : (Lo.st.ptr.add Lo.mo).block = some Lo.b) (by rw [hs4]; decide) hPW
  obtain ⟨blk', hblk', -, -, -, -, hxB⟩ :=
    ho.bytesOf ht (rfl : (Lo.st.ptr.add Lo.so).block = some Lo.b) (by rw [hwb]; decide) hPB
  rw [hblk] at hblk'; cases hblk'
  replace hblk : m.blocks[Lo.b]? = some blk := hblk
  rw [off_add, hs4] at hxW
  rw [off_add, hwb] at hxB
  have hBin : ∀ l, rB.heap l ≠ none ↔ Lo.BoxW l := fun l => by
    rw [up_bytesAt_some hB rfl l, off_add, hwb]; rfl
  -- the three words, for the live threads
  have hwi : ∀ W : Word 32 4, W.b = Lo.b → Lo.so ≤ W.o → W.o + 4 ≤ Lo.so + 12 → W.o % 4 = 0 →
      wb.extract (W.o - Lo.so) (W.o - Lo.so + 4) = Enc.encode (0 : BitVec 32) →
      W.Ok m Alive ∧ (W.hist m).size = 1 ∧ (W.hist m)[0]!.Val (0 : BitVec 32) ∧
        ∀ c, VClock.le (W.hist m)[0]!.clock c = true := fun W hb h1' h2' h4 he =>
    Word.Ok.init ⟨blk, by rw [hb]; exact hblk, hl, by rw [hS]; omega, by rw [hAd]; omega,
        by rw [hK]; decide, by rw [hK]; exact Nat.zero_le _⟩ (by simp [hat])
      (by
        unfold Word.Holds curBytes; rw [hb, hblk]
        show (intOfBytes 32 (blk.bytes.extract W.o (W.o + 4))).run = _
        have : blk.bytes.extract W.o (W.o + 4) = wb.extract (W.o - Lo.so) (W.o - Lo.so + 4) := by
          rw [← hxB, Array.extract_extract]; congr 1 <;> omega
        rw [this, he]; exact intOfBytes_rmw 0)
      (fun e he' hh => hall (fun _ h => h) ((ho.owns 0 ht).1 e he' (.inl
        (Word.touches_of hh fun x a b => by
          rw [hb, upd_self]
          exact Res.excl_of_heap (rsum_heap_ne_r (rsum_heap_ne_l
            ((hBin _).mpr ⟨rfl, by omega, by omega⟩)))))))
  obtain ⟨hwsOk, hwsz, hwsv, -⟩ := hwi Lo.WS rfl (Nat.le_refl _) (by simp [Layout.WS])
    hok.2.2.2.2.2.2.2.1 (by simp [Layout.WS]; exact hw0)
  obtain ⟨hweOk, hwez, hwev, -⟩ := hwi Lo.WE rfl (by simp [Layout.WE]) (by simp [Layout.WE])
    (by simp [Layout.WE]; omega) (by simp [Layout.WE]; exact hw1)
  obtain ⟨hwvOk, hwvz, hwvv, -⟩ := hwi Lo.WV rfl (by simp [Layout.WV]; omega)
    (by simp [Layout.WV]; omega) (by simp [Layout.WV]; omega)
    (by simp [Layout.WV]; rw [show Lo.vo - Lo.so = 8 by omega]; exact hw2)
  -- the mutex holds 0
  have h0 : (L Lo).U32 m 0 := by
    show (intOfBytes 32 (curBytes m Lo.b Lo.mo 4)).run = _
    unfold curBytes; rw [hblk]
    simp only [Option.map_some, Option.getD_some]
    rw [hxW]; exact intOfBytes_rmw 0
  -- the rest: `rB` as the words' cells, `rIO` and the environment
  obtain ⟨rX, hrX, ho'⟩ := Rest.start (S := Lo.st) ht ho hd hdB hBin hB.2.1 hB.2.2
    ⟨A', bs, hA', hbs, hdec, hio⟩ hG
  generalize hGg : upd G0 0 (gO rM { ph := .pre }) = G
  have hG00 : G 0 = gO rM { ph := .pre } := by rw [← hGg, upd_self]
  have hG1 : G 1 = gE := by rw [← hGg, upd_ne _ _ (by decide)]; rfl
  have hGn : ∀ u : ThreadId, 2 ≤ u → G u = gN := fun u h => by
    rw [← hGg, upd_ne _ _ (by unfold ThreadId at *; omega)]
    exact ite_eq_right (by unfold ThreadId at *; omega)
  have hcase : ∀ u : ThreadId, u = 0 ∨ u = 1 ∨ 2 ≤ u := fun u => by unfold ThreadId at *; omega
  have hG3 : G 3 = gN := hGn 3 (by decide)
  have hc : ∀ u, (G u).2.c = .out := fun u => by
    rcases hcase u with rfl | rfl | h
    · rw [hG00]; rfl
    · rw [hG1]; rfl
    · rw [hGn u h]; rfl
  have he : ∀ u, (G u).2.e = .out := fun u => by
    rcases hcase u with rfl | rfl | h
    · rw [hG00]; rfl
    · rw [hG1]; rfl
    · rw [hGn u h]; rfl
  have hgone : ∀ u, u ≠ 0 → (G u).1 = ⟨.gone, rnil, rnil⟩ := fun u hu => by
    rcases hcase u with rfl | rfl | h
    · exact absurd rfl hu
    · rw [hG1]; rfl
    · rw [hGn u h]; rfl
  have hBk : Lo.mo + 4 ≤ blk.bytes.size := by rw [hS]; omega
  refine ⟨rX, FLock.Inv.make (t := 0) (rL := rsum rV rRd) (rW := rW) ho'
    (by simp [joinedB]) ht (fun u hu => ?_) (by rw [upd_self, hG00]; rfl)
    (by rw [hG00]; exact hdM) hdRW
    (fun l => ?_) hW.2.1 hW.2.2 (fun u => ?_) (fun u => ?_) ?_
    ⟨blk, hblk, hl, hBk, by show (blk.addr + Lo.mo) % 4 = 0; rw [hAd]; omega, by rw [hK]; decide,
      by rw [hK]; simp [BlockKind.mappedLo]⟩
    h0 (by rw [hat]; simp) (LockWord.waiters_empty hq)
    (hall (fun u h e => h (by subst e; show (G 1).1.ph = _; rw [hG1]; rfl)) (VClock.le_refl _)), ?_⟩
  · rw [upd_ne _ _ hu]
    unfold FLock.own; split
    · rfl
    · show rsum (G u).1.part (G u).1.held = rnil; rw [hgone u hu]; exact rnil_rsum _
  · rw [up_bytesAt_some hW rfl l, off_add, hs4]
    show _ ↔ l.1 = Lo.b ∧ Lo.mo ≤ l.2 ∧ l.2 < Lo.mo + 4
    rfl
  · by_cases hu : u = 0
    · subst hu; rw [hG00]; exact .inl ⟨.inl rfl, ht, by simp [joinedB]⟩
    · exact .inr (by show (G u).1.ph = _; rw [hgone u hu])
  · by_cases hu : u = 0
    · subst hu; rw [hG00]; rfl
    · show (G u).1.held = _; rw [hgone u hu]
  · -- `v = 3`, `ready = false`
    show R Lo (fun u => (G u).2) (rsum rV rRd)
    rw [R_eq (Y := fun _ => {}) (by dsimp only; rw [hG3]; rfl) (by dsimp only; rw [hG3]; rfl)]
    unfold R vOf
    exact ⟨rV, rRd, hdVR, rfl,
      ⟨⟨A, Lo.size, .stack, Enc.encode (3 : BitVec 32), by rw [off_add]; omega,
        LawfulEnc.size_encode _, LawfulEnc.decode_encode _, hV.1, by decide⟩, hV.2.1, hV.2.2⟩,
      ⟨⟨A, Lo.size, .stack, Lo.eb.enc.encode false, Nat.mod_one _, LawfulEnc.size_encode _,
        LawfulEnc.decode_encode _, hRd.1, by decide⟩, hRd.2.1, hRd.2.2⟩⟩
  · have hX0 : (G 0).2 = { ph := .pre } := by rw [hG00]; rfl
    refine ⟨⟨ht0, ht1, by dsimp only; rw [hG1]; rfl,
        .inl ⟨h2, hX0, fun u hu => by dsimp only; rw [hGn u hu]; rfl⟩⟩,
      by rw [hG1]; rfl, hrX, ⟨blk, hblk, hl, hS, hK⟩, hwsOk, hweOk, hwvOk,
      FCond.Inv.start hwsz hwsv hwez hwev hc (LockWord.waiters_empty hq),
      FEvent.Inv.start _ hwvz hwvv he hq hFresh,
      by rw [hc]; rfl, fun _ => hwez,
      by rw [hwez]; decide, fun h => (by rw [hwez] at h; cases h),
      fun _ _ _ h => (by rw [hc] at h; cases h), fun h => ?_, fun h => ?_, fun j hj => ?_,
      fun h => (by rw [hc] at h; cases h), fun n h => (by rw [hG3] at h; cases h),
      fun h => ?_, fun h => ?_, fun w hw => by simp [hq] at hw, fun u h => absurd (hc u) h⟩
    · rw [hc] at h; exact absurd h (by decide)
    · rw [hG3] at h; rcases h with h | h <;> cases h
    · -- the state has one write: no registration
      have h1 := hj.1; have h2 : j < (Lo.WS.hist m).size := hj.2.1; rw [hwsz] at h2; omega
    · rw [hc] at h; exact absurd h (by decide)
    · rw [hX0] at h; cases h

/-- **After `main`'s stores**, from the `Box`'s bytes `bs` (the mutex and the three words are 0, `v` is 3,
`ready` is `false`), its extent, and `K` and `X` next to the plain mode: the protocol's invariant holds, and
`main`'s part keeps `K` and the plain mode (`Handoff.timed`). The other threads' ghost values are those of
`G0` (`hG₀`). -/
theorem inv_of_box {m : Mem} {r rG : Res} {A : Nat} {bs : Array Byte} (hG : Backdrop Lo.env rG)
    (ho : FOwned (upd (fun _ => rnil) 0 r) rG m) (hs : bs.size = Lo.size)
    (hc : Lo.io = Lo.mo ∧ Lo.mo + 4 = Lo.so ∧ Lo.so + 12 = Lo.xo ∧ Lo.xo + 4 = Lo.ro)
    (hW : bs.extract Lo.mo (Lo.mo + 4) = Enc.encode (0 : BitVec 32))
    (hC : bs.extract Lo.so (Lo.so + 8) = Enc.encode (0 : BitVec 64))
    (hV' : bs.extract (Lo.so + 8) (Lo.so + 12) = Enc.encode (0 : BitVec 32))
    (hV : bs.extract Lo.xo (Lo.xo + 4) = Enc.encode (3 : BitVec 32))
    (hR : bs.extract Lo.ro (Lo.ro + 1) = Lo.eb.enc.encode false)
    (hIo : Lo.io = Enc.size Io → bs.extract 0 Lo.io = Enc.encode (⟨⟩ : Io))
    (hA : A % Lo.align = 0) (h2 : m.threads.size = 2)
    (ht0 : m.threads[0]? = some { spawner := 0, joined := true })
    (ht1 : m.threads[1]? = some { spawner := 0, joined := true, joiner := some 0 })
    (hat : m.atomics = #[]) (hq : m.waiters = #[]) {K X : FAssn} {G : ThreadId → Gh}
    (hG₀ : ∀ g, upd G 0 g = upd G0 0 g)
    (hF : ((up (bytesAt Lo.st.ptr A Lo.size .stack bs) ⋆ bext Lo.b Lo.size .stack) ⋆
      ((K ⋆ X) ⋆ plain)) r) :
    ∃ rM, timed K rM ∧ (proto Lo kidOf).inv (upd G 0 (gO rM { ph := .pre })) m := by
  have hok := Lo.ok
  obtain ⟨_, _, hd, rfl, ⟨rM, _, hdM, rfl, hpM, ⟨_, rW, hdRW, rfl, ⟨rV, rRd, hdVR, rfl, hV₁, hR₁⟩,
    hW₁⟩⟩, ⟨rB, rIO, hdB, rfl, hB₁, hIO⟩⟩ :=
    sep_box (sep_mono_left (fun _ h => sep_mono_left (fun _ h => box_split hs hc h) h) hF)
  refine ⟨rM, sep_mono_right (fun _ h => ?_) (sep_assoc (timed_start
    (sep_mono_left (fun _ _ => trivial) hpM))), ?_⟩
  · obtain ⟨_, _, -, rfl, -, h⟩ := h; exact h.rsum_right _
  rw [hG₀]
  rw [hW] at hW₁; rw [hV] at hV₁; rw [hR] at hR₁
  have hsz : (bs.extract Lo.so (Lo.so + 12)).size = 12 := by simp; omega
  have hx : ∀ k, k ≤ 8 → (bs.extract Lo.so (Lo.so + 12)).extract k (k + 4) =
      bs.extract (Lo.so + k) (Lo.so + k + 4) := fun k hk => by
    rw [Array.extract_extract]; congr 1 <;> omega
  -- the condition's two words: the halves of its 8 bytes
  have hc : ∀ k, k ≤ 4 → (bs.extract Lo.so (Lo.so + 12)).extract k (k + 4) =
      (Enc.encode (0 : BitVec 64)).extract k (k + 4) := fun k hk => by
    rw [← hC, Array.extract_extract, Array.extract_extract]; congr 1 <;> omega
  have hio : (bs.extract 0 Lo.io).size = Lo.io := by simp; omega
  exact inv_start hG ho hd hdM hdRW hdVR hdB
    ⟨A, _, hA, hio, fun h => by rw [hIo (hio.symm.trans h)]; exact LawfulEnc.decode_encode _, hIO⟩
    hW₁ hB₁ hV₁ hR₁ hsz (by rw [hc 0 (by omega)]; decide +kernel)
    (by rw [hc 4 (by omega)]; decide +kernel) (by rw [hx 8 (by omega)]; exact hV') hA h2 ht0 ht1
    hat hq

end Late
end Zig
