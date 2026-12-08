import ZigLean.Sep.Full.AutoWP

/-!
# `main` before its spawns: its stack blocks and their fields, for every protocol and layout

Before its first spawn `main` runs alone (`Solo`): it allocates its stack blocks and stores
their fields, and no step can race. `Solo.Start L k fs m` is that state for any block layout `L`
(block `b`'s size and alignment, `L b`): the first `k` blocks are allocated, and `fs` are the
fields `main` stored (`(b, o, bytes)`: the bytes at offset `o` of block `b`). The rules for the
allocation (`WP.liftMem_startAlloc`), a field pointer (`WP.liftMem_startProj`) and a store
(`WP.liftMem_startStore`) hold for every protocol (`P.WP t`) and are registered for `fsym`
(`AutoAll` imports this module). A client gives its layout at the start (`Solo.Start.init`)
and the step from `Solo.Start` to its invariant (its `start_inv`), nothing else.
-/

namespace Zig
namespace Conc
namespace Proto

open Full

/-- `main` before its spawns: alone, with the first `k` blocks of the layout `L` (block `b`:
`(L b).1` bytes, its address a multiple of `(L b).2`) and the fields `fs` it stored. -/
structure Solo.Start (L : Nat → Nat × Nat) (k : Nat) (fs : List (Nat × Nat × Array Byte))
    (m : Mem) : Prop extends Solo m where
  size : m.blocks.size = k
  blk : ∀ b, b < k → BlkAt m b (L b).1 (L b).2
  flds : ∀ f ∈ fs, f.2.1 + f.2.2.size ≤ (L f.1).1 ∧ curBytes m f.1 f.2.1 f.2.2.size = f.2.2

/-- The start memory of a translation with no globals: `main` alone, no block. -/
theorem Solo.Start.init (L : Nat → Nat × Nat) (σ₀ : Placement) :
    Solo.Start L 0 [] { Mem.ofGlobals σ₀ [] with current := 0 } where
  toSolo := ⟨rfl, rfl, rfl, rfl, fun e he => by simp [Mem.ofGlobals] at he⟩
  size := rfl
  blk := fun b hb => by omega
  flds := fun f hf => by cases hf

/-- The next block of `main`, of the layout's size and alignment. -/
theorem Solo.Start.alloc {L : Nat → Nat × Nat} {k : Nat} {m : Mem} (hs : Solo.Start L k [] m)
    (ha : 0 < (L k).2) : Solo.Start L (k + 1) [] (m.afterAlloc .stack (L k).1 (L k).2) where
  toSolo := ⟨hs.at0, hs.thr, hs.clk, hs.cur, hs.fp⟩
  size := by simp [Mem.afterAlloc, hs.size]
  blk := fun b hb => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hb with h | rfl
    · exact (hs.blk b h).afterAlloc _ _ _
    · have := BlkAt.alloc m (L b).1 (L b).2 ha
      rwa [hs.size] at this
  flds := fun f hf => by cases hf

/-- `p` points into one of the first `k` blocks of the layout `L` (one past the end included). -/
def Solo.InBlk (L : Nat → Nat × Nat) (k : Nat) (p : Ptr) : Bool :=
  match p.block with
  | some b => decide (b < k) && decide (0 ≤ p.off) && decide (p.off ≤ (L b).1)
  | none => false

theorem Solo.InBlk.spec {L : Nat → Nat × Nat} {k : Nat} {p : Ptr} (h : Solo.InBlk L k p = true) :
    ∃ b : Nat, p.block = some b ∧ b < k ∧ 0 ≤ p.off ∧ p.off ≤ (L b).1 := by
  unfold Solo.InBlk at h
  split at h
  · rename_i b hb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨b, hb, h.1.1, h.1.2, h.2⟩
  · cases h

variable {Tgt γ : Type} {P : Proto Tgt γ} {t : ThreadId} {G : ThreadId → γ} {m : Mem} {n : Nat}
  {L : Nat → Nat × Nat} {k : Nat}

/-- **A block of `main` before its spawns** (`allocStack`): the next block of the layout. It
throws only `.stackOverflow`. -/
theorem WP.liftMem_startAlloc {sz al : Nat} (hs : Solo.Start L k [] m) (hsz : sz = (L k).1)
    (hal : al = (L k).2) (ha : 0 < al) {Q : Ptr → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ m', Solo.Start L (k + 1) [] m' → Q ⟨some k, 0⟩ G m' n) :
    P.WP t (ConcM.liftMem (allocStack sz al) : ConcM Tgt Ptr) Q G m n := by
  subst hsz hal
  have hk := hs.size
  subst hk
  refine WP.liftMem (fun e he => .inr (alloc_err he)) (fun q m' hr => ?_) fun hn => ?_
  · obtain ⟨rfl, rfl⟩ := alloc_ok hr
    exact ⟨rfl, h _ (hs.alloc ha)⟩
  · exfalso
    change ((alloc .stack _ _).run m).run = none at hn
    cases hroom : m.allocOk .stack (L m.blocks.size).1 (L m.blocks.size).2
    · rw [alloc_run_noRoom m hroom] at hn; cases hn
    · rw [alloc_run_eq m hroom] at hn; cases hn

/-- **A field pointer** into a block of `main` before its spawns. -/
theorem WP.liftMem_startProj {fs : List (Nat × Nat × Array Byte)} (hs : Solo.Start L k fs m)
    {p : Ptr} {f : Ptr → Ptr} (hp : Solo.InBlk L k p = true) (hfp : Solo.InBlk L k (f p) = true)
    (hfb : (f p).block = p.block) {Q : Ptr → (ThreadId → γ) → Mem → Nat → Prop}
    (h : Q (f p) G m n) :
    P.WP t (ConcM.liftMem (ptrProject p f) : ConcM Tgt Ptr) Q G m n := by
  obtain ⟨b, hpb, hbk, h0, hle⟩ := Solo.InBlk.spec hp
  obtain ⟨b', hpb', -, h0', hle'⟩ := Solo.InBlk.spec hfp
  rw [show b' = b from Option.some.inj (hpb'.symm.trans (hfb.trans hpb))] at hle'
  obtain ⟨blk, hblk, -, hsz, -⟩ := hs.blk b hbk
  exact WP.liftMem_pure (ptrProject_run f hfb (inBounds_of hpb hblk h0 (by omega))
    (inBounds_of (hfb.trans hpb) hblk h0' (by omega))) rfl h

/-- **A store of `main` before its spawns** into one of its blocks, at bytes that hold no field
yet (`hd`): the field it stored (`solo_store`). -/
theorem WP.liftMem_startStore {α : Type} [Enc α] {a : Nat} {fs : List (Nat × Nat × Array Byte)}
    (hs : Solo.Start L k fs m) {p : Ptr} {v : α} (hp : Solo.InBlk L k p = true)
    (hfit : p.off.toNat + (Enc.encode v).size ≤ (L (p.block.getD 0)).1)
    (hal : (L (p.block.getD 0)).2 % a = 0 ∧ p.off.toNat % a = 0)
    (hd : fs.all (fun f => f.1 != p.block.getD 0 || decide (f.2.1 + f.2.2.size ≤ p.off.toNat) ||
      decide (p.off.toNat + (Enc.encode v).size ≤ f.2.1)) = true)
    {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ m', Solo.Start L k ((p.block.getD 0, p.off.toNat, Enc.encode v) :: fs) m' →
      Q () G m' n) :
    P.WP t (ConcM.liftMem (store a p v) : ConcM Tgt Unit) Q G m n := by
  obtain ⟨b, hpb, hbk, h0, -⟩ := Solo.InBlk.spec hp
  have hpe : p = ⟨some b, ((p.off.toNat : Nat) : Int)⟩ := by
    cases p; simp only at hpb h0 ⊢; rw [hpb, Int.toNat_of_nonneg h0]
  have hbd : p.block.getD 0 = b := by rw [hpb]; rfl
  rw [hbd] at hfit hal
  have hblk := hs.blk b hbk
  have hal' : ∀ A : Nat, A % (L b).2 = 0 → (A + p.off.toNat) % a = 0 := fun A hA =>
    Nat.mod_eq_zero_of_dvd (Nat.dvd_add
      (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hal.1) (Nat.dvd_of_mod_eq_zero hA))
      (Nat.dvd_of_mod_eq_zero hal.2))
  rw [hpe]
  obtain ⟨-, -, hK, -, hacc⟩ := access_blk (p := ⟨some b, ((p.off.toNat : Nat) : Int)⟩)
    (len := (Enc.encode v).size) (a := a) hblk hfit hal' rfl
  have hrun := storeBytes_run hacc hK (hs.toSolo.noRace _ _ _)
  refine WP.liftMem (fun e he => (solo_store_noErr hs.toSolo hblk hfit hal' e he).elim)
    (fun _ m' hst => ?_) fun hn => ?_
  swap
  · exfalso
    change ((storeBytes _ a (Enc.encode v) .write).run m).run = none at hn
    rw [hrun] at hn; cases hn
  obtain ⟨hs', hk, -, h1, h2⟩ := solo_store hs.toSolo hblk hfit hal' hst
  refine ⟨by rw [hs'.thr, hs.thr], h _
    { toSolo := hs'
      size := (store_runFacts hst).2.2.2.2.2.2.2.trans hs.size
      blk := fun b' hb' => hk _ _ _ (hs.blk b' hb')
      flds := fun f hf => ?_ }⟩
  rcases List.mem_cons.mp hf with rfl | hf
  · exact ⟨by rw [hbd]; exact hfit, by rw [hbd]; exact h1⟩
  · have hdf := List.all_eq_true.mp hd f hf
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hdf
    rw [hbd] at hdf
    have hin := (hs.flds f hf).1
    refine ⟨hin, ?_⟩
    rw [h2 f.1 f.2.1 f.2.2.size (by
      by_cases hfb : f.1 = b
      · subst hfb
        rcases hdf with (hne | hle) | hle
        · exact absurd rfl hne
        · exact .inr ⟨rfl, hin, .inr hle⟩
        · exact .inr ⟨rfl, hin, .inl hle⟩
      · exact .inl (Ne.symm hfb))]
    exact (hs.flds f hf).2

attribute [fsym] WP.liftMem_startAlloc WP.liftMem_startProj WP.liftMem_startStore

end Proto
end Conc
end Zig
