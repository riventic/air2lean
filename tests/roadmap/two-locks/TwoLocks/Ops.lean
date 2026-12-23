import TwoLocks.Protocol
import ZigLean.Sep.Mem.BytesCut
import ZigLean.Sep.Mem.Local
import ZigLean.Sep.Thread.WPSteps

/-!
# The steps of `twoLocks`

The client's steps as rules of its protocol (`TwoLocks/Protocol.lean`), each from the library's
program with two locks (`TwoLock`): the reads and writes of `x` under `a` and of `y` under `b`,
`io`, the start, the spawn, the child's end, the join and the free. A holder of one lock has a
rule only for that lock's counter.
-/

namespace Zig
namespace TwoLocksClient

open Conc Conc.Proto Zig Zig.FAssn Zig.TwoLock

variable [StructSite] {Tgt : Type} {c : Nat} {hc : c = 1 ∨ c = 2 ∨ c = 3} {wOf : Tgt → Option Ptr}
  {G : ThreadId → Gh} {m m' : Mem} {t : ThreadId} {rA rB rp : Res} {a b : LPh} {x : Ph} {d : Nat}

/-- The client parts with thread `t` at `x`. -/
abbrev At' (G : ThreadId → Gh) (t : ThreadId) (x : Ph) : ThreadId → Ph :=
  upd (fun u => (G u).2) t x

/-- The threads' fact, with thread `t`'s place named. -/
theorem thr_of {g : Gh} (hi : (proto c hc wOf).inv (upd G t g) m) :
    Thr (At' G t g.2) m.threads := by
  have h : Thr (fun u => (upd G t g u).2) m.threads := isP.thr hi
  rwa [upd_snd] at h

/-- The threads' fact at every ghost value. -/
theorem thr_of' (hi : (proto c hc wOf).inv G m) : Thr (fun u => (G u).2) m.threads := isP.thr hi

theorem blk_of (hi : (proto c hc wOf).inv G m) : S.BlkOk m := isP.blk hi

/-- A field pointer of the `Pair` is formed (`ptrProject`, MM-3). -/
theorem projI (hi : (proto c hc wOf).inv G m) {k : Nat} (hk : k ≤ 32) :
    (ptrProject sPtr (·.add k)).run m = pure (sPtr.add k, m) :=
  StructLo.proj (S := S) (blk_of hi) hk

/-- **The read of `io`** by a thread that has not ended. -/
theorem wp_io {Q : Io → (ThreadId → Gh) → Mem → Nat → Prop} {g : Gh}
    (hi : (proto c hc wOf).inv (upd G t g) m) (hcur : m.current = t) (hg : g.1.phA ≠ .gone)
    (h : ∀ m', m'.current = t → m'.threads = m.threads → (proto c hc wOf).inv (upd G t g) m' →
      Q ⟨⟩ G m' d) :
    (proto c hc wOf).WP t (ConcM.liftMem (load Io 8 sPtr) : ConcM Tgt Io) Q G m d :=
  isP.readIo_wp (p := sPtr) (b := StructSite.b) (a := 8) (v := (⟨⟩ : Io)) rfl (by decide)
    (fun _ h₀ => StructLo.IoRest.io_rest (S := S) (T := Io) rfl (fun _ hs h => h hs)
      (Nat.dvd_refl 8) h₀)
    (FClient.pre_covers (hio := fun _ h _ hx => h.rest_io hx) (Nat.le_refl 16)) hi hcur hg h

/-! ## The counters -/

section
omit [StructSite]

theorem load_u32 {p : Ptr} {v : BitVec 32} :
    FTTriple (up (pts p 4 v)) (load (BitVec 32) 4 p) (fun w => ⟪w = v⟫ ⋆ up (pts p 4 v)) := by
  fsym

theorem store_u32 {p : Ptr} {v w : BitVec 32} :
    FTTriple (up (pts p 4 v)) (store 4 p w) (fun _ => up (pts p 4 w)) := by
  fsym

theorem toNat_small {n k : Nat} (h : n ≤ k) (hk : k < 2 ^ 32) :
    (BitVec.ofNat 32 n).toNat = n := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)

end

/-- **The load of `x`** by the holder of `a`: the increments of both threads. -/
theorem wp_loadX {Q : BitVec 32 → (ThreadId → Gh) → Mem → Nat → Prop}
    (hi : (proto c hc wOf).inv (upd G t (gv .holds rA b rB rp x)) m) (hcur : m.current = t)
    (h : ∀ v m' r, v.toNat = sx (At' G t x) → v.toNat ≤ 2 → m'.current = t →
      m'.threads = m.threads → (proto c hc wOf).inv (upd G t (gv .holds r b rB rp x)) m' →
      Q v G m' d) :
    (proto c hc wOf).WP t
      (ConcM.liftMem (load (BitVec 32) 4 (sPtr.add 20)) : ConcM Tgt (BitVec 32)) Q G m d := by
  have hle := (thr_of hi).le.1
  refine isP.holdA_wp x hi hcur load_u32 (fun _ hr => hr) (fun v r hq => (Zig.sep_lift.mp hq).2)
    (fun _ hr => hr) (fun hT => hT) fun v m' r hc' hth hq hi' => ?_
  obtain rfl := (Zig.sep_lift.mp hq).1
  have e := toNat_small hle (by decide)
  exact h _ m' r e (by rw [e]; exact hle) hc' hth hi'

/-- **The load of `y`** by the holder of `b`. -/
theorem wp_loadY {Q : BitVec 32 → (ThreadId → Gh) → Mem → Nat → Prop}
    (hi : (proto c hc wOf).inv (upd G t (gv a rA .holds rB rp x)) m) (hcur : m.current = t)
    (h : ∀ v m' r, v.toNat = sy (At' G t x) → v.toNat ≤ 4 → m'.current = t →
      m'.threads = m.threads → (proto c hc wOf).inv (upd G t (gv a rA .holds r rp x)) m' →
      Q v G m' d) :
    (proto c hc wOf).WP t
      (ConcM.liftMem (load (BitVec 32) 4 (sPtr.add 28)) : ConcM Tgt (BitVec 32)) Q G m d := by
  have hle := (thr_of hi).le.2
  refine isP.holdB_wp x hi hcur load_u32 (fun _ hr => hr) (fun v r hq => (Zig.sep_lift.mp hq).2)
    (fun _ hr => hr) (fun hT => hT) fun v m' r hc' hth hq hi' => ?_
  obtain rfl := (Zig.sep_lift.mp hq).1
  have e := toNat_small hle (by decide)
  exact h _ m' r e (by rw [e]; exact hle) hc' hth hi'

/-- **The store of `x + 1`** by the holder of `a`: the thread has one more increment of `x`, and
`y` stays. -/
theorem wp_storeX {Q : Unit → (ThreadId → Gh) → Mem → Nat → Prop} {v : BitVec 32} {i j : Nat}
    (hi : (proto c hc wOf).inv (upd G t (gv .holds rA b rB rp (.work i j))) m)
    (hcur : m.current = t) (hv : v.toNat = sx (At' G t (.work i j)) + 1) (hi1 : i < 1)
    (h : ∀ m' r, m'.current = t → m'.threads = m.threads →
      (proto c hc wOf).inv (upd G t (gv .holds r b rB rp (.work (i + 1) j))) m' → Q () G m' d) :
    (proto c hc wOf).WP t
      (ConcM.liftMem (store (α := BitVec 32) 4 (sPtr.add 20) v) : ConcM Tgt Unit) Q G m d := by
  have hT := thr_of hi
  have hj : j ≤ 2 := (hT.work_le (upd_self _ _ _)).2
  have hx : sx (At' G t (.work (i + 1) j)) = sx (At' G t (.work i j)) + 1 := by
    have h : sx (At' G t (.work (i + 1) j)) + i = sx (At' G t (.work i j)) + (i + 1) :=
      sx_move hT (.work (i + 1) j)
    omega
  have hy : sy (At' G t (.work (i + 1) j)) = sy (At' G t (.work i j)) := by
    have h : sy (At' G t (.work (i + 1) j)) + j = sy (At' G t (.work i j)) + j :=
      sy_move hT (.work (i + 1) j)
    omega
  refine isP.holdA_wp (.work (i + 1) j) hi hcur store_u32 (fun _ hr => hr) (fun _ r hq => ?_)
    (fun r hr => ?_) (fun hT => hT.move _ (.inl ⟨_, _, rfl, by omega, hj⟩))
    fun _ m' r hc' hth _ hi' => h m' r hc' hth hi'
  · show up (pts _ 4 (BitVec.ofNat 32 (sx (At' G t (.work (i + 1) j))))) r
    rw [hx, ← hv, BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact hq
  · show up (pts _ 4 (BitVec.ofNat 32 (sy (At' G t (.work (i + 1) j))))) r
    rw [hy]; exact hr

/-- **The store of `y + 1`** by the holder of `b`: one more increment of `y`, and `x` stays. -/
theorem wp_storeY {Q : Unit → (ThreadId → Gh) → Mem → Nat → Prop} {v : BitVec 32} {i j : Nat}
    (hi : (proto c hc wOf).inv (upd G t (gv a rA .holds rB rp (.work i j))) m)
    (hcur : m.current = t) (hv : v.toNat = sy (At' G t (.work i j)) + 1) (hj : j < 2)
    (h : ∀ m' r, m'.current = t → m'.threads = m.threads →
      (proto c hc wOf).inv (upd G t (gv a rA .holds r rp (.work i (j + 1)))) m' → Q () G m' d) :
    (proto c hc wOf).WP t
      (ConcM.liftMem (store (α := BitVec 32) 4 (sPtr.add 28) v) : ConcM Tgt Unit) Q G m d := by
  have hT := thr_of hi
  have hi1 : i ≤ 1 := (hT.work_le (upd_self _ _ _)).1
  have hx : sx (At' G t (.work i (j + 1))) = sx (At' G t (.work i j)) := by
    have h : sx (At' G t (.work i (j + 1))) + i = sx (At' G t (.work i j)) + i :=
      sx_move hT (.work i (j + 1))
    omega
  have hy : sy (At' G t (.work i (j + 1))) = sy (At' G t (.work i j)) + 1 := by
    have h : sy (At' G t (.work i (j + 1))) + j = sy (At' G t (.work i j)) + (j + 1) :=
      sy_move hT (.work i (j + 1))
    omega
  refine isP.holdB_wp (.work i (j + 1)) hi hcur store_u32 (fun _ hr => hr) (fun _ r hq => ?_)
    (fun r hr => ?_) (fun hT => hT.move _ (.inl ⟨_, _, rfl, hi1, by omega⟩))
    fun _ m' r hc' hth _ hi' => h m' r hc' hth hi'
  · show up (pts _ 4 (BitVec.ofNat 32 (sy (At' G t (.work i (j + 1)))))) r
    rw [hy, ← hv, BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact hq
  · show up (pts _ 4 (BitVec.ofNat 32 (sx (At' G t (.work i (j + 1)))))) r
    rw [hx]; exact hr

/-- **`main`'s load of `x` after its join**: 2. -/
theorem wp_loadX_done {Q : BitVec 32 → (ThreadId → Gh) → Mem → Nat → Prop}
    (hi : (proto c hc wOf).inv (upd G 0 (gv .holds rA b rB rp .done)) m) (hcur : m.current = 0)
    (h : ∀ v m' r, v.toNat = 2 → m'.current = 0 →
      (proto c hc wOf).inv (upd G 0 (gv .holds r b rB rp .done)) m' → Q v G m' d) :
    (proto c hc wOf).WP 0
      (ConcM.liftMem (load (BitVec 32) 4 (sPtr.add 20)) : ConcM Tgt (BitVec 32)) Q G m d :=
  wp_loadX hi hcur fun v m' r hv _ hc' _ hi' =>
    h v m' r (hv.trans ((thr_of hi).done (upd_self _ _ _)).1) hc' hi'

/-- **`main`'s load of `y` after its join**: 4. -/
theorem wp_loadY_done {Q : BitVec 32 → (ThreadId → Gh) → Mem → Nat → Prop}
    (hi : (proto c hc wOf).inv (upd G 0 (gv a rA .holds rB rp .done)) m) (hcur : m.current = 0)
    (h : ∀ v m' r, v.toNat = 4 → m'.current = 0 →
      (proto c hc wOf).inv (upd G 0 (gv a rA .holds r rp .done)) m' → Q v G m' d) :
    (proto c hc wOf).WP 0
      (ConcM.liftMem (load (BitVec 32) 4 (sPtr.add 28)) : ConcM Tgt (BitVec 32)) Q G m d :=
  wp_loadY hi hcur fun v m' r hv _ hc' _ hi' =>
    h v m' r (hv.trans ((thr_of hi).done (upd_self _ _ _)).2) hc' hi'

/-! ## The start -/

/-- No thread at the start. -/
def G0 : ThreadId → Gh := g₀ .none

/-- **Before the spawn**: `main` owns the `Pair` after its stores (`bs`: `io`, `a` and `b` free,
`x = y = 0`), its extent and the plain mode, next to the memory of the globals `rG`, which has the
environment; the invariant holds with `main` at `pre`. -/
theorem inv_start {r rG : Res} {Al : Nat} {bs : Array Byte}
    (ho : FOwned (upd (fun _ => rnil) 0 r) rG m) (hrG : Backdrop StructSite.env rG)
    (hF : ((up (bytesAt sPtr Al 32 .stack bs) ⋆ bext StructSite.b 32 .stack) ⋆ plain) r)
    (hs : bs.size = 32) (hIo : bs.extract 0 16 = Enc.encode (⟨⟩ : Io))
    (hA : bs.extract 16 20 = Enc.encode (0 : BitVec 32))
    (hX : bs.extract 20 24 = Enc.encode (0 : BitVec 32))
    (hB : bs.extract 24 28 = Enc.encode (0 : BitVec 32))
    (hY : bs.extract 28 32 = Enc.encode (0 : BitVec 32))
    (hAl : Al % 8 = 0) (hth : m.threads = #[{ spawner := 0, joined := true }])
    (hat : m.atomics = #[]) (hq : m.waiters = #[]) :
    ∃ rM, rM.Plain ∧ (proto c hc wOf).inv (upd G0 0 (gO rM .pre)) m := by
  have h0 : ∀ u, 1 ≤ u → upd (fun _ : ThreadId => Ph.none) 0 .pre u = .none := fun u hu =>
    upd_ne _ _ (by unfold ThreadId at *; omega)
  have hT : Thr (upd (fun _ => Ph.none) 0 .pre) m.threads := by
    rw [hth]; exact ⟨rfl, .inl ⟨rfl, upd_self _ _ _, h0⟩⟩
  have reg : ∀ i a x b y e p : FAssn, (((i ⋆ (a ⋆ (x ⋆ (b ⋆ y)))) ⋆ e) ⋆ p) =
      (p ⋆ ((x ⋆ a) ⋆ ((y ⋆ b) ⋆ (i ⋆ e)))) := by intros; ac_rfl
  have pt : ∀ {o : Nat} {r : Res}, (Al + o) % 4 = 0 →
      up (bytesAt (sPtr.add o) Al 32 .stack (Enc.encode (0 : BitVec 32))) r →
      up (pts (sPtr.add o) 4 (0 : BitVec 32)) r := fun {o r} ha h =>
    ⟨⟨Al, 32, .stack, _, by rw [StructLo.off_add]; exact ha, LawfulEnc.size_encode _,
      LawfulEnc.decode_encode _, h.1, by decide⟩, h.2.1, h.2.2⟩
  have hF' := sep_mono_left (fun _ h => sep_mono_left (fun _ h => up_bytesAt_cuts0
    (l := [16, 20, 24, 28]) h (by rw [hs]; simp [Cuts])) h) hF
  simp only [bytesCut, hs, hIo, hA, hX, hB, hY] at hF'
  rw [reg] at hF'
  obtain ⟨_, _, hd, rfl, hP, _, _, hd₁, rfl, ⟨_, _, hd₂, rfl, hX, hA⟩, _, _, hd₃, rfl,
    ⟨_, _, hd₄, rfl, hY, hB⟩, hI⟩ := hF'
  obtain ⟨rM, hp, hi⟩ := TwoLock.start_block (T := T c hc) (Q := plain) (x := .pre) (xn := .none)
    (I := up (bytesAt sPtr Al 32 .stack (Enc.encode (⟨⟩ : Io)))) (Al := Al) ho hrG.2 rfl rfl
    ⟨_, _, hd, rfl, hP, _, _, hd₁, rfl, ⟨_, _, hd₂, rfl, pt (o := 20) (by omega) hX, hA⟩, _, _,
      hd₃, rfl, ⟨_, _, hd₄, rfl, pt (o := 28) (by omega) hY, hB⟩, hI⟩
    ⟨by show (Al + 16) % 4 = 0; omega, by show 16 + 4 ≤ 32; decide,
      by show BlockKind.stack.mappedLo ≤ 16; decide⟩
    ⟨by show (Al + 24) % 4 = 0; omega, by show 24 + 4 ≤ 32; decide,
      by show BlockKind.stack.mappedLo ≤ 24; decide⟩ nofun
    -- the region's bytes are `io`'s, with the extent the rest pins
    (fun r hr => ⟨rsum (rsum r ⟨FHeap.empty, Know.none,
        Ghost.atExt StructSite.b (ECell.auth1 32 .stack Frac.one)⟩) rnil,
      StructLo.IoRest.make ⟨Al, _, hAl, LawfulEnc.size_encode _,
        fun _ => LawfulEnc.decode_encode _, r, _, FHeap.disjoint_empty _, rfl, hr, rfl, rfl, rfl⟩
        Backdrop.nil (FHeap.disjoint_empty _),
      fun l fc h => by simpa [FHeap.union_apply, FHeap.empty] using h⟩) hT hth hat hq
  exact ⟨rM, Res.plain_of hp, hi⟩

/-! ## The spawn, the child's end, the join and the free -/

/-- **`main`'s spawn of the child**: both start `work`. -/
theorem inv_spawn {k : ThreadId} {rM : Res} (hp : rM.Plain) (hi : (proto c hc wOf).inv G m)
    (hg : G 0 = gO rM .pre)
    (hf : (Thread.fork.run { m with current := 0 }).run = some (.ok (k, m'))) :
    k = 1 ∧ m'.current = 0 ∧ ∃ rP, plain rP ∧
      (proto c hc wOf).inv (upd (upd G 1 (gO rP (.work 0 0))) 0 (gO rM (.work 0 0))) m' := by
  obtain ⟨hs, hT, hx, hy⟩ := (thr_of' hi).spawn (by show (G 0).2 = _; rw [hg])
  obtain ⟨rfl, hcur, rP, hP, hi'⟩ := isP.spawn (x₀ := .work 0 0) (x₁ := .work 0 0) hp hi hg hf
    (fun r hr => by
      show up (pts _ 4 (BitVec.ofNat 32 (sx _))) r
      rw [hs, hx]; exact hr)
    (fun r hr => by
      show up (pts _ 4 (BitVec.ofNat 32 (sy _))) r
      rw [hs, hy]; exact hr)
    (by rw [hs]; exact hT)
  rw [hs] at hi'
  exact ⟨hs, hcur, rP, hP, hi'⟩

/-- A thread at the end of `work` goes on: `main` to its join, the child to its end. -/
theorem inv_leave {p : Ph} (hx : p.cx = 1) (hy : p.cy = 2)
    (hp : (t = 0 ∧ p = .joins) ∨ (t = 1 ∧ p = .fin)) (ha : a = .out ∨ a = .gone)
    (hb : b = .out ∨ b = .gone) (hi : (proto c hc wOf).inv (upd G t (gO rp (.work 1 2))) m) :
    (proto c hc wOf).inv (upd G t (gv a rnil b rnil rp p)) m := by
  have hT := thr_of hi
  have ex : sx (At' G t p) = sx (At' G t (.work 1 2)) := by
    have h : sx (At' G t p) + 1 = sx (At' G t (.work 1 2)) + p.cx := sx_move hT p
    omega
  have ey : sy (At' G t p) = sy (At' G t (.work 1 2)) := by
    have h : sy (At' G t p) + 2 = sy (At' G t (.work 1 2)) + p.cy := sy_move hT p
    omega
  refine isP.move p ha hb hi (fun r hr => ?_) (fun r hr => ?_) fun hT => hT.move p (.inr hp)
  · show up (pts _ 4 (BitVec.ofNat 32 (sx (At' G t p)))) r
    rw [ex]; exact hr
  · show up (pts _ 4 (BitVec.ofNat 32 (sy (At' G t p)))) r
    rw [ey]; exact hr

/-- **`main` goes to its join**. -/
theorem inv_joins (hi : (proto c hc wOf).inv (upd G 0 (gO rp (.work 1 2))) m) :
    (proto c hc wOf).inv (upd G 0 (gO rp .joins)) m :=
  inv_leave rfl rfl (.inl ⟨rfl, rfl⟩) (.inl rfl) (.inl rfl) hi

/-- **The child's end** (`QKid`). -/
theorem kid_end (hrp : ∀ l, rp.shared l = none)
    (hi : (proto c hc wOf).inv (upd G 1 (gO rp (.work 1 2))) m) :
    (proto c hc wOf).QKid 1 () G m d := by
  have hi' := inv_leave (p := .fin) rfl rfl (.inr ⟨rfl, rfl⟩) (.inr rfl) (.inr rfl) hi
  exact ⟨_, hi', ⟨rfl, rfl, rfl, hrp⟩, fun _ =>
    joinedAll_of_main (thr_of' hi').spawners (by decide)⟩

/-- **`main`'s join of the child**: `main` goes on at `done` with the child's part in its own. -/
theorem wp_join {σ : Type} {s : σ} {n : Nat} (hp : rp.Plain)
    (hi : (proto c hc wOf).inv (upd G 0 (gO rp .joins)) m)
    {Q : Unit × σ → (ThreadId → Gh) → Mem → Nat → Prop}
    (h : ∀ k G₁ m' rp', n = k + 1 → rp'.Plain → m'.current = 0 →
      (proto c hc wOf).inv (upd G₁ 0 (gO rp' .done)) m' → Q ((), s) G₁ m' k) :
    (proto c hc wOf).WP 0 ((joinC 1 : CM Tgt σ Unit).run s) Q G m n :=
  isP.join_wp (fun _ hf => hf.2.2.2) .done hp (by decide) (by decide)
    (by show (0 : Nat) < 1; decide) ⟨rfl, rfl, rfl⟩ hi (fun _ _ hT h0 => (hT.joins_rec h0).2.2.2)
    (fun Y r h0 hr => by
      show up (pts _ 4 (BitVec.ofNat 32 (sx (upd Y 0 .done)))) r
      rw [show sx (upd Y 0 .done) = sx Y by simp [sx, upd, h0, Ph.cx]]; exact hr)
    (fun Y r h0 hr => by
      show up (pts _ 4 (BitVec.ofNat 32 (sy (upd Y 0 .done)))) r
      rw [show sy (upd Y 0 .done) = sy Y by simp [sy, upd, h0, Ph.cy]]; exact hr)
    (fun _ _ _ hf h1 h0 hT => hT.join h0 (h1.trans hf.2.2.1)) h

/-- **At `done` `main` may free the `Pair`**: the rest pins the block, and the only other thread
is a joined child of `main`. -/
theorem freeable_done (hi : (proto c hc wOf).inv (upd G 0 (gO rp .done)) m)
    (hcur : m.current = 0) : m.Freeable StructSite.b := by
  obtain ⟨blk, hb, hl, -, hk⟩ := blk_of hi
  obtain ⟨-, hs, h1⟩ := (thr_of hi).joined (upd_self _ _ _)
  refine ⟨blk, hb, hl, by rw [hk]; nofun, freeRaces_of_joined (isP.csize hi) fun u hu => ?_⟩
  rw [hs] at hu
  rcases (by unfold ThreadId at *; omega : u = 0 ∨ u = 1) with rfl | rfl
  · exact .inl hcur.symm
  · exact .inr ⟨_, h1, hcur.symm, rfl, rfl⟩

/-- At `done` `main` joined every thread it spawned; a free keeps that. -/
theorem joined_free {q : Ptr} {x : Unit} (h : ((free q).run m).run = some (.ok (x, m')))
    (hi : (proto c hc wOf).inv (upd G 0 (gO rp .done)) m) : joinedAll 0 m' := by
  obtain ⟨h0, hs, h1⟩ := (thr_of hi).joined (upd_self _ _ _)
  refine joinedAll_of_threads (fun r hr _ => ?_) (free_runFacts h).1
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hr
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · rw [Array.getElem?_eq_getElem hi] at h0; rw [Option.some.inj h0]
  · rw [Array.getElem?_eq_getElem hi] at h1; rw [Option.some.inj h1]

end TwoLocksClient
end Zig
