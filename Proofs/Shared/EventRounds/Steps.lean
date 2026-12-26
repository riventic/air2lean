import Proofs.Shared.EventRounds.Protocol
import ZigLean.Sep.Mem.Local
import ZigLean.Sep.Fsym.Auto
import ZigLean.Sep.Thread.WPSteps
import ZigLean.Sep.Sync.LockSteps
import ZigLean.Sep.Sync.WordNewest

/-!
# The steps of the protocol of an event's two rounds

`main`'s start (`inv_of_box_part`), and the client's own ghost steps: a thread moves to its next place at
the same memory (`inv_move`), `main` spawns (`inv_spawnK`) and joins (`wp_join1`, `wp_join2`), a task
registers its `threadlocal` instances (`inv_setTls`) and ends (`inv_fin`, `inv_end`). Each shows the
places' shape and the event's rounds (`Facts`) after it. The sync objects' operations are in `Ops.lean`.
-/

open Zig Zig.Conc Zig.Conc.Proto Zig.FAssn

namespace Zig.EventRounds

/-- A thread out of the lock's code with the part `r` at the places `x`. -/
def gO (r : Res) (x : X) : Gh := (⟨.out, r, rnil⟩, x)

/-- A thread with the part `r` at the places `x` that holds the mutex and its resource `rL`. -/
def gH (r rL : Res) (x : X) : Gh := (⟨.holds, r, rL⟩, x)

/-- `main`'s post: `twice` returns 36 (it read 3 in the first round and 6 in the second), and every
thread is joined. -/
def QM : Except ErrName (BitVec 32) → (ThreadId → Gh) → Mem → Nat → Prop :=
  fun v _ m _ => v = .ok 36 ∧ allConsumed m

/-- No thread at the start. -/
def G0 : ThreadId → Gh := fun _ => (⟨.gone, rnil, rnil⟩, {})

variable [TlsSite] {Tgt : Type} {taskOf : Tgt → Option Ptr}

/-! ## `main`'s start -/

/-- **The `Box`'s bytes after `main`'s store**: the mutex, the event, the value. -/
theorem box_split {r : Res} {A : Nat} {bs : Array Byte} (hs : bs.size = 12)
    (h : up (bytesAt sPtr A 12 .stack bs) r) :
    (up (bytesAt (sPtr.add (0 : Nat)) A 12 .stack (bs.extract 0 4)) ⋆
      (up (bytesAt (sPtr.add (4 : Nat)) A 12 .stack (bs.extract 4 8)) ⋆
       up (bytesAt (sPtr.add (8 : Nat)) A 12 .stack (bs.extract 8 12)))) r := by
  have h0 : up (bytesAt (sPtr.add (0 : Nat)) A 12 .stack (bs.extract 0 12)) r := by
    have e1 : sPtr.add ((0 : Nat) : Int) = sPtr := by simp [sPtr, Ptr.add]
    have e2 : bs.extract 0 12 = bs := by rw [Array.extract_eq_self_iff]; omega
    rw [e1, e2]; exact h
  exact sep_mono_right
    (fun _ hr => StructLo.split_at hr (b := 8) (by omega) (by omega) (by omega))
    (StructLo.split_at h0 (b := 4) (by omega) (by omega) (by omega))

omit [TlsSite] in
theorem sep_box {PW PE PV E pl : FAssn} {r : Res}
    (h : (((PW ⋆ (PE ⋆ PV)) ⋆ E) ⋆ pl) r) : ((pl ⋆ (PV ⋆ PW)) ⋆ (PE ⋆ E)) r := by
  have e : (((PW ⋆ (PE ⋆ PV)) ⋆ E) ⋆ pl) = ((pl ⋆ (PV ⋆ PW)) ⋆ (PE ⋆ E)) := by ac_rfl
  rw [e] at h; exact h

/-- **Before the first spawn**: `main` owns the `Box` after its store (the mutex unlocked, the event
unset, the value 0) with its extent, and `Q`. It gives the event with the extent to the protocol's rest
and the value with the mutex's word to the lock, and keeps `Q`. -/
theorem inv_of_box_part {Q : FAssn} {m : Mem} {r rG : Res} {A : Nat} {bs : Array Byte}
    (hEv : Backdrop StructSite.env rG) (ho : FOwned (upd (fun _ => rnil) 0 r) rG m)
    (hF : ((up (bytesAt sPtr A 12 .stack bs) ⋆ bext StructSite.b 12 .stack) ⋆ Q) r)
    (hs : bs.size = 12)
    (hM : bs.extract 0 4 = Enc.encode (0 : BitVec 32))
    (hE : bs.extract 4 8 = Enc.encode (0 : BitVec 32))
    (hN : bs.extract 8 12 = Enc.encode (0 : BitVec 32))
    (hA : A % 4 = 0) (hth : m.threads = #[{ spawner := 0, joined := true, tls := TlsSite.tls }])
    (hat : m.atomics = #[]) (hq : m.waiters = #[]) :
    ∃ rM, Q rM ∧ (proto taskOf).inv (upd G0 0 (gO rM { ph := .pre })) m := by
  have h1 : m.threads.size = 1 := by rw [hth]; rfl
  have ht : 0 < m.threads.size := by rw [h1]; decide
  -- the block: every byte of the `Box` is `main`'s
  obtain ⟨blk, hblk, hl, hAd, hS, hK, hx⟩ :=
    ho.bytesOf ht (rfl : sPtr.block = some StructSite.b) (by rw [hs]; decide)
      (by rw [upd_self]; exact hF)
  have hx' : blk.bytes.extract 0 12 = bs := by
    have : sPtr.off.toNat = 0 := rfl
    rw [this, hs] at hx; exact hx
  have hext : ∀ a b, b ≤ 12 → blk.bytes.extract a b = bs.extract a b := fun a b hb => by
    rw [← hx', Array.extract_extract]; congr 1 <;> omega
  have hown12 : ∀ x, x < 12 → r.heap (StructSite.b, x) ≠ none := fun x hx12 => by
    obtain ⟨_, _, -, rfl, ⟨rBy, _, -, rfl, hBy, -⟩, -⟩ := hF
    refine rsum_heap_ne_l (rsum_heap_ne_l
      ((up_bytesAt_some hBy rfl (StructSite.b, x)).mpr ⟨rfl, ?_, ?_⟩))
    · show sPtr.off.toNat ≤ x; exact Nat.zero_le _
    · show x < sPtr.off.toNat + bs.size; rw [hs]; exact hx12
  -- each access to a byte of `main`'s part happened before `main`
  have hown0 : ∀ e ∈ m.footprint, e.block = StructSite.b →
      (∃ x, e.off ≤ x ∧ x < e.off + e.len ∧ x < 12) →
      VClock.le e.clock (m.clocks[0]!) = true := fun e he hb ⟨x, h1x, h2x, h3x⟩ =>
    (ho.owns 0 ht).1 e he
      (.inl ⟨x, h1x, h2x, by rw [hb, upd_self]; exact Res.excl_of_heap (hown12 x h3x)⟩)
  -- the pieces
  obtain ⟨_, _, hd, rfl, ⟨rM, _, hdM, rfl, hpM, ⟨rN, rW, hdNW, rfl, hN₁, hW₁⟩⟩,
      ⟨rB, rE, hdB, rfl, hB₁, hE₁⟩⟩ :=
    sep_box (sep_mono_left (fun _ h => sep_mono_left (fun _ h => box_split hs h) h) hF)
  refine ⟨rM, hpM, ?_⟩
  have hFresh : EV.Fresh m := by
    intro i l hl
    have hloc := hl.2
    simp [hat] at hloc
  -- the event's word
  obtain ⟨hevOk, hevz, hevv, -⟩ := StructLo.word_init (W := EV) rfl
    (by show (blk.addr + 4) % 4 = 0; rw [hAd]; omega) (by show 4 + 4 ≤ _; rw [hS]; decide)
    hblk hl hK hat (by
      show (intOfBytes 32 (blk.bytes.extract 4 (4 + 4))).run = _
      rw [hext 4 8 (by decide), hE]; exact intOfBytes_rmw 0)
    (fun e he hh => allLe_of_one h1 (by
      obtain ⟨heb, x, h1x, h2x, h3x, h4x⟩ := hh
      have h4x' : x < 4 + 4 := h4x
      exact hown0 e he heb ⟨x, h1x, h2x, by omega⟩))
  -- the mutex holds 0
  have h0 : L.U32 m 0 := by
    show (intOfBytes 32 (curBytes m StructSite.b 0 4)).run = _
    unfold curBytes; rw [hblk]
    simp only [Option.map_some, Option.getD_some]
    rw [hext 0 4 (by decide), hM]; exact intOfBytes_rmw 0
  -- the rest: `rB` (the event) as the cells, `rE` (the extent) and the globals
  have hBin : ∀ l, rB.heap l ≠ none ↔ EV.In l := fun l => by
    rw [up_bytesAt_some hB₁ rfl l]
    have e : (sPtr.add ((4 : Nat) : Int)).off.toNat = 4 := by simp [Ptr.add]
    rw [e, Array.size_extract, hs]
    show _ ↔ l.1 = StructSite.b ∧ 4 ≤ l.2 ∧ l.2 < 4 + 4
    simp
  obtain ⟨rX, hrX, ho'⟩ := StructLo.Rest.start (S := st) ht ho hd hdB hBin hB₁.2.1 hB₁.2.2
    (.of_bext rfl hA hE₁) hEv
  -- the ghost values
  have hGu : ∀ u, u ≠ 0 → upd G0 0 (gO rM { ph := .pre }) u = G0 u := fun u h => upd_ne _ _ h
  have hX0 : (upd G0 0 (gO rM { ph := .pre }) 0).2 = { ph := .pre } := by rw [upd_self]; rfl
  have hXu : ∀ u, u ≠ 0 → (upd G0 0 (gO rM { ph := .pre }) u).2 = {} := fun u h => by
    rw [hGu u h]; rfl
  have he : ∀ u, (upd G0 0 (gO rM { ph := .pre }) u).2.e = .out := fun u => by
    by_cases h : u = 0
    · subst h; rw [hX0]
    · rw [hXu u h]
  have hset0 : ¬ (EV.hist m)[0]!.Val (2 : BitVec 32) := fun h =>
    absurd (FEvent.val_eq h hevv) (by decide)
  refine ⟨rX, FLock.Inv.make (t := 0) (rL := rN) (rW := rW) ho'
    rfl ht (fun u hu => ?_) (by rw [upd_self, upd_self]; rfl) (by rw [upd_self]; exact hdM) hdNW
    (fun l => ?_) hW₁.2.1 hW₁.2.2 (fun u => ?_) (fun u => ?_) ?_
    ⟨blk, hblk, hl, by rw [hS]; exact of_decide_eq_true rfl,
      by show (blk.addr + 0) % 4 = 0; rw [hAd]; omega,
      by rw [hK]; decide, by rw [hK]; simp [BlockKind.mappedLo]⟩
    h0 (by rw [hat]; simp) (LockWord.waiters_empty hq)
    ((allLe_of_one h1 (VClock.le_refl _)).on _), ?_⟩
  · rw [upd_ne _ _ hu]
    unfold FLock.own; rw [hGu u hu]; split <;> simp [G0, FLock.prod, rnil_rsum]
  · rw [up_bytesAt_some hW₁ rfl l]
    have e : (sPtr.add ((0 : Nat) : Int)).off.toNat = 0 := by simp [Ptr.add]
    rw [e, Array.size_extract, hs]
    refine .trans ?_ L.in_iff.symm
    show _ ↔ l.1 = StructSite.b ∧ 0 ≤ l.2 ∧ l.2 < 0 + 4
    simp
  · by_cases hu : u = 0
    · subst hu; rw [upd_self]; exact .inl ⟨.inl rfl, ht, rfl⟩
    · rw [hGu u hu]; exact .inr rfl
  · by_cases hu : u = 0
    · subst hu; rw [upd_self]; rfl
    · rw [hGu u hu]; rfl
  · -- the value: 0
    show R (fun u => (upd G0 0 (gO rM { ph := .pre }) u).2) rN
    unfold R
    dsimp only
    rw [hXu 1 (by decide), hXu 2 (by decide)]
    rw [hN] at hN₁
    exact ⟨⟨A, 12, .stack, Enc.encode (0 : BitVec 32), by simp [Ptr.add]; omega,
      LawfulEnc.size_encode _, LawfulEnc.decode_encode _, hN₁.1, by decide⟩, hN₁.2.1, hN₁.2.2⟩
  · refine ⟨⟨by rw [hth]; rfl, by show (upd G0 0 _ 0).2.ph.isMain = true; rw [hX0]; rfl,
        fun u hu => hXu u (by unfold ThreadId at *; omega),
        .inl ⟨h1, by show (upd G0 0 _ 0).2.ph = .pre; rw [hX0],
          hXu 1 (by decide), hXu 2 (by decide)⟩⟩,
      hrX, ⟨blk, hblk, hl, hS, hK⟩, hevOk.on _,
      FEvent.Inv.start (E := E) hevz hevv he hq hFresh, ?_, fun w hw => by simp [hq] at hw⟩
    refine ⟨fun u _ k _ hk => by omega, fun j hj _ _ => by omega, fun _ => ?_, fun h => ?_,
      fun h => ?_, fun h => ?_⟩
    · rw [hevz]
      refine iff_of_false hset0 fun h => ?_
      rw [show (upd G0 0 (gO rM { ph := .pre }) 0).2.ph.cur = 1 by rw [hX0]; rfl,
        hXu 1 (by decide)] at h
      rcases h with (h | h) | h <;> cases h
    all_goals
      exfalso
      rw [hX0] at h; cases h

/-! ## Field pointers and the threads -/

/-- A field pointer of the `Box` from the protocol's invariant (`StructLo.proj`). -/
theorem projI {G : ThreadId → Gh} {m : Mem} (hi : (proto taskOf).inv G m) {k : Nat} (hk : k ≤ 12) :
    (ptrProject sPtr (·.add k)).run m = pure (sPtr.add k, m) := by
  obtain ⟨rX, -, hu⟩ := hi
  exact StructLo.proj (S := st) hu.blk hk

/-! ## A thread's ghost steps -/

omit [TlsSite] in
/-- **The rounds after `main`'s move to `x`** at the same writes. -/
theorem Facts.main {Y : ThreadId → X} {h : Array Word.Entry} {c : Array VClock} {x : X}
    (f : Facts Y h c) (hx : x.ph.isMain = true)
    (iss : x.ph ≠ .rs → (h[h.size - 1]!.Val (2 : BitVec 32) ↔ (Y x.ph.cur).Pst))
    (d1 : x.ph.d1 = true → (Y 1).Pst) (d2 : x.ph.d2 = true → (Y 2).Pst)
    (nw : x.ph.sy = true → VClock.le h[h.size - 1]!.clock (c[0]!) = true) :
    Facts (upd Y 0 x) h c := by
  have h1 : upd Y 0 x 1 = Y 1 := upd_ne _ _ (by decide)
  have h2 : upd Y 0 x 2 = Y 2 := upd_ne _ _ (by decide)
  refine ⟨fun u hu => ?_, f.one, ?_, ?_, ?_, ?_⟩
  · by_cases e : u = 0
    · subst e; rw [upd_self] at hu; exact (Ph.main_task hx (Ph.early_task hu)).elim
    · rw [upd_ne _ _ e] at hu; exact f.zl u hu
  all_goals rw [upd_self]
  · rw [upd_ne _ _ (Ph.cur_ne _)]; exact iss
  · rw [h1]; exact d1
  · rw [h2]; exact d2
  · exact nw

omit [TlsSite] in
/-- **The rounds after a task's move to `x`** at the same writes. -/
theorem Facts.task {Y : ThreadId → X} {h : Array Word.Entry} {c : Array VClock} {t : ThreadId}
    {x : X} (f : Facts Y h c) (ht : t ≠ 0) (he : x.ph.early = true → (Y t).ph.early = true)
    (hP : x.Pst ↔ (Y t).Pst) : Facts (upd Y t x) h c := by
  have h0 : upd Y t x 0 = Y 0 := upd_ne _ _ (Ne.symm ht)
  have hp : ∀ u, (upd Y t x u).Pst ↔ (Y u).Pst := fun u => by
    by_cases e : u = t
    · subst e; rw [upd_self]; exact hP
    · rw [upd_ne _ _ e]
  refine ⟨fun u hu => ?_, f.one, ?_, ?_, ?_, ?_⟩
  · by_cases e : u = t
    · subst e; rw [upd_self] at hu; exact f.zl u (he hu)
    · rw [upd_ne _ _ e] at hu; exact f.zl u hu
  all_goals rw [h0]
  · rw [hp]; exact f.iss
  · rw [hp]; exact f.d1
  · rw [hp]; exact f.d2
  · exact f.nw

/-- **`U` after a thread's own ghost step** to `g`, out of the event's code, across a step that
keeps the memory model's data (none, or a join): the shape and the rounds are given. -/
theorem U.place {G : ThreadId → Gh} {rX : Res} {m m' : Mem} {t : ThreadId} {g : Gh}
    (hu : U G rX m) (hb : m'.blocks = m.blocks) (ha : m'.atomics = m.atomics)
    (hf : m'.footprint = m.footprint) (hh : ∀ l, m'.heap l = m.heap l)
    (hts : m'.threads.size = m.threads.size) (hw : m'.waiters = m.waiters)
    (hn : m.nextMsg ≤ m'.nextMsg)
    (hclk : ∀ u : ThreadId, VClock.le (m.clocks[u]!) (m'.clocks[u]!) = true)
    (he₀ : (G t).2.e = .out ∨ (G t).2.e = .sd) (he : g.2.e = .out)
    (hwx : (G t).2.ph.isMain = true → g.2.ph.isMain = true) (hl : ELive g → ELive (G t))
    (hz : E.Live g → E.Live (G t) ∨ FEvent.ResetsLe (EV.hist m) (m.clocks[t]!))
    (hsh : Shape (fun u => (upd G t g u).2) m')
    (hfc : Facts (fun u => (upd G t g u).2) (EV.hist m) m.clocks) : U (upd G t g) rX m' := by
  obtain ⟨hwE, hhE⟩ := hu.ev.fields_size hb ha hf hts hclk
  have hkE : EV.key m' = EV.key m := Mem.wordKey_of_blocks hb _ _ _
  have hkL : L.key m' = L.key m := Mem.wordKey_of_blocks hb _ _ _
  have hI : E.Inv L (upd G t g) m :=
    hu.einv.toOut he₀ (.inl he) (fun h => by cases he.symm.trans h) hwx
      (fun h => by cases he.symm.trans h) (.inr hz)
  refine ⟨hsh, hu.rest.congr fun l _ => hh l, hu.blk.of_blocks hb, hwE.anti fun u h => ?_,
    hI.frame (t := t) (fun _ _ => rfl) rfl rfl hhE hw hclk (Nat.le_of_eq hts.symm) id id
      (hu.einv.fresh.of_eq ha hn) hkE hkL, by rw [hhE]; exact hfc.mono hclk,
    fun w hw' => by rw [hw] at hw'; rw [hkE, hkL]; exact hu.q w hw'⟩
  by_cases e : u = t
  · subst e; rw [upd_self] at h; exact hl h
  · rwa [upd_ne _ _ e] at h

/-- `R` reads only the threads' stores. -/
theorem R_congr {Y Y' : ThreadId → X} {r : Res} (h1 : (Y' 1).cnt = (Y 1).cnt)
    (h2 : (Y' 2).cnt = (Y 2).cnt) (h : R Y r) : R Y' r := by
  unfold R at h ⊢; rw [h1, h2]; exact h

/-- `R` after a change of one thread's place that keeps what it stored. -/
theorem R_upd {G : ThreadId → Gh} {t : ThreadId} {g : Gh} {r : Res} (hc : g.2.cnt = (G t).2.cnt)
    (h : L.R G r) : L.R (upd G t g) r := by
  have hcu : ∀ u, (upd G t g u).2.cnt = (G u).2.cnt := fun u => by
    by_cases e : u = t
    · subst e; rw [upd_self]; exact hc
    · rw [upd_ne _ _ e]
  exact R_congr (Y := fun u => (G u).2) (Y' := fun u => (upd G t g u).2) (hcu 1) (hcu 2) h

/-- **The protocol after a thread's own ghost step** from `g₀` to `g₁` at the same memory: the same
place, part and resource in the lock, the same store of the value. -/
theorem inv_move {G : ThreadId → Gh} {m : Mem} {t : ThreadId} {g₀ g₁ : Gh}
    (hi : (proto taskOf).inv (upd G t g₀) m) (h1 : g₁.1 = g₀.1) (hc : g₁.2.cnt = g₀.2.cnt)
    (he₀ : g₀.2.e = .out ∨ g₀.2.e = .sd) (he : g₁.2.e = .out)
    (hwx : g₀.2.ph.isMain = true → g₁.2.ph.isMain = true) (hl : ELive g₁ → ELive g₀)
    (h : ∀ rX, U (upd G t g₀) rX m →
      (E.Live g₁ → E.Live g₀ ∨ FEvent.ResetsLe (EV.hist m) (m.clocks[t]!)) ∧
      Shape (upd (fun u => (upd G t g₀ u).2) t g₁.2) m ∧
      Facts (upd (fun u => (upd G t g₀ u).2) t g₁.2) (EV.hist m) m.clocks) :
    (proto taskOf).inv (upd G t g₁) m := by
  obtain ⟨rX, hL, hu⟩ := hi
  obtain ⟨hz, hsh, hfc⟩ := h rX hu
  have hG : upd (upd G t g₀) t g₁ = upd G t g₁ := upd_upd _ _ _ _
  refine ⟨rX, ?_, ?_⟩
  · have := hL.relabel (t := t) (g := g₁) (by rw [upd_self]; show g₁.1.ph = g₀.1.ph; rw [h1])
      (by rw [upd_self]; show g₁.1.part = g₀.1.part; rw [h1])
      (by rw [upd_self]; show g₁.1.held = g₀.1.held; rw [h1])
      (fun r hR => R_upd (by rw [upd_self]; exact hc) hR)
    rwa [hG] at this
  · have := hu.place (t := t) (g := g₁) (m' := m) rfl rfl rfl (fun _ => rfl) rfl rfl (Nat.le_refl _)
      (fun _ => VClock.le_refl _) (by rw [upd_self]; exact he₀) he (by rw [upd_self]; exact hwx)
      (by rw [upd_self]; exact hl) (by rw [upd_self]; exact hz) (by rw [upd_snd]; exact hsh)
      (by rw [upd_snd]; exact hfc)
    rwa [hG] at this

/-- `main` is live at each of its places out of the event's code. -/
theorem main_live {g : Gh} (hm : g.2.ph.isMain = true) (he : g.2.e = .out) : E.Live g :=
  ⟨.inl hm, fun h => by
    have h' : g.2.e.Setting := h
    rw [he] at h'; rcases h' with h' | h' <;> cases h'⟩

/-- **`main`'s next place `p₁`**, out of the event's code, between the same spawns and joins. -/
theorem inv_main {G : ThreadId → Gh} {m : Mem} {f : FLG} {p₀ p₁ : Ph}
    (hi : (proto taskOf).inv (upd G 0 (f, { ph := p₀ })) m) (hm₀ : p₀.isMain = true)
    (hm : p₁.isMain = true) (hp : p₀ = .pre → p₁ = .pre) (ho : p₀.one = true → p₁.one = true)
    (hl : p₀.late = true → p₁.late = true) (hj : p₀.rec1 = p₁.rec1 ∧ p₀.rec2 = p₁.rec2)
    (h : ∀ rX, U (upd G 0 (f, { ph := p₀ })) rX m →
      Facts (upd (fun u => (upd G 0 (f, { ph := p₀ }) u).2) 0 { ph := p₁ }) (EV.hist m) m.clocks) :
    (proto taskOf).inv (upd G 0 (f, { ph := p₁ })) m := by
  have hc : ({ ph := p₁ } : X).cnt = ({ ph := p₀ } : X).cnt := by
    revert hm hm₀; cases p₀ <;> cases p₁ <;> decide
  refine inv_move hi rfl hc (.inl rfl) rfl (fun _ => hm) (fun _ => .inr (main_live hm₀ rfl))
    fun rX hu => ⟨fun _ => .inl (main_live hm₀ rfl), ?_, h rX hu⟩
  have hs := hu.shape
  exact Shape.updMain hs hm (by rw [upd_self]; exact hp) (by rw [upd_self]; exact ho)
    (by rw [upd_self]; exact hl) (by rw [upd_self]; exact hj)

/-- **`U` after a task's move to its next place `p₁`**, out of the event's code, before its
`set`. -/
theorem U.task {G : ThreadId → Gh} {rX : Res} {m : Mem} {t : ThreadId} {f : FLG} {p₀ p₁ : Ph}
    {i : Array (BlockId × BlockId)}
    (hu : U (upd G t (f, { ph := p₀, tls := i })) rX m) (h₀ : p₀.early = true)
    (h₁ : p₁.early = true ∨ p₁ = .st) : U (upd G t (f, { ph := p₁, tls := i })) rX m := by
  have hk : p₁.isTask = true := h₁.elim Ph.early_task fun e => by rw [e]; rfl
  have hP : ∀ p : Ph, (p.early = true ∨ p = .st) → ¬ ({ ph := p, tls := i } : X).Pst := fun p hp h => by
    rcases h with (h | h) | h
    · cases h
    · cases h
    · have h' : p = .fin := h
      rw [h'] at hp; rcases hp with hp | hp <;> cases hp
  have := hu.place (t := t) (g := (f, { ph := p₁, tls := i })) (m' := m) rfl rfl rfl (fun _ => rfl) rfl rfl
    (Nat.le_refl _) (fun _ => VClock.le_refl _) (by rw [upd_self]; exact .inl rfl) rfl
    (by rw [upd_self]; exact fun h => (Ph.main_task h (Ph.early_task h₀)).elim)
    (fun _ => by rw [upd_self]; exact .inl h₀)
    (fun _ => .inr (hu.facts.zl t (by rw [upd_self]; exact h₀))) ?_ ?_
  · rwa [upd_upd] at this
  all_goals rw [upd_snd]
  · exact Shape.updTask hu.shape (by rw [upd_self]; exact Ph.early_task h₀) hk (by rw [upd_self])
  · refine hu.facts.task (fun e => ?_) (fun _ => by rw [upd_self]; exact h₀)
      (iff_of_false (hP _ h₁) (by rw [upd_self]; exact hP _ (.inl h₀)))
    subst e
    have := hu.shape.2.1
    dsimp only at this; rw [upd_self] at this
    exact Ph.main_task this (Ph.early_task h₀)

/-- **A task's next place `p₁`** (`U.task`) at the same store of the value. -/
theorem inv_task {G : ThreadId → Gh} {m : Mem} {t : ThreadId} {f : FLG} {p₀ p₁ : Ph}
    {i : Array (BlockId × BlockId)}
    (hi : (proto taskOf).inv (upd G t (f, { ph := p₀, tls := i })) m) (h₀ : p₀.early = true)
    (h₁ : p₁.early = true ∨ p₁ = .st)
    (hc : ({ ph := p₁, tls := i } : X).cnt = ({ ph := p₀, tls := i } : X).cnt) :
    (proto taskOf).inv (upd G t (f, { ph := p₁, tls := i })) m := by
  obtain ⟨rX, hL, hu⟩ := hi
  have := hL.relabel (t := t) (g := (f, { ph := p₁, tls := i })) (by rw [upd_self]; rfl)
    (by rw [upd_self]; rfl) (by rw [upd_self]; rfl)
    (fun r hR => R_upd (by rw [upd_self]; exact hc) hR)
  rw [upd_upd] at this
  exact ⟨rX, this, hu.task h₀ h₁⟩

/-- **A task's end of its `set`** (`sd`): it leaves the event's code. -/
theorem inv_fin {G : ThreadId → Gh} {m : Mem} {t : ThreadId} {rp : Res}
    {i : Array (BlockId × BlockId)}
    (hi : (proto taskOf).inv (upd G t (E.set (gO rp { ph := .st, tls := i }) .sd)) m) :
    (proto taskOf).inv (upd G t (gO rp { ph := .fin, tls := i })) m := by
  refine inv_move hi rfl rfl (.inr rfl) rfl (fun h => by cases h) (fun h => ?_)
    fun rX hu => ⟨fun h => ?_, ?_, ?_⟩
  · rcases h with h | ⟨h | h | h, -⟩ <;> cases h
  · rcases h with ⟨h | h | h, -⟩ <;> cases h
  · exact Shape.updTask hu.shape (by rw [upd_self]; rfl) rfl (by rw [upd_self]; rfl)
  · refine hu.facts.task (fun e => ?_) (fun h => by cases h)
      (iff_of_true (.inr rfl) (by rw [upd_self]; exact .inl (.inr rfl)))
    subst e
    have := hu.shape.2.1
    dsimp only at this; rw [upd_self] at this; cases this

/-- **A task's end**, after its `set`: it leaves the lock for good. -/
theorem inv_end {G : ThreadId → Gh} {m : Mem} {t : ThreadId} {rp : Res}
    {i : Array (BlockId × BlockId)}
    (h : (proto taskOf).inv (upd G t (gO rp { ph := .fin, tls := i })) m) :
    (proto taskOf).inv (upd G t (⟨.gone, rp, rnil⟩, { ph := .fin, tls := i })) m := by
  obtain ⟨rX, hL, hu⟩ := h
  have hG : upd (upd G t (gO rp { ph := .fin, tls := i })) t (⟨.gone, rp, rnil⟩, { ph := .fin, tls := i }) =
      upd G t (⟨.gone, rp, rnil⟩, { ph := .fin, tls := i }) := upd_upd _ _ _ _
  refine ⟨rX, ?_, ?_⟩
  · have := hL.ghost (t := t) (g := (⟨.gone, rp, rnil⟩, { ph := .fin, tls := i })) (by rw [upd_self]; rfl)
      (.inr (.inl rfl)) (by rw [upd_self]; rfl) rfl (fun h => absurd rfl h)
      (fun r hR => R_upd (by rw [upd_self]; rfl) hR)
    rwa [hG] at this
  · have hn : ¬ E.Live (gO rp { ph := .fin, tls := i }) := by rintro ⟨h | h | h, -⟩ <;> cases h
    have := hu.place (t := t) (g := (⟨.gone, rp, rnil⟩, { ph := .fin, tls := i })) (m' := m) rfl rfl rfl
      (fun _ => rfl) rfl rfl (Nat.le_refl _) (fun _ => VClock.le_refl _)
      (by rw [upd_self]; exact .inl rfl) rfl (by rw [upd_self]; exact id)
      (by rw [upd_self]; exact (ELive_snd rfl).mp) (fun h => absurd ((Live_snd rfl).mp h) hn)
      (by rw [hG]; have := hu.shape; rw [upd_snd] at this ⊢; exact this)
      (by rw [hG]; have := hu.facts; rw [upd_snd] at this ⊢; exact this)
    rwa [hG] at this

/-- **A task's start of its `threadlocal` instances** `ids` (`tlsEnter`): its record lists them. -/
theorem inv_setTls {G : ThreadId → Gh} {m : Mem} {t : ThreadId} {rp : Res} {p : Ph}
    (hp : p.isTask = true) (hi : (proto taskOf).inv (upd G t (gO rp { ph := p })) m)
    (ids : Array (BlockId × BlockId)) :
    (proto taskOf).inv (upd G t (gO rp { ph := p, tls := ids })) (m.setTls t ids) := by
  obtain ⟨rX, hL, hu⟩ := hi
  have hG : upd (upd G t (gO rp { ph := p })) t (gO rp { ph := p, tls := ids }) =
      upd G t (gO rp { ph := p, tls := ids }) := upd_upd _ _ _ _
  refine ⟨rX, ?_, ?_⟩
  · have := hL.relabel (t := t) (g := gO rp { ph := p, tls := ids }) (by rw [upd_self]; rfl)
      (by rw [upd_self]; rfl) (by rw [upd_self]; rfl) (fun r hR => R_upd (by rw [upd_self]; rfl) hR)
    rw [hG] at this
    refine this.setTls t ids ((hu.shape.tls_task (t := t) (by rw [upd_self]; exact hp)).trans ?_)
    rw [upd_self]; rfl
  · have := hu.place (t := t) (g := gO rp { ph := p, tls := ids }) (m' := m.setTls t ids) rfl rfl rfl
      (fun _ => rfl) (Mem.setTls_threads_size m t ids) rfl (Nat.le_refl _) (fun _ => VClock.le_refl _)
      (by rw [upd_self]; exact .inl rfl) rfl (by rw [upd_self]; exact id)
      (by rw [upd_self]; exact id) (by rw [upd_self]; exact .inl) ?_ ?_
    · rwa [hG] at this
    all_goals rw [upd_snd]
    · have := hu.shape.setTls (t := t) (by rw [upd_self]; exact hp) ids
      dsimp only at this ⊢
      rwa [upd_self] at this
    · refine hu.facts.task (fun e => ?_) (by rw [upd_self]; exact id) (by rw [upd_self]; exact Iff.rfl)
      subst e
      have := hu.shape.2.1
      dsimp only at this; rw [upd_self] at this
      exact Ph.main_task this hp

/-! ## The spawns -/

/-- **The threads after `main`'s spawn of task `k`**: one more, spawned by `main`, not joined. -/
theorem shape_spawn {G : ThreadId → Gh} {m : Mem} {k : ThreadId} {rM rP : Res} {p₁ : Ph}
    (h : Shape (fun u => (G u).2) m)
    (hk : (k = 1 ∧ (G 0).2.ph = .pre ∧ p₁ = .w1) ∨ (k = 2 ∧ (G 0).2.ph = .zr ∧ p₁ = .w2)) :
    m.threads.size = k ∧ (G k).2 = {} ∧
      Shape (fun u => (upd (upd G k (gO rP { ph := .lk })) 0 (gO rM { ph := p₁ }) u).2)
        { m with threads := m.threads.push { spawner := 0, joined := false } } := by
  obtain ⟨h00, -, hn, hc⟩ := h
  have hk0 : k ≠ 0 := by rcases hk with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
  have e0 : (upd (upd G k (gO rP { ph := .lk })) 0 (gO rM { ph := p₁ }) 0).2 = { ph := p₁ } := by
    rw [upd_self]; rfl
  have ek : (upd (upd G k (gO rP { ph := .lk })) 0 (gO rM { ph := p₁ }) k).2 = { ph := .lk } := by
    rw [upd_ne _ _ hk0, upd_self]; rfl
  have eu : ∀ u, u ≠ 0 → u ≠ k →
      upd (upd G k (gO rP { ph := .lk })) 0 (gO rM { ph := p₁ }) u = G u :=
    fun u h0 hk => by rw [upd_ne _ _ h0, upd_ne _ _ hk]
  have hpush : ∀ i, i < m.threads.size →
      (m.threads.push ({ spawner := 0, joined := false } : ThreadRec))[i]? = m.threads[i]? :=
    fun i hi => by simp only [Array.getElem?_push]; rw [ite_eq_right_iff.mpr (by omega)]
  have hnew : (m.threads.push ({ spawner := 0, joined := false } : ThreadRec))[m.threads.size]? =
      some { spawner := 0, joined := false } := by simp
  generalize upd (upd G k (gO rP { ph := .lk })) 0 (gO rM { ph := p₁ }) = G' at e0 ek eu ⊢
  dsimp only at hc hn
  rcases hk with ⟨rfl, h0, rfl⟩ | ⟨rfl, h0, rfl⟩
  · rcases hc with ⟨a, -, c, d⟩ | ⟨-, b, -⟩ | ⟨-, b, -⟩
    · refine ⟨a, c, ?_, ?_, fun u hu => ?_, .inr (.inl ⟨?_, ?_, ?_, ?_, ?_⟩)⟩
      · show (m.threads.push _)[0]? = _; rw [hpush 0 (by omega)]; exact h00
      · show (G' 0).2.ph.isMain = true; rw [e0]; rfl
      · show (G' u).2 = _
        rw [eu u (by unfold ThreadId at *; omega) (by unfold ThreadId at *; omega)]; exact hn u hu
      · show (m.threads.push _).size = 2; rw [Array.size_push, a]
      · show (G' 0).2.ph.one = true; rw [e0]; rfl
      · show (m.threads.push _)[1]? = some { spawner := 0, joined := false, tls := (G' 1).2.tls }
        rw [ek, show 1 = m.threads.size by omega]; exact hnew
      · show (G' 1).2.ph.isTask = true; rw [ek]; rfl
      · show (G' 2).2 = _; rw [eu 2 (by decide) (by decide)]; exact d
    · rw [h0] at b; cases b
    · rw [h0] at b; cases b
  · rcases hc with ⟨-, b, -⟩ | ⟨a, -, c, d, f⟩ | ⟨-, b, -⟩
    · rw [h0] at b; cases b
    · refine ⟨a, f, ?_, ?_, fun u hu => ?_, .inr (.inr ⟨?_, ?_, ?_, ?_, ?_, ?_⟩)⟩
      · show (m.threads.push _)[0]? = _; rw [hpush 0 (by omega)]; exact h00
      · show (G' 0).2.ph.isMain = true; rw [e0]; rfl
      · show (G' u).2 = _
        rw [eu u (by unfold ThreadId at *; omega) (by unfold ThreadId at *; omega)]; exact hn u hu
      · show (m.threads.push _).size = 3; rw [Array.size_push, a]
      · show (G' 0).2.ph.late = true; rw [e0]; rfl
      · show (G' 1).2.ph.isTask = true; rw [eu 1 (by decide) (by decide)]; exact d
      · show (G' 2).2.ph.isTask = true; rw [ek]; rfl
      · show (m.threads.push _)[1]? = some { (G' 0).2.ph.rec1 with tls := (G' 1).2.tls }
        rw [hpush 1 (by omega), c, e0, eu 1 (by decide) (by decide)]; rfl
      · show (m.threads.push _)[2]? = some { (G' 0).2.ph.rec2 with tls := (G' 2).2.tls }
        rw [e0, ek, show 2 = m.threads.size by omega]; exact hnew
    · rw [h0] at b; cases b

/-- **`main`'s spawn of task `k`** keeps `U`: the task starts at `lk` with a clock above `main`'s,
so above every reset. -/
theorem U_spawn {G : ThreadId → Gh} {rX : Res} {m m' : Mem} {k : ThreadId} {rM rP : Res}
    {p₁ : Ph} (hu : U G rX m) (he₀ : (G 0).2.e = .out)
    (hk : (k = 1 ∧ (G 0).2.ph = .pre ∧ p₁ = .w1) ∨ (k = 2 ∧ (G 0).2.ph = .zr ∧ p₁ = .w2))
    (hcs : m.clocks.size = m.threads.size)
    (hf : (Thread.fork.run { m with current := 0 }).run = some (.ok (k, m'))) :
    U (upd (upd G k (gO rP { ph := .lk })) 0 (gO rM { ph := p₁ })) rX m' := by
  obtain ⟨hsz, hGk, hsh⟩ := shape_spawn (rM := rM) (rP := rP) hu.shape hk
  have hfork := hf
  change ((Thread.forkWith false).run { m with current := 0 }).run = some (.ok (k, m')) at hfork
  have hk0 : k ≠ 0 := by rcases hk with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
  have ht0 : 0 < m.threads.size := by unfold ThreadId at *; omega
  obtain ⟨hclk, hnew⟩ := fork_mem_clocks ht0 hcs hfork
  rw [hsz] at hnew
  have hm0 : (G 0).2.ph.isMain = true := hu.shape.2.1
  have hl0 : E.Live (G 0) := main_live hm0 he₀
  have hm₁ : p₁.isMain = true := by rcases hk with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> rfl
  have h0 : upd (upd G k (gO rP { ph := .lk })) 0 (gO rM { ph := p₁ }) 0 = gO rM { ph := p₁ } :=
    upd_self _ _ _
  have hk' : upd (upd G k (gO rP { ph := .lk })) 0 (gO rM { ph := p₁ }) k = gO rP { ph := .lk } := by
    rw [upd_ne _ _ hk0, upd_self]
  have hX : ∀ u, u ≠ 0 → u ≠ k →
      upd (upd G k (gO rP { ph := .lk })) 0 (gO rM { ph := p₁ }) u = G u :=
    fun u h0 hk => by rw [upd_ne _ _ h0, upd_ne _ _ hk]
  obtain ⟨hwE, hhE⟩ := hu.ev.forkLive (A' := fun u =>
      ELive (upd (upd G k (gO rP { ph := .lk })) 0 (gO rM { ph := p₁ }) u)) ht0 hcs hfork
    (fun u hu' h => by
      by_cases e0 : u = 0
      · subst e0; exact .inr hl0
      · rwa [hX u e0 (by unfold ThreadId at *; omega)] at h) (fun _ => .inr hl0)
  have hz0 := hu.einv.zle 0 hl0
  have hJ : E.Inv L (upd (upd G k (gO rP { ph := .lk })) 0 (gO rM { ph := p₁ })) m :=
    FEvent.Inv.out_upd (FEvent.Inv.out_upd hu.einv (t := k) (g := gO rP { ph := .lk })
      (show (G k).2.e = .out by rw [hGk]) rfl
      (fun h => by
        have h' : (G k).2.ph.isMain = true := h
        rw [hGk] at h'; cases h')
      (.inr fun h => by rcases h with ⟨h | h | h, -⟩ <;> cases h))
    (t := 0) (g := gO rM { ph := p₁ }) (by rw [upd_ne _ _ (Ne.symm hk0)]; exact he₀) rfl
    (fun _ => hm₁) (.inr fun _ => .inl (by rw [upd_ne _ _ (Ne.symm hk0)]; exact hl0))
  -- the facts of the rounds
  have hfc := hu.facts
  have hlk : ¬ ({ ph := .lk } : X).Pst := by rintro ((h | h) | h) <;> cases h
  have hnP : ¬ (G k).2.Pst := by rw [hGk]; rintro ((h | h) | h) <;> cases h
  have hns : ¬ (EV.hist m)[(EV.hist m).size - 1]!.Val (2 : BitVec 32) := fun h =>
    hnP (by
      have := (hfc.iss (by rcases hk with ⟨-, e, -⟩ | ⟨-, e, -⟩ <;> rw [e] <;> decide)).mp h
      rcases hk with ⟨rfl, e, -⟩ | ⟨rfl, e, -⟩ <;> rw [e] at this <;> exact this)
  have hF : Facts (fun u => (upd (upd G k (gO rP { ph := .lk })) 0 (gO rM { ph := p₁ }) u).2)
      (EV.hist m) m'.clocks := by
    refine ⟨fun u h => ?_, hfc.one, fun _ => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · by_cases e0 : u = 0
      · subst e0; exact hz0.trans (hclk 0)
      by_cases ek : u = k
      · subst ek; exact hz0.trans hnew
      rw [hX u e0 ek] at h; exact (hfc.zl u h).trans (hclk u)
    · rw [h0]
      refine iff_of_false hns ?_
      have : p₁.cur = k := by rcases hk with ⟨rfl, -, rfl⟩ | ⟨rfl, -, rfl⟩ <;> rfl
      show ¬ (upd (upd G k (gO rP { ph := .lk })) 0 (gO rM { ph := p₁ }) p₁.cur).2.Pst
      rw [this, hk']; exact hlk
    all_goals
      rw [h0] at h
      rcases hk with ⟨rfl, e, rfl⟩ | ⟨rfl, e, rfl⟩ <;> first | cases h | skip
    rw [hX 1 (by decide) (by decide)]
    exact hfc.d1 (by show (G 0).2.ph.d1 = true; rw [e]; rfl)
  rw [Proto.forkWith_run] at hfork
  simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at hfork
  obtain ⟨-, rfl⟩ := hfork
  exact ⟨Shape.congr hsh rfl (fun _ => rfl) (fun _ => rfl) (fun _ h => h), hu.rest.congr fun _ _ => rfl, hu.blk,
    hwE, hJ.frame (t := 0) (fun _ _ => rfl) rfl rfl hhE rfl hclk (by simp) id id
      (hu.einv.fresh.of_eq rfl (Nat.le_refl _)) rfl rfl, by rw [hhE]; exact hF, hu.q⟩

/-- The value after a spawn: the new task has not stored it. -/
theorem R_spawn {G : ThreadId → Gh} {k : ThreadId} {rM rP : Res} {p₁ : Ph} {r : Res}
    (hk0 : k ≠ 0) (hGk : (G k).2 = {}) (h : L.R G r) :
    L.R (upd (upd G k (gO rP { ph := .lk })) 0 (gO rM { ph := p₁ })) r := by
  have hc : ∀ u, u ≠ 0 →
      (upd (upd G k (gO rP { ph := .lk })) 0 (gO rM { ph := p₁ }) u).2.cnt = (G u).2.cnt :=
    fun u hu => by
      rw [upd_ne _ _ hu]
      by_cases e : u = k
      · subst e; rw [upd_self, hGk]; rfl
      · rw [upd_ne _ _ e]
  exact R_congr (Y := fun u => (G u).2) (Y' := fun u => (upd (upd G k _) 0 _ u).2)
    (hc 1 (by decide)) (hc 2 (by decide)) h

/-- **`main`'s spawn of task `k`**: `main` copies its duplicable plain mode `rM` for the task
(`EUpd.plain_split`), then forks. -/
theorem inv_spawnK {G : ThreadId → Gh} {m m' : Mem} {c k : ThreadId} {rM : Res} {p₀ p₁ : Ph}
    (hp : rM.Plain) (hi : (proto taskOf).inv G m) (hg : G 0 = gO rM { ph := p₀ })
    (hk : (k = 1 ∧ p₀ = .pre ∧ p₁ = .w1) ∨ (k = 2 ∧ p₀ = .zr ∧ p₁ = .w2))
    (hf : (Thread.fork.run { m with current := 0 }).run = some (.ok (c, m'))) :
    c = k ∧ m'.current = 0 ∧ ∃ rP, plain rP ∧
      (proto taskOf).inv (upd (upd G k (gO rP { ph := .lk })) 0 (gO rM { ph := p₁ })) m' := by
  obtain ⟨rX, hL, hU⟩ := hi
  have hL₀ : L.Inv (upd G 0 (G 0)) rX { m with current := 0 } := by
    rw [upd_same]; exact hL.cur 0
  obtain ⟨r, ⟨r₁, rP, hd, rfl, hr₁, hpP⟩, hL'⟩ := hL₀.eupdPart (proto taskOf) rfl
    (by rw [hg]; exact fun h => nomatch h) (EUpd.plain_split (P := fun r => r = L.part (G 0))
      fun r hr => by rw [hr, hg]; exact hp)
  have hrM : rM = r₁ := by rw [hr₁, hg]; rfl
  subst hrM
  -- `U` at the new split of `main`'s part
  have hU' : U (upd G 0 (L.setPart (G 0) (rsum rM rP))) rX { m with current := 0 } := by
    obtain ⟨rY, rfl, hY⟩ := StructLo.Rest.split (fun _ h => h) hU.rest
    exact U_own_native (m := { m with current := 0 }) (m' := { m with current := 0 }) (rY := rY)
      (r := rsum rM rP) (hU.atStop 0) hY (FStepIn.refl _ _) (fun _ _ => rfl) rfl hL'
  have hG' : upd G 0 (L.setPart (G 0) (rsum rM rP)) 0 = gO (rsum rM rP) { ph := p₀ } := by
    rw [upd_self, hg]; rfl
  have hk0 : k ≠ 0 := by rcases hk with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
  have he : upd (upd (upd G 0 (L.setPart (G 0) (rsum rM rP))) k (gO rP { ph := .lk }))
      0 (gO rM { ph := p₁ }) = upd (upd G k (gO rP { ph := .lk })) 0 (gO rM { ph := p₁ }) := by
    rw [upd_comm G _ _ (Ne.symm hk0), upd_upd]
  suffices hs : c = k ∧ (proto taskOf).inv (upd (upd (upd G 0 (L.setPart (G 0) (rsum rM rP))) k
      (gO rP { ph := .lk })) 0 (gO rM { ph := p₁ })) m' from
    ⟨hs.1, by have h := hf; rw [fork_run] at h; cases h; rfl, rP, hpP, he ▸ hs.2⟩
  clear he
  generalize upd G 0 (L.setPart (G 0) (rsum rM rP)) = G₀ at hL' hU' hG' ⊢
  have hk' : (k = 1 ∧ (G₀ 0).2.ph = .pre ∧ p₁ = .w1) ∨ (k = 2 ∧ (G₀ 0).2.ph = .zr ∧ p₁ = .w2) := by
    rw [hG']; exact hk
  obtain ⟨hsz, hGk, -⟩ := shape_spawn (rM := rM) (rP := rP) hU'.shape hk'
  have hsz' : m.threads.size = k := hsz
  have hcs : m.clocks.size = m.threads.size := hL.w.csize
  have hfork := hf
  change ((Thread.forkWith false).run { m with current := 0 }).run = some (.ok (c, m')) at hfork
  rw [Proto.forkWith_run] at hfork
  simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at hfork
  obtain rfl : c = k := by rw [← hfork.1]; exact hsz
  refine ⟨rfl, rX, ?_, U_spawn hU' (by rw [hG']; rfl) hk' hcs hf⟩
  exact hL'.fork (t := 0) (g₁ := gO rM { ph := p₁ }) (g₀ := gO rP { ph := .lk })
    (by rw [hG']; rfl) hf (by rw [hG']; rfl)
    (by show FHeap.Disjoint rM.heap rP.heap; rw [(plain_ghost hpP).1]; exact FHeap.disjoint_empty _)
    rfl rfl rfl rfl fun r hR => R_spawn hk0 hGk hR

/-- `main`'s first spawn. -/
theorem inv_spawn1 {G : ThreadId → Gh} {m m' : Mem} {c : ThreadId} {rM : Res} (hp : rM.Plain)
    (hi : (proto taskOf).inv G m) (hg : G 0 = gO rM { ph := .pre })
    (hf : (Thread.fork.run { m with current := 0 }).run = some (.ok (c, m'))) :
    c = 1 ∧ m'.current = 0 ∧ ∃ rP, plain rP ∧
      (proto taskOf).inv (upd (upd G 1 (gO rP { ph := .lk })) 0 (gO rM { ph := .w1 })) m' :=
  inv_spawnK hp hi hg (.inl ⟨rfl, rfl, rfl⟩) hf

/-- `main`'s second spawn, in the second round. -/
theorem inv_spawn2 {G : ThreadId → Gh} {m m' : Mem} {c : ThreadId} {rM : Res} (hp : rM.Plain)
    (hi : (proto taskOf).inv G m) (hg : G 0 = gO rM { ph := .zr })
    (hf : (Thread.fork.run { m with current := 0 }).run = some (.ok (c, m'))) :
    c = 2 ∧ m'.current = 0 ∧ ∃ rP, plain rP ∧
      (proto taskOf).inv (upd (upd G 2 (gO rP { ph := .lk })) 0 (gO rM { ph := .w2 })) m' :=
  inv_spawnK hp hi hg (.inr ⟨rfl, rfl, rfl⟩) hf

/-! ## The joins -/

/-- At `main`'s places after its second spawn, the threads are the shape's third case. -/
theorem shape3 {Y : ThreadId → X} {m : Mem} (h : Shape Y m) (hl : (Y 0).ph.late = true) :
    m.threads[0]? = some { spawner := 0, joined := true, tls := TlsSite.tls } ∧ m.threads.size = 3 ∧
    m.threads[1]? = some { (Y 0).ph.rec1 with tls := (Y 1).tls } ∧
    m.threads[2]? = some { (Y 0).ph.rec2 with tls := (Y 2).tls } ∧
    (Y 1).ph.isTask = true ∧ (Y 2).ph.isTask = true := by
  obtain ⟨h00, -, -, ⟨-, h1, -⟩ | ⟨-, h2, -⟩ | ⟨a, -, c, d, f, k⟩⟩ := h
  · rw [h1] at hl; cases hl
  · revert h2 hl; cases (Y 0).ph <;> simp [Ph.one, Ph.late]
  · exact ⟨h00, a, f, k, c, d⟩

/-- **`main`'s join call** of task `k`: it consumes the task's handle and waits. -/
theorem inv_call {G : ThreadId → Gh} {m : Mem} {rM : Res} {k : ThreadId} {rec : ThreadRec}
    {p₀ p₁ : Ph} (hi : (proto taskOf).inv (upd G 0 (gO rM { ph := p₀ })) m) (hc : m.current = 0)
    (hr : m.threads[k]? = some rec)
    (hk : k = 1 ∧ p₀ = .s2 ∧ p₁ = .j1 ∨ k = 2 ∧ p₀ = .jn ∧ p₁ = .j2) :
    (proto taskOf).inv (upd G 0 (gO rM { ph := p₁ })) (m.claimed k rec) := by
  obtain ⟨rX, hL, hu⟩ := hi
  have hX0 : (upd G 0 (gO rM { ph := p₀ }) 0).2 = { ph := p₀ } := by rw [upd_self]; rfl
  have hl₀ : p₀.late = true := by rcases hk with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> rfl
  have hl₁ : p₁.late = true := by rcases hk with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> rfl
  have hsy : p₁.sy = false := by rcases hk with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> rfl
  have hcu : p₁.cur = p₀.cur := by rcases hk with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;> rfl
  have hrs : p₀ ≠ .rs := by rcases hk with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> decide
  have hd : p₀.d1 = true ∧ p₀.d2 = true := by
    rcases hk with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> exact ⟨rfl, rfl⟩
  have hcn : ({ ph := p₁ } : X).cnt = ({ ph := p₀ } : X).cnt := by
    rcases hk with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;> rfl
  obtain ⟨-, -, hr1, hr2, -, -⟩ := shape3 hu.shape (by rw [hX0]; exact hl₀)
  rw [hX0] at hr1 hr2
  have hG := upd_upd G 0 (gO rM { ph := p₀ }) (gO rM { ph := p₁ })
  have hsh : Shape (upd (fun u => (upd G 0 (gO rM { ph := p₀ }) u).2) 0 { ph := p₁ })
      (m.claimed k rec) := by
    refine Shape.join hu.shape (by rw [hX0]; exact hl₀) hl₁ ?_ claimed_size ?_ ?_
    · exact claimed_ne (by rcases hk with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide)
    · rcases hk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · rw [claimed_rec hr, hc]; obtain rfl := Option.some.inj (hr.symm.trans hr1); rfl
      · rw [claimed_ne (by decide)]; exact hr1
    · rcases hk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · rw [claimed_ne (by decide)]; exact hr2
      · rw [claimed_rec hr, hc]; obtain rfl := Option.some.inj (hr.symm.trans hr2); rfl
  refine ⟨rX, ?_, ?_⟩
  · have := (hL.relabel (t := 0) (g := gO rM { ph := p₁ }) (by rw [upd_self]; rfl)
      (by rw [upd_self]; rfl) (by rw [upd_self]; rfl)
      (fun r hR => R_upd (by rw [upd_self]; exact hcn) hR)).claim hr
    rwa [hG] at this
  · have hm₀ := main_live (g := gO rM { ph := p₀ }) (Ph.late_main hl₀) rfl
    have := hu.place (t := 0) (g := gO rM { ph := p₁ }) (m' := m.claimed k rec) rfl rfl rfl
      (fun _ => rfl) claimed_size rfl (Nat.le_refl _) (fun _ => VClock.le_refl _)
      (.inl (by rw [hX0])) rfl (fun _ => Ph.late_main hl₁)
      (fun _ => .inr (by rw [upd_self]; exact hm₀)) (fun _ => .inl (by rw [upd_self]; exact hm₀))
      (by rw [upd_snd]; exact hsh) (by
        rw [upd_snd]
        refine hu.facts.main (Ph.late_main hl₁) (fun _ => ?_) (fun _ => ?_) (fun _ => ?_)
          (fun h => Bool.noConfusion (hsy.symm.trans h))
        · have := hu.facts.iss (by rw [hX0]; exact hrs); rw [hX0] at this
          rw [show (gO rM { ph := p₁ }).2.ph.cur = p₀.cur from hcu]; exact this
        · exact hu.facts.d1 (by rw [hX0]; exact hd.1)
        · exact hu.facts.d2 (by rw [hX0]; exact hd.2))
    rwa [hG] at this

/-- **`main`'s join of task 1** after its second wait: it takes the task's part, and task 1 is
joined at `jn`. -/
theorem wp_join1 {σ : Type} {s : σ} {G : ThreadId → Gh} {m : Mem} {n : Nat} {rM : Res}
    (hi : (proto taskOf).inv (upd G 0 (gO rM { ph := .s2 })) m) (hcur : m.current = 0)
    {Q : Unit × σ → (ThreadId → Gh) → Mem → Nat → Prop}
    (h : ∀ k G₁ m' rM', n = k + 1 → m'.current = 0 →
      (proto taskOf).inv (upd G₁ 0 (gO rM' { ph := .jn })) m' → Q ((), s) G₁ m' k) :
    (proto taskOf).WP 0 ((joinC 1 : CM Tgt σ Unit).run s) Q G m n := by
  have hr : m.threads[1]? =
      some { spawner := 0, joined := false, tls := (upd G 0 (gO rM { ph := .s2 }) 1).2.tls } := by
    obtain ⟨_, -, hu⟩ := hi
    have := (shape3 hu.shape (by rw [upd_self]; rfl)).2.2.1
    rw [upd_self] at this; exact this
  refine WP.joinC hr (handleOpen_own hr hcur.symm rfl) (by rw [hcur]; decide) fun k hk =>
    ⟨_, inv_call hi hcur hr (.inl ⟨rfl, rfl, rfl⟩), fun G₁ m₁ hg hi₁ => ?_⟩
  obtain ⟨rX, hL, hu⟩ := hi₁
  have hX0 : (G₁ 0).2 = { ph := .j1 } := by rw [hg]; rfl
  obtain ⟨h00, hs3, hr1, hr2, -, -⟩ := shape3 hu.shape (by rw [hX0]; rfl)
  rw [hX0] at hr1 hr2
  refine ⟨fun _ => ⟨by show (0 : Nat) < 1; decide, by rw [hs3]; decide, ⟨rfl, .inl rfl, rfl⟩,
    joinValid_main h00 rfl hr1⟩, fun hfin m' hj => ?_⟩
  have h10 : (1 : ThreadId) ≠ 0 := by decide
  have hl := hL.join (t := 0) (u := 1) (g := gO (rsum rM (L.own G₁ m₁ 1)) { ph := .jn })
    h10 h10 (by rw [hg]; rfl) hfin.1 hj (by show _ = rsum (G₁ 0).1.part _; rw [hg]; rfl) rfl rfl
    (fun r hR => R_upd (by rw [hg]; rfl) hR)
    (.none fun l => .inr (hL.own_unshared
      (by rw [show L.ph (G₁ 1) = .gone from hfin.1]; rfl) hfin.2.2.2 l))
  obtain ⟨rec, hrec, -, hm'⟩ := join_eq hj
  obtain rfl : rec = _ := Option.some.inj (hrec.symm.trans hr1)
  have hth : m'.threads = m₁.threads.set! 1
      { spawner := 0, joined := true, joiner := some 0, tls := (G₁ 1).2.tls } := by rw [hm']; rfl
  have hclk : ∀ u : ThreadId, VClock.le (m₁.clocks[u]!) (m'.clocks[u]!) = true := fun u => by
    rw [hm']; show VClock.le _ ((m₁.clocks.set! 0 _)[u]!) = true
    rw [Proto.getElem!_set!_ite]
    split
    · rename_i hu0; obtain ⟨rfl, -⟩ := hu0
      exact VClock.le_trans (VClock.le_bump _ _) (VClock.le_merge_left _ _)
    · exact VClock.le_refl _
  have hsh : Shape (upd (fun u => (G₁ u).2) 0 { ph := .jn }) m' := by
    refine Shape.join hu.shape (by rw [hX0]; rfl) rfl ?_ (by rw [hth, Array.size_set!]) ?_ ?_ <;>
      rw [hth, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
    · rw [ite_eq_right (by decide)]
    · rw [ite_eq_left rfl, ite_eq_left (by rw [hs3]; decide)]; rfl
    · rw [ite_eq_right (by decide)]; exact hr2
  have hfc := hu.facts
  have hU := hu.place (t := 0) (g := gO (rsum rM (L.own G₁ m₁ 1)) { ph := .jn }) (m' := m')
    (by rw [hm']) (by rw [hm']) (by rw [hm']) (fun l => by rw [hm']; rfl)
    (by rw [hth, Array.size_set!]) (by rw [hm']) (Nat.le_of_eq (by rw [hm'])) hclk
    (.inl (by rw [hX0])) rfl (fun _ => rfl) (fun _ => .inr (main_live (by rw [hX0]; rfl) (by rw [hX0])))
    (fun _ => .inl (main_live (by rw [hX0]; rfl) (by rw [hX0]))) (by rw [upd_snd]; exact hsh)
    (by
      rw [upd_snd]
      refine hfc.main rfl (fun _ => ?_) (fun _ => ?_) (fun _ => ?_) (fun h => by cases h)
      · have := hfc.iss (by rw [hX0]; decide); rw [hX0] at this; exact this
      · exact hfc.d1 (by rw [hX0]; rfl)
      · exact hfc.d2 (by rw [hX0]; rfl))
  exact h k G₁ m' (rsum rM (L.own G₁ m₁ 1)) hk (by rw [hm']) ⟨rX, hl, hU⟩

/-- **`main`'s join of task 2** at `jn`: then `main` joined every thread, and the end of a block
races with no access. -/
theorem wp_join2 {σ : Type} {s : σ} {G : ThreadId → Gh} {m : Mem} {n : Nat} {rM : Res}
    (hi : (proto taskOf).inv (upd G 0 (gO rM { ph := .jn })) m) (hcur : m.current = 0)
    {Q : Unit × σ → (ThreadId → Gh) → Mem → Nat → Prop}
    (h : ∀ k G₁ m', n = k + 1 → st.BlkOk m' → (∀ b k, m'.freeRaces b k = false) → allConsumed m' →
      Q ((), s) G₁ m' k) :
    (proto taskOf).WP 0 ((joinC 2 : CM Tgt σ Unit).run s) Q G m n := by
  have hr : m.threads[2]? =
      some { spawner := 0, joined := false, tls := (upd G 0 (gO rM { ph := .jn }) 2).2.tls } := by
    obtain ⟨_, -, hu⟩ := hi
    have := (shape3 hu.shape (by rw [upd_self]; rfl)).2.2.2.1
    rw [upd_self] at this; exact this
  refine WP.joinC hr (handleOpen_own hr hcur.symm rfl) (by rw [hcur]; decide) fun k hk =>
    ⟨_, inv_call hi hcur hr (.inr ⟨rfl, rfl, rfl⟩), fun G₁ m₁ hg hi₁ => ?_⟩
  obtain ⟨rX, hL, hu⟩ := hi₁
  have hX0 : (G₁ 0).2 = { ph := .j2 } := by rw [hg]; rfl
  obtain ⟨h00, hs3, hr1, hr2, -, -⟩ := shape3 hu.shape (by rw [hX0]; rfl)
  rw [hX0] at hr1 hr2
  refine ⟨fun _ => ⟨by show (0 : Nat) < 2; decide, by rw [hs3]; decide, ⟨rfl, .inr rfl, rfl⟩,
    joinValid_main h00 rfl hr2⟩, fun _ m' hj => ?_⟩
  obtain ⟨hcur', hth⟩ := join_threads hr2 hj
  have hcs : m'.clocks.size = m'.threads.size := by
    obtain ⟨rec, -, -, rfl⟩ := join_eq hj
    show (m₁.clocks.set! 0 _).size = (m₁.threads.set! 2 _).size
    rw [Array.size_set!, Array.size_set!, hL.w.csize]
  refine h k G₁ m' hk (by obtain ⟨rec, -, -, rfl⟩ := join_eq hj; exact hu.blk)
    (fun b k' => freeRaces_of_joined hcs fun u hu' => ?_) (allConsumed_join hj fun i hi hne => ?_)
  · rw [hcur', hth] at *
    rw [Array.size_setIfInBounds, hs3] at hu'
    rcases lt3 hu' with rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr ⟨_, by rw [Array.getElem?_setIfInBounds_ne (by decide)]; exact hr1, rfl, rfl, rfl⟩
    · exact .inr ⟨_, Array.getElem?_setIfInBounds_self_of_lt (by rw [hs3]; decide), rfl, rfl, rfl⟩
  · rw [hs3] at hi
    rcases lt3 hi with rfl | rfl | rfl
    · exact ⟨_, h00, rfl⟩
    · exact ⟨_, hr1, rfl⟩
    · exact absurd rfl hne

/-! ## A task's start and end -/

/-- **A spawned thread at a task's start** (`lk`) is task 1 or 2. -/
theorem task12 {G : ThreadId → Gh} {m : Mem} {u : ThreadId}
    (hi : (proto taskOf).inv G m) (ht : (G u).2.ph.isTask = true) : u = 1 ∨ u = 2 :=
  let ⟨_, _, hU⟩ := hi
  hU.shape.task ht

/-- **A task's end** (`QKid`), for any ghost value at the protocol's end. -/
theorem qkid_fin {G : ThreadId → Gh} {m : Mem} {d : Nat} {u : ThreadId} (hu : 0 < u) {g : Gh}
    (hg : (proto taskOf).fin g) (hi : (proto taskOf).inv (upd G u g) m) :
    (proto taskOf).QKid u () G m d := by
  exact ⟨g, hi, hg⟩

end Zig.EventRounds
