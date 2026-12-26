import Proofs.Shared.EventOnce.Protocol
import ZigLean.Sep.Mem.Local
import ZigLean.Sep.Fsym.Auto
import ZigLean.Sep.Thread.WPSteps
import ZigLean.Sep.Sync.LockSteps
import ZigLean.Sep.Sync.WordNewest

/-!
# The steps of the protocol of one event and one round

`main`'s start (`inv_of_box_part`), and the client's own ghost steps: `main` moves to `s` at the same
memory (`inv_main`), spawns the task (`inv_spawn`) and joins it (`wp_join`), the task registers its
`threadlocal` instances (`inv_setTls`) and ends (`inv_fin`, `inv_end`). Each shows the places' shape and
the event's round (`Facts`) after it. The event's operations are in `Ops.lean`.
-/

open Zig Zig.Conc Zig.Conc.Proto Zig.FAssn

namespace Zig.EventOnce

/-- A thread with the part `r` at the places `x`. -/
def gO (r : Res) (x : X) : Gh := (⟨.out, r, rnil⟩, x)

/-- The results of `once`: 0 (the wait ended with an error and the event is not set), 2 (an error, and
the event is set), 3 (the wait returned, so the event is set). -/
def Result (v : Except ErrName (BitVec 32)) : Prop := v = .ok 0 ∨ v = .ok 2 ∨ v = .ok 3

/-- `main`'s post: one of the results, and every thread is joined. -/
def QM : Except ErrName (BitVec 32) → (ThreadId → Gh) → Mem → Nat → Prop :=
  fun v _ m _ => Result v ∧ allConsumed m

/-- No thread at the start. -/
def G0 : ThreadId → Gh := fun _ => (⟨.gone, rnil, rnil⟩, {})

variable [TlsSite] {Tgt : Type} {taskOf : Tgt → Option Ptr}

/-! ## `main`'s start -/

/-- **Before the spawn**: `main` owns the `Box` after its store (the event unset) with its extent, and
`Q`. It gives the `Box` to the protocol's rest, and keeps `Q`. The lock without a word asks for
nothing. -/
theorem inv_of_box_part {Q : FAssn} {m : Mem} {r rG : Res} {A : Nat} {bs : Array Byte}
    (hEv : Backdrop StructSite.env rG) (ho : FOwned (upd (fun _ => rnil) 0 r) rG m)
    (hF : ((up (bytesAt sPtr A 4 .stack bs) ⋆ bext StructSite.b 4 .stack) ⋆ Q) r)
    (hs : bs.size = 4) (hE : bs = Enc.encode (0 : BitVec 32))
    (hA : A % 4 = 0) (hth : m.threads = #[{ spawner := 0, joined := true, tls := TlsSite.tls }])
    (hat : m.atomics = #[]) (hq : m.waiters = #[]) :
    ∃ rM, Q rM ∧ (proto taskOf).inv (upd G0 0 (gO rM { ph := .pre })) m := by
  have h1 : m.threads.size = 1 := by rw [hth]; rfl
  have ht : 0 < m.threads.size := by rw [h1]; decide
  -- the block: every byte of the `Box` is `main`'s
  obtain ⟨blk, hblk, hl, hAd, hS, hK, hx⟩ :=
    ho.bytesOf ht (rfl : sPtr.block = some StructSite.b) (by rw [hs]; decide)
      (by rw [upd_self]; exact hF)
  have hx' : blk.bytes.extract 0 4 = bs := by
    have : sPtr.off.toNat = 0 := rfl
    rw [this, hs] at hx; exact hx
  -- the pieces
  obtain ⟨_, rM, hd, rfl, ⟨rB, rE, hdB, rfl, hB₁, hE₁⟩, hpM⟩ := hF
  have hBin : ∀ l, rB.heap l ≠ none ↔ EV.In l := fun l => by
    rw [up_bytesAt_some hB₁ rfl l, hs]
    have e : sPtr.off.toNat = 0 := rfl
    rw [e]
    show _ ↔ l.1 = StructSite.b ∧ 0 ≤ l.2 ∧ l.2 < 0 + 4
    simp
  refine ⟨rM, hpM, ?_⟩
  -- each access to a byte of the `Box` happened before `main`
  have hown0 : ∀ e ∈ m.footprint, e.block = StructSite.b →
      (∃ x, e.off ≤ x ∧ x < e.off + e.len ∧ x < 4) →
      VClock.le e.clock (m.clocks[0]!) = true := fun e he hb ⟨x, h1x, h2x, h3x⟩ =>
    (ho.owns 0 ht).1 e he
      (.inl ⟨x, h1x, h2x, by
        rw [hb, upd_self]
        exact Res.excl_of_heap (rsum_heap_ne_l (rsum_heap_ne_l
          ((hBin (StructSite.b, x)).mpr ⟨rfl, Nat.zero_le _, by show x < 0 + 4; omega⟩)))⟩)
  have hFresh : EV.Fresh m := by
    intro i l hl
    have hloc := hl.2
    simp [hat] at hloc
  -- the event's word
  obtain ⟨hevOk, hevz, hevv, -⟩ := StructLo.word_init (W := EV) rfl
    (by show (blk.addr + 0) % 4 = 0; rw [hAd]; omega) (by show 0 + 4 ≤ _; rw [hS]; decide)
    hblk hl hK hat (by
      show (intOfBytes 32 (blk.bytes.extract 0 (0 + 4))).run = _
      rw [hx', hE]; exact intOfBytes_rmw 0)
    (fun e he hh => allLe_of_one h1 (by
      obtain ⟨heb, x, h1x, h2x, h3x, h4x⟩ := hh
      have h4x' : x < 0 + 4 := h4x
      exact hown0 e he heb ⟨x, h1x, h2x, by omega⟩))
  -- the rest: `rB` (the event) as the cells, `rE` (the extent) and the globals
  have hd' : FHeap.Disjoint rM.heap (rsum rB rE).heap := hd.symm
  replace ho : FOwned (upd (fun _ => rnil) 0 (rsum rM (rsum rB rE))) rG m := rsum_comm hd ▸ ho
  obtain ⟨rX, hrX, ho'⟩ := StructLo.Rest.start (S := st) ht ho hd' hdB hBin hB₁.2.1 hB₁.2.2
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
  have hnW := FLock.noWord_hasWord (X := X)
  refine ⟨rX, FLock.Inv.make (t := 0) (rL := rnil) (rW := rnil) ho'
    rfl ht (fun u hu => ?_) (by rw [upd_self, upd_self]; simp only [rnil_rsum, rsum_rnil]; rfl)
    (fun _ => .inr rfl) (fun _ => .inr rfl)
    (fun l => ⟨fun h => (h rfl).elim, fun h => (hnW h.2.2.2).elim⟩) rfl rfl
    (fun u => ?_) (fun u => ?_) ⟨rfl, rfl, rfl⟩
    (fun {_} => absurd ‹_› hnW) (fun {_} => absurd ‹_› hnW) (fun {_} => absurd ‹_› hnW)
    (LockWord.waiters_empty hq) ((allLe_of_one h1 (VClock.le_refl _)).on _), ?_⟩
  · rw [upd_ne _ _ hu]
    unfold FLock.own; rw [hGu u hu]; split <;> simp [G0, FLock.noWord, FLock.prod, rnil_rsum]
  · by_cases hu : u = 0
    · subst hu; rw [upd_self]; exact .inl ⟨.inl rfl, ht, rfl⟩
    · rw [hGu u hu]; exact .inr rfl
  · by_cases hu : u = 0
    · subst hu; rw [upd_self]; rfl
    · rw [hGu u hu]; rfl
  · refine ⟨⟨by rw [hth]; rfl, by show (upd G0 0 _ 0).2.ph.isMain = true; rw [hX0]; rfl,
        fun u hu => hXu u (by unfold ThreadId at *; omega),
        .inl ⟨h1, by show (upd G0 0 _ 0).2.ph = .pre; rw [hX0], hXu 1 (by decide)⟩⟩,
      hrX, ⟨blk, hblk, hl, hS, hK⟩, hevOk.on _,
      FEvent.Inv.start (E := E) hevz hevv he hq hFresh,
      ⟨fun j hj _ _ => by omega, ?_, fun h => ?_⟩, fun w hw => by simp [hq] at hw⟩
    · rw [hevz]
      refine iff_of_false hset0 fun h => ?_
      rw [hXu 1 (by decide)] at h
      rcases h with (h | h) | h <;> cases h
    · rw [hX0] at h; cases h

/-! ## A thread's ghost steps -/

omit [TlsSite] in
/-- **The round after `main`'s move to `x`** at the same writes. -/
theorem Facts.main {Y : ThreadId → X} {h : Array Word.Entry} {c : Array VClock} {x : X}
    (f : Facts Y h c) (dn : x.ph = .s → h[h.size - 1]!.Val (2 : BitVec 32) ∧
      VClock.le h[h.size - 1]!.clock (c[0]!) = true) : Facts (upd Y 0 x) h c :=
  ⟨f.one, by rw [upd_ne _ _ (by decide)]; exact f.iss, by rw [upd_self]; exact dn⟩

omit [TlsSite] in
/-- **The round after a task's move to `x`** at the same writes. -/
theorem Facts.task {Y : ThreadId → X} {h : Array Word.Entry} {c : Array VClock} {t : ThreadId}
    {x : X} (f : Facts Y h c) (ht : t ≠ 0) (hP : x.Pst ↔ (Y t).Pst) : Facts (upd Y t x) h c := by
  refine ⟨f.one, f.iss.trans ?_, by rw [upd_ne _ _ (Ne.symm ht)]; exact f.dn⟩
  by_cases e : 1 = t
  · subst e; rw [upd_self]; exact hP.symm
  · rw [upd_ne _ _ e]

/-- **`U` after a thread's own ghost step** to `g`, out of the event's code, across a step that
keeps the memory model's data (none, or a join): the shape and the round are given. -/
theorem U.place {G : ThreadId → Gh} {rX : Res} {m m' : Mem} {t : ThreadId} {g : Gh}
    (hu : U G rX m) (hb : m'.blocks = m.blocks) (ha : m'.atomics = m.atomics)
    (hf : m'.footprint = m.footprint) (hh : ∀ l, m'.heap l = m.heap l)
    (hts : m'.threads.size = m.threads.size) (hw : m'.waiters = m.waiters)
    (hn : m.nextMsg ≤ m'.nextMsg)
    (hclk : ∀ u : ThreadId, VClock.le (m.clocks[u]!) (m'.clocks[u]!) = true)
    (he₀ : (G t).2.e = .out ∨ (G t).2.e = .sd) (he : g.2.e = .out)
    (hwx : (G t).2.ph.isMain = true → g.2.ph.isMain = true) (hl : E.Live g → E.Live (G t))
    (hsh : Shape (fun u => (upd G t g u).2) m')
    (hfc : Facts (fun u => (upd G t g u).2) (EV.hist m) m.clocks) : U (upd G t g) rX m' := by
  obtain ⟨hwE, hhE⟩ := hu.ev.fields_size hb ha hf hts hclk
  have hkE : EV.key m' = EV.key m := Mem.wordKey_of_blocks hb _ _ _
  have hI : E.Inv L (upd G t g) m :=
    hu.einv.toOut he₀ (.inl he) (fun h => by cases he.symm.trans h) hwx
      (fun h => by cases he.symm.trans h) (.inl oneShot)
  refine ⟨hsh, hu.rest.congr fun l _ => hh l, hu.blk.of_blocks hb, hwE.anti fun u h => ?_,
    hI.frame (t := t) (fun _ _ => rfl) rfl rfl hhE hw hclk (Nat.le_of_eq hts.symm) id id
      (hu.einv.fresh.of_eq ha hn) hkE (L.key_noWord FLock.noWord_hasWord _ _),
    by rw [hhE]; exact hfc.mono hclk,
    fun w hw' => by rw [hw] at hw'; rw [hkE]; exact hu.q w hw'⟩
  by_cases e : u = t
  · subst e; rw [upd_self] at h; exact hl h
  · rwa [upd_ne _ _ e] at h

/-- **The protocol after a thread's own ghost step** from `g₀` to `g₁` at the same memory: the same
place and part in the lock. -/
theorem inv_move {G : ThreadId → Gh} {m : Mem} {t : ThreadId} {g₀ g₁ : Gh}
    (hi : (proto taskOf).inv (upd G t g₀) m) (h1 : g₁.1 = g₀.1)
    (he₀ : g₀.2.e = .out ∨ g₀.2.e = .sd) (he : g₁.2.e = .out)
    (hwx : g₀.2.ph.isMain = true → g₁.2.ph.isMain = true) (hl : E.Live g₁ → E.Live g₀)
    (h : ∀ rX, U (upd G t g₀) rX m → Shape (upd (fun u => (upd G t g₀ u).2) t g₁.2) m ∧
      Facts (upd (fun u => (upd G t g₀ u).2) t g₁.2) (EV.hist m) m.clocks) :
    (proto taskOf).inv (upd G t g₁) m := by
  obtain ⟨rX, hL, hu⟩ := hi
  obtain ⟨hsh, hfc⟩ := h rX hu
  have hG : upd (upd G t g₀) t g₁ = upd G t g₁ := upd_upd _ _ _ _
  refine ⟨rX, ?_, ?_⟩
  · have := hL.relabel (t := t) (g := g₁) (by rw [upd_self]; show g₁.1.ph = g₀.1.ph; rw [h1])
      (by rw [upd_self]; show g₁.1.part = g₀.1.part; rw [h1])
      (by rw [upd_self]; show g₁.1.held = g₀.1.held; rw [h1]) (fun _ hR => hR)
    rwa [hG] at this
  · have := hu.place (t := t) (g := g₁) (m' := m) rfl rfl rfl (fun _ => rfl) rfl rfl (Nat.le_refl _)
      (fun _ => VClock.le_refl _) (by rw [upd_self]; exact he₀) he (by rw [upd_self]; exact hwx)
      (by rw [upd_self]; exact hl) (by rw [upd_snd]; exact hsh) (by rw [upd_snd]; exact hfc)
    rwa [hG] at this

/-- `main` is live at each of its places out of the event's code. -/
theorem main_live {g : Gh} (hm : g.2.ph.isMain = true) (he : g.2.e = .out) : E.Live g :=
  ⟨.inl hm, fun h => by
    have h' : g.2.e.Setting := h
    rw [he] at h'; rcases h' with h' | h' <;> cases h'⟩

/-- **`main` after a wait that found the event set.** -/
theorem inv_main {G : ThreadId → Gh} {m : Mem} {f : FLG}
    (hi : (proto taskOf).inv (upd G 0 (f, { ph := .w })) m)
    (h : ∀ rX, U (upd G 0 (f, { ph := .w })) rX m → (EV.hist m)[(EV.hist m).size - 1]!.Val
      (2 : BitVec 32) ∧ VClock.le (EV.hist m)[(EV.hist m).size - 1]!.clock (m.clocks[0]!) = true) :
    (proto taskOf).inv (upd G 0 (f, { ph := .s })) m :=
  inv_move hi rfl (.inl rfl) rfl (fun _ => rfl) (fun _ => main_live rfl rfl) fun rX hu =>
    ⟨Shape.updMain hu.shape (by rw [upd_self]; rfl) rfl (.same (by rw [upd_self]; rfl)),
      hu.facts.main fun _ => h rX hu⟩

/-- A thread at the task's place is not `main`. -/
theorem task_ne {G : ThreadId → Gh} {rX : Res} {m : Mem} {t : ThreadId} {g : Gh}
    (hu : U (upd G t g) rX m) (hg : g.2.ph.isTask = true) : t ≠ 0 := by
  rintro rfl
  have := hu.shape.2.1
  dsimp only at this; rw [upd_self] at this
  exact Ph.main_task this hg

/-- **The task's end of its `set`** (`sd`): it leaves the event's code. -/
theorem inv_fin {G : ThreadId → Gh} {m : Mem} {t : ThreadId} {rp : Res}
    {i : Array (BlockId × BlockId)}
    (hi : (proto taskOf).inv (upd G t (E.set (gO rp { ph := .st, tls := i }) .sd)) m) :
    (proto taskOf).inv (upd G t (gO rp { ph := .fin, tls := i })) m := by
  refine inv_move hi rfl (.inr rfl) rfl (fun h => by cases h) (fun h => ?_) fun rX hu => ⟨?_, ?_⟩
  · rcases h with ⟨h | h | h, -⟩ <;> cases h
  · exact Shape.updTask hu.shape (by rw [upd_self]; rfl) rfl (by rw [upd_self]; rfl)
  · exact hu.facts.task (task_ne hu rfl) (iff_of_true (.inr rfl)
      (by rw [upd_self]; exact .inl (.inr rfl)))

/-- **The task's end**, after its `set`: it leaves the lock for good. -/
theorem inv_end {G : ThreadId → Gh} {m : Mem} {t : ThreadId} {rp : Res}
    {i : Array (BlockId × BlockId)}
    (h : (proto taskOf).inv (upd G t (gO rp { ph := .fin, tls := i })) m) :
    (proto taskOf).inv (upd G t (⟨.gone, rp, rnil⟩, { ph := .fin, tls := i })) m := by
  obtain ⟨rX, hL, hu⟩ := h
  have hG : upd (upd G t (gO rp { ph := .fin, tls := i })) t
      (⟨.gone, rp, rnil⟩, { ph := .fin, tls := i }) =
      upd G t (⟨.gone, rp, rnil⟩, { ph := .fin, tls := i }) := upd_upd _ _ _ _
  refine ⟨rX, ?_, ?_⟩
  · have := hL.ghost (t := t) (g := (⟨.gone, rp, rnil⟩, { ph := .fin, tls := i }))
      (by rw [upd_self]; rfl) (.inr (.inl rfl)) (by rw [upd_self]; rfl) rfl (fun h => absurd rfl h)
      (fun _ hR => hR)
    rwa [hG] at this
  · have := hu.place (t := t) (g := (⟨.gone, rp, rnil⟩, { ph := .fin, tls := i })) (m' := m) rfl rfl rfl
      (fun _ => rfl) rfl rfl (Nat.le_refl _) (fun _ => VClock.le_refl _)
      (by rw [upd_self]; exact .inl rfl) rfl (by rw [upd_self]; exact id)
      (by rw [upd_self]; exact (Live_snd rfl).mp)
      (by rw [hG]; have := hu.shape; rw [upd_snd] at this ⊢; exact this)
      (by rw [hG]; have := hu.facts; rw [upd_snd] at this ⊢; exact this)
    rwa [hG] at this

/-- **The task's start of its `threadlocal` instances** `ids` (`tlsEnter`): its record lists them. -/
theorem inv_setTls {G : ThreadId → Gh} {m : Mem} {t : ThreadId} {rp : Res} {p : Ph}
    (hp : p.isTask = true) (hi : (proto taskOf).inv (upd G t (gO rp { ph := p })) m)
    (ids : Array (BlockId × BlockId)) :
    (proto taskOf).inv (upd G t (gO rp { ph := p, tls := ids })) (m.setTls t ids) := by
  obtain ⟨rX, hL, hu⟩ := hi
  have hG : upd (upd G t (gO rp { ph := p })) t (gO rp { ph := p, tls := ids }) =
      upd G t (gO rp { ph := p, tls := ids }) := upd_upd _ _ _ _
  refine ⟨rX, ?_, ?_⟩
  · have := hL.relabel (t := t) (g := gO rp { ph := p, tls := ids }) (by rw [upd_self]; rfl)
      (by rw [upd_self]; rfl) (by rw [upd_self]; rfl) (fun _ hR => hR)
    rw [hG] at this
    refine this.setTls t ids ((hu.shape.tls_task (t := t) (by rw [upd_self]; exact hp)).trans ?_)
    rw [upd_self]; rfl
  · have := hu.place (t := t) (g := gO rp { ph := p, tls := ids }) (m' := m.setTls t ids) rfl rfl rfl
      (fun _ => rfl) (Mem.setTls_threads_size m t ids) rfl (Nat.le_refl _) (fun _ => VClock.le_refl _)
      (by rw [upd_self]; exact .inl rfl) rfl (by rw [upd_self]; exact id)
      (by rw [upd_self]; exact id) ?_ ?_
    · rwa [hG] at this
    all_goals rw [upd_snd]
    · have := hu.shape.setTls (t := t) (by rw [upd_self]; exact hp) ids
      dsimp only at this ⊢
      rwa [upd_self] at this
    · exact hu.facts.task (task_ne hu hp) (by rw [upd_self]; exact Iff.rfl)

/-! ## The spawn -/

/-- **The threads after `main`'s spawn**: one more, spawned by `main`, not joined. -/
theorem shape_spawn {G : ThreadId → Gh} {m : Mem} {rM rP : Res} (h : Shape (fun u => (G u).2) m)
    (hp : (G 0).2.ph = .pre) : m.threads.size = 1 ∧ (G 1).2 = {} ∧
      Shape (fun u => (upd (upd G 1 (gO rP { ph := .st })) 0 (gO rM { ph := .w }) u).2)
        { m with threads := m.threads.push { spawner := 0, joined := false } } := by
  obtain ⟨h00, -, hn, ⟨a, -, c⟩ | ⟨-, b, -⟩⟩ := h
  · have e0 : (upd (upd G 1 (gO rP { ph := .st })) 0 (gO rM { ph := .w }) 0).2 = { ph := .w } := by
      rw [upd_self]; rfl
    have e1 : (upd (upd G 1 (gO rP { ph := .st })) 0 (gO rM { ph := .w }) 1).2 = { ph := .st } := by
      rw [upd_ne _ _ (by decide), upd_self]; rfl
    have e2 : ∀ u, 2 ≤ u → upd (upd G 1 (gO rP { ph := .st })) 0 (gO rM { ph := .w }) u = G u :=
      fun u hu => by
        rw [upd_ne _ _ (by unfold ThreadId at *; omega), upd_ne _ _ (by unfold ThreadId at *; omega)]
    generalize upd (upd G 1 (gO rP { ph := .st })) 0 (gO rM { ph := .w }) = G' at e0 e1 e2 ⊢
    refine ⟨a, c, ?_, ?_, fun u hu => ?_, .inr ⟨?_, ?_, ?_, ?_⟩⟩
    · show (m.threads.push _)[0]? = _
      rw [Array.getElem?_push, ite_eq_right_iff.mpr (by omega)]; exact h00
    · show (G' 0).2.ph.isMain = true; rw [e0]; rfl
    · show (G' u).2 = _
      rw [e2 u hu]; exact hn u hu
    · show (m.threads.push _).size = 2; rw [Array.size_push, a]
    · show (G' 0).2.ph.run = true; rw [e0]; rfl
    · show (m.threads.push _)[1]? = some
        { spawner := 0, joined := false, joiner := (G' 0).2.ph.joiner, tls := (G' 1).2.tls }
      rw [e0, e1, show 1 = m.threads.size from a.symm]; simp [Ph.joiner]
    · show (G' 1).2.ph.isTask = true; rw [e1]; rfl
  · dsimp only at b; rw [hp] at b; cases b

/-- **`main`'s spawn** keeps `U`: the task starts at `st`, and the event is not set. -/
theorem U_spawn {G : ThreadId → Gh} {rX : Res} {m m' : Mem} {rM rP : Res} (hu : U G rX m)
    (he₀ : (G 0).2.e = .out) (hp : (G 0).2.ph = .pre) (hcs : m.clocks.size = m.threads.size)
    (hf : (Thread.fork.run { m with current := 0 }).run = some (.ok (1, m'))) :
    U (upd (upd G 1 (gO rP { ph := .st })) 0 (gO rM { ph := .w })) rX m' := by
  obtain ⟨hsz, hG1, hsh⟩ := shape_spawn (rM := rM) (rP := rP) hu.shape hp
  have hfork := hf
  change ((Thread.forkWith false).run { m with current := 0 }).run = some (.ok (1, m')) at hfork
  have ht0 : 0 < m.threads.size := by omega
  obtain ⟨hclk, -⟩ := fork_mem_clocks ht0 hcs hfork
  have hl0 : E.Live (G 0) := main_live hu.shape.2.1 he₀
  have h10 : (1 : ThreadId) ≠ 0 := by decide
  have hX : ∀ u, u ≠ 0 → u ≠ 1 →
      upd (upd G 1 (gO rP { ph := .st })) 0 (gO rM { ph := .w }) u = G u :=
    fun u h0 h1 => by rw [upd_ne _ _ h0, upd_ne _ _ h1]
  obtain ⟨hwE, hhE⟩ := hu.ev.forkLive (A' := fun u =>
      E.Live (upd (upd G 1 (gO rP { ph := .st })) 0 (gO rM { ph := .w }) u)) ht0 hcs hfork
    (fun u hu' h => by
      by_cases e0 : u = 0
      · subst e0; exact hl0
      · rwa [hX u e0 (by unfold ThreadId at *; omega)] at h) (fun _ => hl0)
  have hJ : E.Inv L (upd (upd G 1 (gO rP { ph := .st })) 0 (gO rM { ph := .w })) m :=
    FEvent.Inv.out_upd (FEvent.Inv.out_upd hu.einv (t := 1) (g := gO rP { ph := .st })
      (show (G 1).2.e = .out by rw [hG1]) rfl
      (fun h => by
        have h' : (G 1).2.ph.isMain = true := h
        rw [hG1] at h'; cases h')
      (.inl oneShot))
    (t := 0) (g := gO rM { ph := .w }) (by rw [upd_ne _ _ (by decide)]; exact he₀) rfl
    (fun _ => rfl) (.inl oneShot)
  -- the round
  have hF : Facts (fun u => (upd (upd G 1 (gO rP { ph := .st })) 0 (gO rM { ph := .w }) u).2)
      (EV.hist m) m.clocks := by
    refine ⟨hu.facts.one, iff_of_false (fun h => ?_) ?_, fun h => ?_⟩
    · have := hu.facts.iss.mp h
      rw [hG1] at this
      rcases this with (h | h) | h <;> cases h
    · rw [upd_ne _ _ h10, upd_self]
      rintro ((h | h) | h) <;> cases h
    · rw [upd_self] at h; cases h
  rw [Proto.forkWith_run] at hfork
  simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at hfork
  obtain ⟨-, rfl⟩ := hfork
  exact ⟨Shape.congr hsh rfl (fun _ => rfl) (fun _ => rfl) (fun _ h => h), hu.rest.congr fun _ _ => rfl,
    hu.blk, hwE, hJ.frame (t := 0) (fun _ _ => rfl) rfl rfl hhE rfl hclk (by simp) id id
      (hu.einv.fresh.of_eq rfl (Nat.le_refl _)) rfl (L.key_noWord FLock.noWord_hasWord _ _),
    by rw [hhE]; exact hF.mono hclk, hu.q⟩

/-- **`main`'s spawn of the task**: `main` copies its duplicable plain mode `rM` for the task
(`EUpd.plain_split`), then forks. -/
theorem inv_spawn {G : ThreadId → Gh} {m m' : Mem} {c : ThreadId} {rM : Res}
    (hp : rM.Plain) (hi : (proto taskOf).inv G m) (hg : G 0 = gO rM { ph := .pre })
    (hf : (Thread.fork.run { m with current := 0 }).run = some (.ok (c, m'))) :
    c = 1 ∧ ∃ rP, plain rP ∧
      (proto taskOf).inv (upd (upd G 1 (gO rP { ph := .st })) 0 (gO rM { ph := .w })) m' := by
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
  have hG' : upd G 0 (L.setPart (G 0) (rsum rM rP)) 0 = gO (rsum rM rP) { ph := .pre } := by
    rw [upd_self, hg]; rfl
  have he : upd (upd (upd G 0 (L.setPart (G 0) (rsum rM rP))) 1 (gO rP { ph := .st }))
      0 (gO rM { ph := .w }) = upd (upd G 1 (gO rP { ph := .st })) 0 (gO rM { ph := .w }) := by
    rw [upd_comm G _ _ (by decide), upd_upd]
  suffices hs : c = 1 ∧ (proto taskOf).inv (upd (upd (upd G 0 (L.setPart (G 0) (rsum rM rP))) 1
      (gO rP { ph := .st })) 0 (gO rM { ph := .w })) m' from ⟨hs.1, rP, hpP, he ▸ hs.2⟩
  clear he
  generalize upd G 0 (L.setPart (G 0) (rsum rM rP)) = G₀ at hL' hU' hG' ⊢
  have hp0 : (G₀ 0).2.ph = .pre := by rw [hG']; rfl
  obtain ⟨hsz, -, -⟩ := shape_spawn (rM := rM) (rP := rP) hU'.shape hp0
  have hsz' : m.threads.size = 1 := hsz
  have hcs : m.clocks.size = m.threads.size := hL.w.csize
  have hfork := hf
  change ((Thread.forkWith false).run { m with current := 0 }).run = some (.ok (c, m')) at hfork
  rw [Proto.forkWith_run] at hfork
  simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at hfork
  obtain rfl : c = 1 := by rw [← hfork.1]; exact hsz
  refine ⟨rfl, rX, ?_, U_spawn hU' (by rw [hG']; rfl) hp0 hcs hf⟩
  exact hL'.fork (t := 0) (g₁ := gO rM { ph := .w }) (g₀ := gO rP { ph := .st })
    (by rw [hG']; rfl) hf (by rw [hG']; rfl)
    (by show FHeap.Disjoint rM.heap rP.heap; rw [(plain_ghost hpP).1]; exact FHeap.disjoint_empty _)
    rfl rfl rfl rfl fun _ hR => hR

/-! ## The join -/

/-- **`main`'s join call**, from any of its places after the spawn: it consumes the task's handle and
waits. -/
theorem inv_call {G : ThreadId → Gh} {m : Mem} {rM : Res} {rec : ThreadRec} {q : Ph} (hq : q.run = true)
    (hi : (proto taskOf).inv (upd G 0 (gO rM { ph := q })) m) (hc : m.current = 0)
    (hr : m.threads[1]? = some rec) :
    (proto taskOf).inv (upd G 0 (gO rM { ph := .j })) (m.claimed 1 rec) := by
  obtain ⟨rX, hL, hu⟩ := hi
  have hG := upd_upd G 0 (gO rM { ph := q }) (gO rM { ph := .j })
  refine ⟨rX, ?_, ?_⟩
  · have := (hL.relabel (t := 0) (g := gO rM { ph := .j }) (by rw [upd_self]; rfl)
      (by rw [upd_self]; rfl) (by rw [upd_self]; rfl) (fun _ hR => hR)).claim hr
    rwa [hG] at this
  · have := hu.place (t := 0) (g := gO rM { ph := .j }) (m' := m.claimed 1 rec) rfl rfl rfl
      (fun _ => rfl) claimed_size rfl (Nat.le_refl _) (fun _ => VClock.le_refl _)
      (.inl (by rw [upd_self]; rfl)) rfl (fun _ => rfl)
      (fun _ => by rw [upd_self]; exact main_live (Ph.run_main hq) rfl)
      (by rw [upd_snd]; exact Shape.updMain hu.shape (by rw [upd_self]; exact hq) rfl
            (.call hr (by rw [hc]; rfl)))
      (by rw [upd_snd]; exact hu.facts.main fun h => by cases h)
    rwa [hG] at this

/-- **`main`'s join of the task**, whether its wait returned or not: then every handle is consumed, and
the end of a block races with no access. -/
theorem wp_join {σ : Type} {s : σ} {q : Ph} (hq : q.run = true) (hn : q.joiner = Option.none)
    {G : ThreadId → Gh} {m : Mem} {n : Nat} {rM : Res} (hi : (proto taskOf).inv (upd G 0 (gO rM { ph := q })) m) (hcur : m.current = 0)
    {Q : Unit × σ → (ThreadId → Gh) → Mem → Nat → Prop}
    (h : ∀ k G₁ m', n = k + 1 → st.BlkOk m' → (∀ b k, m'.freeRaces b k = false) → allConsumed m' →
      Q ((), s) G₁ m' k) :
    (proto taskOf).WP 0 ((joinC 1 : CM Tgt σ Unit).run s) Q G m n := by
  have hr : m.threads[1]? =
      some { spawner := 0, joined := false, tls := (upd G 0 (gO rM { ph := q }) 1).2.tls } := by
    obtain ⟨_, -, hu⟩ := hi
    have := (hu.shape.two (by rw [upd_self]; exact hq)).2.1
    rw [upd_self] at this; exact hn ▸ this
  refine WP.joinC hr (handleOpen_own hr hcur.symm rfl) (by rw [hcur]; decide) fun k hk =>
    ⟨_, inv_call hq hi hcur hr, fun G₁ m₁ hg hi₁ => ?_⟩
  obtain ⟨rX, hL, hu⟩ := hi₁
  obtain ⟨hs2, hr1, -⟩ := hu.shape.two (by rw [hg]; rfl)
  rw [hg] at hr1
  refine ⟨fun _ => ⟨by show (0 : Nat) < 1; decide, by rw [hs2]; decide, ⟨rfl, rfl, rfl⟩,
    joinValid_main hu.shape.1 rfl hr1⟩, fun _ m' hj => ?_⟩
  obtain ⟨hcur', hth⟩ := join_threads hr1 hj
  have hcs : m'.clocks.size = m'.threads.size := by
    obtain ⟨rec, -, -, rfl⟩ := join_eq hj
    show (m₁.clocks.set! 0 _).size = (m₁.threads.set! 1 _).size
    rw [Array.size_set!, Array.size_set!, hL.w.csize]
  refine h k G₁ m' hk (by obtain ⟨rec, -, -, rfl⟩ := join_eq hj; exact hu.blk)
    (fun b k' => freeRaces_of_joined hcs fun u hu' => ?_) (allConsumed_join hj fun i hi hne => ?_)
  · rw [hcur', hth] at *
    rw [Array.size_setIfInBounds, hs2] at hu'
    rcases (by unfold ThreadId at *; omega : u = 0 ∨ u = 1) with rfl | rfl
    · exact .inl rfl
    · exact .inr ⟨_, Array.getElem?_setIfInBounds_self_of_lt (by rw [hs2]; decide), rfl, rfl, rfl⟩
  · obtain rfl : i = 0 := by unfold ThreadId at *; omega
    exact ⟨_, hu.shape.1, rfl⟩

/-- **The task's end** (`QKid`), for any ghost value at the protocol's end. -/
theorem qkid_fin {G : ThreadId → Gh} {m : Mem} {d : Nat} {u : ThreadId} {g : Gh}
    (hg : (proto taskOf).fin g) (hi : (proto taskOf).inv (upd G u g) m) :
    (proto taskOf).QKid u () G m d := by
  exact ⟨g, hi, hg⟩

end Zig.EventOnce
