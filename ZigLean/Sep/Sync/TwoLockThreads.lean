import ZigLean.Sep.Sync.TwoLock

/-!
# The threads of a program with two locks

(ledger #two-lock-product.) The steps of a program with two locks (`TwoLock`,
`ZigLean/Sep/Sync/TwoLock.lean`) at which a thread's place in the program changes outside the
locks' code, once for every program: each is the product's rule (`FLock.Pair.start`, `fork`,
`inv_ghost`, `inv_join`) with the obligations of the program's own rest (`TwoLock.Base`)
discharged. A program supplies only facts about its client parts: that each lock's resource stays
(`hRA`, `hRB`) and its threads' fact at the new parts and thread table (`hT`).

- `TwoLock.start`: the invariant from the one thread's part that holds both words (at `0`), both
  resources and the program's rest.
- `Of.spawn`: a spawn by a thread out of both locks, whose plain part is copied for the child.
- `Of.move`: a thread out of both locks changes its client part, or ends (`gone` at both).
- `Of.join_wp`: the join of an ended thread by a thread out of both locks.
-/

namespace Zig

open FAssn Conc Conc.Proto

namespace TwoLock

variable {X : Type} {T : TwoLock X} {G : ThreadId → FLG2 × X} {rX : Res} {m m' : Mem}
  {Tgt : Type} {P : Proto Tgt (FLG2 × X)}

/-! ## The start -/

/-- The ghost values of a program's one thread before its start: `x` for a thread that does not
exist. -/
abbrev g₀ (x : X) : ThreadId → FLG2 × X := fun _ => gv .gone rnil .gone rnil rnil x

/-- A lock's word whose bytes a thread owns with their block's extent holds `0` in a live, aligned
block. -/
private theorem word_ok {L : LockWord} {own : ThreadId → Res} {rO : Res} {Y : FAssn} {t : ThreadId}
    {Al S : Nat} {Kd : BlockKind} (ho : FOwned own rO m) (ht : t < m.threads.size)
    (hal : (Al + L.o) % 4 = 0) (hsz : L.o + 4 ≤ S) (hK : Kd ≠ .constGlobal)
    (hlo : Kd.mappedLo ≤ L.o)
    (hW : ((up (bytesAt L.ptr Al S Kd (Enc.encode (0 : BitVec 32))) ⋆ bext L.b S Kd) ⋆ Y)
      (own t)) :
    L.BlkOk m ∧ L.U32 m 0 := by
  have hs4 : (Enc.encode (0 : BitVec 32)).size = 4 := LawfulEnc.size_encode _
  obtain ⟨blk, hb, hl, hA, hS, hk, hx⟩ :=
    ho.bytesOf ht (rfl : L.ptr.block = some L.b) (by rw [hs4]; decide) hW
  have hoff : L.ptr.off.toNat = L.o := by simp [LockWord.ptr]
  rw [hoff, hs4] at hx
  refine ⟨⟨blk, hb, hl, by rw [hS]; exact hsz, by rw [hA]; exact hal, by rw [hk]; exact hK,
    by rw [hk]; exact hlo⟩, ?_⟩
  show (intOfBytes 32 (curBytes m L.b L.o 4)).run = _
  unfold curBytes; rw [hb]
  simp only [Option.map_some, Option.getD_some]
  rw [hx]; exact intOfBytes_rmw 0

private theorem word_in {L : LockWord} [L.HasWord] {Al S : Nat} {Kd : BlockKind} {r : Res}
    (h : up (bytesAt L.ptr Al S Kd (Enc.encode (0 : BitVec 32))) r) (l : Zig.Loc) :
    r.heap l ≠ none ↔ L.In l := by
  rw [up_bytesAt_some h (rfl : L.ptr.block = some L.b) l,
    show L.ptr.off.toNat = L.o by simp [LockWord.ptr], LawfulEnc.size_encode]
  exact L.in_iff.symm

/-- **The start of a program with two locks** (`FLock.Pair.start` for the one thread `0`): its
part holds both words' bytes, which hold `0` in live blocks (`hwA`, `hwB`), each lock's resource
at the start client parts, and the program's rest `I`, which has the read-shared bytes and pins
the block. The program's globals `rG` have the environment of its sync objects (`hkn`). The
invariant holds with thread `0` out of both locks at the client part `x`, its part `rM` with
`Q`. -/
theorem start {r rG : Res} {Q I : FAssn} {x xn : X} {Al S Al' S' : Nat} {Kd Kd' : BlockKind}
    (ho : FOwned (upd (fun _ => rnil) 0 r) rG m) (hkn : rG.know.Has T.E.env)
    (hF : (Q ⋆ ((T.RA (upd (fun _ => xn) 0 x) ⋆
        up (bytesAt T.A.ptr Al S Kd (Enc.encode (0 : BitVec 32)))) ⋆
      ((T.RB (upd (fun _ => xn) 0 x) ⋆
        up (bytesAt T.B.ptr Al' S' Kd' (Enc.encode (0 : BitVec 32)))) ⋆ I))) r)
    (hwA : T.A.BlkOk m ∧ T.A.U32 m 0) (hwB : T.B.BlkOk m ∧ T.B.U32 m 0)
    (hI : ∀ r, I r → r.Pins T.b T.Sz T.K ∧
      ∃ r', T.E.Io r' ∧ ∀ l fc, r'.heap l = some fc → r.heap l = some fc)
    (hT : T.E.T (upd (fun _ => xn) 0 x) m.threads)
    (hth : m.threads = #[{ spawner := 0, joined := true }]) (hat : m.atomics = #[])
    (hq : m.waiters = #[]) :
    ∃ rM, Q rM ∧ T.Inv (upd (g₀ xn) 0 (gv .out rnil .out rnil rM x)) m := by
  have h1 : m.threads.size = 1 := by rw [hth]; rfl
  have ht : 0 < m.threads.size := by rw [h1]; decide
  have hj0 : joinedB m 0 = false := by unfold joinedB; rw [hth]; rfl
  obtain ⟨rM, _, hdP, rfl, hQ, _, _, hdAB, rfl, ⟨rLA, rWA, hdA, rfl, hRA, hWA⟩, _, rI, hdBY, rfl,
    ⟨rLB, rWB, hdB, rfl, hRB, hWB⟩, hrI⟩ := hF
  refine ⟨rM, hQ, ?_⟩
  obtain ⟨GG, hGG⟩ : ∃ GG, GG = upd (g₀ xn) 0 (gv .out rnil .out rnil rM x) := ⟨_, rfl⟩
  rw [← hGG]
  have hG0 : GG 0 = gv .out rnil .out rnil rM x := by rw [hGG, upd_self]
  have hGu : ∀ u, u ≠ 0 → GG u = gv .gone rnil .gone rnil rnil xn := fun u hu => by
    rw [hGG, upd_ne _ _ hu]
  have hxs : (fun u => (GG u).2) = upd (fun _ => xn) 0 x := by rw [hGG, upd_snd]
  have hall := (allLe_of_one h1 (VClock.le_refl (m.clocks[0]!)))
  have hph : ∀ f : FLG2 × X → LPh, f (gv .out rnil .out rnil rM x) = .out →
      f (gv .gone rnil .gone rnil rnil xn) = .gone → ∀ u, ((f (GG u) = .out ∨ f (GG u) = .away) ∧
        u < m.threads.size ∧ joinedB m u = false) ∨ f (GG u) = .gone := fun f h0 hn u => by
    by_cases hu : u = 0
    · subst hu; rw [hG0]; exact .inl ⟨.inl h0, ht, hj0⟩
    · rw [hGu u hu]; exact .inr hn
  have hheld : ∀ u, T.A.held (GG u) = rnil ∧ T.B.held (GG u) = rnil := fun u => by
    by_cases hu : u = 0
    · subst hu; rw [hG0]; exact ⟨rfl, rfl⟩
    · rw [hGu u hu]; exact ⟨rfl, rfl⟩
  obtain ⟨hi, hk⟩ := FLock.Pair.start (A := T.A) (B := T.B) (G := GG) (t := 0) (rLA := rLA)
    (rWA := rWA) (rLB := rLB) (rWB := rWB) (rYw := rnil) (rY := rI) (Wd := fun _ => False)
    ho hj0 ht
    (fun u hu => by
      rw [upd_ne _ _ hu]; unfold FLock.own; rw [hGu u hu]
      split <;> first | rfl | exact rnil_rsum rnil)
    (by rw [upd_self, hG0, rnil_rsum]; rfl) (by rw [hG0, rnil_rsum]; exact hdP) hdA
    (by rw [rnil_rsum]; exact hdAB) hdB (by rw [rnil_rsum]; exact hdBY)
    (fun _ => .inl rfl) (fun _ => ⟨fun h => absurd rfl h, fun h => h.elim⟩) rfl rfl
    (word_in (L := T.A.toLockWord) hWA) hWA.2.1 hWA.2.2
    (word_in (L := T.B.toLockWord) hWB) hWB.2.1 hWB.2.2
    (hph T.A.ph rfl rfl) (hph T.B.ph rfl rfl) (fun u => (hheld u).1) (fun u => (hheld u).2)
    (by show T.RA (fun u => (GG u).2) rLA; rw [hxs]; exact hRA)
    (by show T.RB (fun u => (GG u).2) rLB; rw [hxs]; exact hRB)
    hwA.1 hwA.2 hwB.1 hwB.2 (by rw [hat]; simp) (by rw [hat]; simp)
    (LockWord.waiters_empty hq) (LockWord.waiters_empty hq) (hall.on _)
  obtain ⟨hpin, r', hr', hsub⟩ := hI rI hrI
  refine ⟨_, hi, _, rLB, rnil, _, rfl, .refl _, hk,
    ⟨by rw [hxs]; exact hT, ?_, hkn.mono fun _ h => .inr (.inr h), r', hr', ?_⟩,
    Res.Pins.right (Res.Pins.left hpin), fun l hl => hi.rest_live
      ((Res.owned_sep rfl rfl).mpr (.inr (Res.owned_of_heap hl)))⟩
  · -- every access to the read-shared region happened before thread `0`, which owned it
    refine fun e he hr => .inr fun u hu => ?_
    obtain rfl : u = 0 := by rw [h1] at hu; omega
    obtain ⟨z, h1', h2', h3'⟩ := T.E.touch r' e hr' hr
    obtain ⟨fc, hfc⟩ := Option.ne_none_iff_exists'.mp h3'
    refine (ho.owns 0 ht).1 e he (.inl ⟨z, h1', h2', ?_⟩)
    rw [upd_self]
    refine Res.excl_of_heap (rsum_heap_ne_r (rsum_heap_ne_r (rsum_heap_ne_r ?_)))
    rw [hsub _ _ hfc]; nofun
  · intro l fc hl
    show ((cellsAt (fun _ => False) m).heap l).or ((rI.heap l).or (rG.heap l)) = some fc
    rw [cellsAt_none (fun h => h), hsub l fc hl]; rfl

/-- **The start with both locks in the pinned block** (`start`; a struct with two locks): the
block's extent beside the words gives that they are live, aligned and at `0`. -/
theorem start_block {r rG : Res} {Q I : FAssn} {x xn : X} {Al : Nat}
    (ho : FOwned (upd (fun _ => rnil) 0 r) rG m) (hkn : rG.know.Has T.E.env)
    (hbA : T.bA = T.b) (hbB : T.bB = T.b)
    (hF : (Q ⋆ ((T.RA (upd (fun _ => xn) 0 x) ⋆
        up (bytesAt T.A.ptr Al T.Sz T.K (Enc.encode (0 : BitVec 32)))) ⋆
      ((T.RB (upd (fun _ => xn) 0 x) ⋆
        up (bytesAt T.B.ptr Al T.Sz T.K (Enc.encode (0 : BitVec 32)))) ⋆
        (I ⋆ bext T.b T.Sz T.K)))) r)
    (hA : (Al + T.oA) % 4 = 0 ∧ T.oA + 4 ≤ T.Sz ∧ T.K.mappedLo ≤ T.oA)
    (hB : (Al + T.oB) % 4 = 0 ∧ T.oB + 4 ≤ T.Sz ∧ T.K.mappedLo ≤ T.oB) (hK : T.K ≠ .constGlobal)
    (hI : ∀ r, I r → ∃ r', T.E.Io r' ∧ ∀ l fc, r'.heap l = some fc → r.heap l = some fc)
    (hT : T.E.T (upd (fun _ => xn) 0 x) m.threads)
    (hth : m.threads = #[{ spawner := 0, joined := true }]) (hat : m.atomics = #[])
    (hq : m.waiters = #[]) :
    ∃ rM, Q rM ∧ T.Inv (upd (g₀ xn) 0 (gv .out rnil .out rnil rM x)) m := by
  have ht : 0 < m.threads.size := by rw [hth]; decide
  have regA : ∀ q ra wa rb wb i b : FAssn, (q ⋆ ((ra ⋆ wa) ⋆ ((rb ⋆ wb) ⋆ (i ⋆ b)))) =
      ((wa ⋆ b) ⋆ (q ⋆ (ra ⋆ ((rb ⋆ wb) ⋆ i)))) := by intros; ac_rfl
  have regB : ∀ q ra wa rb wb i b : FAssn, (q ⋆ ((ra ⋆ wa) ⋆ ((rb ⋆ wb) ⋆ (i ⋆ b)))) =
      ((wb ⋆ b) ⋆ (q ⋆ ((ra ⋆ wa) ⋆ (rb ⋆ i)))) := by intros; ac_rfl
  have h := hF
  rw [show r = upd (fun _ => rnil) 0 r 0 from (upd_self _ _ _).symm] at h
  have h₁ := h
  rw [regA, ← hbA] at h
  rw [regB, ← hbB] at h₁
  refine start ho hkn hF (word_ok (L := T.A.toLockWord) ho ht hA.1 hA.2.1 hK hA.2.2 h)
    (word_ok (L := T.B.toLockWord) ho ht hB.1 hB.2.1 hK hB.2.2 h₁) (fun r hr => ?_) hT hth hat hq
  refine ⟨Res.Pins.of_bauth (q := Frac.one) (sep_comm hr), ?_⟩
  obtain ⟨r₁, r₂, -, rfl, h1, -⟩ := hr
  obtain ⟨r', hr', hsub⟩ := hI r₁ h1
  exact ⟨r', hr', fun l fc hl => by
    show (r₁.heap l).or (r₂.heap l) = some fc
    rw [hsub l fc hl]; rfl⟩

/-! ## The spawn -/

/-- **A spawn by thread `t`, out of both locks** (module doc): `t` keeps its plain part `rp` and
goes to the client part `x₁`; the child gets a copy of it and starts at `x₀`. -/
theorem Of.spawn (hP : T.Of P) {t c : ThreadId} {rp : Res} {x x₀ x₁ : X} (hpl : rp.Plain)
    (hi : P.inv G m) (hg : G t = gv .out rnil .out rnil rp x)
    (hf : (Thread.fork.run { m with current := t }).run = some (.ok (c, m')))
    (hRA : ∀ r, T.RA (fun u => (G u).2) r →
      T.RA (upd (upd (fun u => (G u).2) m.threads.size x₀) t x₁) r)
    (hRB : ∀ r, T.RB (fun u => (G u).2) r →
      T.RB (upd (upd (fun u => (G u).2) m.threads.size x₀) t x₁) r)
    (hT : T.E.T (upd (upd (fun u => (G u).2) m.threads.size x₀) t x₁)
      (m.threads.push { spawner := t, joined := false })) :
    c = m.threads.size ∧ m'.current = t ∧ ∃ rP, plain rP ∧
      P.inv (upd (upd G c (gv .out rnil .out rnil rP x₀)) t (gv .out rnil .out rnil rp x₁)) m' := by
  obtain ⟨rX, hA, hU⟩ := (hP.inv _ _).mp hi
  have hA₀ : T.A.Inv (upd G t (G t)) rX { m with current := t } := by
    rw [upd_same]; exact hA.cur t
  have hU₀ : FLock.Pair.U T.B T.Base (upd G t (G t)) rX { m with current := t } := by
    rw [upd_same]; exact FLock.Pair.U_atStop t hU fun _ h => h.atStop t
  obtain ⟨r, ⟨r₁, rP, -, rfl, hr₁, hpP⟩, hA', hU'⟩ := FLock.Pair.eupdPart T.pair P hA₀ hU₀ rfl
    (by rw [hg]; exact nofun)
    (EUpd.plain_split (P := fun r => r = T.A.part (G t)) fun r hr => by rw [hr, hg]; exact hpl)
    fun r _ sB rL rH rX' _ _ _ _ _ hu => hu.relabel rfl
  obtain rfl : r₁ = rp := by rw [hr₁, hg]; rfl
  have hf' := hf
  rw [Proto.fork_run] at hf'
  simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at hf'
  obtain ⟨hc, hm'⟩ := hf'
  have hc' : c = m.threads.size := hc.symm
  have hth : m'.threads = m.threads.push { spawner := t, joined := false } := by rw [← hm']
  have hcu : m'.current = t := by rw [← hm']
  have hbl : m'.heap = m.heap := by rw [← hm']; rfl
  have hct : t ≠ c := by
    have := (hA.w.live t (by show T.A.ph (G t) ≠ .gone; rw [hg]; exact nofun)).1
    rw [hc']; exact Nat.ne_of_lt this
  refine ⟨hc', hcu, rP, hpP, ?_⟩
  -- the ghost values after the copy differ from `G` only at `t`, which the spawn overwrites
  obtain ⟨G₁, hG₁⟩ : ∃ G₁, G₁ = upd G t (T.A.setPart (G t) (rsum r₁ rP)) := ⟨_, rfl⟩
  rw [← hG₁] at hA' hU'
  have hG₁t : G₁ t = gv .out rnil .out rnil (rsum r₁ rP) x := by rw [hG₁, upd_self, hg]; rfl
  have hu2 : ∀ a b, upd (upd G₁ c a) t b = upd (upd G c a) t b := fun a b => by
    rw [hG₁, upd_comm G _ _ hct, upd_upd]
  have hxs₁ : (fun u => (G₁ u).2) = fun u => (G u).2 := by
    rw [hG₁, upd_snd]; exact upd_same (fun u => (G u).2) t
  have hxs : ∀ a b : FLG2 × X, (fun u => (upd (upd G₁ c a) t b u).2) =
      upd (upd (fun u => (G u).2) m.threads.size a.2) t b.2 := fun a b => by
    rw [upd_snd, upd_snd, hxs₁, hc']
  rw [hP.inv, ← hu2]
  obtain ⟨h1, h2⟩ := FLock.Pair.fork (gt := false) (g₁ := gv .out rnil .out rnil r₁ x₁)
    (g₀ := gv .out rnil .out rnil rP x₀) hA' hU' (by rw [hG₁t]; rfl) (by rw [hG₁t]; rfl) hf
    (by rw [hG₁t]; rfl)
    (by show FHeap.Disjoint r₁.heap rP.heap; rw [(plain_ghost hpP).1]
        exact FHeap.disjoint_empty _)
    rfl rfl rfl rfl rfl rfl rfl rfl
    (fun r hr => by
      have h : T.RA (fun u => (G₁ u).2) r := hr
      show T.RA (fun u => (upd (upd G₁ c _) t _ u).2) r
      rw [hxs₁] at h; rw [hxs]; exact hRA r h)
    (fun r hr => by
      have h : T.RB (fun u => (G₁ u).2) r := hr
      show T.RB (fun u => (upd (upd G₁ c _) t _ u).2) r
      rw [hxs₁] at h; rw [hxs]; exact hRB r h)
    fun sB rL rH rY _ _ _ _ hu => ⟨hu.cl.fork (gt := false)
        (hA.w.live t (by show T.A.ph (G t) ≠ .gone; rw [hg]; exact nofun)).1 hA.w.csize hf
        (by rw [hxs, hth]; exact hT), hu.pin, fun l hl => by rw [hbl]; exact hu.live l hl⟩
  exact ⟨rX, h1, h2⟩

/-! ## A change of place outside the locks -/

/-- **A thread out of both locks changes its client part, or ends** (module doc): it stays `out`
at each lock or goes to `gone`, and keeps its part. -/
theorem Of.move (hP : T.Of P) {t : ThreadId} {rp : Res} {x : X} {a b : LPh} (x' : X)
    (ha : a = .out ∨ a = .gone) (hb : b = .out ∨ b = .gone)
    (hi : P.inv (upd G t (gv .out rnil .out rnil rp x)) m)
    (hRA : ∀ r, T.RA (upd (fun u => (G u).2) t x) r → T.RA (upd (fun u => (G u).2) t x') r)
    (hRB : ∀ r, T.RB (upd (fun u => (G u).2) t x) r → T.RB (upd (fun u => (G u).2) t x') r)
    (hT : T.E.T (upd (fun u => (G u).2) t x) m.threads →
      T.E.T (upd (fun u => (G u).2) t x') m.threads) :
    P.inv (upd G t (gv a rnil b rnil rp x')) m := by
  obtain ⟨rX, hA, hU⟩ := (hP.inv _ _).mp hi
  obtain ⟨h1, h2⟩ := FLock.Pair.inv_ghost (t := t) (g := gv a rnil b rnil rp x') hA hU
    (by rw [upd_self]; rfl) (ha.imp_right .inl) (by rw [upd_self]; rfl) rfl
    (fun r hr => by
      have h : T.RA (fun u => (upd G t (gv .out rnil .out rnil rp x) u).2) r := hr
      show T.RA (fun u => (upd (upd G t _) t _ u).2) r
      rw [upd_snd] at h; rw [upd_upd, upd_snd]; exact hRA r h)
    (by rw [upd_self]; rfl) (hb.imp_right .inl) rfl
    (fun r hr => by
      have h : T.RB (fun u => (upd G t (gv .out rnil .out rnil rp x) u).2) r := hr
      show T.RB (fun u => (upd (upd G t _) t _ u).2) r
      rw [upd_snd] at h; rw [upd_upd, upd_snd]; exact hRB r h)
    fun _ _ _ _ _ _ _ _ hu => ⟨hu.cl.relabel (by
      have h := hu.cl.thr
      rw [upd_snd] at h; rw [upd_upd, upd_snd]; exact hT h), hu.pin, hu.live⟩
  rw [upd_upd] at h1 h2
  exact (hP.inv _ _).mpr ⟨rX, h1, h2⟩

/-! ## The join -/

/-- **A join of `u` by `t`, out of both locks** (module doc): `t`'s threads' fact gives that `u`
is a child of `t` whose handle nobody consumed (`hrec`). While `t` waits it is at the client part
`xw`, where the fact holds of the consumed handle (`hTw`), gives `u`'s record (`hrecw`) and excludes a
circle of joins (`hcyc`); after the join `t` is at the client part `x'` with `u`'s part in its own. -/
theorem Of.join_wp (hP : T.Of P) (hfs : ∀ g, P.fin g → ∀ l, g.1.part.shared l = none)
    {σ : Type} {s : σ} {t u : ThreadId} {rp : Res} {x : X} (xw x' : X) {n : Nat} (hpl : rp.Plain)
    (hut : u ≠ t) (hu0 : u ≠ 0) (hrk : ∀ G m, P.rank G m t < P.rank G m u)
    (hj : P.joins (gv .out rnil .out rnil rp xw)) (hcur : m.current = t)
    (hi : P.inv (upd G t (gv .out rnil .out rnil rp x)) m)
    (hrec : ∀ Y ts, T.E.T Y ts → Y t = x → ts[u]? = some { spawner := t, joined := false })
    (hrecw : ∀ Y ts, T.E.T Y ts → Y t = xw →
      ts[u]? = some { spawner := t, joined := false, joiner := some t })
    (hcyc : ∀ Y (m : Mem), T.E.T Y m.threads → Y t = xw → Thread.joinCycle m t = false)
    (hRAw : ∀ Y r, Y t = x → T.RA Y r → T.RA (upd Y t xw) r)
    (hRBw : ∀ Y r, Y t = x → T.RB Y r → T.RB (upd Y t xw) r)
    (hTw : ∀ Y ts, Y t = x → T.E.T Y ts →
      T.E.T (upd Y t xw) (ts.set! u { spawner := t, joined := false, joiner := some t }))
    (hRA : ∀ Y r, Y t = xw → T.RA Y r → T.RA (upd Y t x') r)
    (hRB : ∀ Y r, Y t = xw → T.RB Y r → T.RB (upd Y t x') r)
    (hT : ∀ Y ts g, P.fin g → Y u = g.2 → Y t = xw → T.E.T Y ts →
      T.E.T (upd Y t x') (ts.set! u { spawner := t, joined := true, joiner := some t }))
    {Q : Unit × σ → (ThreadId → FLG2 × X) → Mem → Nat → Prop}
    (h : ∀ k G₁ m' rp', n = k + 1 → rp'.Plain → m'.current = t →
      P.inv (upd G₁ t (gv .out rnil .out rnil rp' x')) m' → Q ((), s) G₁ m' k) :
    P.WP t ((joinC u : CM Tgt σ Unit).run s) Q G m n := by
  have hx₀ : (fun v => (upd G t (gv .out rnil .out rnil rp x) v).2) t = x := by simp only [upd_self]
  have hr₀ := hrec _ _ (hP.thr hi) hx₀
  have hiw : P.inv (upd G t (gv .out rnil .out rnil rp xw))
      (m.claimed u { spawner := t, joined := false }) := by
    obtain ⟨rX, hA, hU⟩ := (hP.inv _ _).mp hi
    have hxs : (fun v => (upd (upd G t (gv .out rnil .out rnil rp x)) t
        (gv .out rnil .out rnil rp xw) v).2) =
        upd (fun v => (upd G t (gv .out rnil .out rnil rp x) v).2) t xw := upd_snd _ _ _
    obtain ⟨h1, h2⟩ := FLock.Pair.inv_claim (t := t) (u := u) (g := gv .out rnil .out rnil rp xw)
      hA hU hr₀ (by rw [upd_self]; rfl) (.inl rfl) (by rw [upd_self]; rfl) rfl
      (fun r hr => by
        show T.RA (fun v => (upd (upd G t _) t _ v).2) r
        rw [hxs]; exact hRAw _ r hx₀ hr)
      (by rw [upd_self]; rfl) (.inl rfl) rfl
      (fun r hr => by
        show T.RB (fun v => (upd (upd G t _) t _ v).2) r
        rw [hxs]; exact hRBw _ r hx₀ hr)
      fun _ _ _ _ _ _ _ _ hu => ⟨hu.cl.threads (by
        rw [hxs]; have := hTw _ _ hx₀ hu.cl.thr; rw [← hcur] at this ⊢; exact this) (by simp) (fun _ => VClock.le_refl _) rfl,
        hu.pin, hu.live⟩
    rw [upd_upd] at h1 h2
    exact (hP.inv _ _).mpr ⟨rX, h1, h2⟩
  refine WP.joinC hr₀ (handleOpen_own hr₀ hcur.symm rfl) (by rw [hcur]; exact hut)
    (fun k hk => ⟨_, hiw, fun G₁ m₁ hg hi₁ => ?_⟩) hP.cost
  have hx : (fun v => (G₁ v).2) t = xw := by show (G₁ t).2 = xw; rw [hg]
  have hr := hrecw _ _ (hP.thr hi₁) hx
  refine ⟨fun _ => ⟨hrk _ _, (Array.getElem?_eq_some_iff.mp hr).1, hj,
    joinValid_of hr rfl rfl rfl (hcyc _ _ (hP.thr hi₁) hx)⟩, fun hfin m' hjn => ?_⟩
  obtain ⟨rX, hA, hU⟩ := (hP.inv _ _).mp hi₁
  obtain ⟨rec, hrc, -, hm'⟩ := join_eq hjn
  have hrc' : m₁.threads[u]? = some rec := hrc
  rw [hr] at hrc'
  obtain rfl := Option.some.inj hrc'
  have hth : m'.threads = m₁.threads.set! u { spawner := t, joined := true, joiner := some t } := by
    rw [hm']
  have hbl : m'.heap = m₁.heap := by rw [hm']; rfl
  have hgone : T.A.ph (G₁ u) = .gone := hP.finA _ hfin
  have hxs : ∀ rp', (fun v => (upd G₁ t (gv .out rnil .out rnil rp' x') v).2) =
      upd (fun v => (G₁ v).2) t x' := fun _ => upd_snd _ _ _
  obtain ⟨rp', hrp'⟩ : ∃ rp', rp' = rsum rp (T.A.own G₁ m₁ u) := ⟨_, rfl⟩
  obtain ⟨h1, h2⟩ := FLock.Pair.inv_join (t := t) (u := u) (g := gv .out rnil .out rnil rp' x')
    hA hU hut hu0 hjn (by rw [hg]; rfl) hgone (by rw [hg]; exact hrp') rfl rfl
    (fun r hr => by
      show T.RA (fun v => (upd G₁ t _ v).2) r
      rw [hxs]; exact hRA _ r hx hr)
    (by rw [hg]; rfl) (hP.finB _ hfin) rfl rfl
    (fun r hr => by
      show T.RB (fun v => (upd G₁ t _ v).2) r
      rw [hxs]; exact hRB _ r hx hr)
    (.none fun l => .inr (hA.own_unshared (by rw [hgone]; rfl) (hfs _ hfin) l))
    fun _ _ _ _ _ _ _ _ hu => ⟨hu.cl.join hjn (by
      rw [hxs, hth]; exact hT _ _ _ hfin rfl hx hu.cl.thr), hu.pin,
      fun l hl => by rw [hbl]; exact hu.live l hl⟩
  exact h k G₁ m' rp' hk (by rw [hrp']; exact hpl.rsum_left _) (by rw [hm'])
    ((hP.inv _ _).mpr ⟨rX, h1, h2⟩)

end TwoLock
end Zig
