import ThreadLocals.Gen
import ZigLean.Sep.Fsym.AutoAll
import ZigLean.Sep.Thread.ThreadSpawn
import ZigLean.Sep.Thread.ThreadFacts

/-!
# A thread-local pointer used after its thread ended

The protocol carries complete full-state resources.
`fsym` walks the generated dispatcher and main; the other proofs construct the invariant at
its synchronization boundaries. The original public no-success statement is unchanged.

The non-strict protocol over `FOwned` permits a native stopping error.
-/

open Zig Zig.Conc Zig.Conc.Proto Zig.FAssn

namespace ThreadLocals.Leak

/-- `p`, `main`'s stack slot: the first block after `mem0`'s one global. -/
abbrev pBlk : Ptr := ⟨some 1, 0⟩

/-- Whole output-slot ownership, including its allocation extent and alignment. -/
def slot (bs : Array Byte) : FAssn :=
  FAssn.ex fun A => ⟪A % 8 = 0⟫ ⋆
    (up (bytesAt pBlk A 8 .stack bs) ⋆ bext 1 8 .stack)

/-- The child receives the entire initially undefined slot. On completion it owns the
encoded pointer in that slot and knowledge of the instance's death. -/
def KidA : Option BlockId → FAssn
  | none => slot (Array.replicate 8 .undef)
  | some c => slot (writeBytes (Array.replicate 8 .undef) 0 (Enc.encode (⟨some c, 0⟩ : Ptr))) ⋆ dead c

inductive Gh where
  | none
  | main (spawned : Bool) (part : Res)
  | kid (leaked : Option BlockId) (part : Res)

def Gh.res : Gh → Res
  | .none => rnil
  | .main _ r | .kid _ r => r

/-- Joining consumes the child's ownership; its old ghost value is retained only as data. -/
def ownOf (G : ThreadId → Gh) (m : Mem) (u : ThreadId) : Res :=
  if joinedB m u then rnil else (G u).res

structure Inv (G : ThreadId → Gh) (m : Mem) : Prop where
  own : ∃ rO, FOwned (ownOf G m) rO m
  pre : ∀ r, G 0 = .main false r →
    (∀ v, v ≠ 0 → G v = .none) ∧ m.threads.size = 1
  post : ∀ r, G 0 = .main true r → m.threads.size = 2 ∧ joinedB m 1 = false ∧
    (∃ c rK, G 1 = .kid c rK) ∧ ∀ v, v ≠ 0 → v ≠ 1 → G v = .none
  main : ∃ spawned r, G 0 = .main spawned r
  kids : ∀ c r, G 1 = .kid c r → KidA c r
  /-- The kid's record lists no instance before it runs. -/
  fresh : ∀ r, G 1 = .kid none r → m.tlsOf 1 = #[]

def proto : Proto Tgt Gh where
  inv := Inv
  init tgt g := match tgt with
    | .leak out => out = pBlk ∧ ∃ r, g = .kid none r
    | .bumpTwice _ => False
  fin g := ∃ c r, g = .kid (some c) r

instance : proto.ErrnoStable := .of_fowned fun _ _ _ _ _ hi ho =>
  ⟨hi.own.imp fun _ => ho _ _, hi.pre, hi.post, hi.main, hi.kids, hi.fresh⟩

def QM : Except ErrName (BitVec 32) → (ThreadId → Gh) → Mem → Nat → Prop := fun _ _ _ _ => False

theorem leak_eq (p : Ptr) : leak p = (tlsPtr 0 >>= fun i => store (α := Ptr) 8 p i) := by
  unfold leak
  simp [StateT.run'_eq, StateT.run_bind, StateT.run_monadLift]

theorem decode_ptr (c : BlockId) :
    (Enc.decode (Enc.encode (⟨some c, 0⟩ : Ptr)) : Result Ptr) = pure ⟨some c, 0⟩ :=
  LawfulEnc.decode_encode _

/-! ## Pure invariant data -/

theorem kid_live {G : ThreadId → Gh} {m : Mem} {u : ThreadId} {r : Res}
    (hi : Inv G m) (hu : 0 < u) (hg : G u = .kid none r) :
    u = 1 ∧ u < m.threads.size ∧ joinedB m u = false := by
  obtain ⟨spawned, rP, h0⟩ := hi.main
  cases spawned with
  | false =>
      have hn := (hi.pre rP h0).1 u (Nat.ne_of_gt hu)
      rw [hg] at hn
      cases hn
  | true =>
      obtain ⟨hsz, hj, _, hn⟩ := hi.post rP h0
      have h1 : u = 1 := by
        refine Classical.byContradiction fun he => ?_
        have := hn u (Nat.ne_of_gt hu) he
        rw [hg] at this
        cases this
      subst u
      exact ⟨rfl, by rw [hsz]; decide, hj⟩

theorem ownOf_main (m : Mem) (g : Gh) :
    ownOf (upd (fun _ => .none) 0 g) m = upd (fun _ => rnil) 0 g.res := by
  funext u
  by_cases hu : u = 0
  · subst u; simp [ownOf, joinedB, upd]
  · simp only [ownOf, upd, hu, ↓reduceIte, Gh.res]
    split <;> rfl

/-- Pure start-of-protocol data. `R` is retained intact; only the slot is destined for the kid. -/
theorem inv_start {m : Mem} {r rO : Res} {R : FAssn}
    (ho : FOwned (upd (fun _ => rnil) 0 r) rO m)
    (hp : (R ⋆ slot (Array.replicate 8 .undef)) r)
    (hsz : m.threads.size = 1) :
    ∃ rP rK, FHeap.Disjoint rP.heap rK.heap ∧ R rP ∧ KidA none rK ∧
      Inv (upd (fun _ => .none) 0 (.main false (rsum rP rK))) m := by
  obtain ⟨rP, rK, hd, rfl, hP, hK⟩ := hp
  refine ⟨rP, rK, hd, hP, hK, ⟨⟨rO, ?_⟩, ?_, ?_, ?_, ?_, fun r h => by
    rw [upd_ne _ _ (by decide)] at h; cases h⟩⟩
  · rw [ownOf_main]; exact ho
  · intro r h
    cases h
    exact ⟨fun v hv => upd_ne _ _ hv, hsz⟩
  · intro r h; cases h
  · exact ⟨false, _, upd_self _ _ _⟩
  · intro c r h
    rw [upd_ne _ _ (by decide)] at h
    cases h

/-- Native fork transfers the full slot and preserves the protocol/global frame `rO`. -/
theorem inv_spawn {G : ThreadId → Gh} {m m' : Mem} {child : ThreadId}
    {rP rK : Res} (hi : Inv G m) (hg : G 0 = .main false (rsum rP rK))
    (hd : FHeap.Disjoint rP.heap rK.heap) (hK : KidA none rK)
    (hf : (Thread.fork.run { m with current := 0 }).run = some (.ok (child, m'))) :
    child = 1 ∧ m'.current = 0 ∧ m'.threads[1]? = some { spawner := 0, joined := false } ∧
      Inv (upd (upd G 1 (.kid none rK)) 0 (.main true rP)) m' := by
  obtain ⟨hn, hsz⟩ := hi.pre _ hg
  obtain ⟨rfl, hth⟩ := fork_threads hf
  have hcur : m'.current = 0 := congrArg Mem.current (fork_eq hf).2
  obtain ⟨rO, ho⟩ := hi.own
  have hown : ownOf G m 0 = rsum rP rK := by simp [ownOf, joinedB, hg, Gh.res]
  have ho' := FOwned.fork (ho.current 0) (by rw [hsz]; decide) hown hd hf
  have hjb := joinedB_fork hf
  have hj1 : joinedB m 1 = false := by
    simp [joinedB, Array.getElem?_eq_none (show m.threads.size ≤ 1 by omega)]
  have he : ownOf (upd (upd G 1 (.kid none rK)) 0 (.main true rP)) m' =
      upd (upd (ownOf G m) 0 rP) 1 rK := by
    funext u
    unfold ownOf
    rw [hjb]
    by_cases h0 : u = 0
    · subst u; simp [joinedB, upd, Gh.res]
    · by_cases h1 : u = 1
      · subst u; simp [hj1, upd, Gh.res]
      · simp [upd, h0, h1]
  rw [hsz] at ho' ⊢
  refine ⟨rfl, hcur, by rw [hth, Array.getElem?_push, ite_eq_left hsz.symm],
    ⟨⟨rO, by rw [he]; exact ho'⟩, ?_, ?_, ?_, ?_, fun _ _ => by
      simp [Mem.tlsOf, hth, hsz, Array.getElem_push]⟩⟩
  · intro r h; rw [upd_self] at h; cases h
  · intro r h
    rw [upd_self] at h; cases h
    refine ⟨by rw [hth]; simp [hsz], ?_, ⟨none, rK, by simp [upd]⟩, ?_⟩
    · rw [hjb]; exact hj1
    · intro v hv0 hv1
      rw [upd_ne _ _ hv0, upd_ne _ _ hv1]
      exact hn v hv0
  · exact ⟨true, rP, upd_self _ _ _⟩
  · intro c r h
    rw [upd_ne _ _ (by decide), upd_self] at h
    cases h
    exact hK

/-- Pure completion data. Both record equalities are supplied by the existing TLS entry
and memory-step rules; all metadata projections are derived here, not added as premises. -/
theorem inv_kid_done {G : ThreadId → Gh} {m mA m' : Mem} {r r' rO : Res} {c : BlockId}
    {ids : Array (BlockId × BlockId)}
    (hi : Inv G m) (hg : G 1 = .kid none r)
    (ho' : FOwned (upd (ownOf G m) 1 r') rO m') (hq : KidA (some c) r')
    (hA : mA.threads = m.threads) (hth : m'.threads = (mA.setTls 1 ids).threads) :
    Inv (upd G 1 (.kid (some c) r')) m' := by
  obtain ⟨_, _, hj⟩ := kid_live hi (by decide) hg
  have hsz : m'.threads.size = m.threads.size := by
    rw [hth, Mem.setTls_threads_size, hA]
  have hjb : joinedB m' = joinedB m := by
    calc
      joinedB m' = joinedB (mA.setTls 1 ids) := by unfold joinedB; rw [hth]
      _ = joinedB mA := joinedB_setTls _ _ _
      _ = joinedB m := by unfold joinedB; rw [hA]
  have he : ownOf (upd G 1 (.kid (some c) r')) m' = upd (ownOf G m) 1 r' := by
    funext u
    unfold ownOf
    rw [hjb]
    by_cases hu : u = 1
    · subst u; simp [hj, upd, Gh.res]
    · rw [upd_ne _ _ hu, upd_ne _ _ hu]
  refine ⟨⟨rO, by rw [he]; exact ho'⟩, ?_, ?_, ?_, ?_, fun r h => by rw [upd_self] at h; cases h⟩
  · intro rP h0
    rw [upd_ne _ _ (by decide)] at h0
    have hn := (hi.pre rP h0).1 1 (by decide)
    rw [hg] at hn; cases hn
  · intro rP h0
    rw [upd_ne _ _ (by decide)] at h0
    obtain ⟨hs, hj1, _, hn⟩ := hi.post rP h0
    exact ⟨hsz.trans hs, by rw [hjb]; exact hj1,
      ⟨some c, r', upd_self _ _ _⟩,
      fun v hv0 hv1 => by rw [upd_ne _ _ hv1]; exact hn v hv0 hv1⟩
  · obtain ⟨s, rP, h0⟩ := hi.main
    exact ⟨s, rP, by rw [upd_ne _ _ (by decide)]; exact h0⟩
  · intro c' r'' h
    rw [upd_self] at h; cases h; exact hq

/-- A native join returns the child's complete resource and retains the entire parent part. -/
theorem inv_join {G : ThreadId → Gh} {m m' : Mem} {rP rK : Res} {c : BlockId}
    (hi : Inv G m) (hg : G 0 = .main true rP) (hK : G 1 = .kid (some c) rK)
    (hj : ((Thread.join 1).run { m with current := 0 }).run = some (.ok ((), m'))) :
    ∃ c rO r, FOwned (upd (upd (ownOf G m) 1 rnil) 0 r) rO m' ∧
      m'.current = 0 ∧ 0 < m'.threads.size ∧ (KidA (some c) ⋆ (· = rP)) r := by
  obtain ⟨hsz, hjb, _, _⟩ := hi.post rP hg
  have hka := hi.kids (some c) rK hK
  obtain ⟨rO, ho⟩ := hi.own
  have e0 : ownOf G m 0 = rP := by simp [ownOf, joinedB, hg, Gh.res]
  have e1 : ownOf G m 1 = rK := by simp [ownOf, hjb, hK, Gh.res]
  have hd := ho.disj (u := 0) (v := 1) (by rw [hsz]; decide) (by rw [hsz]; decide) (by decide)
  rw [e0, e1] at hd
  have hu : (KidA (some c)).Unshared :=
    .sep (.ex fun _ => .sep (.lift _) (.sep (.up _) (.bext _ _ _)))
      (.of_gh fun _ h => h.2.2)
  have ho' := FOwned.join (ho.current 0) (by rw [hsz]; decide) (by decide) hj
    (.none fun l => .inr (by rw [e1]; exact hu rK hka l))
  rw [e0, e1] at ho'
  obtain ⟨rec, hr, _, hm⟩ := Proto.join_eq hj
  refine ⟨c, rO, rsum rP rK, ho', ?_, ?_, sep_comm ⟨rP, rK, hd, rfl, rfl, hka⟩⟩
  · rw [hm]
  · rw [hm]; simp [hsz]

/-- **`main`'s join call** consumes the child's handle; nobody's part changes. -/
theorem inv_call {G : ThreadId → Gh} {m : Mem} {rec : ThreadRec} (hi : Inv G m)
    (hr : m.threads[1]? = some rec) : Inv G (m.claimed 1 rec) := by
  have he : ownOf G (m.claimed 1 rec) = ownOf G m := by
    funext u; unfold ownOf; rw [joinedB_claimed hr]
  obtain ⟨rO, ho⟩ := hi.own
  refine ⟨⟨rO, by rw [he]; exact ho.setThread 1 _⟩, fun r h => ?_, fun r h => ?_, hi.main, hi.kids,
    fun r h => by rw [tlsOf_claimed hr]; exact hi.fresh r h⟩
  · exact ⟨(hi.pre r h).1, claimed_size.trans (hi.pre r h).2⟩
  · obtain ⟨hs, hj, hk, hn⟩ := hi.post r h
    exact ⟨claimed_size.trans hs, by rw [joinedB_claimed hr]; exact hj, hk, hn⟩

/-- **`main`'s join of the child** (a stop): it gets the child's slot, which holds the pointer to the
dead instance. -/
theorem wp_join {σ : Type} {s : σ} {G : ThreadId → Gh} {m : Mem} {n : Nat} {rP : Res}
    (hi : Inv (upd G 0 (.main true rP)) m) (hcur : m.current = 0)
    (hr : m.threads[1]? = some { spawner := 0, joined := false })
    {Q : Unit × σ → (ThreadId → Gh) → Mem → Nat → Prop}
    (h : ∀ k G₁ m' (c : BlockId) (own : ThreadId → Res) (rO r : Res), n = k + 1 →
      FOwned (upd own 0 r) rO m' → m'.current = 0 → 0 < m'.threads.size →
      (KidA (some c) ⋆ (· = rP)) r → Q ((), s) G₁ m' k) :
    proto.WP 0 ((joinC 1 : CM Tgt σ Unit).run s) Q G m n := by
  refine WP.joinC hr (handleOpen_own hr hcur.symm rfl) (by rw [hcur]; decide) fun k hk =>
    ⟨_, inv_call hi hr, fun G₁ m₁ hg hi₁ => ⟨nofun, fun ⟨c, rK, hK⟩ m' hj => ?_⟩⟩
  obtain ⟨c, rO, r, ho, hc, hsz, hq⟩ := inv_join hi₁ hg hK hj
  exact h k G₁ m' c _ rO r hk ho hc hsz hq

/-! ## Actual initialization: globals are the protocol frame, never recreated or discarded. -/

def startGlobals : List (Array Byte × Nat × BlockKind) :=
  [(Enc.encode (7 : BitVec 32), 4, .global)]

theorem start_fit : Mem.GlobalsFit startGlobals := by
  simp [Mem.GlobalsFit, startGlobals, LawfulEnc.size_encode_u32]

theorem start_owned :
    FOwned plainOwn (initRes .fresh startGlobals) { mem0 .fresh with current := 0 } := by
  have hs := Mem.init_fseq .fresh startGlobals start_fit
  have hh := (initRes_holds .fresh startGlobals (by simp [startGlobals])).1.swap
  have hh' : Holds (Mem.ofGlobals .fresh startGlobals)
      ⟨FHeap.empty, Know.none, Ghost.plain⟩ (initRes .fresh startGlobals) := by
    simpa only [Ghost.unit_add] using
      hh.addPlain (Mem.noStack_of_stacks rfl) (fun L => by simp [initRes_ac, ACell.unit])
  have ho := FOwned.one hh' rfl rfl rfl hs.2.1 hs.2.2 (Mem.MsgCov.of_atomics rfl)
    (by intro v; rfl) (by intro v; simp [initRes_ac, ACell.unit])
  simpa [mem0, startGlobals, Mem.mainTls, plainOwn] using
    (ho.setTls 0 #[(0, 0)] rfl).current 0

theorem start_facts :
    FOwned plainOwn (initRes .fresh startGlobals) { mem0 .fresh with current := 0 } ∧
      plain (plainOwn 0) ∧ (mem0 .fresh).blocks.size = 1 ∧
      (mem0 .fresh).threads.size = 1 := by
  exact ⟨start_owned, by rw [plainOwn_zero]; exact plain_intro, rfl, rfl⟩

/-! ## Program walks -/

theorem slot_undef : writeBytes (Array.replicate 8 .undef) 0 (Array.replicate (Enc.size Ptr) .undef) =
    Array.replicate 8 .undef := writeBytes_all (by simp; rfl)

theorem inv_alloc {m : Mem} {r rO : Res} {A : Nat} {R : FAssn}
    (ho : FOwned (upd plainOwn 0 r) rO m)
    (hp : ((up (bytesAt pBlk A 8 .stack
        (writeBytes (Array.replicate 8 .undef) 0 (Array.replicate (Enc.size Ptr) .undef))) ⋆
        bext 1 8 .stack) ⋆ R) r)
    (ha : A % 8 = 0) (hth : m.threads = (mem0 .fresh).threads) :
    ∃ rP rK, FHeap.Disjoint rP.heap rK.heap ∧ R rP ∧ KidA none rK ∧
      Inv (upd (fun _ => .none) 0 (.main false (rsum rP rK))) m := by
  have he : upd plainOwn 0 r = upd (fun _ => rnil) 0 r := by
    unfold plainOwn
    rw [upd_upd]
  rw [he] at ho
  rw [slot_undef] at hp
  apply inv_start ho _ (by rw [hth]; rfl)
  obtain ⟨rK, rP, hd, he, hk, hp⟩ := hp
  exact sep_comm ⟨rK, rP, hd, he, ⟨A, sep_lift.mpr ⟨ha, hk⟩⟩, hp⟩

theorem inv_spawn_slot {G : ThreadId → Gh} {m m' : Mem} {child : ThreadId}
    {rP rK : Res} {A : Nat} (hi : Inv G m) (hg : G 0 = .main false (rsum rP rK))
    (hd : FHeap.Disjoint rP.heap rK.heap)
    (hk : (up (bytesAt pBlk A 8 .stack (Array.replicate 8 .undef)) ⋆ bext 1 8 .stack) rK)
    (ha : A % 8 = 0)
    (hf : (Thread.fork.run { m with current := 0 }).run = some (.ok (child, m'))) :
    child = 1 ∧ m'.current = 0 ∧ m'.threads[1]? = some { spawner := 0, joined := false } ∧
      Inv (upd (upd G 1 (.kid none rK)) 0 (.main true rP)) m' :=
  inv_spawn hi hg hd ⟨A, sep_lift.mpr ⟨ha, hk⟩⟩ hf

theorem registered {m m₁ : Mem} {t : ThreadId} {ids : Array (BlockId × BlockId)}
    {key b : BlockId} {xs : List (BlockId × BlockId)}
    (hth : m₁.threads = m.threads) (hc : m₁.current = t) (ht : t < m.threads.size)
    (hids : ids.toList = (key, b) :: xs) :
    t < (m₁.setTls t ids).threads.size ∧
      (m₁.setTls t ids).tlsInstance (m₁.setTls t ids).current key = some b ∧
      ((m₁.setTls t ids).tlsOf t).toList = (key, b) :: xs := by
  have hs := Mem.tlsOf_setTls m₁ t t ids (by rwa [hth])
  simp only [↓reduceIte] at hs
  refine ⟨by rwa [Mem.setTls_threads_size, hth], ?_⟩
  change (m₁.setTls t ids).tlsInstance m₁.current key = some b ∧ _
  simp [hc, Mem.tlsInstance_toList, hs, hids]

theorem tls_preserved {m m' : Mem} {t : ThreadId} {key b : BlockId}
    (hth : m'.threads = m.threads) (ht : t < m.threads.size)
    (hids : (m.tlsOf t).toList = [(key, b)]) :
    t < m'.threads.size ∧ (m'.tlsOf t).toList.map (·.2) = [b] := by
  rw [Mem.tlsOf_of_threads hth, hids, hth]
  exact ⟨ht, rfl⟩

theorem dying {r : Res} {b : BlockId} {A : Nat} {R : FAssn} {bs : Array Byte} {ids : List BlockId}
    (hids : ids = [b]) (hp : (R ⋆ gblk b A bs) r) (hbs : 0 < bs.size) :
    (tlsDying ids ⋆ R) r := by
  subst ids
  obtain ⟨r₁, r₂, hd, e, h1, h2⟩ := hp
  exact sep_comm ⟨r₁, r₂, hd, e, h1, sep_emp.mpr ⟨A, bs, sep_lift.mpr ⟨hbs, h2⟩⟩⟩

theorem kid_post {G : ThreadId → Gh} {m mA mS m' : Mem} {r r' rO : Res}
    {c : BlockId} {A d : Nat} {ids : Array (BlockId × BlockId)}
    (hi : Inv G m) (hg : G 1 = .kid none r)
    (ho : FOwned (upd (ownOf G m) 1 r') rO m')
    (hq : (tlsDead ((mS.tlsOf 1).toList.map (·.2)) ⋆
      up (bytesAt pBlk A 8 .stack (writeBytes (Array.replicate 8 .undef) 0
        (Enc.encode (⟨some c, 0⟩ : Ptr)))) ⋆ bext 1 8 .stack) r')
    (ha : A % 8 = 0) (hids : (mS.tlsOf 1).toList.map (·.2) = [c])
    (hth : m'.threads = (mA.setTls 1 ids).threads) (hA : mA.threads = m.threads) :
    proto.QKid 1 () G m' d := by
  rw [hids] at hq
  simp only [tlsDead, List.foldr_cons, List.foldr_nil, Auto.sep_emp_eq'] at hq
  obtain ⟨rD, rS, hd, he, hD, hS⟩ := hq
  have hk : KidA (some c) r' :=
    sep_comm ⟨rD, rS, hd, he, hD, ⟨A, sep_lift.mpr ⟨ha, hS⟩⟩⟩
  exact ⟨.kid (some c) r', inv_kid_done hi hg ho hk hA hth, ⟨c, r', rfl⟩⟩

theorem dispatch_spec (tgt : Tgt) (g : Gh) (hg : proto.init tgt g) (u : ThreadId)
    (G : ThreadId → Gh) (m : Mem) (d : Nat) (hu : 0 < u) (hgu : G u = g) (hi : Inv G m) :
    proto.WP u (dispatch tgt) (proto.QKid u) G { m with current := u } d := by
  cases tgt with
  | bumpTwice _ => exact hg.elim
  | leak out =>
      obtain ⟨rfl, r, rfl⟩ := hg
      obtain ⟨rfl, htl, hj⟩ := kid_live hi hu hgu
      obtain ⟨rO, ho⟩ := hi.own
      have h0 : ({ m with current := 1 } : Mem).tlsOf 1 = #[] := hi.fresh r hgu
      have ho' := ho.current 1
      have hp : KidA none (ownOf G m 1) := by
        have hK := hi.kids none r hgu
        simpa [ownOf, hj, hgu, Gh.res] using hK
      have hinit : ∀ x ∈ tlsInit, 0 < x.2.2 ∧ 0 < x.2.1.size := by
        simp [tlsInit, LawfulEnc.size_encode_u32]
      have hbs : 0 < (Enc.encode (7 : BitVec 32)).size := by simp [LawfulEnc.size_encode_u32]
      fsym [Functor.discard, @map_const, Function.comp_apply, leak_eq, tlsInit,
        WP.liftMem_tlsEnter_fowned (P := proto) hinit,
        registered (m := m) (t := 1), tlsOwn_one_eq, joinedB_setTls,
        tls_preserved (t := 1), dying, slot, KidA, tlsInst]
      apply kid_post hi hgu <;> assumption

theorem mem0_threads : (mem0 .fresh).threads.size = 1 := by decide

theorem start_size :
    (Mem.ofGlobals .fresh [(Enc.encode (7 : BitVec 32), 4, .global)]).blocks.size = 1 := rfl

theorem frame_dead {X Y R : FAssn} {r : Res} {b : BlockId}
    (h : (X ⋆ Y ⋆ dead b ⋆ R) r) : (dead b ⋆ X ⋆ Y ⋆ R) r := by
  rw [sep_left_comm_eq Y, sep_left_comm_eq X] at h
  exact h

theorem still_live {m m' : Mem} {t : ThreadId} (h : m'.threads = m.threads)
    (ht : t < m.threads.size) : t < m'.threads.size := by rwa [h]

set_option maxHeartbeats 1000000 in
theorem main_spec (d : Nat) : proto.WP 0 leaked QM (fun _ => .none) { (mem0 .fresh) with current := 0 } d := by
  letI : Inhabited Res := ⟨rnil⟩
  have := start_facts
  unfold leaked
  fsym [inv_alloc, inv_spawn_slot, wp_join, slot, KidA, pBlk, proto, QM, start_size,
    frame_dead, still_live (t := 0),
    FTotalTriple.storeBytesBlock, FTotalTriple.loadBlock_stored]

/-- **A pointer to a thread-local used after its thread ended never gives a result**, under
every schedule and every fuel: each run throws or runs out of fuel. -/
theorem leaked_never_ok (env : Env) (henv : env.spawn = .available) {fuel : Nat} {o : Nat → Nat} {v : Except ErrName (BitVec 32)} {m : Mem} :
    (Sched.run env dispatch fuel o leaked (mem0 .fresh)).run ≠ some (.ok (v, m)) := fun h => by
  obtain ⟨_, _, hq⟩ := proto.run_sound env (Proto.of_available henv) dispatch (fun _ => .none) dispatch_spec
    (fun h => by cases h) mem0_threads main_spec h
  exact hq

end ThreadLocals.Leak
