import ThreadLocals.Gen
import ZigLean.Sep.Full.AutoAll
import ZigLean.Sep.Full.ThreadSpawn
import ZigLean.Sep.Full.ThreadFacts
import ZigLean.Sep.Full.ThreadTls

/-!
# A thread-local pointer used after its thread ended

The protocol carries complete full-state resources.
`fsym` walks the generated dispatcher and main; the other proofs construct the invariant at
its synchronization boundaries. The original public no-success statement is unchanged.

The non-strict protocol over `FOwned` permits a native stopping error.
-/

open Zig Zig.Conc Zig.Conc.Proto Zig.Full Zig.Full.FAssn

namespace ThreadLocals.Leak

/-- `p`, `main`'s stack slot: the first block after `mem0`'s one global. -/
def pBlk : Ptr := ⟨some 1, 0⟩

/-- Whole output-slot ownership, including its allocation extent and alignment. -/
def slot (bs : Array Byte) : FAssn :=
  FAssn.ex fun A => ⟪A % 8 = 0⟫ ⋆
    (up (bytesAt pBlk A 8 .stack bs) ⋆ bext 1 8 .stack)

/-- The child receives the entire initially undefined slot. On completion it owns the
encoded pointer in that slot and knowledge of the instance's death. -/
def KidA : Option BlockId → FAssn
  | none => slot (Array.replicate 8 .undef)
  | some c => slot (Enc.encode (⟨some c, 0⟩ : Ptr)) ⋆ dead c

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
  spawners : ∀ rec ∈ m.threads, rec.spawner = 0

def proto : Proto Tgt Gh where
  inv := Inv
  init tgt g := match tgt with
    | .leak out => out = pBlk ∧ ∃ r, g = .kid none r
    | .bumpTwice _ => False
  fin g := ∃ c r, g = .kid (some c) r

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
    (hsz : m.threads.size = 1) (hsp : ∀ rec ∈ m.threads, rec.spawner = 0) :
    ∃ rP rK, FHeap.Disjoint rP.heap rK.heap ∧ R rP ∧ KidA none rK ∧
      Inv (upd (fun _ => .none) 0 (.main false (rsum rP rK))) m := by
  obtain ⟨rP, rK, hd, rfl, hP, hK⟩ := hp
  refine ⟨rP, rK, hd, hP, hK, ⟨⟨rO, ?_⟩, ?_, ?_, ?_, ?_, hsp⟩⟩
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
    child = 1 ∧ m'.current = 0 ∧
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
  refine ⟨rfl, hcur, ⟨⟨rO, by rw [he]; exact ho'⟩, ?_, ?_, ?_, ?_, ?_⟩⟩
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
  · intro rec hr
    rw [hth] at hr
    rcases Array.mem_push.mp hr with hr | rfl
    · exact hi.spawners rec hr
    · rfl

/-- Registration changes a TLS field, preserving the invariant's spawner projection. -/
theorem spawners_setTls {m : Mem} {u : ThreadId} {ids : Array (BlockId × BlockId)}
    (hsp : ∀ rec ∈ m.threads, rec.spawner = 0) :
    ∀ rec ∈ (m.setTls u ids).threads, rec.spawner = 0 := by
  intro rec hr
  obtain ⟨old, hold, he⟩ := Mem.setTls_spawner hr
  rw [← he]
  exact hsp old hold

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
  have hsp : ∀ rec ∈ m'.threads, rec.spawner = 0 := by
    rw [hth]
    apply spawners_setTls
    intro rec hr
    rw [hA] at hr
    exact hi.spawners rec hr
  have he : ownOf (upd G 1 (.kid (some c) r')) m' = upd (ownOf G m) 1 r' := by
    funext u
    unfold ownOf
    rw [hjb]
    by_cases hu : u = 1
    · subst u; simp [hj, upd, Gh.res]
    · rw [upd_ne _ _ hu, upd_ne _ _ hu]
  refine ⟨⟨rO, by rw [he]; exact ho'⟩, ?_, ?_, ?_, ?_, hsp⟩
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
theorem inv_join {G : ThreadId → Gh} {m m' : Mem} {rP : Res}
    (hi : Inv G m) (hg : G 0 = .main true rP) (hfin : proto.fin (G 1))
    (hj : ((Thread.join 1).run { m with current := 0 }).run = some (.ok ((), m'))) :
    ∃ c rO r, FOwned (upd (upd (ownOf G m) 1 rnil) 0 r) rO m' ∧
      (KidA (some c) ⋆ (· = rP)) r ∧ m'.current = 0 ∧ 0 < m'.threads.size := by
  obtain ⟨hsz, hjb, _, _⟩ := hi.post rP hg
  obtain ⟨c, rK, hK⟩ := hfin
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
    fun l => .inr (by rw [e1]; exact hu rK hka l)
  rw [e0, e1] at ho'
  obtain ⟨rec, hr, _, hm⟩ := Proto.join_eq hj
  refine ⟨c, rO, rsum rP rK, ho', sep_comm ⟨rP, rK, hd, rfl, rfl, hka⟩, ?_, ?_⟩
  · rw [hm]
  · rw [hm]; simp [hsz]

/-! ## Actual initialization: globals are the protocol frame, never recreated or discarded. -/

def startGlobals : List (Array Byte × Nat × BlockKind) :=
  [(Enc.encode (7 : BitVec 32), 4, .global)]

theorem start_owned :
    FOwned plainOwn (initRes .fresh startGlobals) { mem0 .fresh with current := 0 } := by
  have hs := Mem.init_fseq .fresh startGlobals
    (by simp [Mem.GlobalsFit, startGlobals, LawfulEnc.size_encode_u32])
  have hh := (initRes_holds .fresh startGlobals (by simp [startGlobals])).1.swap
  have hh' : Holds (Mem.ofGlobals .fresh startGlobals)
      ⟨FHeap.empty, Know.none, Ghost.plain⟩ (initRes .fresh startGlobals) := by
    simpa only [Ghost.unit_add] using
      hh.addPlain (Mem.noStack_of_stacks rfl) (fun L => by simp [initRes_ac, ACell.unit])
  have ho := FOwned.one hh' rfl rfl rfl hs.2.1 hs.2.2 (Mem.MsgCov.of_atomics rfl)
    (by intro v; rfl) (by intro v; simp [Res.NoCur, initRes_ac, ACell.unit])
  simpa [mem0, startGlobals, Mem.mainTls, plainOwn] using
    (ho.setTls 0 #[(0, 0)]).current 0

theorem start_facts :
    FOwned plainOwn (initRes .fresh startGlobals) { mem0 .fresh with current := 0 } ∧
      plain (plainOwn 0) ∧ (mem0 .fresh).blocks.size = 1 ∧
      (mem0 .fresh).threads.size = 1 ∧
      (∀ rec ∈ (mem0 .fresh).threads, rec.spawner = 0) := by
  exact ⟨start_owned, by rw [plainOwn_zero]; exact plain_intro, rfl, rfl, by decide⟩

/-! ## Program walks -/

theorem dispatch_spec (tgt : Tgt) (g : Gh) (hg : proto.init tgt g) (u : ThreadId)
    (G : ThreadId → Gh) (m : Mem) (d : Nat) (hu : 0 < u) (hgu : G u = g) (hi : Inv G m) :
    proto.WP u (dispatch tgt) (proto.QKid u) G { m with current := u } d := by
  cases tgt with
  | bumpTwice _ => exact hg.elim
  | leak out =>
      obtain ⟨rfl, r, rfl⟩ := hg
      obtain ⟨rfl, htl, hj⟩ := kid_live hi hu hgu
      obtain ⟨rO, ho⟩ := hi.own
      have ho' := ho.current 1
      have hp : KidA none (ownOf G m 1) := by
        have hK := hi.kids none r hgu
        simpa [ownOf, hj, hgu, Gh.res] using hK
      have hja := joinedAll_of_main hi.spawners (by decide : 0 < (1 : Nat))
      have hinit : ∀ x ∈ tlsInit, 0 < x.2.2 ∧ 0 < x.2.1.size := by
        simp [tlsInit, LawfulEnc.size_encode_u32]
      fsym [Functor.discard, @map_const, Function.comp_apply, leak_eq, tlsInit,
        WP.liftMem_tlsEnter_fowned hinit,
        WP.liftMem_tlsExit_dead_fowned, tlsOwn_one_eq,
        Mem.tlsOf_setTls, Mem.tlsInstance_toList, joinedB_setTls,
        slot, KidA, tlsInst, tlsDying, tlsDead,
        inv_kid_done, proto, Proto.QKid, joinedAll_of_threads]

theorem mem0_threads : (mem0 .fresh).threads.size = 1 := by decide

set_option maxHeartbeats 1000000 in
theorem main_spec (d : Nat) : proto.WP 0 leaked QM (fun _ => .none) { (mem0 .fresh) with current := 0 } d := by
  have := start_facts
  unfold leaked
  fsym [inv_start, inv_spawn, inv_join, slot, KidA, pBlk, proto, QM,
    FTotalTriple.storeBytesBlock, FTotalTriple.loadBlock, decode_ptr, Thread.joinValid, Mem.isGated,
    @join_run, joinedAll_of_threads]

/-- **A pointer to a thread-local used after its thread ended never gives a result**, under
every schedule and every fuel: each run throws or runs out of fuel. -/
theorem leaked_never_ok (env : Env) (henv : env.spawn = .available) {fuel : Nat} {o : Nat → Nat} {v : Except ErrName (BitVec 32)} {m : Mem} :
    (Sched.run env dispatch fuel o leaked (mem0 .fresh)).run ≠ some (.ok (v, m)) := fun h => by
  obtain ⟨_, _, hq⟩ := proto.run_sound env (Proto.of_available henv) dispatch (fun _ => .none) dispatch_spec
    (fun h => by cases h) mem0_threads main_spec h
  exact hq

end ThreadLocals.Leak
