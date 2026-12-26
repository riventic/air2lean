import ZigLean.Sep.Iface.Dispatch
import ZigLean.Sep.Os.EnvHost
import ZigLean.Sep.Os.Mmap
import ZigLean.Sep.Fsym.AutoThread
import ZigLean.Sep.Thread.ThreadFacts

/-!
# Host requests in a thread (premises ENV-01, ENV-03, EXT-04)

A host request (`Env.Linux.write`, `read`, `close`) of a thread of a concurrent program. The
rules of `ZigLean/Sep/Os/EnvHost.lean` are sequential; here each request is shown local to the
thread that holds the host fragment `hostOwn H` and the request's buffer (`ThreadLocal`,
`ZigLean/Sep/Thread/ThreadStep.lean`), so `fsym` applies those same rules in every thread
(`FTTotalTriple.ofSeq`), with no copy of them. A thread gets `hostOwn H` as any other resource: by
the spawn (a task's capture), a lock or a join.

* **`External.claim`** (EXT-04): the generated call of a registry model in a concurrent program
  first claims the whole block of each declared footprint parameter. The thread that owns the
  whole block passes it, and the block stays (`FTotalTriple.claim`, `ThreadLocal.claim`). It is
  stated for every footprint parameter type and both kinds, not for the host models only.
* **`Env.Linux.write`, `read`, `close`** are local (`ThreadLocal.env_write`, `env_read`,
  `env_close`): a request changes the host and who is on the SC order, which no other thread's
  resource names, and accesses only the owned buffer. A read stores what the host sent, so its
  buffer bound is ENV-01's `readBound`.
* **`FOwned.addEnv`**, `FOwned.start0_env`: the start of a program hands an environment component
  to a thread, as `Holds.addEnv` does for a sequential program; `FOwned.env` reads it off a
  thread's part at the end.

`readv` and `writev` record their accesses themselves (the footprint `recorded`, EXT-04), so their
calls claim nothing: `ZigLean/Sep/Os/EnvIovec.lean`.
-/

namespace Zig

open FAssn Conc

/-! ## The claim of a footprint block -/

/-- Every thread may access a block whose extent is held (`Block.Open`): the block is live and has a
byte that a resource can own. -/
private theorem open_of_bext {b : BlockId} {S : Nat} {K : BlockKind} {P : FAssn}
    (he : Within (bext b S K) P) {m : Mem} {r rF : Res} (hh : Holds m r rF) (hp : P r) :
    ∃ blk, m.blocks[b]? = some blk ∧ blk.bytes.size = S ∧ blk.kind = K ∧ ∀ t, blk.Open t := by
  obtain ⟨R, hr⟩ := he r hp
  obtain ⟨blk, hb, hl, hS, hK, hlo⟩ := hh.bauth hr
  exact ⟨blk, hb, hS, hK, fun t => ⟨hl, .inr (by
    rw [hK, hS]; exact Nat.lt_of_le_of_lt (K.accessLo_le t) hlo)⟩⟩

/-- A claim's run on the block of its parameter. -/
private theorem claim_run {α : Type} [External.Region α] {x : α} {k : AccessKind} {b : BlockId}
    {blk : Block} {m : Mem} (hx : External.Region.block x = some b) (hb : m.blocks[b]? = some blk)
    (ho : ∀ t, blk.Open t) :
    (External.claim x k).run m = (recordAccessIn b blk 0 blk.bytes.size k).run m := by
  simp only [External.claim, StateT.run, hx, hb, if_pos (ho _)]

/-- **The claim of a block that the program owns whole** (its extent and all its bytes): it
records one access, and the block stays. A `const` global cannot be claimed for writing. -/
@[fsym] theorem FTotalTriple.claim {α : Type} [External.Region α] {x : α} {k : AccessKind} {q : Ptr}
    {A S : Nat} {K : BlockKind} {bs : Array Byte} {b : BlockId}
    (hb : q.block = some b) (hx : External.Region.block x = q.block)
    (hK : k.isWrite = true → K ≠ .constGlobal) :
    FTotalTriple (up (bytesAt q A S K bs) ⋆ bext b S K) (External.claim x k)
      (fun _ => up (bytesAt q A S K bs) ⋆ bext b S K) :=
  .of_run fun m r rF hh hp hs => by
    obtain ⟨blk, hblk, -, hkd, hop⟩ := open_of_bext (Within.refl _).sepR hh hp
    obtain ⟨m', hrun, hm'⟩ := External.claim_run x k hs.1.single (fun b' blk' h1 h2 => by
      cases (hx.trans hb).symm.trans h1
      cases hblk.symm.trans h2
      exact hop _) fun b' blk' h1 h2 h3 => by
      cases (hx.trans hb).symm.trans h1
      cases hblk.symm.trans h2
      exact Bool.eq_false_iff.mpr fun hw => hK hw (hkd.symm.trans h3)
    rcases hm' with rfl | ⟨_, _, rfl⟩
    · exact ⟨(), _, r, hrun, hh, hp, hs⟩
    · exact ⟨(), _, r, hrun, hh.readAt _ _ _ _ _, hp, hs.readAt _ _ _ _ _⟩

/-- The generated model call `claim … *> implementation` as the bind that the walk steps. -/
@[fsym_norm] theorem seqRight_memM {α β : Type} (x : MemM α) (y : MemM β) :
    (x *> y) = x >>= fun _ => y := rfl

/-- The generated call of a model with a `recorded` footprint is the model's own run. -/
@[fsym_norm] theorem recorded_eq {α : Type} (x : MemM α) : External.recorded x = x := rfl

namespace ThreadLocal

/-- **A claim is local to the thread that owns the block whole** (its bytes and its extent, two
parts of `P`, first: they fix the block and the bytes): no other thread's access of it is
unordered with the claim. -/
@[fsym_provider] theorem claim {α : Type} [External.Region α] {x : α} {k : AccessKind} {q : Ptr}
    {A S : Nat} {K : BlockKind} {bs : Array Byte} {b : BlockId} {P : FAssn}
    (hw : Within (up (bytesAt q A S K bs)) P) (he : Within (bext b S K) P)
    (hb : q.block = some b) (hx : External.Region.block x = q.block) (h0 : q.off = 0)
    (hS : bs.size = S) :
    ThreadLocal P (External.claim x k) := by
  refine intro fun m r rF hh hp hc ho => ?_
  obtain ⟨blk, hblk, hsz, -, hop⟩ := open_of_bext he hh hp
  have hblk₀ : m.noFp.blocks[b]? = some blk := hblk
  have hown : ∀ y, 0 ≤ y → y < 0 + blk.bytes.size → r.heap.erase (b, y) ≠ none := fun y _ h => by
    obtain ⟨R, hr⟩ := hw r hp
    exact (OwnsAt.bytesAt hb).sepL r hr y (by simp [h0]) (by simp [h0]; omega)
  have hnr := noRace_owned (k := k) hc ho hown
  refine ⟨?_, fun v m₀ e => ?_⟩
  · unfold RunFp
    rw [claim_run (m := m.noFp.withFp m.footprint) (hx.trans hb) hblk₀ hop,
      claim_run (hx.trans hb) hblk₀ hop]
    exact RunFp.recordAccessIn hnr.1 hnr.2
  · rw [claim_run (hx.trans hb) hblk₀ hop] at e
    have hnc : k.isWrite = true → ¬ m.noFp.IsConst b := by
      rintro hw ⟨blk', h1, h2⟩
      rw [hblk₀] at h1; cases h1
      have e' : ((recordAccessIn b blk 0 blk.bytes.size k).run m.noFp).run = some (.ok (v, m₀)) := e
      simp only [recordAccessIn, h2, hw, ↓reduceIte] at e'
      exact Proto.MemM.throw_ok e'
    obtain ⟨-, rfl⟩ := Proto.recordAccessIn_ok e
    refine ⟨Mem.readAt_cases (P := (FStepIn rF.owned m.noFp · _)) (.refl _ _)
      (.recordAt (m := m.noFp) hc.1 hh.erase_disj_owned hown
        (Array.getElem?_eq_some_iff.mp hblk).1 hnc), fun _ _ _ h => ?_⟩
    rwa [Mem.heap_readAt] at h

end ThreadLocal

/-! ## A host step, then a local step -/

/-- A host step changes the host and who is on the SC order: no thread's state, no block, no
recorded access. -/
theorem _root_.Zig.FStepIn.hostStep (m : Mem) (hF : Heap) {hR : Heap} (H : Env.Host) :
    FStepIn hF m (m.hostStep H) hR :=
  .of_same (fun _ h => h) (hsc := fun u hu => Mem.onSc_scOffIf rfl u hu)

namespace ThreadLocal

/-- **A pure function of a local step's result** is local. -/
theorem map {α β : Type} {P : FAssn} {c : MemM α} (hl : ThreadLocal P c) (g : α → β) :
    ThreadLocal P (c >>= fun x => Pure.pure (g x)) := by
  have e : ∀ m, ((c >>= fun x => Pure.pure (g x) : MemM β).run m).run =
      (c.run m).run.map (Except.map fun p => (g p.1, p.2)) := fun m => by
    rw [StateT.run_bind, ExceptT.run_bind]
    cases (c.run m).run with
    | none => rfl
    | some x => cases x <;> rfl
  intro m r rF hh hp hc ho
  obtain ⟨hrun, hst⟩ := hl m r rF hh hp hc ho
  refine ⟨?_, fun v m' h => ?_⟩
  · have := congrArg (Option.map (Except.map (ε := Error) fun p : α × Mem => (g p.1, p.2))) hrun
    rw [e, e]
    have hg : (Except.map fun p : β × Mem => (p.1, p.2.noFp)) ∘
        (Except.map (ε := Error) fun p : α × Mem => (g p.1, p.2)) =
        (Except.map fun p => (g p.1, p.2)) ∘ (Except.map fun p => (p.1, p.2.noFp)) := by
      funext x; cases x <;> rfl
    simp only [Option.map_map] at this ⊢
    rw [hg]; exact this
  · have h' : ((c >>= fun x => Pure.pure (g x) : MemM β).run m).run = some (.ok (v, m')) := h
    rw [e] at h'
    cases hr : (c.run m).run with
    | none => rw [hr] at h'; cases h'
    | some x =>
      rw [hr] at h'
      cases x with
      | error _ => cases h'
      | ok y => cases h'; exact hst y.1 y.2 hr

open Env Env.Linux

variable {H : Host} {fd : BitVec 32} {h : Handle} {R : FAssn} {α : Type}

/-- **A host step, then a step local to the thread that holds the host after it**, is local to the
thread that holds the host before it: how every request is built. -/
theorem of_hostStep {H' : Host} {f c : MemM α}
    (hf : ∀ m : Mem, m.host = H → f.run m = c.run (m.hostStep H'))
    (hl : ThreadLocal (hostOwn H' ⋆ R) c) : ThreadLocal (hostOwn H ⋆ R) f := by
  intro m r rF hh hp hc ho
  have hH : m.host = H := hh.env hp
  obtain ⟨r₂, hR, rfl⟩ := envOwn_sep_elim hp
  obtain ⟨hrun, hstep⟩ := hl (m.hostStep H') _ rF ((hh.putEnv (k := .host) H').leaveSc true)
    (envOwn_sep_intro hR) hc ho
  refine ⟨?_, fun v m' e => ?_⟩
  · rw [hf m hH, hf m.noFp hH]; exact hrun
  · rw [hf m hH] at e
    obtain ⟨hst, hrev⟩ := hstep v m' e
    exact ⟨(FStepIn.hostStep m _ H').trans hst, hrev⟩

/-- The run of a sequence, by the first step's outcome (as the requests' models are written). -/
private theorem run_bind_match {β : Type} (c : MemM α) (f : α → MemM β) (m : Mem) :
    (c >>= f).run m = match (c.run m).run with
      | some (.ok (v, m₁)) => (f v).run m₁
      | some (.error e) => MonadExcept.throw e
      | none => ExceptT.mk none := by
  rw [StateT.run_bind]
  refine ExceptT.ext ?_
  rw [ExceptT.run_bind]
  cases (c.run m).run with
  | none => rfl
  | some x => cases x <;> rfl

/-- A run that agrees with `c`'s wherever the host is `H`. -/
theorem of_run {P : FAssn} (hw : Within (hostOwn H) P) {f c : MemM α}
    (hf : ∀ m : Mem, m.host = H → f.run m = c.run m) (hl : ThreadLocal P c) : ThreadLocal P f := by
  intro m r rF hh hp hc ho
  have hH : m.host = H := hh.env (hw r hp).choose_spec
  rw [hf m hH, hf m.noFp hH]
  exact hl m r rF hh hp hc ho

/-- **The rest of a precondition with the host fragment**: it owns and reads the same bytes. -/
theorem host_rest {P : FAssn} (hw : Within (hostOwn H) P) :
    ∃ R : FAssn, (∀ r, P r → (hostOwn H ⋆ R) r) ∧ (∀ q n, OwnsPtr P q n → OwnsPtr R q n) ∧
      ∀ q n, ReadsPtr P q n → ReadsPtr R q n := by
  refine ⟨fun r => P ⟨r.heap, r.know, (Ghost.envAt .host (.own H)).add r.gh⟩, fun r hp => ?_,
    fun q n ho b hb r hp => ho b hb ⟨r.heap, r.know, (Ghost.envAt .host (.own H)).add r.gh⟩ hp,
    fun q n ho b hb r hp x h1 h2 => ?_⟩
  · obtain ⟨F, hr⟩ := hw r hp
    obtain ⟨r₂, -, rfl⟩ := envOwn_sep_elim hr
    exact envOwn_sep_intro hp
  · have := ho b hb _ hp x h1 h2
    rw [Res.owned_ne] at this ⊢
    simpa [Ghost.envAt] using this

/-- **`close` is local** to the thread that holds the host. -/
@[fsym_provider] theorem env_close {P : FAssn} (hw : Within (hostOwn H) P)
    (hfd : handle? fd = some h) (ho : H.ops.isOpen H.env h = true) :
    ThreadLocal P (Env.Linux.close fd) := by
  obtain ⟨R, hPR, -⟩ := host_rest hw
  exact (of_hostStep (R := R) (H' := H.afterClose h) (c := Pure.pure 0)
    (fun m hH => by subst hH; exact close_ok ⟨hfd, ho⟩) (ThreadLocal.pure _)).pre hPR

/-- **`read` is local** to the thread that holds the host and the first `c` bytes at `q`: the host
step, then an owned store of what the host sent, at most `c` bytes by ENV-01's `readBound`. -/
@[fsym_provider] theorem env_read {P : FAssn} {errs : List IoError} {q : Ptr} {c : BitVec 64}
    (hw : Within (hostOwn H) P) (hC : Contract H.ops errs) (hfd : handle? fd = some h)
    (ho : H.ops.isOpen H.env h = true) (hown : OwnsPtr P q c.toNat) :
    ThreadLocal P (Env.Linux.read (fd, q, c)) := by
  obtain ⟨R, hPR, hO, -⟩ := host_rest hw
  replace hown := hO _ _ hown
  refine ThreadLocal.pre ?_ hPR
  have hopen : ∀ m : Mem, m.host = H → (openHandle fd m).run = some (.ok h) :=
    fun m hH => OpenAt.run ⟨hfd, by rw [hH]; exact ho⟩
  by_cases hn : c.toNat = 0
  · exact of_hostStep (H' := H) (c := Pure.pure 0) (fun m hH => by
      subst hH; simp only [StateT.run, Env.Linux.read, hopen m rfl, hn, ↓reduceIte]; rfl)
      (ThreadLocal.pure _)
  cases hR : (H.afterRead h c.toNat).1 with
  | error e =>
    exact of_hostStep (H' := (H.afterRead h c.toNat).2) (c := Pure.pure (errReturn e))
      (fun m hH => by
        subst hH; simp only [StateT.run, Env.Linux.read, hopen m rfl, hn, ↓reduceIte, hR]; rfl)
      (ThreadLocal.pure _)
  | ok bytes =>
    by_cases he : bytes.isEmpty = true
    · exact of_hostStep (H' := (H.afterRead h c.toNat).2) (c := Pure.pure 0)
        (fun m hH => by
          subst hH
          simp only [StateT.run, Env.Linux.read, hopen m rfl, hn, ↓reduceIte, hR, he]; rfl)
        (ThreadLocal.pure _)
    have hle : (received bytes).size ≤ c.toNat := by
      have := readGot_le hC ho c.toNat
      rwa [hR, readGot, ← received_size] at this
    refine of_hostStep (H' := (H.afterRead h c.toNat).2)
      (c := Zig.storeBytes q 1 (received bytes) >>= fun _ =>
        Pure.pure (BitVec.ofNat 64 bytes.length)) (fun m hH => ?_)
      (map (ThreadLocal.storeBytes fun b hb => OwnsAt.sepR fun r hr x h1 h2 =>
        hown b hb r hr x h1 (by omega)) _)
    subst hH
    rw [run_bind_match]
    simp only [StateT.run, Env.Linux.read, hopen m rfl, hn, ↓reduceIte, hR, he, Bool.false_eq_true]
    split <;> rename_i hst <;> rw [hst] <;> rfl

/-- **`write` is local** to the thread that holds the host and may read the `c` bytes at `p`: an
owned read of the bytes, then the host step. -/
@[fsym_provider] theorem env_write {P : FAssn} {p : Ptr} {c : BitVec 64}
    (hw : Within (hostOwn H) P) (hfd : handle? fd = some h) (ho : H.ops.isOpen H.env h = true)
    (hown : ReadsPtr P p c.toNat) :
    ThreadLocal P (Env.Linux.write (fd, p, c)) := by
  obtain ⟨R, hPR, -, hO⟩ := host_rest hw
  replace hown := hO _ _ hown
  refine ThreadLocal.pre ?_ hPR
  have hopen : ∀ m : Mem, m.host = H → (openHandle fd m).run = some (.ok h) :=
    fun m hH => OpenAt.run ⟨hfd, by rw [hH]; exact ho⟩
  by_cases hn : c.toNat = 0
  · exact of_hostStep (H' := H) (c := Pure.pure 0) (fun m hH => by
      subst hH; simp only [StateT.run, Env.Linux.write, hopen m rfl, hn, ↓reduceIte]; rfl)
      (ThreadLocal.pure _)
  let send (bytes : Array Byte) : MemM (BitVec 64) := match byteValues? bytes.toList with
    | some buf => fun m =>
      Pure.pure ((m.host.afterWrite h buf).1, m.hostStep (m.host.afterWrite h buf).2)
    | none => MonadExcept.throw .unspecified
  refine of_run (c := Zig.loadBytes p c.toNat 1 >>= send) (fun _ hr => ⟨_, hr⟩) (fun m hH => ?_)
    (bind (Q := fun _ => hostOwn H ⋆ R) (loadBytesOwned fun b hb r hp x h1 h2 => ?_)
      (fun m r rF hh hp hs v m₁ e => ?_) fun bytes => ?_)
  · subst hH
    rw [run_bind_match]
    simp only [StateT.run, Env.Linux.write, hopen m rfl, hn, ↓reduceIte]
    split <;> rename_i hst <;> rw [hst]
    · rename_i bytes _
      simp only [send]
      cases byteValues? bytes.toList <;> rfl
  · obtain ⟨r₁, r₂, -, rfl, -, hR⟩ := hp
    exact (Res.owned_sep rfl rfl).mpr (.inr (hown b hb r₂ hR x h1 h2))
  · obtain ⟨b, blk, o, -, -, -, rfl⟩ := Proto.loadBytes_ok e
    exact ⟨r, hh.readAt _ _ _ _ _, hp, hs.readAt _ _ _ _ _⟩
  · simp only [send]
    cases byteValues? bytes.toList with
    | none => exact ThreadLocal.throw _
    | some buf =>
      exact of_hostStep (H' := (H.afterWrite h buf).2) (c := Pure.pure (H.afterWrite h buf).1)
        (fun m hH => by subst hH; rfl) (ThreadLocal.pure _)

end ThreadLocal

/-! ## The start of a program with an environment component -/

/-- An environment fragment owns no byte. -/
theorem envOwn_owned {k : EnvKey} {v : k.Val} {r : Res} (h : envOwn k v r) : r.owned = Heap.empty :=
  Res.owned_eq_empty h.1 (by rw [h.2.2]; rfl)

/-- A `sepN` of resources without a fragment of an environment component holds none. -/
theorem sepN_noEnv {x : EnvFrag} {f : Nat → FAssn} (hf : ∀ j r, f j r → r.gh.env x = 0) :
    ∀ {n : Nat} {r : Res}, sepN n f r → r.gh.env x = 0
  | 0, _, h => by rw [h.2.2]; rfl
  | n + 1, _, ⟨r₁, r₂, _, rfl, h1, h2⟩ => by
    rw [Ghost.add_env, hf n r₁ h1, sepN_noEnv hf h2]

namespace FOwned

variable {own : ThreadId → Res} {rO : Res} {m : Mem} {t : ThreadId} {k : EnvKey}

/-- **The adequacy step of an environment component for a thread** (`Holds.addEnv`): when no part
and not the rest holds a fragment of `k`, the memory with `k` set to `v` keeps the parts, and
thread `t` holds `envOwn k v` too. -/
theorem addEnv (ho : FOwned own rO m) (ht : t < m.threads.size) (v : k.Val)
    (h0 : ∀ u p, (own u).gh.env ⟨k, p⟩ = 0) (hO : ∀ p, rO.gh.env ⟨k, p⟩ = 0)
    (hk : k.Exclusive := by trivial) :
    FOwned (upd own t ⟨(own t).heap, (own t).know, (Ghost.envAt k (.own v)).add (own t).gh⟩) rO
      (m.putEnv k v) := by
  have hth : (m.putEnv k v).threads = m.threads := by cases k <;> first | rfl | exact hk.elim
  refine ⟨?_, fun u hu => ?_, fun u hu => ?_, ?_, ?_, fun u w => ?_, ho.noCur.2⟩
  · obtain ⟨rT, hs, hh⟩ := ho.holds
    obtain ⟨rR, hR, hd, rfl⟩ := parts_pick ht hs
    rw [hth]
    refine ⟨_, parts_put (r := ⟨(own t).heap, (own t).know, (Ghost.envAt k (.own v)).add (own t).gh⟩)
      ht hR hd, ?_⟩
    have h := (hh.addEnv k (fun w => by
      rw [Ghost.add_env, sepN_noEnv (fun j r h => by rw [h]; exact h0 j w) hs, hO w]) hk).putEnv v
    rwa [← Ghost.add_assoc] at h
  · have hown : m.OwnsRes u (upd own t
        ⟨(own t).heap, (own t).know, (Ghost.envAt k (.own v)).add (own t).gh⟩ u) := by
      by_cases e : u = t
      · subst e; rw [upd_self, Ghost.add_comm]
        exact (Mem.OwnsRes.addGh_iff).mpr (ho.owns u (hth ▸ hu))
      · rw [upd_ne _ _ e]; exact ho.owns u (hth ▸ hu)
    cases k <;> exact hown
  · rw [hth] at hu
    rw [upd_ne _ _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le ht hu))]; exact ho.outside u hu
  · cases k <;> first | exact ho.csize | exact hk.elim
  · cases k <;> first | exact ho.conc | exact hk.elim
  · by_cases e : u = t
    · subst e; rw [upd_self]; simpa [Ghost.envAt] using ho.noCur.1 u w
    · rw [upd_ne _ _ e]; exact ho.noCur.1 u w

/-- A thread's part with `envOwn k v` fixes the component. -/
theorem env (ho : FOwned own rO m) (ht : t < m.threads.size) {v : k.Val} {R : FAssn}
    (h : (envOwn k v ⋆ R) (own t)) : m.env k = v := by
  obtain ⟨_, -, -, hh⟩ := ho.part ht
  exact hh.env h

/-- **`main` alone takes an environment component** at the start: with the part `r` that holds no fragment
of `k`, it has `envOwn k v` too. -/
theorem addEnv_main {r : Res} {P : FAssn} (ho : FOwned (upd (fun _ => rnil) 0 r) rnil m)
    (hth : 0 < m.threads.size) (hp : P r) (h0 : ∀ p, r.gh.env ⟨k, p⟩ = 0) (v : k.Val)
    (hk : k.Exclusive := by trivial) :
    ∃ r', FOwned (upd (fun _ => rnil) 0 r') rnil (m.putEnv k v) ∧ (envOwn k v ⋆ P) r' := by
  have h := ho.addEnv (k := k) hth v (fun u p => by
    by_cases e : u = 0
    · subst e; rw [upd_self]; exact h0 p
    · rw [upd_ne _ _ e]; rfl) (fun _ => rfl) hk
  rw [Proto.upd_upd, upd_self] at h
  exact ⟨_, h, envOwn_sep_intro hp⟩

/-- **The start of `main` of a program with no globals in an environment** (`start0_facts`): the
component `k` starts as `v`, and `main` holds it with the plain mode. -/
theorem start0_env {σ : Placement} (v : k.Val) (hm : m = (Mem.ofGlobals σ []).putEnv k v)
    (hk : k.Exclusive := by trivial) :
    ∃ r, FOwned (upd (fun _ => rnil) 0 r) rnil { m with current := 0 } ∧ (envOwn k v ⋆ plain) r ∧
      m.threads = #[{ spawner := 0, joined := true }] := by
  subst hm
  obtain ⟨r, ho, hp⟩ := addEnv_main (k := k) (start0_plain σ) Nat.one_pos plain_intro (fun _ => rfl) v hk
  exact ⟨r, by cases k <;> first | exact ho | exact hk.elim, hp, by cases k <;> first | rfl | exact hk.elim⟩

end FOwned

end Zig
