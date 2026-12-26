import ZigLean.Sep.Thread.ThreadOwned
import ZigLean.Sep.Mem.Local
import ZigLean.Sep.Core.Init
import ZigLean.Conc.Base.Tls
import ZigLean.Sep.Fsym.AutoThread
import ZigLean.Sep.Fsym.Auto
import ZigLean.Sep.Fsym.AutoWP
import ZigLean.Conc.Tls

/-!
# Thread-local storage in the full-state thread logic

Rules for a thread with `threadlocal` globals (`ZigLean/Mem/Tls.lean`, `ConcM.tlsThread`) over the
threads' parts (`FOwned`, `ZigLean/Sep/Thread/ThreadOwned.lean`); `docs/sep-threads.md` §TLS.

- **An instance is a block of its thread**: a `.global` block with its bytes and its full extent
  (`gblk`). `tlsOwn inits ids` is the thread's instances after its start: one new block per
  `threadlocal` global of `inits`, in order, keyed as in `inits`, holding the initial bytes at an
  aligned address. `tlsDying bids` is the instances at the thread's end, with any bytes.
- **Thread start** (`tlsEnter`): the allocations are a thread triple (`FTTriple.tlsAllocs`); the
  registration changes only the thread's record (`FOwned.setTls`). Together:
  `WP.liftMem_tlsEnter_fowned`.
- **Thread end** (`tlsExit`): it frees the instances that the thread's record lists
  (`WP.liftMem_tlsExit_fowned`, from `FTTriple.freeBlocks`).
- **`tlsPtr` in a contract**: `cur t ⋆ tlsRec t ids` names the running thread and its instances, so the
  pointer has a triple (`FTotalTriple.tlsPtr`), local to the thread (`ThreadLocal.tlsPtr`). `tlsRec` is
  knowledge (`docs/sep-full-state.md` §Environment fragments): a thread gets it at its start
  (`WP.liftMem_tlsEnter_known`) or at any later step (`FOwned.knowTls`), and `main` of a sequential run at
  the program's start (`FTriple.run_init_tls`, `ZigLean/Sep/Core/Init.lean`).
- **`tlsPtr` in a protocol**: from the fragment in the thread's part (`WP.liftMem_tlsPtr_fowned`), or, where
  the records are facts of the invariant, against the current memory (`WP.liftMem_tlsPtr_bind`, from
  `WP.liftMem_congr`: a `MemM` step is read only at the memory it runs in). `WP.liftM_tlsPtr` handles
  the lifted call in a concurrent body.
- **`main`'s instances** are blocks of the start memory: `FOwned.one` gives `main` any resource
  that the start memory holds (`initRes_holds`, `ZigLean/Sep/Core/Init.lean`).
-/

namespace Zig
section

open FAssn Conc Proto

/-- Expose the general TLS lifetime wrapper to the protocol WP normal form. -/
@[fsym_norm] theorem tlsThread_eq {Tgt : Type}
    (inits : List (BlockId × Array Byte × Nat)) (body : ConcM Tgt Unit) :
    ConcM.tlsThread inits body = (do
      ConcM.liftMem (tlsEnter inits)
      body
      ConcM.liftMem tlsExit) := rfl

/-! ## Instances -/

/-- A `.global` block `b` at address `A` with the bytes `bs` and its full extent. -/
abbrev gblk (b : BlockId) (A : Nat) (bs : Array Byte) : FAssn :=
  up (bytesAt ⟨some b, 0⟩ A bs.size .global bs) ⋆ bext b bs.size .global

/-- A new instance of a `threadlocal` global with the initial bytes `bs` and the alignment `a`,
at a nonzero address. -/
abbrev tlsInst (b : BlockId) (bs : Array Byte) (a : Nat) : FAssn :=
  FAssn.ex fun A => ⟪0 < A ∧ A % a = 0⟫ ⋆ gblk b A bs

/-- The instances `ids` (key, block) of the `threadlocal` globals `inits` (key, initial bytes,
alignment) after a thread start. -/
def tlsOwn : List (BlockId × Array Byte × Nat) → List (BlockId × BlockId) → FAssn
  | [], [] => emp
  | (k, bs, a) :: rest, (k', b) :: ids => ⟪k' = k⟫ ⋆ (tlsInst b bs a ⋆ tlsOwn rest ids)
  | _, _ => fun _ => False

/-- The instance blocks `bids` at a thread's end: whole `.global` blocks, with any bytes. -/
def tlsDying : List BlockId → FAssn
  | [] => emp
  | b :: bids =>
    (FAssn.ex fun A => FAssn.ex fun bs : Array Byte => ⟪0 < bs.size⟫ ⋆ gblk b A bs) ⋆ tlsDying bids

/-- Persistent knowledge of every instance ended by a thread exit. -/
def tlsDead (bids : List BlockId) : FAssn := bids.foldr (fun b R => dead b ⋆ R) emp

/-- The instances of one `threadlocal` global. -/
theorem tlsOwn_one {k : BlockId} {bs : Array Byte} {a : Nat} {l : List (BlockId × BlockId)}
    {r : Res} (h : tlsOwn [(k, bs, a)] l r) : ∃ b, l = [(k, b)] ∧ tlsInst b bs a r := by
  match l, h with
  | [(k', b)], h =>
    have h' : (⟪k' = k⟫ ⋆ (tlsInst b bs a ⋆ emp)) r := h
    obtain ⟨e, hi⟩ := sep_lift.mp h'
    subst e
    exact ⟨b, rfl, sep_emp.mp hi⟩
  | [], h => exact h.elim
  | _ :: _ :: _, h =>
    obtain ⟨-, h⟩ := sep_lift.mp h
    obtain ⟨_, _, -, -, -, h⟩ := h
    exact h.elim

/-- The singleton instance list in assertion form, so its identity survives arbitrary frames. -/
theorem tlsOwn_one_eq {k : BlockId} {bs : Array Byte} {a : Nat} {l : List (BlockId × BlockId)} :
    tlsOwn [(k, bs, a)] l =
      FAssn.ex (fun b => ⟪l = [(k, b)]⟫ ⋆ tlsInst b bs a) := by
  funext r
  apply propext
  constructor
  · intro h
    obtain ⟨b, hl, hi⟩ := tlsOwn_one h
    exact ⟨b, sep_lift.mpr ⟨hl, hi⟩⟩
  · intro h
    obtain ⟨b, h⟩ := h
    obtain ⟨rfl, hi⟩ := sep_lift.mp h
    exact sep_lift.mpr ⟨rfl, sep_emp.mpr hi⟩

/-! ## The instance pointer in a contract -/

/-- `tlsRec t ids` names thread `t`'s record, if `ids` lists an instance. -/
theorem Holds.tlsOf_eq {m : Mem} {r rF : Res} {R : FAssn} {t : ThreadId} {key b : BlockId}
    {ids : Array (BlockId × BlockId)} (hh : Holds m r rF) (hp : (tlsRec t ids ⋆ R) r)
    (hk : (ids.toList.find? (·.1 == key)).map (·.2) = some b) : m.tlsOf t = ids := by
  have hi : ids = #[] ∨ ids = m.tlsOf t := hh.env_le (k := .tls t) hp
  rcases hi with rfl | h
  · simp at hk
  · exact h.symm

/-- **`tlsPtr` in a contract**: the running thread `t` (`cur t`) knows its instances `ids` (`tlsRec`),
so the pointer is the one to its own instance of `key`. Without either fragment there is no
contract (`tlsPtr_no_contract`, `tests/roadmap/sep-auto`): the record of another thread says
nothing of the pointer that the running one gets. -/
@[fsym] theorem FTotalTriple.tlsPtr {t : ThreadId} {key b : BlockId} {ids : Array (BlockId × BlockId)}
    (hk : (ids.toList.find? (·.1 == key)).map (·.2) = some b) :
    FTotalTriple (cur t ⋆ tlsRec t ids) (Zig.tlsPtr key)
      (fun p => ⟪p = ⟨some b, 0⟩⟫ ⋆ (cur t ⋆ tlsRec t ids)) :=
  .of_run fun m r rF hh hp hs => by
    have hc : m.current = t := hh.current hp
    exact ⟨_, _, _, tlsPtr_run (by rw [Mem.tlsInstance_toList, hc, hh.tlsOf_eq (sep_comm hp) hk, hk]), hh,
      sep_lift.mpr ⟨rfl, hp⟩, hs⟩

/-- **`tlsPtr` is local** to its thread: it touches no byte. -/
@[fsym_provider] theorem ThreadLocal.tlsPtr {P : FAssn} {key : BlockId} :
    ThreadLocal P (Zig.tlsPtr key) := by
  intro m r rF _ _ _ _
  have hn : m.noFp.tlsInstance m.noFp.current key = m.tlsInstance m.current key := rfl
  unfold Zig.tlsPtr
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hn]
  cases m.tlsInstance m.current key with
  | none => exact ⟨rfl, fun v m' e => by cases e⟩
  | some b => exact ⟨rfl, fun v m' e => by cases e; exact ⟨.refl m _, Mem.NoRevive.revivesOwned (.refl m)⟩⟩

/-- A thread's instances are knowledge: the fragment is duplicable. -/
theorem EUpd.tlsRec_dup {t : ThreadId} {ids : Array (BlockId × BlockId)} :
    EUpd (tlsRec t ids) (tlsRec t ids ⋆ tlsRec t ids) :=
  envSeen_dup

/-! ## Thread triples -/

namespace FTTriple

/-- A pure step with a known result (`StateT.lift` of a `Result`: wrapping arithmetic, checks). -/
theorem liftR_ok {α : Type} {r : Result α} {x : α} {P : FAssn} (hr : r.run = some (.ok x)) :
    FTTriple P (StateT.lift r : MemM α) (fun y => ⟪y = x⟫ ⋆ P) :=
  FTTriple.of_run fun m r' _ hh hp hc ho =>
    ⟨x, m, r', by rw [show r = pure x from hr]; rfl, hh, sep_lift.mpr ⟨rfl, hp⟩, hc, ho,
      FStepIn.refl m _⟩

/-- One new instance (`tlsAlloc`): a new `.global` block with the initial bytes. -/
theorem tlsAlloc {bs : Array Byte} {a : Nat} (ha : 0 < a) (hn : 0 < bs.size) :
    FTTriple emp (Zig.tlsAlloc bs a)
      (fun p => FAssn.ex fun b => ⟪p = ⟨some b, 0⟩⟫ ⋆ tlsInst b bs a) := by
  unfold Zig.tlsAlloc
  refine (FTTriple.ofSeq (FTriple.alloc' .global bs.size a ha hn (by decide))
    (ThreadLocal.alloc .global bs.size a)).bind fun p =>
    FTTriple.ex fun A => FTTriple.ex fun b => FTTriple.lift fun ⟨hpb, h0, hA0, hA⟩ => ?_
  have hp : p = ⟨some b, 0⟩ := by cases p; simp_all
  subst hp
  refine (by fsym : FTTriple (up (bytesAt ⟨some b, 0⟩ A bs.size .global
    (Array.replicate bs.size .undef)) ⋆ bext b bs.size .global) _ _).bind fun _ => ?_
  rw [writeBytes_all (by simp)]
  exact FTTriple.ret' _ fun _ h => ⟨b, sep_lift.mpr ⟨rfl, A, sep_lift.mpr ⟨⟨hA0, hA⟩, h⟩⟩⟩

/-- **The instances of a thread start** (`tlsAllocs`), for every list of `threadlocal` globals. -/
theorem tlsAllocs : ∀ (inits : List (BlockId × Array Byte × Nat)),
    (∀ x ∈ inits, 0 < x.2.2 ∧ 0 < x.2.1.size) →
    FTTriple emp (Zig.tlsAllocs inits) (fun ids => tlsOwn inits ids.toList)
  | [], _ => by
    simp only [Zig.tlsAllocs]
    exact FTTriple.ret' _ fun _ h => by simpa [tlsOwn] using h
  | (key, bs, a) :: rest, h => by
    obtain ⟨ha, hn⟩ := h _ List.mem_cons_self
    simp only [Zig.tlsAllocs]
    refine (tlsAlloc ha hn).bind fun p => FTTriple.ex fun b => FTTriple.lift fun hp => ?_
    subst hp
    refine (((tlsAllocs rest fun x hx => h x (List.mem_cons_of_mem _ hx)).frameL
      (R := tlsInst b bs a)).pre fun _ h => sep_emp.mpr h).bind fun ids => ?_
    refine FTTriple.ret' _ fun _ h => ?_
    have e : (#[(key, (some b : Option BlockId).getD 0)] ++ ids).toList = (key, b) :: ids.toList := by
      simp
    show tlsOwn _ (#[(key, (some b : Option BlockId).getD 0)] ++ ids).toList _
    rw [e]
    exact sep_lift.mpr ⟨rfl, h⟩

/-- **The thread end's frees** (`freeBlocks`) of whole instance blocks. -/
theorem freeBlocks : ∀ (bids : List BlockId) {R : FAssn},
    FTTriple (tlsDying bids ⋆ R) (Zig.freeBlocks bids) (fun _ => R)
  | [], R => by
    simp only [Zig.freeBlocks]
    exact FTTriple.ret' _ fun _ h => sep_emp.mp (sep_comm h)
  | b :: bids, R => by
    simp only [Zig.freeBlocks]
    refine FTTriple.pre (P := FAssn.ex fun A => FAssn.ex fun bs : Array Byte =>
      ⟪0 < bs.size⟫ ⋆ (gblk b A bs ⋆ (tlsDying bids ⋆ R))) ?_ fun _ h => ?_
    · refine FTTriple.ex fun A => FTTriple.ex fun bs => FTTriple.lift fun hn => ?_
      have hf := FTTotalTriple.ofSeq
        (FTotalTriple.free (p := ⟨some b, 0⟩) (A := A) (K := .global) (bs := bs) rfl rfl rfl hn
          (by decide))
        (ThreadLocal.free_of (Within.refl _).sepL (Within.refl _).sepR rfl rfl rfl)
      exact (hf.toPartial.frame).bind
        fun _ => (freeBlocks bids).pre fun _ h => sep_emp.mp (sep_comm h)
    · obtain ⟨A, h⟩ := sep_ex.mp (sep_assoc h)
      obtain ⟨bs, h⟩ := sep_ex.mp h
      exact ⟨A, bs, sep_assoc h⟩

/-- Ending any list of owned instances retains their deadness as full-state knowledge. -/
theorem freeBlocks_dead : ∀ (bids : List BlockId) {R : FAssn},
    FTTriple (tlsDying bids ⋆ R) (Zig.freeBlocks bids) (fun _ => tlsDead bids ⋆ R)
  | [], R => by
    simp only [Zig.freeBlocks, tlsDying, tlsDead, List.foldr_nil]
    fsym
  | b :: bids, R => by
    simp only [Zig.freeBlocks, tlsDying, tlsDead, List.foldr_cons]
    fsym [FTotalTriple.free_dead, freeBlocks_dead bids (R := dead b ⋆ R)]

end FTTriple

/-! ## The threads' parts -/

namespace FOwned

variable {own : ThreadId → Res} {rO : Res} {m : Mem}

/-- The registration of a thread start changes only a thread's record, which listed no instances
before: the parts stay. -/
theorem setTls (ho : FOwned own rO m) (u : ThreadId) (ids : Array (BlockId × BlockId))
    (h0 : m.tlsOf u = #[]) :
    FOwned own rO (m.setTls u ids) := by
  have hs : (m.setTls u ids).threads.size = m.threads.size := by simp
  exact ⟨by
      rw [hs]; obtain ⟨rT, h1, h2⟩ := ho.holds
      exact ⟨rT, h1, h2.setTls h0 ids⟩,
    fun v hv => ho.owns v (by rw [hs] at hv; exact hv),
    fun v hv => ho.outside v (by rw [hs] at hv; exact hv), by rw [hs]; exact ho.csize, ho.conc,
    ho.noCur⟩

/-- **A thread learns the instances of a thread**, its own as it starts: `tlsRec u ids` for what the
memory records, in the part of any thread `t`, beside everything that it has. -/
theorem knowTls {t : ThreadId} {P : FAssn} (ho : FOwned own rO m) (ht : t < m.threads.size) (hp : P (own t))
    (u : ThreadId) : ∃ r, (tlsRec u (m.tlsOf u) ⋆ P) r ∧ FOwned (upd own t r) rO m := by
  refine ⟨_, envFrag_sep_intro (k := .tls u) (p := .seen (m.tlsOf u)) hp, ?_, fun v hv => ?_, fun v hv => ?_, ho.csize,
    ho.conc, fun v w => ?_, ho.noCur.2⟩
  · obtain ⟨rT, hs, hh⟩ := ho.holds
    obtain ⟨rR, hR, hd, rfl⟩ := parts_pick ht hs
    refine ⟨_, parts_put (r := ⟨(own t).heap, (own t).know,
      (Ghost.envAt (.tls u) (.seen (m.tlsOf u))).add (own t).gh⟩) ht hR hd, ?_⟩
    have h := hh.see (k := .tls u) (v := m.tlsOf u) id (.refl _)
    rwa [← Ghost.add_assoc] at h
  · by_cases e : v = t
    · subst e; rw [upd_self, Ghost.add_comm]
      exact (Mem.OwnsRes.addGh_iff).mpr (ho.owns v hv)
    · rw [upd_ne _ _ e]; exact ho.owns v hv
  · rw [upd_ne _ _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le ht hv))]; exact ho.outside v hv
  · by_cases e : v = t
    · subst e; rw [upd_self]; simpa [Ghost.envAt] using ho.noCur.1 v w
    · rw [upd_ne _ _ e]; exact ho.noCur.1 v w

/-- **One thread owns `r`**: in a memory with one thread and no recorded access, any resource it
holds next to `rO` is thread `0`'s part (`main`'s globals at program start, `initRes_holds`).
Neither holds the running thread's token (`FOwned.noCur`). -/
theorem one {r : Res} (hh : Holds m r rO) (h1 : m.threads.size = 1) (hc : m.clocks.size = 1)
    (hf : m.footprint = #[]) (hw : ShapesWF (shapes m)) (hl : m.LiveLayout) (hmc : m.MsgCov)
    (hnr : r.NoCur) (hnO : rO.NoCur) :
    FOwned (upd (fun _ => rnil) 0 r) rO m where
  noCur := ⟨fun u => by
    by_cases e : u = 0
    · subst e; rw [upd_self]; exact hnr
    · rw [upd_ne _ _ e]; exact fun _ => rfl, hnO⟩
  holds := by
    refine ⟨r, ?_, hh⟩
    rw [h1]
    refine ⟨r, rnil, FHeap.disjoint_empty _, ?_, by simp [partOf], ⟨rfl, rfl, rfl⟩⟩
    rw [res_eta r]; simp [FHeap.union_empty, Know.union_none, Ghost.add_unit]
  owns _ _ := .of_owns fun e he => by rw [hf] at he; simp at he
  outside u hu := by
    rw [h1] at hu; rw [upd_ne _ _ (by unfold ThreadId at *; omega)]; exact ⟨rfl, rfl, rfl⟩
  csize := by rw [hc, h1]
  conc := ⟨hw, hl, hmc⟩

end FOwned

end

/-! ## Steps of a thread with `threadlocal` globals -/

namespace Conc
namespace Proto

/-- A normalized TLS-record lookup has no memory effect and returns its registered pointer. -/
@[fsym] theorem WP.liftMem_tlsPtr {Tgt γ : Type} {P : Proto Tgt γ}
    {m : Mem} {t : ThreadId} {G : ThreadId → γ} {n : Nat} {key b : BlockId}
    {Q : Ptr → (ThreadId → γ) → Mem → Nat → Prop}
    (hk : m.tlsInstance m.current key = some b) (h : Q ⟨some b, 0⟩ G m n) :
    P.WP t (ConcM.liftMem (tlsPtr key) : ConcM Tgt Ptr) Q G m n :=
  WP.liftMem_pure (tlsPtr_run hk) rfl h

open Zig

variable {Tgt γ σ α β : Type} {P : Proto Tgt γ} {t : ThreadId} {G : ThreadId → γ} {m : Mem}
  {n : Nat} {own : ThreadId → Res} {rO : Res}

/-- **`tlsPtr` by a thread whose part knows its instances** (`tlsRec`, `FOwned.knowTls`): the pointer to
its own one, in the same memory with the same parts. -/
@[fsym] theorem WP.liftMem_tlsPtr_fowned {key b : BlockId} {ids : Array (BlockId × BlockId)} {R : FAssn}
    {Q : Ptr → (ThreadId → γ) → Mem → Nat → Prop} (ho : FOwned own rO m) (hc : m.current = t)
    (htl : t < m.threads.size) (hp : (tlsRec t ids ⋆ R) (own t))
    (hk : (ids.toList.find? (·.1 == key)).map (·.2) = some b) (h : Q ⟨some b, 0⟩ G m n) :
    P.WP t (ConcM.liftMem (tlsPtr key) : ConcM Tgt Ptr) Q G m n := by
  obtain ⟨_, -, -, hh⟩ := ho.part htl
  exact WP.liftMem_tlsPtr (by rw [Mem.tlsInstance_toList, hc, hh.tlsOf_eq hp hk, hk]) h

/-- The registration of a thread start: only the thread's record changes. -/
theorem WP.liftMem_setTls {ids : Array (BlockId × BlockId)}
    {Q : PUnit → (ThreadId → γ) → Mem → Nat → Prop} (h : Q () G (m.setTls m.current ids) n) :
    P.WP t (ConcM.liftMem (modify fun m : Mem => m.setTls m.current ids) : ConcM Tgt PUnit) Q G m n := by
  have hrun : ((modify fun m : Mem => m.setTls m.current ids : MemM PUnit).run m).run =
      some (.ok ((), m.setTls m.current ids)) := rfl
  refine WP.liftMem (fun e he => ?_) (fun a m' hr => ?_) fun hn => by rw [hrun] at hn; cases hn
  · rw [hrun] at he; cases he
  · have e := modify_ok hr
    subst e
    exact ⟨by simp, h⟩

/-- `tlsPtr` in a concurrent body: the thread's own instance, no memory change. -/
theorem WP.liftM_tlsPtr {key b : BlockId} {s : σ} {Q : Ptr × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (hk : m.tlsInstance m.current key = some b) (h : Q (⟨some b, 0⟩, s) G m n) :
    P.WP t ((_root_.liftM (tlsPtr key) : CM Tgt σ Ptr).run s) Q G m n :=
  WP.liftM (fun e he => by rw [tlsPtr_run hk] at he; cases he) (fun a m' hr => by
    rw [tlsPtr_run hk] at hr
    simp only [pure, StateT.pure, ExceptT.run, ExceptT.pure, ExceptT.mk, Option.some.injEq,
      Except.ok.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact ⟨rfl, h⟩) fun hn => by rw [tlsPtr_run hk] at hn; cases hn

/-- A `MemM` step is read only at the memory it runs in. -/
theorem WP.liftMem_congr {x y : MemM α} {Q : α → (ThreadId → γ) → Mem → Nat → Prop}
    (h : x.run m = y.run m) (hy : P.WP t (ConcM.liftMem y : ConcM Tgt α) Q G m n) :
    P.WP t (ConcM.liftMem x : ConcM Tgt α) Q G m n := by
  unfold WP at hy ⊢
  show P.Safe t Q m.threads.size G (.leaf (x.run m))
  rw [h]; exact hy

/-- **A step of thread `t` followed by more of the same `MemM` step** (`x >>= f`): `x` by its thread
triple on `t`'s part, then `f` from the memory and the part after `x`. -/
theorem WP.liftMem_fowned_bind {x : MemM β} {f : β → MemM α} {Pa : FAssn} {Qa : β → FAssn}
    {Q : α → (ThreadId → γ) → Mem → Nat → Prop} (ht : FTTriple Pa x Qa) (ho : FOwned own rO m)
    (hc : m.current = t) (htl : t < m.threads.size) (hp : Pa (own t))
    (h : ∀ a m' r', FOwned (upd own t r') rO m' → Qa a r' → m'.current = t →
      m'.threads = m.threads → P.WP t (ConcM.liftMem (f a) : ConcM Tgt α) Q G m' n)
    (hret : P.Partial ∨ FTTReturns Pa x := by
      first
        | exact .inl (.inl rfl)
        | exact .inl (.inr rfl)
        | assumption
        | exact .inl (by assumption)
        | exact .inl (.inr (by assumption))
        | exact .inl (.inl (by assumption))) :
    P.WP t (ConcM.liftMem (x >>= f) : ConcM Tgt α) Q G m n := by
  rw [liftMem_bind]
  exact WP.bind (WP.liftMem_fowned ht ho hc htl hp (fun a m' r' _ _ ho' hq hc' ht' _ _ _ _ _ =>
    h a m' r' ho' hq hc' ht') hret)

/-- A first step that, in the current memory, returns `v` and changes nothing. -/
theorem WP.liftMem_bind_pure {x : MemM β} {v : β} {f : β → MemM α}
    {Q : α → (ThreadId → γ) → Mem → Nat → Prop} (hx : x.run m = pure (v, m))
    (h : P.WP t (ConcM.liftMem (f v) : ConcM Tgt α) Q G m n) :
    P.WP t (ConcM.liftMem (x >>= f) : ConcM Tgt α) Q G m n :=
  WP.liftMem_congr (by rw [StateT.run_bind, hx]; rfl) h

/-- **`tlsPtr` in a step of generated code**: the current thread's instance, from its record. -/
theorem WP.liftMem_tlsPtr_bind {key b : BlockId} {f : Ptr → MemM α}
    {Q : α → (ThreadId → γ) → Mem → Nat → Prop} (hk : m.tlsInstance m.current key = some b)
    (h : P.WP t (ConcM.liftMem (f ⟨some b, 0⟩) : ConcM Tgt α) Q G m n) :
    P.WP t (ConcM.liftMem (tlsPtr key >>= f) : ConcM Tgt α) Q G m n :=
  WP.liftMem_bind_pure (tlsPtr_run hk) h

/-- **A thread start** (`tlsEnter inits`) of thread `t` with the part `R`: afterwards the part also
holds the new instances `ids` (`tlsOwn`), and `t`'s record lists them. A thread starts once: its record
listed no instance before. -/
theorem WP.liftMem_tlsEnter_fowned {inits : List (BlockId × Array Byte × Nat)} {R : FAssn}
    {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (hinit : ∀ x ∈ inits, 0 < x.2.2 ∧ 0 < x.2.1.size) (ho : FOwned own rO m) (hc : m.current = t)
    (htl : t < m.threads.size) (hp : R (own t)) (h0 : m.tlsOf t = #[])
    (h : ∀ (ids : Array (BlockId × BlockId)) (m₁ : Mem) (r' : Res), FOwned (upd own t r') rO (m₁.setTls t ids) →
      (R ⋆ tlsOwn inits ids.toList) r' → m₁.current = t → m₁.threads = m.threads →
      Q () G (m₁.setTls t ids) n)
    (hpart : P.Partial := by first | exact .inl rfl | exact .inr rfl | assumption) :
    P.WP t (ConcM.liftMem (tlsEnter inits) : ConcM Tgt Unit) Q G m n := by
  unfold tlsEnter
  rw [liftMem_bind]
  refine WP.bind (WP.liftMem_fowned ((FTTriple.tlsAllocs inits hinit).frameL (R := R)
    |>.pre fun _ h => Zig.sep_emp.mpr h) ho hc htl hp (fun ids m₁ r' _ _ ho₁ hq hc₁ ht₁ _ _ _ _ _ => ?_)
    (.inl hpart))
  refine WP.liftMem_setTls ?_
  rw [hc₁]
  exact h ids m₁ r' (ho₁.setTls t ids ((Mem.tlsOf_of_threads ht₁ t).trans h0)) hq hc₁ ht₁

/-- **A thread start that hands the thread its record** (`tlsRec`), for contracts of its functions that
read a `threadlocal` (`FTotalTriple.tlsPtr`): `WP.liftMem_tlsEnter_fowned` and `FOwned.knowTls`. -/
theorem WP.liftMem_tlsEnter_known {inits : List (BlockId × Array Byte × Nat)} {R : FAssn}
    {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (hinit : ∀ x ∈ inits, 0 < x.2.2 ∧ 0 < x.2.1.size) (ho : FOwned own rO m) (hc : m.current = t)
    (htl : t < m.threads.size) (hp : R (own t)) (h0 : m.tlsOf t = #[])
    (h : ∀ (ids : Array (BlockId × BlockId)) (m' : Mem) (r' : Res), FOwned (upd own t r') rO m' →
      (tlsRec t ids ⋆ (R ⋆ tlsOwn inits ids.toList)) r' → m'.current = t →
      m'.threads.size = m.threads.size → m'.tlsOf t = ids → Q () G m' n)
    (hpart : P.Partial := by first | exact .inl rfl | exact .inr rfl | assumption) :
    P.WP t (ConcM.liftMem (tlsEnter inits) : ConcM Tgt Unit) Q G m n := by
  refine WP.liftMem_tlsEnter_fowned hinit ho hc htl hp h0 (fun ids m₁ r' ho₁ hq hc₁ ht₁ => ?_) hpart
  have hsz : (m₁.setTls t ids).threads.size = m.threads.size := by rw [Mem.setTls_threads_size, ht₁]
  have hid : (m₁.setTls t ids).tlsOf t = ids := by
    rw [Mem.tlsOf_setTls _ _ _ _ (ht₁ ▸ htl), ite_eq_left rfl]
  obtain ⟨r₂, hq₂, ho₂⟩ := ho₁.knowTls (P := R ⋆ tlsOwn inits ids.toList) (hsz ▸ htl)
    (by rw [upd_self]; exact hq) t
  rw [upd_upd] at ho₂
  rw [hid] at hq₂
  exact h ids _ r₂ ho₂ hq₂ hc₁ hsz hid

/-- **A thread end** (`tlsExit`) of thread `t` whose part holds the instance blocks that its
record lists (`tlsDying`) next to `R`: afterwards the part is `R`. -/
theorem WP.liftMem_tlsExit_fowned {R : FAssn} {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (ho : FOwned own rO m) (hc : m.current = t) (htl : t < m.threads.size)
    (hp : (tlsDying ((m.tlsOf t).toList.map (·.2)) ⋆ R) (own t))
    (h : ∀ m' r', FOwned (upd own t r') rO m' → R r' → m'.current = t → m'.threads = m.threads →
      Q () G m' n)
    (hpart : P.Partial := by first | exact .inl rfl | exact .inr rfl | assumption) :
    P.WP t (ConcM.liftMem tlsExit : ConcM Tgt Unit) Q G m n := by
  refine WP.liftMem_congr (y := Zig.freeBlocks ((m.tlsOf t).toList.map (·.2)))
    (by simp only [tlsExit, StateT.run_bind, StateT.run_get, pure_bind, hc]) ?_
  exact WP.liftMem_fowned (FTTriple.freeBlocks _) ho hc htl hp (fun _ m' r' _ _ ho' hq hc' ht' _ _ _ _ _ =>
    h m' r' ho' hq hc' ht') (.inl hpart)

/-- A thread exit consumes its instances and retains knowledge that every instance is dead. -/
@[fsym] theorem WP.liftMem_tlsExit_dead_fowned {R : FAssn}
    {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (ho : FOwned own rO m) (hc : m.current = t) (htl : t < m.threads.size)
    (hp : (tlsDying ((m.tlsOf t).toList.map (·.2)) ⋆ R) (own t))
    (h : ∀ m' r', FOwned (upd own t r') rO m' →
      (tlsDead ((m.tlsOf t).toList.map (·.2)) ⋆ R) r' → m'.current = t →
      m'.threads = m.threads → Q () G m' n)
    (hpart : P.Partial := by
      first
        | exact .inl rfl
        | exact .inr rfl
        | assumption
        | exact .inl (by assumption)
        | exact .inr (by assumption)) :
    P.WP t (ConcM.liftMem tlsExit : ConcM Tgt Unit) Q G m n := by
  refine WP.liftMem_congr (y := Zig.freeBlocks ((m.tlsOf t).toList.map (·.2)))
    (by simp only [tlsExit, StateT.run_bind, StateT.run_get, pure_bind, hc]) ?_
  exact WP.liftMem_fowned (FTTriple.freeBlocks_dead _) ho hc htl hp
    (fun _ m' r' _ _ ho' hq hc' ht' _ _ _ _ _ => h m' r' ho' hq hc' ht') (.inl hpart)

/-! ### Errors of the thread-local steps (audit soundness-2026-10-14 S4)

Thread entry and exit and the instance pointer throw only `.illegal` or `.stackOverflow`, errors
at which the native program stops (`Error.nativeStops`), so a partial-correctness proof meets their
error premise with `ErrOk.of_run`. -/

theorem tlsPtr_native {key : BlockId} :
    ∀ e, ((tlsPtr key).run m).run = some (.error e) → e.nativeStops := by
  unfold tlsPtr
  refine MemM.native_bind MemM.native_get fun _ _ _ => ?_
  split
  · exact MemM.native_pure
  · exact MemM.native_throw rfl

theorem tlsAllocs_native : ∀ {inits : List (BlockId × Array Byte × Nat)} {m : Mem},
    ∀ e, ((tlsAllocs inits).run m).run = some (.error e) → e.nativeStops
  | [], _ => MemM.native_pure
  | (_, _, _) :: _, _ => by
    unfold tlsAllocs tlsAlloc
    exact MemM.native_bind (MemM.native_bind alloc_native fun _ _ _ =>
      MemM.native_bind storeBytes_native fun _ _ _ => MemM.native_pure) fun _ _ _ =>
      MemM.native_bind tlsAllocs_native fun _ _ _ => MemM.native_pure

theorem tlsEnter_native {inits : List (BlockId × Array Byte × Nat)} :
    ∀ e, ((tlsEnter inits).run m).run = some (.error e) → e.nativeStops :=
  MemM.native_bind tlsAllocs_native fun _ _ _ => MemM.native_modify

theorem freeBlocks_native : ∀ {bs : List BlockId} {m : Mem},
    ∀ e, ((freeBlocks bs).run m).run = some (.error e) → e.nativeStops
  | [], _ => MemM.native_pure
  | _ :: _, _ => by
    unfold freeBlocks
    exact MemM.native_bind free_native fun _ _ _ => freeBlocks_native

theorem tlsExit_native : ∀ e, ((tlsExit).run m).run = some (.error e) → e.nativeStops :=
  MemM.native_bind MemM.native_get fun _ _ _ => freeBlocks_native

/-- A load through a pointer into a dead block throws `.illegal` before it reads anything. -/
theorem load_dead_native {T : Type} [Enc T] {p : Ptr} {b : BlockId} {a : Nat}
    (hd : m.Dead b) (hp : p.block = some b) :
    ∀ e, ((load T a p).run m).run = some (.error e) → e.nativeStops :=
  load_native_of_read fun _ _ hl => by
    obtain ⟨b', blk, o, hacc, -, -, -⟩ := loadBytes_ok hl
    obtain ⟨hpb, hblk, hl, -⟩ := access_eq hacc
    obtain ⟨blk', hb', hl'⟩ := hd
    rw [hp, Option.some.injEq] at hpb
    subst hpb
    rw [hb', Option.some.injEq] at hblk
    subst hblk
    rw [hl'] at hl
    cases hl

/-- Reading a block known dead in a thread's part cannot return a value. The protocol must
permit native stopping errors; a strict safety proof cannot use this rule. -/
@[fsym] theorem WP.liftMem_load_dead_fowned {T : Type} [Enc T] {p : Ptr} {b a : Nat}
    {R : FAssn} {Q : T → (ThreadId → γ) → Mem → Nat → Prop}
    (ho : FOwned own rO m) (htl : t < m.threads.size)
    (hp : (dead b ⋆ R) (own t))
    (hpb : p.block = some b := by first | assumption | rfl)
    (hs : P.strict = false := by first | assumption | rfl) :
    P.WP t (ConcM.liftMem (load T a p) : ConcM Tgt T) Q G m n := by
  obtain ⟨_, _, _, hh⟩ := ho.part htl
  have hd : m.Dead b := hh.dead hp
  exact WP.liftMem (ErrOk.of_run hs (load_dead_native hd hpb))
    (fun _ _ hr => (load_dead hd hpb hr).elim) (fun _ => .inl hs)

end Proto
end Conc

end Zig
