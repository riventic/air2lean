import ZigLean.Sep.Std.ThreadFutexLock
import ZigLean.Sep.Sync.StructRest
import ZigLean.Sep.Thread.ThreadTls

/-!
# The start and the end of a thread with `threadlocal` globals, next to a lock

The generated dispatcher of a program with `threadlocal` globals runs a spawned thread's body
between `tlsEnter` and `tlsExit` (`ConcM.tlsThread`). Both are steps of the thread on its own part,
except that the start also registers the new instances in the thread's record:

* `FLock.Inv.setTls`: the lock's invariant does not read the records' instances.
* `FLock.Fits.wp_tlsEnter`: after the start the thread's part has its instances (`tlsOwn`). The
  client gives the protocol's invariant after the registration, since its `U` may read the record.
* `FLock.Fits.wp_tlsExit`: the end takes the instances that the record lists from the part.
* `FLock.Fits.wp_withTls_turns`: a thread's body between the two, with the turns that the thread holds
  in a protocol with a turn cost. Neither the start nor the end has a stop, so they pay nothing
  (`WP.liftMem_uncharged`). `wp_withTls` is the case without a cost.
-/

namespace Zig

open FAssn Conc Conc.Proto

/-! ## The start and the end of a thread always end -/

theorem alloc_run_ne_none (kind : BlockKind) (size align : Nat) :
    ∀ m, ((alloc kind size align).run m).run ≠ none := by
  refine M.bind_run_ne_none M.get_run_ne_none fun m => ?_
  split
  · exact M.bind_run_ne_none (M.set_run_ne_none _) fun _ => M.pure_run_ne_none _
  · exact M.throw_run_ne_none _

theorem storeBytes_run_ne_none (p : Ptr) (align : Nat) (bs : Array Byte) (kind : AccessKind) :
    ∀ m, ((storeBytes p align bs kind).run m).run ≠ none :=
  M.bind_run_ne_none M.get_run_ne_none fun m =>
    M.bind_run_ne_none (M.lift_run_ne_none (m.accessW_run_ne_none _ _ _)) fun _ =>
      M.bind_run_ne_none (recordAccess_run_ne_none _ _ _ _) fun _ =>
        M.bind_run_ne_none M.get_run_ne_none fun _ => M.set_run_ne_none _

theorem free_run_ne_none (p : Ptr) : ∀ m, ((free p).run m).run ≠ none := by
  refine M.bind_run_ne_none M.get_run_ne_none fun m => ?_
  repeat' split
  all_goals first | exact M.throw_run_ne_none _ | exact M.set_run_ne_none _

theorem tlsAllocs_run_ne_none : ∀ inits m, ((tlsAllocs inits).run m).run ≠ none
  | [] => M.pure_run_ne_none _
  | _ :: rest => M.bind_run_ne_none
      (M.bind_run_ne_none (alloc_run_ne_none _ _ _) fun _ =>
        M.bind_run_ne_none (storeBytes_run_ne_none _ _ _ _) fun _ => M.pure_run_ne_none _)
      fun _ => M.bind_run_ne_none (tlsAllocs_run_ne_none rest) fun _ => M.pure_run_ne_none _

theorem tlsEnter_run_ne_none (inits : List (BlockId × Array Byte × Nat)) :
    ∀ m, ((tlsEnter inits).run m).run ≠ none :=
  M.bind_run_ne_none (tlsAllocs_run_ne_none inits) fun _ => M.modify_run_ne_none _

theorem freeBlocks_run_ne_none : ∀ bs m, ((freeBlocks bs).run m).run ≠ none
  | [] => M.pure_run_ne_none _
  | _ :: bs => M.bind_run_ne_none (free_run_ne_none _) fun _ => freeBlocks_run_ne_none bs

theorem tlsExit_run_ne_none : ∀ m, (tlsExit.run m).run ≠ none :=
  M.bind_run_ne_none M.get_run_ne_none fun _ => freeBlocks_run_ne_none _

/-- A thread's instances after its start are instances that its end can take. -/
theorem tlsOwn.dying : ∀ {inits : List (BlockId × Array Byte × Nat)}
    {ids : List (BlockId × BlockId)} {r : Res}, (∀ x ∈ inits, 0 < x.2.2 ∧ 0 < x.2.1.size) →
    tlsOwn inits ids r → tlsDying (ids.map (·.2)) r
  | [], [], _, _, h => h
  | (_, bs, _) :: _, (_, _) :: _, _, hi, h => by
    obtain ⟨-, h⟩ := sep_lift.mp h
    refine sep_mono_left (fun _ h => ?_) (sep_mono_right (fun _ h =>
      tlsOwn.dying (fun x hx => hi x (List.mem_cons_of_mem _ hx)) h) h)
    obtain ⟨A, h⟩ := h
    exact ⟨A, bs, sep_lift.mpr ⟨(hi _ List.mem_cons_self).2, (sep_lift.mp h).2⟩⟩
  | [], _ :: _, _, _, h => h.elim
  | _ :: _, [], _, _, h => h.elim

theorem Res.turns_rsum (r₁ r₂ : Res) : (rsum r₁ r₂).turns = r₁.turns + r₂.turns := by
  simp [Res.turns]

/-- The plain mode holds no turns. -/
theorem plain_turns {r : Res} (h : plain r) : r.turns = 0 := by
  obtain ⟨_, _, -, rfl, ⟨-, -, h₁⟩, ⟨-, -, h₂⟩⟩ := h
  simp [Res.turns, h₁, h₂, Ghost.ofAC, ACell.fragAt]

/-- A thread's instances hold no turns. -/
theorem tlsOwn.turns : ∀ {inits : List (BlockId × Array Byte × Nat)}
    {ids : List (BlockId × BlockId)} {r : Res}, tlsOwn inits ids r → r.turns = 0
  | [], [], _, ⟨_, _, h⟩ => by simp [Res.turns, h]
  | _ :: _, (_, _) :: _, _, h => by
    obtain ⟨-, r₁, r₂, -, rfl, ⟨A, h₁⟩, h₂⟩ := sep_lift.mp h
    obtain ⟨-, r₃, r₄, -, rfl, ⟨-, -, h₃⟩, -, -, h₄⟩ := sep_lift.mp h₁
    have := tlsOwn.turns h₂
    simp only [Res.turns] at this
    simp [Res.turns, h₃, h₄, this, Ghost.atExt]
  | [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h => h.elim

/-- A region that threads read stays read-shared when a thread's record gets its instances. -/
theorem Conc.ReadShared.setTls {S : FootprintEntry → Prop} {m : Mem} (h : ReadShared S m)
    (t : ThreadId) (ids : Array (BlockId × BlockId)) : ReadShared S (m.setTls t ids) := fun e he hr => by
  simp only [SomeLe, AllLe, Mem.setTls_threads_size]; exact h e he hr

/-- The records after a registration: thread `t`'s lists its new instances. -/
theorem Mem.setTls_getElem? (m : Mem) (t : ThreadId) (ids : Array (BlockId × BlockId)) (i : Nat) :
    (m.setTls t ids).threads[i]? =
      if t = i then (m.threads[i]?).map ({ · with tls := ids }) else m.threads[i]? := by
  simp only [Mem.setTls, Array.getElem?_modify]

namespace FLock

variable {γ : Type} {L : FLock γ}

/-- **The registration of a thread start keeps the lock's invariant**: it changes only which
instances the thread's record lists. -/
theorem Inv.setTls {G : ThreadId → γ} {rX : Res} {m : Mem} (hi : L.Inv G rX m) (t : ThreadId)
    (ids : Array (BlockId × BlockId)) : L.Inv G rX (m.setTls t ids) := by
  have hs : (m.setTls t ids).threads.size = m.threads.size := Mem.setTls_threads_size m t ids
  have hj := joinedB_setTls m t ids
  have hown : L.own G (m.setTls t ids) = L.own G m := by funext u; simp only [FLock.own, hj]
  obtain ⟨rL, ho, h1, h2, h3, h4⟩ := hi.rest
  have hw := hi.w
  refine ⟨⟨by rw [hs]; exact hw.csize, fun u hu => by rw [hs, hj]; exact hw.live u hu, hw.blk,
    hw.word, hw.one, ⟨hw.loc.only, hw.loc.ok, hw.loc.plain⟩, fun e he ht => ?_, fun i l hl => ?_,
    hw.fq, fun h => ?_, hw.owner⟩, ⟨rL, by rw [hown]; exact ho.setTls t ids, h1, h2,
    fun hF => ⟨(h3 hF).1, ?_⟩, h4⟩, hi.xoff, hi.pdisj, hi.idle, hi.res⟩
  · simp only [SomeLe, LockWord.LiveLe, AllLeOn, hs]; exact hw.wfp e he ht
  · simp only [SomeLe, hs]; exact hw.rel i l hl
  · simp only [hs]; exact hw.wit h
  · constructor <;> intro e he hk ht <;> simp only [LockWord.LiveLe, AllLeOn, hs]
    · exact (h3 hF).2.1 e he hk ht
    · exact (h3 hF).2.2 e he hk ht

variable {Tgt : Type} {K : FPrim γ} {P : Proto Tgt γ} {U : (ThreadId → γ) → Res → Mem → Prop}
  {ok : γ → Prop} {t : ThreadId} {G : ThreadId → γ} {g : γ} {m : Mem} {n : Nat} {R : FAssn}

/-- `Fits` does not read the turn cost. -/
theorem Fits.uncharged (hP : L.Fits K P U ok) : L.Fits K { P with cost := none } U ok :=
  { hP with }

/-- **A thread start** (`tlsEnter inits`) of a thread at `g`, not `gone`, whose part has `R`:
afterwards the part also has the new instances `ids`, and the thread's record lists them. -/
theorem Fits.wp_tlsEnter (hP : L.Fits K P U ok)
    {inits : List (BlockId × Array Byte × Nat)} (hin : ∀ x ∈ inits, 0 < x.2.2 ∧ 0 < x.2.1.size)
    (hg : L.ph g ≠ .gone) (hp : R (L.part g)) (hc : m.current = t) (hi : P.inv (upd G t g) m)
    {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ (ids : Array (BlockId × BlockId)) m' r, (R ⋆ tlsOwn inits ids.toList) r →
      m'.current = t → P.inv (upd G t (L.setPart g r)) m' → Q () G (m'.setTls t ids) n) :
    P.WP t (ConcM.liftMem (tlsEnter inits) : ConcM Tgt Unit) Q G m n := by
  refine WP.liftMem_uncharged (tlsEnter_run_ne_none inits m) ?_
  unfold tlsEnter
  rw [liftMem_bind]
  refine WP.bind (hP.uncharged.wp_partStep rfl (r := L.part g) hg
    (((FTTriple.tlsAllocs inits hin).frameL (R := R)).pre fun _ h => sep_emp.mpr h).frame hc hp
    (by rwa [L.setPart_self]) fun ids m' r _ hq hc' hi' => WP.liftMem_setTls ?_)
  rw [hc']
  exact h ids m' r hq hc' hi'

/-- **A thread end** (`tlsExit`) of a thread at `g`, not `gone`, whose part has the instances that
its record lists next to `R`: afterwards the part has `R`. -/
theorem Fits.wp_tlsExit (hP : L.Fits K P U ok) (hg : L.ph g ≠ .gone)
    (hp : (tlsDying ((m.tlsOf t).toList.map (·.2)) ⋆ R) (L.part g)) (hc : m.current = t)
    (hi : P.inv (upd G t g) m) {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ m' r, R r → m'.current = t → P.inv (upd G t (L.setPart g r)) m' → Q () G m' n) :
    P.WP t (ConcM.liftMem tlsExit : ConcM Tgt Unit) Q G m n :=
  WP.liftMem_uncharged (tlsExit_run_ne_none m) <|
  WP.liftMem_congr (y := Zig.freeBlocks ((m.tlsOf t).toList.map (·.2)))
    (by simp only [tlsExit, StateT.run_bind, StateT.run_get, pure_bind, hc])
    (hP.uncharged.wp_partStep rfl (r := L.part g) hg (FTTriple.freeBlocks _).frame hc hp
      (by rwa [L.setPart_self]) fun _ m' r _ hq hc' hi' => h m' r hq hc' hi')

end FLock

/-! ## A program with any list of `threadlocal` globals

The generated code of a program without `threadlocal` globals has no `tlsThread` and no `mainTls`. A
proof over the code of several programs (a code structure) states both cases with these two. -/

/-- A spawned thread's body in the dispatcher of a program with the `threadlocal` globals `inits`. -/
def Conc.ConcM.withTls {Tgt : Type} :
    List (BlockId × Array Byte × Nat) → ConcM Tgt Unit → ConcM Tgt Unit
  | [], body => body
  | x :: inits, body => ConcM.tlsThread (x :: inits) body

/-- **A spawned thread's body with the thread's instances** of any list of `threadlocal` globals
(`withTls`): the thread makes them (`FLock.Fits.wp_tlsEnter`), runs `body` with them in its part, and
frees them (`wp_tlsExit`). `s r i` and `e r i` are its ghost values at the start and at the end of
`body`, with the part `r` and the instances `i` in its record. The thread starts `body` with `a`
turns and ends it with `b`; it makes and frees its instances without a stop, so they cost none. -/
theorem FLock.Fits.wp_withTls_turns {γ Tgt : Type} {L : FLock γ} {K : FPrim γ} {P : Proto Tgt γ}
    {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop} (hP : L.Fits K P U ok)
    {t : ThreadId} {tls : List (BlockId × Array Byte × Nat)}
    (htls : ∀ x ∈ tls, 0 < x.2.2 ∧ 0 < x.2.1.size) {body : ConcM Tgt Unit} {a b : Nat}
    {s e : Res → Array (BlockId × BlockId) → γ}
    (hs : ∀ r i, L.ph (s r i) ≠ .gone ∧ L.part (s r i) = r ∧ ∀ r', L.setPart (s r i) r' = s r' i)
    (he : ∀ r i, L.ph (e r i) ≠ .gone ∧ L.part (e r i) = r ∧ ∀ r', L.setPart (e r i) r' = e r' i)
    (hreg : ∀ G m r ids, P.inv (upd G t (s r #[])) m →
      P.inv (upd G t (s r ids)) (m.setTls t ids))
    (hbody : ∀ G m d (r : Res) i, r.Plain → P.inv (upd G t (s (r.addTurns a) i)) m → m.current = t →
      P.TurnsLe (r.addTurns a) (L.part (G t)) →
      P.WP t body (fun _ G' m' _ => m'.current = t ∧ P.inv (upd G' t (e (r.addTurns b) i)) m' ∧
        P.TurnsLe (r.addTurns b) (L.part (G' t))) G m d)
    (hrec : ∀ G m r i, P.inv (upd G t (e r i)) m → m.tlsOf t = i)
    (hend : ∀ G m d (r : Res) i, plain r → P.inv (upd G t (e (r.addTurns b) i)) m → m.current = t →
      P.TurnsLe (r.addTurns b) (L.part (G t)) → P.QEnd t () G m d)
    {G : ThreadId → γ} {m : Mem} {d : Nat} {r : Res} (hp : plain r)
    (hi : P.inv (upd G t (s (r.addTurns a) #[])) m) (hc : m.current = t)
    (ht : P.TurnsLe (r.addTurns a) (L.part (G t))) :
    P.WP t (ConcM.withTls tls ((fun _ => ()) <$> body)) (P.QEnd t) G m d := by
  -- the turns next to a part that has none
  have hle {r₁ r₂ r' : Res} {k : Nat} (h₂ : r₂.turns = 0) (h : P.TurnsLe (r₁.addTurns k) r') :
      P.TurnsLe (r₂.addTurns k) r' := h.imp_right fun h => by
    rw [Res.turns_addTurns] at h ⊢; omega
  cases tls with
  | nil =>
    exact WP.map (WP.mono (fun _ _ _ _ h => hend _ _ _ _ _ hp h.2.1 h.1 h.2.2)
      (hbody G m d r _ (Res.plain_of hp) hi hc ht))
  | cons x tls =>
    refine WP.bind (hP.wp_tlsEnter (R := plain ⋆ turns a) htls (hs _ #[]).1
      (by rw [(hs _ #[]).2.1]; exact Res.addTurns_of hp a) hc hi
      fun ids m₁ r₁ hr hc₁ hi₁ => ?_)
    rw [(hs _ #[]).2.2] at hi₁
    obtain ⟨r₂, r₃, hd, rfl, hr₂, h₃⟩ := sep_assoc' (sep_mono_right (fun _ => sep_comm) (sep_assoc hr))
    rw [Res.eq_addTurns (r := r₂) ⟨r₂, r₃, hd, rfl, rfl, h₃⟩] at hi₁
    have hn : r₂.turns = 0 := by
      obtain ⟨_, _, -, rfl, h₁, h₂⟩ := hr₂
      rw [Res.turns_rsum, plain_turns h₁, h₂.turns]
    refine WP.bind (WP.map (WP.mono (fun _ G₂ m₂ _ h => ?_)
      (hbody G _ d r₂ ids (Res.plain_of_sep (sep_comm hr₂)) (hreg _ _ _ ids hi₁) hc₁ (hle hn ht))))
    refine hP.wp_tlsExit (R := plain ⋆ turns b) (he _ ids).1 ?_ h.1 h.2.1 fun m₃ r₃ hr₃ hc₃ hi₃ => ?_
    · rw [hrec _ _ _ _ h.2.1, (he _ ids).2.1]
      exact sep_assoc (Res.addTurns_of
        (sep_comm (sep_mono_right (fun _ h => h.dying htls) hr₂)) b)
    · rw [(he _ ids).2.2] at hi₃
      obtain ⟨r₄, r₅, hd, rfl, h₄, h₅⟩ := hr₃
      rw [Res.eq_addTurns (r := r₄) ⟨r₄, r₅, hd, rfl, rfl, h₅⟩] at hi₃
      exact hend _ _ _ _ _ h₄ hi₃ hc₃ (hle (plain_turns h₄) h.2.2)

/-- `wp_withTls_turns` in a protocol without a turn cost. -/
theorem FLock.Fits.wp_withTls {γ Tgt : Type} {L : FLock γ} {K : FPrim γ} {P : Proto Tgt γ}
    {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop} (hP : L.Fits K P U ok)
    (hcost : P.cost = none) {t : ThreadId} {tls : List (BlockId × Array Byte × Nat)}
    (htls : ∀ x ∈ tls, 0 < x.2.2 ∧ 0 < x.2.1.size) {body : ConcM Tgt Unit}
    {s e : Res → Array (BlockId × BlockId) → γ}
    (hs : ∀ r i, L.ph (s r i) ≠ .gone ∧ L.part (s r i) = r ∧ ∀ r', L.setPart (s r i) r' = s r' i)
    (he : ∀ r i, L.ph (e r i) ≠ .gone ∧ L.part (e r i) = r ∧ ∀ r', L.setPart (e r i) r' = e r' i)
    (hreg : ∀ G m r ids, P.inv (upd G t (s r #[])) m →
      P.inv (upd G t (s r ids)) (m.setTls t ids))
    (hbody : ∀ G m d r i, r.Plain → P.inv (upd G t (s r i)) m → m.current = t →
      P.WP t body (fun _ G' m' _ => m'.current = t ∧ P.inv (upd G' t (e r i)) m') G m d)
    (hrec : ∀ G m r i, P.inv (upd G t (e r i)) m → m.tlsOf t = i)
    (hend : ∀ G m d r i, plain r → P.inv (upd G t (e r i)) m → P.QKid t () G m d)
    {G : ThreadId → γ} {m : Mem} {d : Nat} {r : Res} (hp : plain r)
    (hi : P.inv (upd G t (s r #[])) m) (hc : m.current = t) :
    P.WP t (ConcM.withTls tls ((fun _ => ()) <$> body)) (P.QKid t) G m d :=
  WP.mono (fun _ _ _ _ h => h.kid) (hP.wp_withTls_turns htls (a := 0) (b := 0) hs he hreg
    (fun G m d r i hr hi hc _ => WP.mono
      (fun _ _ _ _ h => ⟨h.1, by rw [Res.addTurns_zero]; exact h.2, .inl hcost⟩)
      (hbody G m d r i hr (by rwa [Res.addTurns_zero] at hi) hc))
    hrec (fun G m d r i hr hi _ _ => by
      rw [Res.addTurns_zero] at hi
      obtain ⟨g, hi, hf⟩ := hend G m d r i hr hi
      exact ⟨g, hi, hf, fun _ h => nomatch hcost.symm.trans h⟩)
    hp (by rwa [Res.addTurns_zero]) hc (.inl hcost))

/-- The memory at the start of a program with the globals `gs`, of which `inits` are
`threadlocal`. -/
def Mem.ofGlobalsTls (σ : Placement) (gs : List (Array Byte × Nat × BlockKind)) :
    List (BlockId × Array Byte × Nat) → Mem
  | [] => Mem.ofGlobals σ gs
  | x :: inits => (Mem.ofGlobals σ gs).mainTls ((x :: inits).map (·.1)).toArray

/-- `main`'s instances of the `threadlocal` globals `inits`: each global's own block. It reduces to
`#[]` for a program with none. -/
def Mem.mainIds (inits : List (BlockId × Array Byte × Nat)) : Array (BlockId × BlockId) :=
  (inits.map fun x => (x.1, x.1)).toArray

theorem Mem.mainIds_eq (inits : List (BlockId × Array Byte × Nat)) :
    Mem.mainIds inits = (inits.map (·.1)).toArray.map fun k => (k, k) := by
  rw [List.map_toArray, List.map_map]; rfl

theorem Mem.ofGlobalsTls_eq (σ : Placement) (gs : List (Array Byte × Nat × BlockKind)) :
    ∀ inits, Mem.ofGlobalsTls σ gs inits = (Mem.ofGlobals σ gs).setTls 0 (Mem.mainIds inits)
  | [] => by
    have h := Mem.ofGlobals_threads σ gs
    show Mem.ofGlobals σ gs = (Mem.ofGlobals σ gs).setTls 0 #[]
    unfold Mem.setTls
    generalize Mem.ofGlobals σ gs = m at h ⊢
    cases m; subst h; rfl
  | _ :: _ => by rw [Mem.mainIds_eq]; rfl

/-- Only `main` is there at the start. -/
theorem Mem.ofGlobalsTls_size (σ : Placement) (gs : List (Array Byte × Nat × BlockKind))
    (inits : List (BlockId × Array Byte × Nat)) :
    (Mem.ofGlobalsTls σ gs inits).threads.size = 1 := by
  rw [Mem.ofGlobalsTls_eq, Mem.setTls_threads_size, Mem.ofGlobals_threads]; rfl

/-- **The start of `main` with a part of the globals** of a program with `threadlocal` globals: as
`FOwned.start_globals_own`, and `main`'s record lists its instances. -/
theorem FOwned.start_globals_ownTls {σ : Placement} {gs : List (Array Byte × Nat × BlockKind)}
    (hfit : Mem.GlobalsFit gs) {E K : FAssn} (hE : (Mem.ofGlobals σ gs).Knows E)
    (hK : (Mem.ofGlobals σ gs).Has K) {inits : List (BlockId × Array Byte × Nat)} {m : Mem}
    (hm : m = Mem.ofGlobalsTls σ gs inits) :
    ∃ rK rX, K rK ∧ Backdrop E rX ∧
      FOwned (Conc.upd (fun _ => rnil) 0 ⟨rK.heap, rK.know, rK.gh.add Ghost.plain⟩) rX
        { m with current := 0 } ∧
      m.threads = #[{ spawner := 0, joined := true, tls := Mem.mainIds inits }] ∧ m.atomics = #[] ∧
      m.waiters = #[] ∧ m.blocks.size = gs.length := by
  obtain ⟨rK, rX, hK, hX, ho, hth, hat, hq, hb⟩ := FOwned.start_globals_own hfit hE hK rfl
  subst hm
  rw [Mem.ofGlobalsTls_eq]
  exact ⟨rK, rX, hK, hX, ho.setTls 0 _, by simp only [Mem.setTls, hth]; rfl, hat, hq, hb⟩

/-- **The start of `main`** of a program with `threadlocal` globals: as `FOwned.start_globals`, and
`main`'s record lists its instances. -/
theorem FOwned.start_globalsTls {σ : Placement} {gs : List (Array Byte × Nat × BlockKind)}
    (hfit : Mem.GlobalsFit gs) {E : FAssn} (hE : (Mem.ofGlobals σ gs).Knows E)
    {inits : List (BlockId × Array Byte × Nat)} {m : Mem} (hm : m = Mem.ofGlobalsTls σ gs inits) :
    ∃ rX ids, Backdrop E rX ∧
      FOwned (Conc.upd (fun _ => rnil) 0 ⟨FHeap.empty, Know.none, Ghost.plain⟩) rX
        { m with current := 0 } ∧
      plain (Conc.upd (fun _ => rnil) 0 ⟨FHeap.empty, Know.none, Ghost.plain⟩ 0) ∧
      m.threads = #[{ spawner := 0, joined := true, tls := ids }] ∧ m.atomics = #[] ∧
      m.waiters = #[] ∧ m.blocks.size = gs.length := by
  obtain ⟨rX, hX, ho, hpl, hth, hat, hq, hb⟩ := FOwned.start_globals hfit hE rfl
  subst hm
  rw [Mem.ofGlobalsTls_eq]
  exact ⟨rX, _, hX, ho.setTls 0 _, hpl, by simp only [Mem.setTls, hth]; rfl, hat, hq, hb⟩

/-- A `StructSite` with `main`'s instances of the program's `threadlocal` globals (`Mem.mainIds`), for a
protocol that knows which ones `main`'s record lists. A client that runs on an implementation with
state in a `threadlocal` variable of `main` needs it (`IoFutexImpl.Ready`). -/
class TlsSite extends StructSite where
  tls : Array (BlockId × BlockId)

end Zig
