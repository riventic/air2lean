import ZigLean.Sep.Thread.ThreadCall
import ZigLean.Sep.Thread.ThreadTls
import ZigLean.Sep.Fsym.AutoAll

/-!
# A contract of a function that reads a `threadlocal` (`FTotalTriple.tlsPtr`)

`cur t ⋆ tlsRec t ids`: thread `t` runs, and its instances are `ids`. A function on these fragments
and on the instance's bytes has a contract, sequential and concurrent (across a stop); a client calls
it by the contract; and the program's start gives `main` the fragments (`main_run`). Without the
running thread's own fragment there is no contract (`tlsPtr_no_contract`), and another thread's
fragment does not help (`other_thread_no_contract`, with a memory that has it,
`other_thread_memory`).
-/

namespace SepAuto.TlsPtr

open Zig Zig.FAssn Zig.Conc

/-- `counter += 1` on a `threadlocal var counter: u32` with the key `key`; the old value. -/
def bump (key : BlockId) : MemM (BitVec 32) := do
  let p ← tlsPtr key
  let v ← load (BitVec 32) 4 p
  store 4 p (v + 1)
  pure v

variable {t : ThreadId} {key b : BlockId} {ids : Array (BlockId × BlockId)} {v : BitVec 32}

/-- **The contract**: `t`'s own instance goes up. -/
theorem bump_spec (hk : (ids.toList.find? (·.1 == key)).map (·.2) = some b) :
    FTotalTriple (cur t ⋆ (tlsRec t ids ⋆ up (pts ⟨some b, 0⟩ 4 v))) (bump key)
      (fun r => ⟪r = v⟫ ⋆ (cur t ⋆ (tlsRec t ids ⋆ up (pts ⟨some b, 0⟩ 4 (v + 1))))) := by
  unfold bump
  fsym

/-- **A client calls it by its contract**, twice. -/
theorem twice (hk : (ids.toList.find? (·.1 == key)).map (·.2) = some b) :
    FTotalTriple (cur t ⋆ (tlsRec t ids ⋆ up (pts ⟨some b, 0⟩ 4 v))) (bump key >>= fun _ => bump key)
      (fun r => ⟪r = v + 1⟫ ⋆ (cur t ⋆ (tlsRec t ids ⋆ up (pts ⟨some b, 0⟩ 4 (v + 1 + 1))))) := by
  fsym [bump_spec hk]

/-- An increment, a stop, and a read. -/
def bumpStop {Tgt : Type} (key : BlockId) : ConcM Tgt (BitVec 32) := do
  let _ ← ConcM.liftMem (bump key)
  ConcM.yield
  let p ← ConcM.liftMem (tlsPtr key)
  ConcM.liftMem (load (BitVec 32) 4 p)

/-- **Across a stop**: other threads run between the increment and the second read, and `t`'s instance is
the same one. -/
theorem stop {Tgt : Type} (hk : (ids.toList.find? (·.1 == key)).map (·.2) = some b) :
    CTriple (cur t ⋆ (tlsRec t ids ⋆ up (pts ⟨some b, 0⟩ 4 v))) (bumpStop (Tgt := Tgt) key)
      (fun r => ⟪r = v + 1⟫ ⋆ (cur t ⋆ (tlsRec t ids ⋆ up (pts ⟨some b, 0⟩ 4 (v + 1))))) := by
  unfold bumpStop
  fsym [bump_spec hk]

/-- The globals of a program with `threadlocal var counter: u32 = 7`. -/
abbrev gs : List (Array Byte × Nat × BlockKind) := [(Enc.encode (7 : BitVec 32), 4, .global)]

/-- **The program's start gives `main` its fragments**: the two increments of `main` return, with 8. -/
theorem main_run (σ : Placement) :
    ∃ m', (bump 0 >>= fun _ => bump 0).run ((Mem.ofGlobals σ gs).mainTls #[0]) = pure (8, m') := by
  have hp {A B C D E : FAssn} {r : Res} (h : ((A ⋆ (B ⋆ C) ⋆ D) ⋆ E) r) : ((E ⋆ (A ⋆ B)) ⋆ (C ⋆ D)) r :=
    ac_cast h (by ac_rfl)
  have ht := ((twice (t := 0) (key := 0) (b := 0) (ids := #[0].map fun k => (k, k)) (v := 7) (by simp)).frame
    (R := fun _ => True)).conseq
      (P' := (tlsRec 0 (#[0].map fun k => (k, k)) ⋆ globals gs ⋆ plain) ⋆ cur 0) (Q' := fun r => ⟪r = 8⟫ ⋆ fun _ => True)
      (fun _ h => sep_mono_right (fun _ _ => trivial) (hp (sep_mono_left (fun _ h => sep_mono_right
        (fun _ h => sep_mono_left (fun _ h => globals_pts (gs := gs) (j := 0) (a := 4) (K := .global) rfl
          (LawfulEnc.size_encode _) (LawfulEnc.decode_encode (7 : BitVec 32)) (by decide) (by decide) h) h) h) h)))
      fun _ _ h => let ⟨e, _⟩ := sep_lift.mp (sep_assoc h); sep_lift.mpr ⟨e, trivial⟩
  obtain ⟨r, m', r', hr, -, hq, -⟩ := ht.run_init_tls σ gs
    (by simp [Mem.GlobalsFit, gs, LawfulEnc.size_encode_u32])
    (by intro g hg; simp at hg; subst hg; rfl) #[0]
  obtain ⟨rfl, -⟩ := sep_lift.mp hq
  exact ⟨m', hr⟩

/-! ## No contract without the running thread's fragment -/

/-- **A call that begins with a read of a `threadlocal` meets no contract** whose precondition a memory
satisfies without a fragment of the running thread's instances: the same resources fit the memory whose
record lists none, and there `tlsPtr` is `.illegal`. -/
theorem tlsPtr_no_contract {Tgt α : Type} {P : FAssn} {Q : α → FAssn} {f : Ptr → ConcM Tgt α} {m : Mem}
    {r rF : Res} (hh : Holds m r rF) (hp : P r) (hc : m.FConc) (ho : m.OwnsRes m.current r)
    (ht : m.current < m.threads.size) (h0 : ∀ p, (r.gh.add rF.gh).env ⟨.tls m.current, p⟩ = 0) :
    ¬ CTriple P (ConcM.liftMem (tlsPtr key) >>= f) Q := by
  intro h
  have hr := h 0 (m.setTls m.current #[]) r rF
    (hh.envChange (.tls m.current) #[] rfl (hh.ghost.2.2.2.putEnv_free (.tls m.current) #[] h0 ht)) hp hc ho
  have hn : (m.setTls m.current #[]).tlsInstance (m.setTls m.current #[]).current key = none := by
    show (((m.setTls m.current #[]).tlsOf m.current).find? _).map _ = none
    rw [Mem.tlsOf_setTls _ _ _ _ ht, ite_eq_left rfl]; rfl
  have e : (tlsPtr key).run (m.setTls m.current #[]) = throw .illegal := by
    simp only [tlsPtr, StateT.run_bind, StateT.run_get, pure_bind, hn]; rfl
  have e' : (ConcM.liftMem (tlsPtr key) >>= f : ConcM Tgt α) 0 (m.setTls m.current #[]) =
      .leaf (some (.error .illegal)) := by
    show CoN.bind (.leaf ((tlsPtr key).run (m.setTls m.current #[]))) _ = _
    rw [e]; rfl
  rw [e'] at hr
  cases CTriple.Run.error_iff.mp hr

/-- `cur t ⋆ tlsRec u ids` holds no fragment of `t`'s instances, for `u ≠ t`. -/
theorem other_env {u : ThreadId} (hu : u ≠ t) {r : Res} (h : (cur t ⋆ tlsRec u ids) r) (p) :
    r.gh.env ⟨.tls t, p⟩ = 0 := by
  obtain ⟨r₁, r₂, -, rfl, ⟨-, -, g1⟩, -, -, g2⟩ := h
  rw [Ghost.add_env, g1, g2]
  show 0 + EnvCell.one _ _ = 0
  rw [EnvCell.one_ne fun e => hu (by cases e; rfl)]

/-- **Another thread's fragment is refused**: `u`'s instances say nothing of the pointer that `t`
gets. -/
theorem other_thread_no_contract {Tgt α : Type} {Q : α → FAssn} {f : Ptr → ConcM Tgt α} {m : Mem} {r : Res}
    {u : ThreadId} (hu : u ≠ t) (hh : Holds m r ⟨FHeap.empty, Know.none, Ghost.unit⟩)
    (hp : (cur t ⋆ tlsRec u ids) r) (hc : m.FConc) (ho : m.OwnsRes m.current r)
    (ht : t < m.threads.size) :
    ¬ CTriple (cur t ⋆ tlsRec u ids) (ConcM.liftMem (tlsPtr key) >>= f) Q := by
  obtain rfl : m.current = t := hh.current hp
  exact tlsPtr_no_contract hh hp hc ho ht fun p => by
    rw [Ghost.add_unit]; exact other_env hu hp p

/-- **Such a memory exists**: `main` spawned thread `1`, which registered an instance, and `main` runs and
knows it. `main` has no contract for a read of the `threadlocal` from that. -/
theorem other_thread_memory (σ : Placement) {Tgt α : Type} {Q : α → FAssn} {f : Ptr → ConcM Tgt α} :
    ¬ CTriple (cur 0 ⋆ tlsRec 1 #[(key, b)]) (ConcM.liftMem (tlsPtr key) >>= f) Q := by
  let m₀ : Mem := Mem.ofGlobals σ []
  let m : Mem := { m₀ with
    threads := m₀.threads.push { spawner := 0, joined := false, tls := #[(key, b)] }
    clocks := m₀.clocks.push m₀.clocks[0]! }
  have hs : m₀.FSeq := Mem.init_fseq σ [] (by simp [Mem.GlobalsFit])
  have h0 : Holds m ⟨FHeap.empty, Know.none, Ghost.unit⟩ ⟨FHeap.empty, Know.none, Ghost.unit⟩ := by
    have hb : m.blocks = #[] := Array.eq_empty_of_size_eq_zero (by simpa using Mem.ofGlobals_size σ [])
    have h := holds_exts (m := m) (h := FHeap.empty) (k := Know.none) (E := fun _ => none)
      ⟨fun l => by simp [Mem.heap, hb, FHeap.empty], fun _ _ h => by cases h⟩ (fun _ h => h.elim) (exts_true fun _ _ _ h => by cases h)
      (Mem.noStack_of_stacks rfl)
    rwa [Ghost.exts_none] at h
  have h1 := (h0.see (k := .tls 1) (v := #[(key, b)]) id (.inr rfl)).addCur fun v => by simp [Ghost.envAt]
  exact other_thread_no_contract (by decide) h1
    (sep_comm (sep_cur_intro (R := tlsRec 1 #[(key, b)]) ⟨rfl, rfl, by simp⟩))
    ⟨by show 0 < (m₀.clocks.push _).size; simp, hs.2.1, hs.2.2⟩ (.of_owns fun e he => by simp [m, m₀] at he)
    (by show 0 < (m₀.threads.push _).size; simp)

/-! ## In a protocol -/

section Protocol

open Proto

variable {Tgt γ : Type} {P : Proto Tgt γ} {G : ThreadId → γ} {m : Mem} {n : Nat} {own : ThreadId → Res}
  {rO : Res} {Q : BitVec 32 → (ThreadId → γ) → Mem → Nat → Prop}

/-- **A thread calls `stop` by its contract**, in any protocol whose invariant keeps the parts: other
threads run at the stop, and no part holds `cur t` then. -/
theorem call_stop {res : γ → Res} {set : γ → Res → γ} (hcost : P.cost = none)
    (hres : ∀ g r, res (set g r) = r)
    (hinv : ∀ G m, P.inv G m → t < m.threads.size ∧ ∃ rO, FOwned (fun u => res (G u)) rO m)
    (hloc : ∀ G m m' rO rR r', P.inv G m → sepN m.threads.size (partsBut (fun u => res (G u)) t) rR →
      FOwned (upd (fun u => res (G u)) t r') rO m' →
      FStepIn (rsum rR rO).owned { m with current := t } m' ((rsum rR rO).shared.inter (res (G t)).shared) →
      P.inv (upd G t (set (G t) r')) m')
    (hk : (ids.toList.find? (·.1 == key)).map (·.2) = some b) (hi : P.inv G m) (hc : m.current = t)
    (hp : (tlsRec t ids ⋆ up (pts ⟨some b, 0⟩ 4 v)) (res (G t))) :
    P.WP t (bumpStop key) (fun r _ _ _ => r = v + 1) G m n :=
  WP.call_fownedCur (Qa := fun r => ⟪r = v + 1⟫ ⋆ (tlsRec t ids ⋆ up (pts ⟨some b, 0⟩ 4 (v + 1))))
    ((stop hk).conseq (fun _ h => sep_comm h) fun _ _ h => ac_cast h (by ac_rfl)) hcost hres hinv hloc
    (fun _ _ _ _ _ _ _ _ _ _ _ _ hq => (sep_lift.mp hq).1) hi hc hp

/-- **A thread that starts reads its own instance** by the fragment that its start gives it. -/
theorem start_read (hpart : P.Partial) (ho : FOwned own rO m) (hc : m.current = t) (htl : t < m.threads.size)
    (hp : emp (own t)) (h0 : m.tlsOf t = #[]) {Q : Ptr → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ b m', m'.tlsOf t = #[(key, b)] → Q ⟨some b, 0⟩ G m' n) :
    P.WP t (ConcM.liftMem (tlsEnter [(key, Enc.encode (7 : BitVec 32), 4)]) >>= fun _ =>
      ConcM.liftMem (tlsPtr key) : ConcM Tgt Ptr) Q G m n := by
  refine WP.bind (WP.liftMem_tlsEnter_known (by simp [LawfulEnc.size_encode_u32]) ho hc htl hp h0
    (fun ids m' r' ho' hq hc' hsz hid => ?_) hpart)
  obtain ⟨r₁, r₂, hd, e, h1, r₃, r₄, hd', e', h3, h4⟩ := id hq
  obtain ⟨b, hb, -⟩ := tlsOwn_one h4
  obtain rfl : ids = #[(key, b)] := by cases ids; simp_all
  exact WP.liftMem_tlsPtr_fowned ho' hc' (hsz ▸ htl) (by rw [upd_self]; exact hq) (by simp) (h b m' hid)

end Protocol

end SepAuto.TlsPtr
