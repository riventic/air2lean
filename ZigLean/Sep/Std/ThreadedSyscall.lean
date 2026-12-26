import ZigLean.Sep.Atomic.Atomic
import ZigLean.Sep.Thread.StackPart
import ZigLean.Sep.Thread.ThreadTls

/-!
# The registration of a cancelable syscall of `Io.Threaded` (`Syscall.start`, `Syscall.finish`)

A wait of `Io.Threaded` that a cancelation request can end registers its thread first:
`Syscall.start` reads the `threadlocal` `Thread.current` and, for a thread that `Io.Threaded`
started, changes that thread's shared status word. A thread that `Io.Threaded` did not start (the
main thread, a `std.Thread`) has `null` there: `start` changes nothing and `finish` does nothing,
so no request reaches such a thread.

* `SyscallCode`: the code of the two functions in a program's translation, as data.
* `SyscallCode.Ready`: the running thread's `Thread.current` is `null` in its own part. It is what
  the cancelable futex wait asks of its caller (`IoFutexImpl.Ready`, `ThreadFutexCancel.lean`).
* `SyscallCode.start_wp`: `start` at such a state, for every protocol that lets the thread step on
  its own part: it gives the unregistered syscall and the part comes back exactly.
* `SyscallCode.ready_of_tlsEnter`: std's thread start establishes `Ready`.

A registered thread is outside this contract: its `start` and `finish` change a word that the
canceling thread shares, which is no step on the thread's part.
-/

namespace Zig

open FAssn Conc Conc.Proto

/-! ## Reads that keep the part -/

/-- **A step that changes no block and no atomic location gives the part back exactly**, next to
what its triple says of the value. -/
theorem FTTriple.keep {α : Type} {r₀ : Res} {c : MemM α} {Q : α → FAssn}
    (h : FTTriple (· = r₀) c Q)
    (hk : ∀ m a m', (c.run m).run = some (.ok (a, m')) →
      m'.blocks = m.blocks ∧ m'.atomics = m.atomics ∧ MemAuth.Keep m m') :
    FTTriple (· = r₀) c (fun a r => (∃ r', Q a r') ∧ r = r₀) := by
  rintro m r rF hh rfl hc ho
  have hx := h m r rF hh rfl hc ho
  match hrun : (c.run m).run with
  | none => trivial
  | some (.error e) => rw [hrun] at hx; exact hx
  | some (.ok (a, m')) =>
    rw [hrun] at hx
    obtain ⟨r', -, hq, hc', -, hs⟩ := hx
    obtain ⟨hb, ha, hka⟩ := hk m a m' hrun
    have hh' := Holds.congrMem hb ha hh hka
    exact ⟨r, hh', ⟨⟨r', hq⟩, rfl⟩, hc', owns_step hh ho hs (Mem.NoRevive.of_blocks hb).revivesOwned
      hh', hs⟩

/-- **A load at bytes of the part gives the part back exactly.** -/
theorem FTTriple.load_keep {T : Type} [Enc T] {al : Nat} {p : Ptr} {r₀ : Res} {Q : T → FAssn}
    (h : FTTriple (· = r₀) (Zig.load T al p) Q) :
    FTTriple (· = r₀) (Zig.load T al p) (fun a r => (∃ r', Q a r') ∧ r = r₀) :=
  h.keep fun m a m' hr => by
    obtain ⟨b, blk, o, -, -, -, rfl⟩ := load_ok hr
    unfold Mem.readAt
    split <;> exact ⟨rfl, rfl, MemAuth.Keep.of_blocks rfl rfl rfl rfl⟩

/-! ## `Thread.current` -/

/-- The `threadlocal` `?*Thread` in the block `b` is `null`, somewhere in the part. -/
def idleCell (b : BlockId) : FAssn :=
  up (pts ⟨some b, 0⟩ 8 (none : Option Ptr)) ⋆ fun _ => True

theorem idleCell.of_pts {b : BlockId} {r : Res} (h : up (pts ⟨some b, 0⟩ 8 (none : Option Ptr)) r) :
    idleCell b r :=
  ⟨r, rnil, fun _ => .inr rfl, (rsum_rnil r).symm, h, trivial⟩

/-- Only the part's bytes matter. -/
theorem idleCell.of_sub {b : BlockId} {r r' x : Res} (h : idleCell b r)
    (hr : r'.heap = r.heap ∪ x.heap) (hd : FHeap.Disjoint r.heap x.heap) : idleCell b r' := by
  obtain ⟨r₁, r₂, hd₁, rfl, hu, -⟩ := h
  have hd₂ := FHeap.disjoint_union_left.mp hd
  refine ⟨r₁, ⟨r₂.heap ∪ x.heap, r'.know, r'.gh⟩, FHeap.disjoint_union_right.mpr ⟨hd₁, hd₂.1⟩, ?_,
    hu, trivial⟩
  show r' = ⟨r₁.heap ∪ (r₂.heap ∪ x.heap), r₁.know.union r'.know, r₁.gh.add r'.gh⟩
  rw [hu.2.1, hu.2.2, Know.none_union, Ghost.unit_add, ← FHeap.union_assoc]
  exact congrArg (fun h => (⟨h, r'.know, r'.gh⟩ : Res)) hr

/-- The read of a `null` `Thread.current`. -/
theorem idleCell.load {b : BlockId} {r : Res} (h : idleCell b r) :
    FTTriple (· = r) (Zig.load (Option Ptr) 8 ⟨some b, 0⟩) (fun v r' => v = none ∧ r' = r) := by
  obtain ⟨r₁, r₂, hd₁, rfl, hu, -⟩ := h
  have hl : FTTriple (up (pts ⟨some b, 0⟩ 8 (none : Option Ptr)))
      (Zig.load (Option Ptr) 8 ⟨some b, 0⟩)
      (fun v => ⟪v = none⟫ ⋆ up (pts ⟨some b, 0⟩ 8 (none : Option Ptr))) := by
    fsym
  refine (FTTriple.load_keep ((hl.frame (R := fun _ => True)).pre fun _ h =>
    ⟨r₁, r₂, hd₁, h, hu, trivial⟩)).post ?_
  rintro v _ ⟨⟨_, _, _, _, _, hv, _⟩, rfl⟩
  exact ⟨(sep_lift.mp hv).1, rfl⟩

/-! ## The code -/

/-- `Syscall.start` and `Syscall.finish` in a program's generated code: what every version's
translation of them must be on a thread whose `Thread.current` is `null`. The equation is between
programs, so the start's locals and exits are the translation's own, and so is the code of a
registered thread (`reg`). -/
structure SyscallCode (Tgt : Type) where
  /-- The `threadlocal` `Thread.current`, by the block of its start value. -/
  key : BlockId
  /-- `Io.Threaded.Syscall`, and its value without a thread. -/
  Sc : Type
  idle : Sc
  start : ConcM Tgt (Except ErrName Sc)
  finish : Sc → ConcM Tgt Unit
  finish_idle : finish idle = pure ()
  /-- The stack blocks of `start`: what they charge, their push, and what the code for `null` does
  with them, which gives the unregistered syscall and frees them. -/
  room : Nat
  X : Type
  push : MemM X
  init : X → MemM (Except ErrName Sc)
  start_eq : ∃ reg : X → Option Ptr → ConcM Tgt (Except ErrName Sc), start = (do
    let x ← ConcM.liftMem push
    let q ← ConcM.liftMem (tlsPtr key)
    let v ← ConcM.liftMem (load (Option Ptr) 8 q)
    let c ← ConcM.liftMem (StateT.lift (optPtrIsSome v))
    if c then reg x v else ConcM.liftMem (init x))
  push_threads : ∀ m x m', (push.run m).run = some (.ok (x, m')) → m'.threads = m.threads
  push_init : ∀ (t : ThreadId) (r : Res), stackPre room t r → ∃ B : X → FAssn,
    (∀ b x r', idleCell b r → B x r' → idleCell b r') ∧
    FTTriple ((· = r) ⋆ cur t) push (fun x => B x ⋆ cur t) ∧
    ∀ x, FTTriple (B x ⋆ cur t) (init x) (fun v => (⟪v = .ok idle⟫ ⋆ (· = r)) ⋆ cur t)

namespace SyscallCode

variable {Tgt : Type} (S : SyscallCode Tgt)

/-- **Thread `t` is not registered with `Io.Threaded`**: its `Thread.current` is `null`, and it has
the variable in its part `r`. -/
def Ready (t : ThreadId) (r : Res) (m : Mem) : Prop :=
  ∃ b, m.tlsInstance t S.key = some b ∧ idleCell b r

theorem Ready.of_threads {t : ThreadId} {r r' : Res} {m m' : Mem} (h : S.Ready t r m)
    (hth : m'.threads = m.threads) (hr : ∀ b, idleCell b r → idleCell b r') : S.Ready t r' m' :=
  let ⟨b, hb, hc⟩ := h
  ⟨b, (Mem.tlsInstance_of_threads hth t S.key).trans hb, hr b hc⟩

variable {γ : Type} {P : Proto Tgt γ} {t : ThreadId} {G : ThreadId → γ} {m : Mem} {n : Nat}

/-- **`Syscall.start` of a thread that is not registered** (`Ready`), for every protocol that lets
the thread step on its part `r` at the states `put r` (`IoFutexImpl.waitSched_wp`'s premise): it
gives the unregistered syscall, and the part comes back. -/
theorem start_wp {put : Res → γ} {r : Res} (hcur : m.current = t) (hpre : stackPre S.room t r)
    (hrdy : S.Ready t r m) (hi : P.inv (upd G t (put r)) m)
    (hpart : ∀ {α : Type} {x : MemM α} {Pa : FAssn} {Qa : α → FAssn} {r : Res}
      {G₁ : ThreadId → γ} {m₁ : Mem} {d : Nat} {Q₁ : α → (ThreadId → γ) → Mem → Nat → Prop},
      FTTriple (Pa ⋆ Zig.cur t) x (fun a => Qa a ⋆ Zig.cur t) → m₁.current = t → Pa r →
      P.inv (upd G₁ t (put r)) m₁ →
      (∀ a m' r', (x.run m₁).run = some (.ok (a, m')) → Qa a r' → m'.current = t →
        P.inv (upd G₁ t (put r')) m' → Q₁ a G₁ m' d) →
      P.WP t (ConcM.liftMem x : ConcM Tgt α) Q₁ G₁ m₁ d)
    {Q : Except ErrName S.Sc → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ m', m'.current = t → P.inv (upd G t (put r)) m' → Q (.ok S.idle) G m' n) :
    P.WP t S.start Q G m n := by
  obtain ⟨B, hsub, hpush, hinit⟩ := S.push_init t r hpre
  obtain ⟨b, htl, hcell⟩ := hrdy
  obtain ⟨_, hstart⟩ := S.start_eq
  rw [hstart]
  refine WP.bind (hpart hpush hcur rfl hi fun x m₁ r₁ hr hB hc₁ hi₁ => ?_)
  have htl₁ : m₁.tlsInstance m₁.current S.key = some b := by
    rw [hc₁, Mem.tlsInstance_of_threads (S.push_threads _ _ _ hr)]; exact htl
  refine WP.bind (WP.liftMem_tlsPtr htl₁ (WP.bind (hpart (hsub b x r₁ hcell hB).load.frame hc₁ rfl hi₁
    fun v m₂ r₂ _ hq hc₂ hi₂ => ?_)))
  obtain ⟨rfl, rfl⟩ := hq
  refine WP.bind (show P.WP t (pure false) _ G m₂ n from WP.pure' ?_)
  exact hpart (hinit x) hc₂ hB hi₂ fun v m₃ r₃ _ hq hc₃ hi₃ => by
    obtain ⟨rfl, rfl⟩ := sep_lift.mp hq
    exact h m₃ hc₃ hi₃

end SyscallCode

/-! ## Threads that are not registered -/

/-- The new instances of a thread start hold the start value of each `threadlocal` global. -/
theorem tlsOwn_find {key : BlockId} {bs : Array Byte} {a : Nat} :
    ∀ {inits : List (BlockId × Array Byte × Nat)} {ids : List (BlockId × BlockId)} {r : Res},
      tlsOwn inits ids r → inits.find? (·.1 == key) = some (key, bs, a) →
      ∃ b, ids.find? (·.1 == key) = some (key, b) ∧ (tlsInst b bs a ⋆ fun _ => True) r
  | [], _, _, _, hf => nomatch hf
  | (k, bs', a') :: rest, (k', b) :: ids, r, h₀, hf => by
    obtain ⟨hkk, h⟩ := sep_lift.mp h₀
    clear h₀
    subst hkk
    simp only [List.find?_cons] at hf ⊢
    split at hf
    · simp only [Option.some.injEq, Prod.mk.injEq] at hf
      obtain ⟨rfl, rfl, rfl⟩ := hf
      exact ⟨b, by simp, sep_mono_right (fun _ _ => trivial) h⟩
    · obtain ⟨r₁, r₂, hd, rfl, h₁, h₂⟩ := h
      obtain ⟨b', hb', r₃, r₄, hd', rfl, h₃, -⟩ := tlsOwn_find h₂ hf
      refine ⟨b', hb', ?_⟩
      have : ((tlsInst b bs' a' ⋆ (tlsInst b' bs a ⋆ fun _ => True))) (rsum r₁ (rsum r₃ r₄)) :=
        ⟨r₁, _, hd, rfl, h₁, r₃, r₄, hd', rfl, h₃, trivial⟩
      rw [show (tlsInst b bs' a' ⋆ (tlsInst b' bs a ⋆ fun _ => True)) =
        (tlsInst b' bs a ⋆ (tlsInst b bs' a' ⋆ fun _ => True)) by ac_rfl] at this
      exact sep_mono_right (fun _ _ => trivial) this

/-- **std's thread start leaves the thread unregistered**: after `tlsEnter` (`main`'s start and the
start of every spawned thread), whose variables' start values have a `null` `Thread.current`, the
thread is ready for a cancelable wait with its part (`WP.liftMem_tlsEnter_fowned`'s post). -/
theorem SyscallCode.ready_of_tlsEnter {Tgt : Type} (S : SyscallCode Tgt)
    {inits : List (BlockId × Array Byte × Nat)} {ids : Array (BlockId × BlockId)} {R : FAssn}
    {r : Res} {t : ThreadId} {m : Mem} {a : Nat}
    (hf : inits.find? (·.1 == S.key) = some (S.key, Enc.encode (none : Option Ptr), a)) (ha : 8 ∣ a)
    (ht : t < m.threads.size) (h : (R ⋆ tlsOwn inits ids.toList) r) :
    S.Ready t r (m.setTls t ids) := by
  obtain ⟨r₁, r₂, hd, rfl, -, h₂⟩ := h
  obtain ⟨b, hb, hi⟩ := tlsOwn_find h₂ hf
  refine ⟨b, ?_, idleCell.of_sub (r := r₂) (x := r₁) ?_ (FHeap.union_comm hd) hd.symm⟩
  · rw [Mem.tlsInstance_toList, Mem.tlsOf_setTls _ _ _ _ ht, ite_eq_left rfl, hb]; rfl
  · obtain ⟨r₃, r₄, hd', rfl, ⟨A, h₃⟩, h₄⟩ := hi
    obtain ⟨⟨-, hA⟩, r₅, r₆, hd₅, rfl, h₅, -⟩ := sep_lift.mp h₃
    exact sep_mono_right (fun _ _ => trivial) (sep_assoc (Q := fun _ => True) (R := fun _ => True)
      ⟨_, r₄, hd', rfl, ⟨r₅, r₆, hd₅, rfl, ⟨⟨A, _, _, _,
        Nat.mod_eq_zero_of_dvd (Nat.dvd_trans ha (Nat.dvd_of_mod_eq_zero hA)),
        LawfulEnc.size_encode _, LawfulEnc.decode_encode _, h₅.1, by decide⟩, h₅.2⟩, trivial⟩, h₄⟩)

end Zig
