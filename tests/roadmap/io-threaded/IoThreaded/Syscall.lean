import IoThreaded.Slots
import ZigLean.Sep.Std.ThreadFutexPart

/-!
# The syscall registration of `Io.Threaded` (0.16.0, 0.17.1, Linux and macOS)

`Io.Threaded.Syscall.start` and `finish` as translated from std are the library's registration code
(`SyscallCode`). One text for all four translations.
-/

open Zig Zig.Conc Zig.Conc.Proto Zig.FAssn

namespace IoThreaded.Syscall

open IoThreaded.Slots

/-! ## The code of an unregistered thread -/

/-- The error union that `start` returns, in memory. -/
abbrev retEnc : Zig.Enc (Except Zig.ErrName Io_Threaded_Syscall) :=
  Zig.errorUnionEnc (⟨#["Canceled"], by decide, by decide⟩ : Zig.ErrorDomain) inferInstance

/-- The four stack blocks of `start`, one for each value that it returns by. -/
def push : MemM (Ptr × Ptr × Ptr × Ptr) := do
  let s₁ ← allocStack 16 8
  let s₂ ← allocStack 16 8
  let s₃ ← allocStack 16 8
  let s₄ ← allocStack 16 8
  pure (s₁, s₂, s₃, s₄)

/-- `.{ .thread = null }` through the return block `s`. -/
def idleAt (s : Ptr) : MemM (Except ErrName Io_Threaded_Syscall) := do
  let q ← errSetOk Io_Threaded_Syscall 8 s
  store (α := Option Ptr) 8 q none
  @load (Except ErrName Io_Threaded_Syscall) retEnc 8 s

/-- `start`'s code for a `null` `Thread.current`. -/
def init (x : Ptr × Ptr × Ptr × Ptr) : MemM (Except ErrName Io_Threaded_Syscall) := do
  let v ← idleAt x.1
  free x.2.2.2
  free x.2.2.1
  free x.2.1
  free x.1
  pure v

theorem start_eq : ∃ reg : Ptr × Ptr × Ptr × Ptr → Option Ptr →
    ConcM Tgt (Except ErrName Io_Threaded_Syscall), Io_Threaded_Syscall_start = (do
      let x ← ConcM.liftMem push
      let q ← ConcM.liftMem (tlsPtr 0)
      let v ← ConcM.liftMem (load (Option Ptr) 8 q)
      let c ← ConcM.liftMem (StateT.lift (optPtrIsSome v))
      if c then reg x v else ConcM.liftMem (init x)) := by
  refine ⟨fun x v => (?_ : Ptr → Ptr → Ptr → Ptr → Option Ptr → ConcM Tgt _)
    x.1 x.2.1 x.2.2.1 x.2.2.2 v, ?_⟩
  rotate_left
  · unfold Io_Threaded_Syscall_start push init idleAt
    simp only [fsym_norm, -Zig.Auto.optPtrIsSome_cases, StateT.run'_eq, bind_assoc, pure_bind,
      Norm.ite_bind, StateT.run_bind, StateT.run_get, StateT.run_pure]
    rfl

theorem push_threads (m : Mem) (x : Ptr × Ptr × Ptr × Ptr) (m' : Mem)
    (h : (push.run m).run = some (.ok (x, m'))) : m'.threads = m.threads := by
  unfold push at h
  obtain ⟨_, _, h₁, h⟩ := Proto.MemM.bind_ok h
  obtain ⟨_, _, h₂, h⟩ := Proto.MemM.bind_ok h
  obtain ⟨_, _, h₃, h⟩ := Proto.MemM.bind_ok h
  obtain ⟨_, _, h₄, h⟩ := Proto.MemM.bind_ok h
  cases h
  exact (allocStack_runFacts h₄).2.2.2.2.2.1.trans <| (allocStack_runFacts h₃).2.2.2.2.2.1.trans <|
    (allocStack_runFacts h₂).2.2.2.2.2.1.trans (allocStack_runFacts h₁).2.2.2.2.2.1

/-! ## Its proof -/

/-- The return block with its error code written. -/
def tagged : Array Byte := writeBytes (Array.replicate 16 .undef) 8 (Enc.encode (0 : BitVec 16))

/-- The return block with `.{ .thread = null }`. -/
def idleBytes : Array Byte := writeBytes tagged 0 (Enc.encode (none : Option Ptr))

theorem tagged_size : tagged.size = 16 := by with_unfolding_all rfl

theorem idleBytes_size : idleBytes.size = 16 := by with_unfolding_all rfl

theorem idleBytes_decode :
    @Enc.decode _ retEnc (idleBytes.extract 0 16) = pure (.ok { thread := none }) := by
  with_unfolding_all rfl

theorem idleAt_block {s : Ptr} {A : Nat} {b : BlockId} (hb : s.block = some b) (h0 : s.off = 0)
    (hA : A % 8 = 0) :
    FTTriple (up (bytesAt s A 16 .stack (Array.replicate 16 .undef)) ⋆ bext b 16 .stack) (idleAt s)
      (fun v => ⟪v = .ok { thread := none }⟫ ⋆
        (up (bytesAt s A 16 .stack idleBytes) ⋆ bext b 16 .stack)) := by
  have he : errSetOk Io_Threaded_Syscall 8 s = (do
      store (α := BitVec 16) 2 (s.add 8) 0
      ptrProject s (·.add (0 : Nat))) := by with_unfolding_all rfl
  have hs := tagged_size
  have htag : FTTriple (up (bytesAt s A 16 .stack (Array.replicate 16 .undef)) ⋆ bext b 16 .stack)
      (store (α := BitVec 16) 2 (s.add 8) 0)
      (fun _ => up (bytesAt s A 16 .stack tagged) ⋆ bext b 16 .stack) := by
    unfold tagged
    fsym
  have hstore : FTTriple (up (bytesAt s A 16 .stack tagged) ⋆ bext b 16 .stack)
      (store (α := Option Ptr) 8 s none)
      (fun _ => up (bytesAt s A 16 .stack idleBytes) ⋆ bext b 16 .stack) := by
    unfold idleBytes
    fsym
  have hload : FTTriple (up (bytesAt s A 16 .stack idleBytes) ⋆ bext b 16 .stack)
      (@load _ retEnc 8 s) (fun v => ⟪v = .ok { thread := none }⟫ ⋆
        (up (bytesAt s A 16 .stack idleBytes) ⋆ bext b 16 .stack)) := by
    letI := retEnc
    exact FTTriple.ofSeq (FTotalTriple.loadBlock hb (by decide)
      (by rw [idleBytes_size]; decide) idleBytes_decode (by rw [h0]; simpa using hA)).1
      (ThreadLocal.load (OwnsPtr.sepL (OwnsPtr.bytesAt_in rfl (Int.le_refl _)
        (by rw [idleBytes_size]; exact Nat.le_refl _))))
  unfold idleAt
  rw [he, bind_assoc]
  refine htag.bind fun _ => (FTTriple.ptrProjectAt hb (by decide) (by omega)).bind fun q =>
    FTTriple.lift fun hq => ?_
  rw [hq, Int.natCast_zero, Ptr.add_zero]
  exact hstore.bind fun _ => hload

theorem idleAt_part {P : BlockId → FAssn} {s : Ptr} :
    FTTriple (SPart 16 8 P s (Array.replicate 16 .undef)) (idleAt s)
      (fun v => ⟪v = .ok { thread := none }⟫ ⋆ SPart 16 8 P s idleBytes) :=
  FTTriple.ex fun _ => FTTriple.ex fun _ => FTTriple.lift fun ⟨hb, h0, hA⟩ =>
    (idleAt_block hb h0 hA).frame.post fun _ _ h => by
      obtain ⟨hv, h⟩ := sep_lift.mp (sep_assoc h)
      exact sep_lift.mpr ⟨hv, .of hb h0 hA h⟩

theorem push_init (t : ThreadId) (r : Res) (hp : stackPre 96 t r) :
    ∃ B : Ptr × Ptr × Ptr × Ptr → FAssn, (∀ b x r', idleCell b r → B x r' → idleCell b r') ∧
      FTTriple ((· = r) ⋆ cur t) push (fun x => B x ⋆ cur t) ∧
      ∀ x, FTTriple (B x ⋆ cur t) (init x)
        (fun v => (⟪v = .ok { thread := none }⟫ ⋆ (· = r)) ⋆ cur t) := by
  obtain ⟨T, E, hT, halloc, hfree, hheap⟩ :=
    stackPre.blocks (n := 16) (a := 8) (k := 4) (by decide) (by decide) hp
  let S (i : Nat) (q : Ptr) (bs : Array Byte) : FAssn := SPart 16 8 (E i) q bs
  let u : Array Byte := Array.replicate 16 .undef
  have ha : ∀ i, i < 4 → ∀ F : FAssn, FTTriple ((F ⋆ T i) ⋆ cur t) (allocStack 16 8)
      (fun q => ((F ⋆ S i q u) ⋆ T (i + 1)) ⋆ cur t) := fun i hi F => by
    rw [show ((F ⋆ T i) ⋆ cur t) = ((T i ⋆ cur t) ⋆ F) by ac_rfl]
    refine ((halloc i hi).frame (R := F)).post fun q r h => ?_
    rwa [show (((F ⋆ S i q u) ⋆ T (i + 1)) ⋆ cur t) = (((S i q u ⋆ T (i + 1)) ⋆ cur t) ⋆ F)
      by ac_rfl]
  have hf : ∀ i q bs, bs.size = 16 → ∀ F : FAssn, FTTriple (((F ⋆ S i q bs) ⋆ T (i + 1)) ⋆ cur t)
      (free q) (fun _ => (F ⋆ T i) ⋆ cur t) := fun i q bs hbs F => by
    rw [show (((F ⋆ S i q bs) ⋆ T (i + 1)) ⋆ cur t) = (((S i q bs ⋆ T (i + 1)) ⋆ cur t) ⋆ F)
      by ac_rfl]
    refine ((hfree i q bs hbs).frame (R := F)).post fun _ r h => ?_
    rwa [show ((F ⋆ T i) ⋆ cur t) = ((T i ⋆ cur t) ⋆ F) by ac_rfl]
  refine ⟨fun x => (((S 0 x.1 u ⋆ S 1 x.2.1 u) ⋆ S 2 x.2.2.1 u) ⋆ S 3 x.2.2.2 u) ⋆ T 4,
    ?_, ?_, fun x => ?_⟩
  · rintro b x r' hb ⟨r₁, r₂, hd, rfl, -, h⟩
    exact hb.of_sub (x := r₁) (by rw [← hheap 4 r₂ h]; exact FHeap.union_comm hd)
      (by rw [← hheap 4 r₂ h]; exact hd.symm)
  · unfold push
    rw [← hT]
    exact (halloc 0 (by decide)).bind fun _ => (ha 1 (by decide) _).bind fun _ =>
      (ha 2 (by decide) _).bind fun _ => (ha 3 (by decide) _).bind fun _ => FTTriple.ret _
  · unfold init
    let F : FAssn := ((S 1 x.2.1 u ⋆ S 2 x.2.2.1 u) ⋆ S 3 x.2.2.2 u) ⋆ (T 4 ⋆ cur t)
    rw [show (((((S 0 x.1 u ⋆ S 1 x.2.1 u) ⋆ S 2 x.2.2.1 u) ⋆ S 3 x.2.2.2 u) ⋆ T 4) ⋆ cur t) =
      (S 0 x.1 u ⋆ F) by unfold F; ac_rfl]
    refine (idleAt_part.frame (R := F)).bind fun v => ?_
    rw [sep_assoc_eq]
    refine FTTriple.lift fun hv => ?_
    rw [show (S 0 x.1 idleBytes ⋆ F) = (((((S 0 x.1 idleBytes ⋆ S 1 x.2.1 u) ⋆ S 2 x.2.2.1 u) ⋆
      S 3 x.2.2.2 u) ⋆ T 4) ⋆ cur t) by unfold F; ac_rfl]
    refine (hf 3 _ _ (by simp [u]) _).bind fun _ => (hf 2 _ _ (by simp [u]) _).bind fun _ =>
      (hf 1 _ _ (by simp [u]) _).bind fun _ => (hfree 0 _ _ idleBytes_size).bind fun _ =>
      FTTriple.ret' _ fun r h => ?_
    rw [hT] at h
    exact sep_mono_left (fun _ h => sep_lift.mpr ⟨hv, h⟩) h

/-- **`Syscall.start` and `finish` of `Io.Threaded` are the library's registration code**: the
`threadlocal` `Thread.current` is global `0`. -/
def code : SyscallCode Tgt where
  key := 0
  Sc := Io_Threaded_Syscall
  idle := { thread := none }
  start := Io_Threaded_Syscall_start
  finish := Io_Threaded_Syscall_finish
  finish_idle := by unfold Io_Threaded_Syscall_finish; rfl
  room := 96
  X := Ptr × Ptr × Ptr × Ptr
  push := push
  init := init
  start_eq := start_eq
  push_threads := push_threads
  push_init := push_init

end IoThreaded.Syscall
