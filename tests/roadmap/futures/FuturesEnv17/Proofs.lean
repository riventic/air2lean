import ZigLean.Env.Linux
import ZigLean.Sep.Thread.Future
import ZigLean.Sep.Fsym.AutoAll
import FuturesEnv17.Gen

/-!
# C08: an environment operation in a future's task

`FuturesEnv17.Gen` is `futures_env.zig`, translated from AIR with `os.linux.read` bound to the
host model (ENV-03, `ZigLean/Env/Linux.lean`). `awaitRead` starts a task that reads one byte into
the parent's buffer and awaits it. The file of the Zig 0.17.1 translation is written; the file of
the 0.16.0 translation is the same text with that version's names (`scripts/fixtures.py instance`,
`check.sh`).

The host is any one that meets ENV-01's contract. The parent owns the host fragment `hostOwn H`
and its buffer, hands both to the task at the spawn (`Cap`) and gets them back at the join
(`Done`), so the walk of the task's body is the sequential host rules
(`ZigLean/Sep/Os/EnvHost.lean`) in a thread (`EnvHostThread.lean`). The strict future protocol
(`FutureS.proto`) then gives the result of every schedule:

* `awaitRead_result`: what `awaitRead` returns is the host's answer to one read of one byte
  (`awaited`): the byte, end of stream, or the error's Zig name. The host is asked exactly once,
  and no block is left.
* `awaitRead_safe`: no schedule faults, whatever the host answers.
-/

open Zig Zig.Conc Zig.Conc.Proto Zig.FAssn Zig.Env Zig.Env.Linux

namespace FuturesEnv17.Proofs

open FutureS

/-! ## The task -/

theorem errno_err (e : IoError) :
    os_linux_errno__anon_e364564323c2 (errReturn e) = pure ⟨BitVec.ofNat 16 (errno e)⟩ := by
  cases e <;> rfl

theorem errno_ok (n : Nat) (h1 : n < 2 ^ 63) :
    os_linux_errno__anon_e364564323c2 (BitVec.ofNat 64 n) = pure os_linux_E__enum_1.SUCCESS := by
  have hti : (BitVec.ofNat 64 n).toInt = n := by
    rw [BitVec.toInt_eq_toNat_of_lt] <;> simp <;> omega
  have hgt : Zig.gt true (BitVec.ofNat 64 n) 18446744073709547520#64 = true := by
    have hm : (18446744073709547520#64).toInt = -4096 := by decide
    simp only [Zig.gt, Zig.lt, ite_true, BitVec.slt, hm, hti, decide_eq_true_eq]
    omega
  have hlt : Zig.lt true (BitVec.ofNat 64 n) 0#64 = false := by
    simp [Zig.lt, BitVec.slt, hti]
  simp [os_linux_errno__anon_e364564323c2, zig_unfold, hgt, hlt, Zig.enumOf, os_linux_E__enum_1.ofInt?,
    Zig.val]
  rfl

/-- The name `readOne` gives each host error. -/
def readName : IoError → ErrName
  | .wouldBlock => "WouldBlock"
  | .inputOutput => "InputOutput"
  | _ => "Unexpected"

/-- What the task returns for the host's answer. -/
def taskResult : Except IoError (List UInt8) → Except ErrName (BitVec 64)
  | .ok bytes => .ok (BitVec.ofNat 64 bytes.length)
  | .error e => .error (readName e)

/-- What the parent returns for the host's answer: the byte, end of stream, or the task's error. -/
def awaited : Except IoError (List UInt8) → Except ErrName (BitVec 8)
  | .ok [] => .error "EndOfStream"
  | .ok (b :: _) => .ok (BitVec.ofNat 8 b.toNat)
  | .error e => .error (readName e)

/-- The parent's one-byte buffer, with the extent needed to free it after the join. -/
def buffer (p : Ptr) (bs : Array Byte) : FAssn :=
  FAssn.ex fun A : Nat => FAssn.ex fun b : BlockId =>
    ⟪p.block = some b ∧ p.off = 0⟫ ⋆ (up (bytesAt p A 1 .stack bs) ⋆ bext b 1 .stack)

/-- The buffer after the host's answer. -/
def filled (H : Host) (h : Handle) : Array Byte :=
  writeBytes (Enc.encode (0 : BitVec 8)) 0 (received (readGot (H.afterRead h 1).1))

set_option maxHeartbeats 2000000 in
/-- **The task's body**: one request for one byte, whose answer is the result, and the received
byte is in the buffer. -/
theorem readOne_spec {H : Host} {errs : List IoError} (hC : Contract H.ops errs)
    {fd : BitVec 32} {h : Handle} (hfd : handle? fd = some h)
    (ho : H.ops.isOpen H.env h = true) (p : Ptr) :
    FTTriple (hostOwn H ⋆ buffer p (Enc.encode (0 : BitVec 8))) (readOne fd p)
      (fun v => ⟪v = taskResult (H.afterRead h 1).1⟫ ⋆
        (hostOwn (H.afterRead h 1).2 ⋆ buffer p (filled H h))) := by
  refine FTTriple.pre (P := FAssn.ex fun A : Nat => FAssn.ex fun b : BlockId =>
    ⟪p.block = some b ∧ p.off = 0⟫ ⋆ (hostOwn H ⋆
      (up (bytesAt p A 1 .stack (Enc.encode (0 : BitVec 8))) ⋆ bext b 1 .stack))) ?_ fun r hr => ?_
  · refine FTTriple.ex fun A => FTTriple.ex fun b => FTTriple.lift fun ⟨hb, h0⟩ => ?_
    have ht : FTTriple (hostOwn H ⋆
        (up (bytesAt p A 1 .stack (Enc.encode (0 : BitVec 8))) ⋆ bext b 1 .stack)) (readOne fd p)
        (fun v => ⟪v = taskResult (H.afterRead h 1).1⟫ ⋆
          (hostOwn (H.afterRead h 1).2 ⋆
            (up (bytesAt p A 1 .stack (filled H h)) ⋆ bext b 1 .stack))) := by
      unfold readOne filled
      fsym [FTotalTriple.errno_ok_step errno_ok, FTotalTriple.errno_err_step errno_err]
      all_goals simp_all [taskResult, readName]
    exact ht.post fun _ _ h => sep_mono_right (fun _ h => sep_mono_right
      (fun _ h => ⟨A, b, sep_lift.mpr ⟨⟨hb, h0⟩, h⟩⟩) h) h
  · obtain ⟨A, h⟩ := Zig.sep_ex.mp (Zig.sep_comm hr)
    obtain ⟨b, h⟩ := Zig.sep_ex.mp h
    obtain ⟨hb, h⟩ := sep_lift.mp (Zig.sep_assoc h)
    exact ⟨A, b, sep_lift.mpr ⟨hb, Zig.sep_comm h⟩⟩

/-! ## The buffer after the answer -/

theorem got_le {H : Host} {errs : List IoError} (hC : Contract H.ops errs) {h : Handle}
    (ho : H.ops.isOpen H.env h = true) : (readGot (H.afterRead h 1).1).length ≤ 1 :=
  readGot_le hC ho 1

theorem filled_size {H : Host} {errs : List IoError} (hC : Contract H.ops errs) {h : Handle}
    (ho : H.ops.isOpen H.env h = true) : (filled H h).size = 1 := by
  have := got_le hC ho
  unfold filled
  rw [size_writeBytes, received_size, LawfulEnc.size_encode]
  show min 0 1 + _ + (1 - (0 + _)) = 1
  omega

/-- A received byte is the buffer's value. -/
theorem filled_byte {H : Host} {h : Handle} {b : UInt8} (hr : (H.afterRead h 1).1 = .ok [b]) :
    filled H h = Enc.encode (BitVec.ofNat 8 b.toNat) := by
  unfold filled; rw [hr]
  rw [show received (readGot (.ok [b])) = Enc.encode (BitVec.ofNat 8 b.toNat) by
    rw [Enc.encode_byte]; simp [received, readGot]]
  exact writeBytes_all (by rw [LawfulEnc.size_encode, LawfulEnc.size_encode])

/-- The buffer after its initialisation `.{0}`. -/
theorem init_byte : writeBytes (Array.replicate 1 Byte.undef) 0
    (Enc.encode (#v[0] : Vector (BitVec 8) 1)) = Enc.encode (0 : BitVec 8) := by
  decide +kernel

/-! ## The protocol -/

/-- The storage dictionary of `ReadError!usize` that the generated code binds. -/
abbrev readEnc : Enc (Except ErrName (BitVec 64)) :=
  errorUnionEnc (⟨#["InputOutput", "Unexpected", "WouldBlock"], by decide, by decide⟩ : ErrorDomain)
    inferInstance

attribute [local instance] readEnc

theorem read_size (w : Except ErrName (BitVec 64)) :
    (Enc.encode w).size = Enc.size (Except ErrName (BitVec 64)) :=
  errorUnionEnc_size_encode
    (d := ⟨#["InputOutput", "Unexpected", "WouldBlock"], by decide, by decide⟩) w

theorem taskResult_decode (a : Except IoError (List UInt8)) :
    Enc.decode (Enc.encode (taskResult a)) = (pure (taskResult a) : Result _) := by
  have hdom : (errTagOf (taskResult a)).all
      (#["InputOutput", "Unexpected", "WouldBlock"] : Array ErrName).contains = true := by
    rcases a with e | _
    · cases e <;> simp [errTagOf, taskResult, readName]
    · rfl
  exact errorUnionEnc_decode (by rw [errorUnionEnc_encode hdom]; exact LawfulEnc.decode_encode _) hdom

/-- The undefined bytes of a `ReadError!usize` do not decode. -/
theorem undef_read (v : Except ErrName (BitVec 64)) :
    Enc.decode (Array.replicate (Enc.size (Except ErrName (BitVec 64))) Byte.undef) ≠
      (pure v : Result _) := by
  intro h
  have : (readEnc.decode (Array.replicate readEnc.size Byte.undef)).run =
      some (.error .unspecified) := by decide
  rw [show readEnc.decode (Array.replicate readEnc.size Byte.undef) = pure v from h] at this
  cases this

section Client

variable (H : Host) (h : Handle)

def readSlot (fd : BitVec 32) : Tgt → Option Ptr
  | .readOne_future slot (fd', _) => if fd' = fd then some slot else none

/-- The spawn hands the task the host and the buffer. -/
def readCap : Tgt → FAssn
  | .readOne_future _ (_, p) => hostOwn H ⋆ buffer p (Enc.encode (0 : BitVec 8))

/-- The join gives them back after the answer. -/
def readDone : Tgt → Except ErrName (BitVec 64) → FAssn
  | .readOne_future _ (_, p), _ => hostOwn (H.afterRead h 1).2 ⋆ buffer p (filled H h)

abbrev readProto (fd : BitVec 32) :=
  FutureS.proto (readSlot fd) (readCap H) (readDone H h) (fun v => v = taskResult (H.afterRead h 1).1)

variable {H h}

theorem read_task {errs : List IoError} (hC : Contract H.ops errs) {fd : BitVec 32}
    (hfd : handle? fd = some h) (ho : H.ops.isOpen H.env h = true)
    (tgt : Tgt) (g : Gh Tgt) (hg : (readProto H h fd).init tgt g)
    (u : ThreadId) (G : ThreadId → Gh Tgt) (m : Mem) (n : Nat) (_hu : 0 < u) (hgu : G u = g)
    (hi : (readProto H h fd).inv G m) :
    (readProto H h fd).WP u (dispatch tgt) ((readProto H h fd).QKid u) G
      { m with current := u } n := by
  obtain ⟨r, A, slot, rfl, hsl, hi', hp⟩ := task_start hg hgu hi
  cases tgt with
  | readOne_future slot' args =>
    obtain ⟨fd', p⟩ := args
    simp only [readSlot] at hsl
    split at hsl
    · cases hsl; subst fd'
      exact task_wp_memory hi' hp (by simp [readSlot]) (readOne_spec hC hfd ho p)
        (fun v _ => read_size v) (by decide)
    · cases hsl

/-- What the parent's run ends with: the answer's result, the host after exactly one request, every
task joined and every block freed. -/
def awaitPost (H : Host) (h : Handle) (v : Except ErrName (BitVec 8)) (m : Mem) : Prop :=
  v = awaited (H.afterRead h 1).1 ∧ m.host = (H.afterRead h 1).2 ∧ joinedAll 0 m ∧ Freed m

/-- The memory at program start in the host environment `H`. -/
def start (σ : Placement) (H : Host) : Mem := { mem0 σ with host := H }

theorem hostOwn_owned {H : Host} : ∀ r, hostOwn H r → r.owned = Heap.empty :=
  fun _ hr => Res.owned_eq_empty hr.1 (by rw [hr.2.2]; rfl)

set_option maxHeartbeats 1500000 in
theorem awaitRead_main {errs : List IoError} (hC : Contract H.ops errs) {fd : BitVec 32}
    (hfd : handle? fd = some h) (ho : H.ops.isOpen H.env h = true) (σ : Placement) (io : Io)
    (n : Nat) :
    (readProto H h fd).WP 0 (awaitRead io fd) (fun v _ m _ => awaitPost H h v m)
      (fun _ => .none) { start σ H with current := 0 } n := by
  unfold awaitRead
  obtain ⟨r₀, hf, hp, ht⟩ := FOwned.start0_env (σ := σ) (m := start σ H) (k := .host) H rfl
  -- the two stack blocks
  refine WP.bind (WP.liftMem_fowned (by fsym : FTTriple plain _ _).frameL
    hf rfl (by simp only [ht]; decide) (by rw [upd_self]; exact hp)
    fun p m₁ r₁ _ _ ho₁ hq₁ hc₁ ht₁ _ _ _ _ _ => ?_)
  obtain ⟨Ax, hq₁⟩ := Zig.sep_ex.mp (Zig.sep_comm hq₁)
  obtain ⟨bx, hq₁⟩ := Zig.sep_ex.mp hq₁
  obtain ⟨⟨hxb, hx0, -, hxa⟩, hq₁⟩ := sep_lift.mp (Zig.sep_assoc hq₁)
  refine WP.bind (WP.liftMem_fowned ((by fsym [FTriple.allocStackDrop] : FTTriple plain _ _).frameL
      (R := (up (bytesAt p Ax 1 .stack (Array.replicate 1 .undef)) ⋆ bext bx 1 .stack) ⋆ hostOwn H))
    ho₁ hc₁ (by rw [ht₁]; simp only [ht]; decide) (by rw [upd_self]; exact of_eq (by ac_rfl) hq₁)
    fun f m₂ r₂ _ _ ho₂ hq₂ hc₂ ht₂ _ _ _ _ _ => ?_)
  obtain ⟨A, hq₂⟩ := Zig.sep_ex.mp (Zig.sep_comm hq₂)
  obtain ⟨b, hq₂⟩ := Zig.sep_ex.mp hq₂
  obtain ⟨⟨hb, h0, -, ha⟩, hq₂⟩ := sep_lift.mp (Zig.sep_assoc hq₂)
  have hal : (A + f.off.toNat) % Future.align (Except ErrName (BitVec 64)) = 0 := by
    rw [h0]; exact ha
  have ht₂' : m₂.threads = #[{ spawner := 0, joined := true }] := by rw [ht₂, ht₁]; exact ht
  -- the buffer's initial value
  refine WP.bind ?_
  rw [StateT.run'_eq]
  refine WP.map ?_
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  have hst : FTTriple (up (bytesAt p Ax 1 .stack (Array.replicate 1 .undef)) ⋆ bext bx 1 .stack)
      (store (α := Vector (BitVec 8) 1) 1 p #v[0])
      (fun _ => up (bytesAt p Ax 1 .stack (writeBytes (Array.replicate 1 .undef) 0
        (Enc.encode (#v[0] : Vector (BitVec 8) 1)))) ⋆ bext bx 1 .stack) := by
    fsym
  rw [init_byte] at hst
  have hdec : ∀ v, v = taskResult (H.afterRead h 1).1 →
      Enc.decode (Enc.encode v) = (pure v : Result _) := by
    rintro _ rfl; exact taskResult_decode _
  let M : FAssn := bext b 24 .stack
  refine WP.bind (WP.liftM_fowned (hst.frame (R := hostOwn H ⋆
      (up (bytesAt f A 24 .stack (Array.replicate 24 .undef)) ⋆ M))) ho₂ hc₂
    (by rw [ht₂']; decide) (by rw [upd_self]; exact of_eq (by unfold M; ac_rfl) hq₂)
    fun _ m₃ r₃ _ ho₃ hq₃ hc₃ ht₃ => ?_)
  rw [upd_upd, upd_upd, upd_upd] at ho₃
  have hi : FutureS.Inv (readSlot fd) (readDone H h) (fun v => v = taskResult (H.afterRead h 1).1)
      (upd (fun _ => .none) 0 (.main r₃ [])) m₃ := Inv.init ho₃ (by rw [ht₃]; exact ht₂')
  -- the spawn hands over the host and the buffer; the join returns them
  have hr : ((M ⋆ up (bytesAt f A 24 .stack (Array.replicate 24 .undef))) ⋆
      (hostOwn H ⋆ buffer p (Enc.encode (0 : BitVec 8)))) r₃ :=
    sep_mono_right (fun _ hr => sep_mono_right
      (fun _ hr => ⟨Ax, bx, sep_lift.mpr ⟨⟨hxb, hx0⟩, hr⟩⟩) hr) (of_eq (by ac_rfl) hq₃)
  refine wp_async_capture (io := io) (M := M)
    (D := fun _ => hostOwn (H.afterRead h 1).2 ⋆ buffer p (filled H h)) hi hr
    (Unshared.bext _ _ _) (fun _ => by simp [readSlot]) (fun _ => rfl) (fun _ _ => rfl) (.inl rfl) ?_
    hal (by decide) (by decide) (by decide) (by decide) read_size hdec
    (fun v hv => FutureProto.decode_consumed_def (read_size v) (hdec v hv) undef_read)
    (fun hz => absurd hz (by decide)) ?_
  · intro G m k hi₀ hc
    have ho' := hi₀.own
    refine WP.liftMem_fowned (readOne_spec hC hfd ho p).frameL ho' hc
      (Array.getElem?_eq_some_iff.mp hi₀.t0).1 (by rw [ownOf_main]; exact hr)
      fun v m' r' _ _ ho' hpost hc' ht' _ _ _ _ _ => ?_
    obtain ⟨hv, hpost⟩ := sep_lift_right hpost
    exact ⟨hv, hc', r', by rw [upd_upd]; exact Inv.mainStep hi₀ ho' ht', of_eq (by ac_rfl) hpost⟩
  · intro v G m k r hv hi₄ hc₄ hpost
    subst hv
    have ht₄ := (Array.getElem?_eq_some_iff.mp hi₄.t0).1
    let settled := Enc.encode ({ task := none, result := some (taskResult (H.afterRead h 1).1) } :
      Future (Except ErrName (BitVec 64)))
    -- both blocks are freed on every path; the host stays with `main`
    have hend : ∀ (v : Except ErrName (BitVec 8)) (m' : Mem) (r' : Res),
        v = awaited (H.afterRead h 1).1 →
        FutureS.Inv (readSlot fd) (readDone H h) (fun v => v = taskResult (H.afterRead h 1).1)
          (upd G 0 (.main r' [])) m' → m'.current = 0 →
        ((M ⋆ (hostOwn (H.afterRead h 1).2 ⋆ buffer p (filled H h))) ⋆
          up (bytesAt f A 24 .stack settled)) r' →
        (readProto H h fd).WP 0 ((free f : ConcM Tgt Unit) >>= fun _ =>
            (free p : ConcM Tgt Unit) >>= fun _ => pure v)
          (fun v _ m _ => awaitPost H h v m) G m' k := by
      intro v m' r' hv hi' hc' hpost
      have hs := FutureProto.consumed_size (read_size (taskResult (H.afterRead h 1).1))
      have hfree := FTTriple.ofSeq (FTotalTriple.free (A := A) (K := .stack) hb hs h0
        (by decide) (by decide)).1
        (ThreadLocal.free_of (Within.refl _).sepL (Within.refl _).sepR hb hs h0)
      refine WP.bind (WP.liftMem_fowned (hfree.frameL
          (R := hostOwn (H.afterRead h 1).2 ⋆ buffer p (filled H h)))
        hi'.own hc' (Array.getElem?_eq_some_iff.mp hi'.t0).1
        (by rw [ownOf_main]; exact of_eq (by unfold M; ac_rfl) hpost)
        fun _ m₆ r₆ _ _ ho₆ hq₆ hc₆ ht₆ _ _ _ _ _ => ?_)
      obtain ⟨Ay, hq₆⟩ := Zig.sep_ex.mp (Zig.sep_comm (Zig.sep_emp.mp hq₆))
      obtain ⟨b', hq₆⟩ := Zig.sep_ex.mp hq₆
      obtain ⟨⟨hyb, hy0⟩, hq₆⟩ := sep_lift.mp (Zig.sep_assoc hq₆)
      exact wp_free_last_frame (F := hostOwn (H.afterRead h 1).2) (A := Ay) (S := 1)
        (Inv.mainStep hi' ho₆ ht₆) hc₆ (of_eq (by ac_rfl) hq₆) hostOwn_owned hyb hy0
        (filled_size hC ho) (by decide) fun m₇ r₇ hi₇ hF hj hfr =>
          ⟨hv, hi₇.own.env (k := .host) (R := emp) (Array.getElem?_eq_some_iff.mp hi₇.t0).1
            (by rw [ownOf_main]; exact sep_emp.mpr hF), hj, hfr⟩
    cases hans : (H.afterRead h 1).1 with
    | error e =>
      dsimp only [taskResult]
      simp only [StateT.run_bind]
      refine WP.bind (WP.callRC_ok rfl ?_)
      exact WP.pure' (hend (.error (readName e)) _ _ (by rw [hans]; rfl) hi₄ hc₄ hpost)
    | ok bytes =>
      have hlen := got_le hC ho
      rw [hans] at hlen
      match bytes, hlen with
      | [], _ =>
        exact WP.pure' (hend (.error "EndOfStream") _ _ (by rw [hans]; rfl) hi₄ hc₄ hpost)
      | [c], _ =>
        rw [filled_byte hans] at hpost hend
        have hld : FTTriple (buffer p (Enc.encode (BitVec.ofNat 8 c.toNat)))
            (load (BitVec 8) 1 (p.elem 1 0)) (fun v => ⟪v = BitVec.ofNat 8 c.toNat⟫ ⋆
              buffer p (Enc.encode (BitVec.ofNat 8 c.toNat))) := by
          refine FTTriple.ex fun Ay => FTTriple.ex fun b' => FTTriple.lift fun ⟨hyb, hy0⟩ => ?_
          have hl : FTTriple (up (bytesAt p Ay 1 .stack (Enc.encode (BitVec.ofNat 8 c.toNat))) ⋆
              bext b' 1 .stack) (load (BitVec 8) 1 (p.elem 1 0))
              (fun v => ⟪v = BitVec.ofNat 8 c.toNat⟫ ⋆
                (up (bytesAt p Ay 1 .stack (Enc.encode (BitVec.ofNat 8 c.toNat))) ⋆
                  bext b' 1 .stack)) := by
            rw [show p.elem 1 0 = p by simp [Ptr.elem, Ptr.add]]
            fsym [FTotalTriple.loadBlock (T := BitVec 8) (A := Ay) (S := 1) (K := .stack)
              (al := 1) hyb (by decide) (by rw [LawfulEnc.size_encode]; decide)
              (LawfulEnc.decode_extract (BitVec.ofNat 8 c.toNat)) (by simp [hy0, Nat.mod_one])]
          exact hl.post fun _ _ h => sep_mono_right
            (fun _ h => ⟨Ay, b', sep_lift.mpr ⟨⟨hyb, hy0⟩, h⟩⟩) h
        show Proto.WP _ 0 ((ConcM.liftMem (load (BitVec 8) 1 (p.elem 1 0)) >>= fun a =>
          pure (a, ({ buf := p, f := f } : awaitReadLocals))) >>= fun x =>
            pure (awaitReadExit.ret (.ok x.1), x.2)) _ _ _ _
        refine WP.bind ?_
        refine WP.bind ?_
        refine WP.liftMem_fowned (hld.frame
            (R := (M ⋆ hostOwn (H.afterRead h 1).2) ⋆ up (bytesAt f A 24 .stack settled)))
          hi₄.own hc₄ ht₄ (by rw [ownOf_main]; exact of_eq (by ac_rfl) hpost)
          fun v m₅ r₅ _ _ ho₅ hq₅ hc₅ ht₅ _ _ _ _ _ => WP.pure' (WP.pure' ?_)
        obtain ⟨hv, hq₆⟩ := sep_lift.mp (Zig.sep_assoc hq₅)
        exact hend (.ok v) _ _ (by rw [hans, hv]; rfl) (Inv.mainStep hi₄ ho₅ ht₅) hc₅
          (of_eq (by ac_rfl) hq₆)
      | _ :: _ :: _, hlen => simp [readGot] at hlen

/-- **What the parent gets**, under every schedule and for every host that meets ENV-01's contract:
each result of `awaitRead(io, fd)` is the host's answer to one read of one byte (`awaited`): the
byte the task received, `error.EndOfStream` when it received none, or the name of the task's error.
The final host is the one after exactly that request, and no block or unjoined task is left. -/
theorem awaitRead_result {errs : List IoError} (hC : Contract H.ops errs) {fd : BitVec 32}
    (hfd : handle? fd = some h) (ho : H.ops.isOpen H.env h = true) (env : Zig.Env)
    (henv : env.spawn = .available) {σ : Placement} (io : Io) {fuel : Nat} {o : Nat → Nat}
    {v : Except ErrName (BitVec 8)} {m : Mem}
    (hrun : (Sched.run env dispatch fuel o (awaitRead io fd) (start σ H)).run = some (.ok (v, m))) :
    v = awaited (H.afterRead h 1).1 ∧ m.host = (H.afterRead h 1).2 ∧ joinedAll 0 m ∧ Freed m := by
  obtain ⟨_, _, hq⟩ := (readProto H h fd).run_sound env (Proto.of_available henv) dispatch
    (fun _ => .none) (read_task hC hfd ho) (fun _ _ _ _ _ hq => hq.2.2.1) rfl
    (awaitRead_main hC hfd ho σ io) hrun
  exact hq

/-- No schedule of `awaitRead` gives an error other than stack overflow: the task's error is a
result, and the byte that the task writes and the parent reads is no race. -/
theorem awaitRead_safe {errs : List IoError} (hC : Contract H.ops errs) {fd : BitVec 32}
    (hfd : handle? fd = some h) (ho : H.ops.isOpen H.env h = true) (env : Zig.Env)
    (henv : env.spawn = .available) {σ : Placement} (io : Io) {fuel : Nat} {o : Nat → Nat}
    {e : Error} (he : e ≠ .stackOverflow) :
    (Sched.run env dispatch fuel o (awaitRead io fd) (start σ H)).run ≠ some (.error e) :=
  (readProto H h fd).run_safe env (Proto.of_available henv) dispatch (fun _ => .none) rfl
    (read_task hC hfd ho) (fun _ _ _ _ hq => hq.2.2.1) rfl (awaitRead_main hC hfd ho σ io) he

/-! ### Negative: the task needs the host and the buffer

Without the host fragment, or without the buffer, the request has no rule in the task's thread, so
its body does not walk. The claim (EXT-04) needs the buffer; the request needs both. -/

set_option linter.unusedVariables false in
example {errs : List IoError} (hC : Contract H.ops errs) {fd : BitVec 32}
    (hfd : handle? fd = some h) (ho : H.ops.isOpen H.env h = true) {p : Ptr} {A : Nat}
    {b : BlockId} (hb : p.block = some b) (h0 : p.off = 0) : True := by
  fail_if_success
    have : FTTriple (up (bytesAt p A 1 .stack (Enc.encode (0 : BitVec 8))) ⋆ bext b 1 .stack)
        (readOne fd p) (fun _ => up (bytesAt p A 1 .stack (filled H h)) ⋆ bext b 1 .stack) := by
      unfold readOne filled
      fsym [FTotalTriple.errno_ok_step errno_ok, FTotalTriple.errno_err_step errno_err]
  fail_if_success
    have : FTTriple (hostOwn H) (readOne fd p) (fun _ => hostOwn (H.afterRead h 1).2) := by
      unfold readOne
      fsym [FTotalTriple.errno_ok_step errno_ok, FTotalTriple.errno_err_step errno_err]
  trivial

end Client

/-! ## Not vacuous: a host for each answer, run

`answering a` is a host whose reads all answer `a`. It meets the contract, and the kernel runs
`awaitRead` in it to each kind of result. -/

def answering (a : Except IoError (Option UInt8)) : Host where
  ops := {
    Ops.closedAll with
    isOpen := fun s h => !s.contains (.close h)
    read := fun s h max => (a.map (·.toList.take max), s ++ [.read h max])
    close := fun s h => s ++ [.close h] }

theorem answering_contract (a : Except IoError (Option UInt8)) :
    Contract (answering a).ops [.wouldBlock, .brokenPipe, .noSpaceLeft, .accessDenied, .inputOutput,
      .connectionReset] where
  readBound := by
    intro s h max bytes s' _ hr
    cases a <;> simp [answering, Except.map] at hr
    rw [← hr.1]; exact List.length_take_le _ _
  readError := by intro s h max e s' _ _; cases e <;> simp
  readFrame := by intro s h max h' _; simp [answering]
  writeProgress := by intro s h buf n s' _ _ hw; simp [answering, Ops.closedAll] at hw
  writeError := by intro s h buf e s' _ _; cases e <;> simp
  writeFrame := by intro s h buf h' _; rfl
  closeReleases := by intro s h _; simp [answering]
  closeFrame := by intro s h h' hne; simp [answering, hne]
  clockMonotone := by intro s r k _; exact Nat.le_refl _

/-- One schedule (choice `o` at every turn) of `awaitRead(io, 0)` in the host `answering a`
returns `w`. -/
def returns (o : Nat) (a : Except IoError (Option UInt8)) (w : Except ErrName (BitVec 8)) : Bool :=
  match (Sched.run ⟨.any, .available⟩ dispatch 40 (fun _ => o) (awaitRead ⟨⟩ 0)
      (start .fresh (answering a))).run, w with
  | some (.ok (.ok x, _)), .ok y => x == y
  | some (.ok (.error x, _)), .error y => x == y
  | _, _ => false

theorem returns_answers : ∀ o < 2,
    returns o (.ok (some 7)) (.ok 7) ∧ returns o (.ok none) (.error "EndOfStream") ∧
    returns o (.error .wouldBlock) (.error "WouldBlock") ∧
    returns o (.error .inputOutput) (.error "InputOutput") ∧
    returns o (.error .accessDenied) (.error "Unexpected") := by
  decide +kernel

end FuturesEnv17.Proofs
