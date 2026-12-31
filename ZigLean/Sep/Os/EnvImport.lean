import ZigLean.Sep.Mem.Try
import ZigLean.Sep.Core.ErrTriple
import ZigLean.Sep.Fsym.AutoAttr
import ZigLean.Env.Import

/-!
# Rules of the host imports

The step rules of `Env.Import.importCall`, the family of imports of a wasm module that take scalars
and one byte range, in the full-state logic: over the host fragment `hostOwn H`, for every installed
host `H` and every name. The bytes that the host reads are owned (`bytesAt`) or known bytes of a
`const` global (`cbytesAt`), and stay.

A call has two outcomes, and the host chooses: it returns (the total rules, `hostOwn` moves to the
host after the call), or it ends the activation (`…_ends`, an error rule at `.trap`). The two side
conditions exclude each other, so the walk of an error goal splits on the host's answer. The premise
of an import says which of them a client may count on (`Env.HostLog.LogResumes`, ENV-04); the rules
assume neither.

`fsym` has the rules for a whole buffer (`importCall_received`) and for a string literal without its
sentinel (`importCall_literal`). For a buffer that the program assembled, the client names the bytes
`b` that the host reads and passes the rule, `fsym [FTotalTriple.importCall_part b]`; `Import.Shows`
says that the buffer holds them, and its pure lemmas prove it for a buffer that was written from its
start on.
-/
namespace Zig

namespace Env.Import
open Linux

/-- The `n` bytes from byte `k` on of `bs` are the defined bytes `b`. -/
def Shows (bs : Array Byte) (k n : Nat) (b : List UInt8) : Prop :=
  k + n ≤ bs.size ∧ bs.extract k (k + n) = received b

theorem received_append (a b : List UInt8) : received (a ++ b) = received a ++ received b := by
  simp [received_eq]

theorem Shows.size {bs : Array Byte} {k n : Nat} {b : List UInt8} (h : Shows bs k n b) :
    n = b.length := by
  have := congrArg Array.size h.2
  rw [received_size, Array.size_extract] at this
  have := h.1
  omega

/-- The start of a buffer. -/
theorem Shows.start {b rest : List UInt8} {n : Nat} (hn : n = b.length) :
    Shows (received (b ++ rest)) 0 n b := by
  subst hn
  refine ⟨by simp [received_size], ?_⟩
  rw [received_append, ← received_size b, Nat.zero_add]
  simp

/-- The whole buffer. -/
theorem Shows.all {b : List UInt8} {n : Nat} (hn : n = b.length) : Shows (received b) 0 n b := by
  simpa using Shows.start (rest := []) hn

/-! The pure lemmas for a buffer that the program assembles: offsets and lengths are the program's
terms, compared by arithmetic. -/

/-- No bytes. -/
@[fsym] theorem Shows.none {bs : Array Byte} {j n : Nat} {b : List UInt8} (hb : b.length = 0)
    (hn : n = b.length) (hj : j ≤ bs.size) : Shows bs j n b := by
  obtain rfl := List.length_eq_zero_iff.mp hb
  subst hn
  exact ⟨hj, by simp [received_eq]; omega⟩

/-- What a copy of `b` to byte `k` leaves there. -/
@[fsym] theorem Shows.written {bs : Array Byte} {j k m n : Nat} {b : List UInt8} (hj : j = k)
    (hm : m = b.length) (hn : n = b.length) (hk : k + m ≤ bs.size) :
    Shows (writeBytes bs k ((received b).extract 0 m)) j n b := by
  subst hj hm
  have hx : (received b).extract 0 b.length = received b := by rw [← received_size b]; simp
  rw [hx]
  have hs : j + (received b).size ≤ bs.size := by rw [received_size]; exact hk
  refine ⟨by rw [writeBytes_size _ _ _ hs, hn]; exact hk, ?_⟩
  rw [hn, ← received_size b]
  exact extract_writeBytes _ _ _ hs

/-- **A copy of `b` behind the bytes `a`.** -/
@[fsym] theorem Shows.append {bs : Array Byte} {j k m n : Nat} {a b : List UInt8}
    (ha : Shows bs j a.length a) (hj : k = j + a.length) (hm : m = b.length)
    (hn : n = a.length + b.length) (hk : k + m ≤ bs.size) :
    Shows (writeBytes bs k ((received b).extract 0 m)) j n (a ++ b) := by
  have hw := Shows.written (j := k) rfl hm hm hk
  have hs : (writeBytes bs k ((received b).extract 0 m)).size = bs.size :=
    writeBytes_size _ _ _ (by simp [received_size]; omega)
  refine ⟨by omega, ?_⟩
  have h1 : (writeBytes bs k ((received b).extract 0 m)).extract j (j + a.length) = received a := by
    rw [← ha.2]
    exact extract_writeBytes_disjoint bs k ((received b).extract 0 m) j a.length
      (by simp [received_size]; omega) ha.1 (.inr (by omega))
  have h2 := hw.2
  generalize writeBytes bs k ((received b).extract 0 m) = x at h1 h2 ⊢
  rw [received_append, ← h1, ← h2, hj, Array.extract_append_extract]
  congr 1 <;> omega

/-- Nothing behind the bytes `a`. -/
@[fsym] theorem Shows.append_none {bs : Array Byte} {j n : Nat} {a b : List UInt8}
    (hb : b.length = 0) (ha : Shows bs j n a) : Shows bs j n (a ++ b) := by
  obtain rfl := List.length_eq_zero_iff.mp hb
  rwa [List.append_nil]

/-- A read of the range that `Shows` describes, from owned bytes. -/
theorem Shows.readAt {bs : Array Byte} {q p : Ptr} {n A S : Nat} {K : BlockKind} {b : List UInt8}
    (h : Shows bs (p.off - q.off).toNat n b) (hpb : p.block = q.block) (hpo : q.off ≤ p.off)
    (hn : 0 < n) : ReadAt p 1 (received b) (FAssn.up (Zig.bytesAt q A S K bs)) := by
  have hr := ReadAt.bytesAt_part (p := q) (al := 1) (A := A) (S := S) (K := K)
    (o := (p.off - q.off).toNat) (Nat.mod_one _) hn h.1
  rwa [add_off_sub hpb hpo, h.2] at hr

/-- A read of a prefix of the bytes of a `const` global. -/
theorem Shows.readAt_const {bs : Array Byte} {p : Ptr} {n A : Nat} {b : List UInt8}
    (h : Shows bs 0 n b) (hn : 0 < n) : ReadAt p 1 (received b) (cbytesAt p A bs) :=
  fun m r rF hh hp => by
    have hb := h.size
    have h1 := h.1
    obtain ⟨i, blk, hpb, hblk, hl, h0, hlo, -, hx⟩ :=
      ReadAt.cbytesAt (a := 1) (A := A) (Nat.mod_one _) (by omega : 0 < bs.size) m r rF hh hp
    refine ⟨i, blk, hpb, hblk, hl, h0, hlo, Nat.mod_one _, fun j hj => ?_⟩
    rw [received_size] at hj
    rw [hx j (by omega)]
    simp only [← h.2]
    simp

/-- How a run ends that calls an import and then panics, by the host's answer `r` to the call: with
the program's own panic if the host returned (`r`), and with the host's `.trap` otherwise. The error
predicate of a panic handler, for every host. -/
inductive StoppedBy (r : Bool) : Error → Prop
  | program (h : r = true) : StoppedBy r .panic
  | host (h : ¬r = true) : StoppedBy r .trap

attribute [fsym] StoppedBy.program StoppedBy.host

end Env.Import

open FAssn Env Env.Import

variable {H : Env.Host} {name : String} {args : List Nat} {P : FAssn} {p q : Ptr} {n A S : Nat}
  {K : BlockKind} {bs : Array Byte} {b : List UInt8} {E : Error → Prop}

/-! ## A call, from any resource that shows the bytes -/

/-- The host's part of a call from which it returns. -/
theorem FTotalTriple.import_answer (hr : (H.ops.call H.env ⟨name, args, b⟩).1 = true) :
    FTotalTriple (hostOwn H ⋆ P) (answer name args (Linux.received b))
      (fun _ => hostOwn (H.afterCall ⟨name, args, b⟩).2 ⋆ P) :=
  of_run fun m r rF hh hp hs => by
    have hH : m.host = H := hh.env hp
    obtain ⟨r₂, hb₂, rfl⟩ := envOwn_sep_elim hp
    refine ⟨(), _, _, ?_, (hh.putEnv (k := .host) (H.afterCall ⟨name, args, b⟩).2).leaveSc true,
      envOwn_sep_intro hb₂, (hs.putEnv .host (H.afterCall ⟨name, args, b⟩).2).leaveSc true⟩
    show answer name args (Linux.received b) m = _
    simp only [answer, Linux.received_eq, Linux.byteValues?_map, hH]
    exact ite_eq_left hr

/-- The host's part of a call in which it ends the activation. -/
theorem FErrTriple.import_answer_ends (hr : ¬(H.ops.call H.env ⟨name, args, b⟩).1 = true)
    (hE : E .trap) :
    FErrTriple E (hostOwn H ⋆ P) (answer name args (Linux.received b)) (fun _ => ⟪False⟫) := by
  intro m r rF hh hp _
  have hH : m.host = H := hh.env hp
  have hrun : (answer name args (Linux.received b)).run m = MonadExcept.throw Error.trap := by
    show answer name args (Linux.received b) m = _
    simp only [answer, Linux.received_eq, Linux.byteValues?_map, hH]
    exact ite_eq_right hr
  rw [hrun]
  exact hE

theorem FTotalTriple.import_readBytes (hn : n = b.length)
    (h : 0 < n → ReadAt p 1 (Linux.received b) P) :
    FTotalTriple P (readBytes p n) (fun x => ⟪x = Linux.received b⟫ ⋆ P) := by
  unfold readBytes
  by_cases h0 : n = 0
  · rw [ite_eq_left h0]
    have e : Linux.received b = #[] :=
      Array.eq_empty_of_size_eq_zero (by rw [Linux.received_size, ← hn, h0])
    exact (FTotalTriple.ret (Q := fun x => ⟪x = Linux.received b⟫ ⋆ P) #[]).pre fun _ hp =>
      sep_lift.mpr ⟨e.symm, hp⟩
  · rw [ite_eq_right h0]
    exact FTotalTriple.loadBytes_of (h (Nat.pos_of_ne_zero h0)) (Nat.pos_of_ne_zero h0)
      (by rw [Linux.received_size, hn])

/-- **A call that returns**: the host after the call; the bytes stay. -/
theorem FTotalTriple.importCall_of (hn : n = b.length)
    (h : 0 < n → ReadAt p 1 (Linux.received b) P)
    (hr : (H.ops.call H.env ⟨name, args, b⟩).1 = true) :
    FTotalTriple (hostOwn H ⋆ P) (importCall name args p n)
      (fun _ => hostOwn (H.afterCall ⟨name, args, b⟩).2 ⋆ P) := by
  refine FTotalTriple.bind (((FTotalTriple.import_readBytes hn h).frame (R := hostOwn H)).pre
    fun _ hp => sep_comm hp) fun x => ?_
  refine FTotalTriple.pre (P := ⟪x = Linux.received b⟫ ⋆ (P ⋆ hostOwn H)) (.lift fun hx => ?_)
    fun _ hp => sep_assoc hp
  subst hx
  exact (FTotalTriple.import_answer hr).pre fun _ hp => sep_comm hp

/-- **A call in which the host ends the activation**: the run ends with `.trap`. -/
theorem FErrTriple.importCall_ends_of (hn : n = b.length)
    (h : 0 < n → ReadAt p 1 (Linux.received b) P)
    (hr : ¬(H.ops.call H.env ⟨name, args, b⟩).1 = true) (hE : E .trap) :
    FErrTriple E (hostOwn H ⋆ P) (importCall name args p n) (fun _ => ⟪False⟫) := by
  refine FErrTriple.bind (.ofTotal (((FTotalTriple.import_readBytes hn h).frame
    (R := hostOwn H)).pre fun _ hp => sep_comm hp)) fun x => ?_
  refine FErrTriple.pre (P := ⟪x = Linux.received b⟫ ⋆ (P ⋆ hostOwn H)) (.lift fun hx => ?_)
    fun _ hp => sep_assoc hp
  subst hx
  exact (FErrTriple.import_answer_ends hr hE).pre fun _ hp => sep_comm hp

/-! ## The rules of a client -/

/-- **A call that returns**, of the bytes `b` in a buffer at `q`. The client names `b`. -/
theorem FTotalTriple.importCall_part (b : List UInt8) (hpb : p.block = q.block) (hpo : q.off ≤ p.off)
    (hb : Shows bs (p.off - q.off).toNat n b) (hr : (H.ops.call H.env ⟨name, args, b⟩).1 = true) :
    FTotalTriple (hostOwn H ⋆ up (bytesAt q A S K bs)) (importCall name args p n)
      (fun _ => hostOwn (H.afterCall ⟨name, args, b⟩).2 ⋆ up (bytesAt q A S K bs)) :=
  .importCall_of hb.size (hb.readAt hpb hpo) hr

/-- **A call in which the host ends the activation**, of the bytes `b` in a buffer at `q`. -/
theorem FErrTriple.importCall_part_ends (b : List UInt8) (hpb : p.block = q.block)
    (hpo : q.off ≤ p.off) (hb : Shows bs (p.off - q.off).toNat n b)
    (hr : ¬(H.ops.call H.env ⟨name, args, b⟩).1 = true) (hE : E .trap) :
    FErrTriple E (hostOwn H ⋆ up (bytesAt q A S K bs)) (importCall name args p n)
      (fun _ => ⟪False⟫) :=
  .importCall_ends_of hb.size (hb.readAt hpb hpo) hr hE

/-- **A call that returns**, of a whole buffer (a slice argument). -/
@[fsym] theorem FTotalTriple.importCall_received (hn : n = b.length)
    (hr : (H.ops.call H.env ⟨name, args, b⟩).1 = true) :
    FTotalTriple (hostOwn H ⋆ up (bytesAt p A S K (Linux.received b))) (importCall name args p n)
      (fun _ => hostOwn (H.afterCall ⟨name, args, b⟩).2 ⋆
        up (bytesAt p A S K (Linux.received b))) :=
  .importCall_part b rfl (Int.le_refl _) (by rw [Int.sub_self]; exact .all hn) hr

/-- **A call in which the host ends the activation**, of a whole buffer. -/
@[fsym] theorem FErrTriple.importCall_received_ends (hn : n = b.length)
    (hr : ¬(H.ops.call H.env ⟨name, args, b⟩).1 = true) (hE : E .trap) :
    FErrTriple E (hostOwn H ⋆ up (bytesAt p A S K (Linux.received b))) (importCall name args p n)
      (fun _ => ⟪False⟫) :=
  .importCall_part_ends b rfl (Int.le_refl _) (by rw [Int.sub_self]; exact .all hn) hr hE

/-- **A call that returns**, of a string literal: a `const` global, `rest` its sentinel. -/
@[fsym] theorem FTotalTriple.importCall_literal {rest : List UInt8} (hn : n = b.length)
    (hr : (H.ops.call H.env ⟨name, args, b⟩).1 = true) :
    FTotalTriple (hostOwn H ⋆ cbytesAt p A (Linux.received (b ++ rest))) (importCall name args p n)
      (fun _ => hostOwn (H.afterCall ⟨name, args, b⟩).2 ⋆
        cbytesAt p A (Linux.received (b ++ rest))) :=
  .importCall_of hn (Shows.readAt_const (.start hn)) hr

/-- **A call in which the host ends the activation**, of a string literal. -/
@[fsym] theorem FErrTriple.importCall_literal_ends {rest : List UInt8} (hn : n = b.length)
    (hr : ¬(H.ops.call H.env ⟨name, args, b⟩).1 = true) (hE : E .trap) :
    FErrTriple E (hostOwn H ⋆ cbytesAt p A (Linux.received (b ++ rest))) (importCall name args p n)
      (fun _ => ⟪False⟫) :=
  .importCall_ends_of hn (Shows.readAt_const (.start hn)) hr hE

end Zig
