import ZigLean.Sep.Mem.Try
import ZigLean.Sep.Core.ErrTriple
import ZigLean.Sep.Fsym.AutoAttr
import ZigLean.Env.Boxhub

/-!
# Rules of the host imports (ENV-04)

The step rules of `Env.Import.importCall` in the full-state logic, over the host fragment
`hostOwn H`, for every installed host `H`, and their instances for `boxhub_log` and `boxhub_panic`
at every pointer width. The bytes that the host reads are owned (`bytesAt`) or known bytes of a
`const` global (`cbytesAt`, a string literal), and stay.

A call has two outcomes, and the host chooses: it returns (the total rules, `hostOwn` moves to the
host after the call), or it ends the activation (`…_ends`, an error rule at `.trap`). The two side
conditions exclude each other, so the walk of an error goal splits on them; `boxhub_log`'s rule
takes ENV-04's `LogResumes` instead.

A client imports this module beside `ZigLean.Sep.Fsym.AutoAll`: a theorem carries the premises of the
modules it imports, and ENV-04 is about two functions of one host.
-/
namespace Zig

namespace Env.Import

/-- The host after a call of the import `name` that read `bytes`. -/
def after (H : Host) (name : String) (args : List Nat) (bytes : Array Byte) : Host :=
  (H.afterCall ⟨name, args, values bytes⟩).2

/-- Does the host return from that call? -/
def returns (H : Host) (name : String) (args : List Nat) (bytes : Array Byte) : Bool :=
  (H.ops.call H.env ⟨name, args, values bytes⟩).1

@[simp] theorem after_ops (H : Host) (name : String) (args : List Nat) (bytes : Array Byte) :
    (after H name args bytes).ops = H.ops := rfl

theorem after_log (H : Host) (name : String) (args : List Nat) (bytes : Array Byte) :
    (after H name args bytes).log = H.log ++ [.called ⟨name, args, values bytes⟩] := rfl

theorem defined_iff {bs : Array Byte} :
    Defined bs ↔ Linux.byteValues? bs.toList = some (values bs) := by
  unfold Defined values
  cases Linux.byteValues? bs.toList <;> simp

@[simp] theorem values_empty : values #[] = [] := rfl

theorem defined_empty : Defined #[] := rfl

/-- The values of the bytes that a byte string encodes are the string. -/
@[simp] theorem values_received (b : List UInt8) : values (Linux.received b) = b := by
  simp [values, Linux.received_eq, Linux.byteValues?_map]

theorem defined_received (b : List UInt8) : Defined (Linux.received b) := by
  simp [Defined, Linux.received_eq, Linux.byteValues?_map]

end Env.Import

section

open FAssn Env Env.Import

variable {H : Env.Host} {name : String} {args : List Nat} {P : FAssn} {p : Ptr} {n : Nat}
  {bs : Array Byte}

/-- The host's part of a call from which it returns. -/
theorem FTotalTriple.import_answer (hd : Defined bs) (hr : returns H name args bs = true) :
    FTotalTriple (hostOwn H ⋆ P) (answer name args bs)
      (fun _ => hostOwn (after H name args bs) ⋆ P) :=
  of_run fun m r rF hh hp hs => by
    have hH : m.host = H := hh.env hp
    obtain ⟨r₂, hb₂, rfl⟩ := envOwn_sep_elim hp
    refine ⟨(), _, _, ?_, (hh.putEnv (k := .host) (after H name args bs)).leaveSc true,
      envOwn_sep_intro hb₂, (hs.putEnv .host (after H name args bs)).leaveSc true⟩
    show answer name args bs m = _
    simp only [answer, defined_iff.mp hd, hH]
    exact if_pos hr

/-- The host's part of a call in which it ends the activation. -/
theorem FErrTriple.import_answer_ends {E : Error → Prop} (hd : Defined bs)
    (hr : returns H name args bs = false) (hE : E .trap) :
    FErrTriple E (hostOwn H ⋆ P) (answer name args bs) (fun _ => ⟪False⟫) := by
  intro m r rF hh hp _
  have hH : m.host = H := hh.env hp
  have hrun : (answer name args bs).run m = throw .trap := by
    show answer name args bs m = _
    simp only [answer, defined_iff.mp hd, hH]
    exact if_neg (by simpa [returns] using hr)
  rw [hrun]
  exact hE

/-- The bytes that a call reads, from any resource that a load may read them of. -/
theorem FTotalTriple.import_readBytes (hs : bs.size = n) (h : 0 < n → ReadAt p 1 bs P) :
    FTotalTriple P (readBytes p n) (fun x => ⟪x = bs⟫ ⋆ P) := by
  unfold readBytes
  by_cases hn : n = 0
  · rw [if_pos hn]
    have e : bs = #[] := Array.eq_empty_of_size_eq_zero (hs.trans hn)
    exact (FTotalTriple.ret (Q := fun x => ⟪x = bs⟫ ⋆ P) #[]).pre fun _ hp =>
      sep_lift.mpr ⟨e.symm, hp⟩
  · rw [if_neg hn]
    exact FTotalTriple.loadBytes_of (h (Nat.pos_of_ne_zero hn)) (Nat.pos_of_ne_zero hn) hs

/-- **A call of a host import that returns**: the host after the call; the bytes stay. -/
theorem FTotalTriple.importCall_of (hs : bs.size = n) (h : 0 < n → ReadAt p 1 bs P)
    (hd : Defined bs) (hr : returns H name args bs = true) :
    FTotalTriple (hostOwn H ⋆ P) (importCall name args p n)
      (fun _ => hostOwn (after H name args bs) ⋆ P) := by
  refine FTotalTriple.bind (((FTotalTriple.import_readBytes hs h).frame (R := hostOwn H)).pre
    fun _ hp => sep_comm hp) fun x => ?_
  refine FTotalTriple.pre (P := ⟪x = bs⟫ ⋆ (P ⋆ hostOwn H)) (.lift fun hx => ?_) fun _ hp => sep_assoc hp
  subst hx
  exact (FTotalTriple.import_answer hd hr).pre fun _ hp => sep_comm hp

/-- **A call in which the host ends the activation**: the run ends with `.trap`. -/
theorem FErrTriple.importCall_ends_of {E : Error → Prop} (hs : bs.size = n)
    (h : 0 < n → ReadAt p 1 bs P) (hd : Defined bs) (hr : returns H name args bs = false)
    (hE : E .trap) :
    FErrTriple E (hostOwn H ⋆ P) (importCall name args p n) (fun _ => ⟪False⟫) := by
  refine FErrTriple.bind (.ofTotal (((FTotalTriple.import_readBytes hs h).frame
    (R := hostOwn H)).pre fun _ hp => sep_comm hp)) fun x => ?_
  refine FErrTriple.pre (P := ⟪x = bs⟫ ⋆ (P ⋆ hostOwn H)) (.lift fun hx => ?_) fun _ hp => sep_assoc hp
  subst hx
  exact (FErrTriple.import_answer_ends hd hr hE).pre fun _ hp => sep_comm hp

/-! ## `boxhub_log` and `boxhub_panic`

The range starts at any pointer `p` into the bytes at `q`; a whole buffer is `p = q`. -/

namespace Env.Import

/-- The `n` bytes from the pointer `p` on of the bytes `bs` at `q` (what the host reads). -/
def part (bs : Array Byte) (q p : Ptr) (n : Nat) : Array Byte :=
  bs.extract (p.off - q.off).toNat ((p.off - q.off).toNat + n)

theorem part_size {bs : Array Byte} {q p : Ptr} {n : Nat}
    (hk : (p.off - q.off).toNat + n ≤ bs.size) : (part bs q p n).size = n := by
  simp [part]; omega

theorem readAt_part {bs : Array Byte} {q p : Ptr} {n A S : Nat} {K : BlockKind}
    (hpb : p.block = q.block) (hpo : q.off ≤ p.off) (hk : (p.off - q.off).toNat + n ≤ bs.size)
    (hn : 0 < n) : ReadAt p 1 (part bs q p n) (up (Zig.bytesAt q A S K bs)) := by
  have h := ReadAt.bytesAt_part (p := q) (al := 1) (A := A) (S := S) (K := K)
    (o := (p.off - q.off).toNat) (Nat.mod_one _) hn hk
  rwa [add_off_sub hpb hpo] at h

theorem readAt_cpart {bs : Array Byte} {q p : Ptr} {n A : Nat} (hpb : p.block = q.block)
    (hpo : q.off ≤ p.off) (hk : (p.off - q.off).toNat + n ≤ bs.size) (hn : 0 < n) :
    ReadAt p 1 (part bs q p n) (cbytesAt q A bs) := fun m r rF hh hp => by
  -- The range is itself known `const` bytes, and it is not empty.
  obtain ⟨b, blk, hpb', hblk, hl, h0, hlo, -, hx⟩ :=
    ReadAt.cbytesAt (a := 1) (A := A) (Nat.mod_one _) (by omega : 0 < bs.size) m r rF hh hp
  refine ⟨b, blk, hpb.trans hpb', hblk, hl, by omega, by omega, Nat.mod_one _, fun i hi => ?_⟩
  have hi' : i < n := by simpa [part_size hk] using hi
  have h := hx ((p.off - q.off).toNat + i) (by omega)
  rw [show p.off.toNat + i = q.off.toNat + ((p.off - q.off).toNat + i) by omega, h]
  simp [part]

end Env.Import

section

variable {w : PtrWidth} {q : Ptr} {A S : Nat} {K : BlockKind} {level : BitVec 32} {c : BitVec w.bits}

/-- **`boxhub_log`** of owned, defined bytes: the host after the call. -/
@[fsym] theorem FTotalTriple.boxhubLog_bytesAt (hl : Boxhub.LogResumes H.ops)
    (hpb : p.block = q.block) (hpo : q.off ≤ p.off) (hk : (p.off - q.off).toNat + c.toNat ≤ bs.size)
    (hd : Defined (part bs q p c.toNat)) :
    FTotalTriple (hostOwn H ⋆ up (bytesAt q A S K bs)) (Boxhub.log w (level, p, c))
      (fun _ => hostOwn (after H "boxhub_log" [level.toNat] (part bs q p c.toNat)) ⋆
        up (bytesAt q A S K bs)) :=
  FTotalTriple.importCall_of (part_size hk) (readAt_part hpb hpo hk) hd (hl _ _ _)

/-- **`boxhub_log`** of the bytes of a `const` global. -/
@[fsym] theorem FTotalTriple.boxhubLog_cbytesAt (hl : Boxhub.LogResumes H.ops)
    (hpb : p.block = q.block) (hpo : q.off ≤ p.off) (hk : (p.off - q.off).toNat + c.toNat ≤ bs.size)
    (hd : Defined (part bs q p c.toNat)) :
    FTotalTriple (hostOwn H ⋆ cbytesAt q A bs) (Boxhub.log w (level, p, c))
      (fun _ => hostOwn (after H "boxhub_log" [level.toNat] (part bs q p c.toNat)) ⋆
        cbytesAt q A bs) :=
  FTotalTriple.importCall_of (part_size hk) (readAt_cpart hpb hpo hk) hd (hl _ _ _)

/-- **`boxhub_panic`** of owned, defined bytes, when the host returns. -/
@[fsym] theorem FTotalTriple.boxhubPanic_bytesAt (hpb : p.block = q.block) (hpo : q.off ≤ p.off)
    (hk : (p.off - q.off).toNat + c.toNat ≤ bs.size) (hd : Defined (part bs q p c.toNat))
    (hr : returns H "boxhub_panic" [] (part bs q p c.toNat) = true) :
    FTotalTriple (hostOwn H ⋆ up (bytesAt q A S K bs)) (Boxhub.panic w (p, c))
      (fun _ => hostOwn (after H "boxhub_panic" [] (part bs q p c.toNat)) ⋆
        up (bytesAt q A S K bs)) :=
  FTotalTriple.importCall_of (part_size hk) (readAt_part hpb hpo hk) hd hr

/-- **`boxhub_panic`** of owned, defined bytes, when the host ends the activation. -/
@[fsym] theorem FErrTriple.boxhubPanic_bytesAt_ends {E : Error → Prop} (hpb : p.block = q.block)
    (hpo : q.off ≤ p.off) (hk : (p.off - q.off).toNat + c.toNat ≤ bs.size)
    (hd : Defined (part bs q p c.toNat))
    (hr : ¬returns H "boxhub_panic" [] (part bs q p c.toNat) = true) (hE : E .trap) :
    FErrTriple E (hostOwn H ⋆ up (bytesAt q A S K bs)) (Boxhub.panic w (p, c)) (fun _ => ⟪False⟫) :=
  FErrTriple.importCall_ends_of (part_size hk) (readAt_part hpb hpo hk) hd (by simpa using hr) hE

/-- **`boxhub_panic`** of the bytes of a `const` global (a string literal), when the host returns. -/
@[fsym] theorem FTotalTriple.boxhubPanic_cbytesAt (hpb : p.block = q.block) (hpo : q.off ≤ p.off)
    (hk : (p.off - q.off).toNat + c.toNat ≤ bs.size) (hd : Defined (part bs q p c.toNat))
    (hr : returns H "boxhub_panic" [] (part bs q p c.toNat) = true) :
    FTotalTriple (hostOwn H ⋆ cbytesAt q A bs) (Boxhub.panic w (p, c))
      (fun _ => hostOwn (after H "boxhub_panic" [] (part bs q p c.toNat)) ⋆ cbytesAt q A bs) :=
  FTotalTriple.importCall_of (part_size hk) (readAt_cpart hpb hpo hk) hd hr

/-- **`boxhub_panic`** of the bytes of a `const` global, when the host ends the activation. -/
@[fsym] theorem FErrTriple.boxhubPanic_cbytesAt_ends {E : Error → Prop} (hpb : p.block = q.block)
    (hpo : q.off ≤ p.off) (hk : (p.off - q.off).toNat + c.toNat ≤ bs.size)
    (hd : Defined (part bs q p c.toNat))
    (hr : ¬returns H "boxhub_panic" [] (part bs q p c.toNat) = true) (hE : E .trap) :
    FErrTriple E (hostOwn H ⋆ cbytesAt q A bs) (Boxhub.panic w (p, c)) (fun _ => ⟪False⟫) :=
  FErrTriple.importCall_ends_of (part_size hk) (readAt_cpart hpb hpo hk) hd (by simpa using hr) hE

end

end

end Zig
