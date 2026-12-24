import ZigLean.Sep.Iface.WriterIface
import ZigLean.Sep.Inv.Offer

/-!
# Streaming file I/O behind `std.Io`'s vtable: one contract for every implementation (E03)

`std.Io.File`'s `writeStreaming`, `writeStreamingAll` and `readStreaming` (Zig 0.16.0, 0.17.1)
call the slot `operate` of `Io.VTable` with an `Io.Operation`, and `close` calls the slot
`fileClose`. The contract of the two slots is stated here once, for every implementation, in the
one contract form of an interface function (`FnSpec`, `Dispatch.lean`), and for every type of
context, file, operation and result (`FileOps`: how the operation and the result of a translation
are built).

* `Open f l` and `Closed f l` are the implementation's own assertions, opaque to a client: the
  handle `f` is open, or was closed, and `l : FileLog` is what went through it: the bytes the
  implementation accepted and the bytes it delivered. `R` is state that belongs to no file.
* **Write** (`header`, then every slice of `data`, the last one `splat` times: `fileBytes`): the
  slices are read and returned unchanged. `.ok n` means partial progress: `n` is at most the number
  of offered bytes, and exactly the first `n` were accepted. An error is one of the errors `Ew` or
  `error.Canceled`, and the accepted bytes grew by some prefix of the offered ones: an
  implementation may fail after a part of the bytes.
* **Read**: `.ok n` filled the first `n` bytes of the buffers, in order, with `n` bytes that the
  file delivered; the bytes after them are any. An error is one of `Er` or `error.Canceled`; then
  the buffers hold any bytes, and what the file had delivered may be lost.
* **Close**: takes the open handles and gives them back closed, so a client that uses a closed
  handle, or closes one twice, has no proof.

`.ok 0` is allowed for both (Zig: "May return 0 reads which is different than
`error.EndOfStream`"; the writers' `drain` alike, `WriterIface.lean`). A client's loop over a write
is therefore partial correctness (`CTriple`), and no rule here says that a call returns: whether an
implementation's retry after `EINTR` ends is no part of the contract.

The caller's obligation is `data.len ≠ 0`: `Io.Threaded` reads `data[data.len - 1]`.
-/

namespace Zig

open FAssn

/-- What went through a file handle: the bytes that the implementation accepted by writes and those
that it delivered by reads, in order. -/
structure FileLog where
  wrote : List UInt8 := []
  read : List UInt8 := []

/-- The arguments of `Io.Operation.FileWriteStreaming`. -/
structure FileWrite (F : Type) where
  file : F
  header : Slice
  data : Slice
  splat : BitVec 64

/-- How a translation builds the operations and results of the slot `operate`: the operation
`file_write_streaming`, the operation `file_read_streaming` of a file and its buffers, and the
result of each. -/
structure FileOps (F O T : Type) where
  write : FileWrite F → O
  read : F → Slice → O
  wrote : Except ErrName (BitVec 64) → T
  got : Except ErrName (BitVec 64) → T

/-- A header, which may be absent (`&.{}`, whose pointer owns no byte). -/
def headerAt (s : Slice) : Option DataPart → FAssn
  | none => ⟪s.len = 0⟫
  | some d => ⟪s = d.s ∧ s.len.toNat = d.bytes.length⟫ ⋆
      up (bytesAt s.ptr d.A d.S d.K (d.bytes.map wbyte).toArray)

/-- The bytes that a write offers: the header, then `data`, its last slice `splat` times. -/
def fileBytes (hd : Option DataPart) (D : List DataPart) (splat : Nat) : List UInt8 :=
  (hd.map (·.bytes)).getD [] ++ flat D splat

/-- One slice offered once, without a header (`writeStreamingAll`'s call). -/
@[simp, fsym_arith] theorem fileBytes_single (d : DataPart) : fileBytes none [d] 1 = d.bytes := by
  simp [fileBytes]

/-- One buffer of a read: the slice, its block's address, size and kind, and the bytes it holds. -/
structure BufPart where
  s : Slice
  A : Nat
  S : Nat
  K : BlockKind
  bytes : Array Byte

/-- The buffers `D` at `p` (an array of `[]u8`, 16 bytes each) and their bytes, in blocks that the
implementation can write. -/
def buffersAt (p : Ptr) : List BufPart → FAssn
  | [] => FAssn.emp
  | d :: ds => up (pts p 8 d.s) ⋆ ⟪d.K ≠ .constGlobal ∧ d.bytes.size = d.s.len.toNat⟫ ⋆
      up (bytesAt d.s.ptr d.A d.S d.K d.bytes) ⋆ buffersAt (p.add 16) ds

/-- A buffer without its bytes: what a read keeps of it. -/
def BufPart.place (d : BufPart) : Slice × Nat × Nat × BlockKind := (d.s, d.A, d.S, d.K)

/-- The bytes of the buffers in order. -/
def bufferBytes (D : List BufPart) : List Byte := (D.map (·.bytes.toList)).flatten

/-- The files `fs` at `p`, `size` bytes each (`fileClose`'s argument). -/
def filesAt {F : Type} [Enc F] (p : Ptr) (a : Nat) : List F → FAssn
  | [] => FAssn.emp
  | f :: fs => up (pts p a f) ⋆ filesAt (p.add (Enc.size F)) a fs

/-- Every file of `fs` with its log. -/
def eachFile {F : Type} (P : F → FileLog → FAssn) : List (F × FileLog) → FAssn
  | [] => FAssn.emp
  | f :: fs => P f.1 f.2 ⋆ eachFile P fs

/-- The files `fs` at `p`, each with its struct and its state `P`: `filesAt` and `eachFile` in one
list (`filesWith_split`). A loop over the files keeps the ones it has treated in this form
(`filesWith_snoc`) beside the `filesAt`/`eachFile` of the rest. -/
def filesWith {F : Type} [Enc F] (P : F → FileLog → FAssn) (p : Ptr) (a : Nat) :
    List (F × FileLog) → FAssn
  | [] => FAssn.emp
  | f :: fs => (up (pts p a f.1) ⋆ P f.1 f.2) ⋆ filesWith P (p.add (Enc.size F)) a fs

/-- The file after the files `xs` joins them. -/
theorem filesWith_snoc {F : Type} [Enc F] {P : F → FileLog → FAssn} {a : Nat} {f : F} {l : FileLog} :
    ∀ {xs : List (F × FileLog)} {p : Ptr}, EUpd
      (filesWith P p a xs ⋆ (up (pts (p.add ((Enc.size F * xs.length : Nat) : Int)) a f) ⋆ P f l))
      (filesWith P p a (xs ++ [(f, l)]))
  | [], p => EUpd.of_imp fun _ h => by
    simp only [List.length_nil, Nat.mul_zero, Int.cast_ofNat_Int, Ptr.add_zero] at h
    exact sep_comm h
  | x :: xs, p => EUpd.trans (EUpd.of_imp fun _ h => sep_assoc h)
    (EUpd.frameL (EUpd.trans (EUpd.of_imp fun _ h => by
      refine sep_mono_right (fun _ h => ?_) h
      rw [Ptr.add_add, show ((Enc.size F : Nat) : Int) + ((Enc.size F * xs.length : Nat) : Int) =
        ((Enc.size F * (x :: xs).length : Nat) : Int) by
          rw [List.length_cons, Nat.mul_succ]; omega]
      exact h) filesWith_snoc))

/-- The structs and the states of the files, apart. -/
theorem filesWith_split {F : Type} [Enc F] {P : F → FileLog → FAssn} {a : Nat} :
    ∀ {fs : List (F × FileLog)} {p : Ptr}, EUpd (filesWith P p a fs)
      (filesAt p a (fs.map (·.1)) ⋆ eachFile P fs)
  | [], _ => EUpd.of_imp fun _ h => sep_emp.mpr h
  | f :: fs, p => EUpd.trans (EUpd.frameL filesWith_split) (EUpd.of_imp fun _ h => by
    have e : ((up (pts p a f.1) ⋆ P f.1 f.2) ⋆
          (filesAt (p.add (Enc.size F)) a (fs.map (·.1)) ⋆ eachFile P fs)) =
        ((up (pts p a f.1) ⋆ filesAt (p.add (Enc.size F)) a (fs.map (·.1))) ⋆
          (P f.1 f.2 ⋆ eachFile P fs)) := by ac_rfl
    exact (congrFun e _).mp h)

section FileIface

variable {Tgt C F O T : Type}

/-- The precondition of `operate` at a write `q`: the open file, the header and the slices `D`, at
least one. -/
def fileWritePre (V : FileOps F O T) (ctx : C) (R : FAssn) (Open : F → FileLog → FAssn)
    (q : FileWrite F) (l : FileLog) (hd : Option DataPart) (D : List DataPart) (a : C × O) : FAssn :=
  ⟪a.1 = ctx ∧ a.2 = V.write q ∧ D ≠ [] ∧ q.data.len.toNat = D.length⟫ ⋆
    R ⋆ Open q.file l ⋆ headerAt q.header hd ⋆ dataAt q.data.ptr D

/-- What a write leaves of the log `l`, by its result `r`, when it offered `offered`: canceled, the
first `n` bytes accepted, or an error of `Ew`. -/
def FileWrote (V : FileOps F O T) (Ew : Array ErrName) (l l' : FileLog) (offered : List UInt8)
    (r : Except ErrName T) : Prop :=
  (r = .error "Canceled" ∧ ∃ k, l' = { l with wrote := l.wrote ++ offered.take k }) ∨
  (∃ n : BitVec 64, r = .ok (V.wrote (.ok n)) ∧ n.toNat ≤ offered.length ∧
    l' = { l with wrote := l.wrote ++ offered.take n.toNat }) ∨
  ∃ e, r = .ok (V.wrote (.error e)) ∧ Ew.contains e = true ∧
    ∃ k, l' = { l with wrote := l.wrote ++ offered.take k }

/-- A canceled write may have accepted nothing. -/
@[fsym] theorem FileWrote.canceled {V : FileOps F O T} {Ew : Array ErrName} {l : FileLog}
    {offered : List UInt8} : FileWrote V Ew l l offered (.error "Canceled") :=
  .inl ⟨rfl, 0, by simp⟩

/-- The postcondition of `operate` at a write: the slices are unchanged and the file is open, with
the log that the result says (`FileWrote`). -/
def fileWritePost (V : FileOps F O T) (Ew : Array ErrName) (R : FAssn) (Open : F → FileLog → FAssn)
    (q : FileWrite F) (l : FileLog) (hd : Option DataPart) (D : List DataPart) (_ : C × O)
    (r : Except ErrName T) : FAssn :=
  R ⋆ headerAt q.header hd ⋆ dataAt q.data.ptr D ⋆ FAssn.ex fun l' : FileLog =>
    ⟪FileWrote V Ew l l' (fileBytes hd D q.splat.toNat) r⟫ ⋆ Open q.file l'

/-- The precondition of `operate` at a read into the buffers `D`, at least one. -/
def fileReadPre (V : FileOps F O T) (ctx : C) (R : FAssn) (Open : F → FileLog → FAssn)
    (f : F) (data : Slice) (l : FileLog) (D : List BufPart) (a : C × O) : FAssn :=
  ⟪a.1 = ctx ∧ a.2 = V.read f data ∧ D ≠ [] ∧ data.len.toNat = D.length⟫ ⋆
    R ⋆ Open f l ⋆ buffersAt data.ptr D

/-- What a read leaves of the log `l` and the buffers' bytes `bs`, by its result `r`: canceled, the
first `n` bytes filled, or an error of `Er`. -/
def FileGot (V : FileOps F O T) (Er : Array ErrName) (l l' : FileLog) (bs : List Byte)
    (r : Except ErrName T) : Prop :=
  (r = .error "Canceled" ∧ ∃ lost, l' = { l with read := l.read ++ lost }) ∨
  (∃ (n : BitVec 64) (got : List UInt8), r = .ok (V.got (.ok n)) ∧ got.length = n.toNat ∧
    n.toNat ≤ bs.length ∧ bs.take n.toNat = got.map wbyte ∧ l' = { l with read := l.read ++ got }) ∨
  ∃ e, r = .ok (V.got (.error e)) ∧ Er.contains e = true ∧ ∃ lost, l' = { l with read := l.read ++ lost }

/-- A canceled read may have lost nothing. -/
@[fsym] theorem FileGot.canceled {V : FileOps F O T} {Er : Array ErrName} {l : FileLog}
    {bs : List Byte} : FileGot V Er l l bs (.error "Canceled") :=
  .inl ⟨rfl, [], by simp⟩

/-- The postcondition of `operate` at a read: the same buffers, with the bytes and the log that the
result says (`FileGot`). -/
def fileReadPost (V : FileOps F O T) (Er : Array ErrName) (R : FAssn) (Open : F → FileLog → FAssn)
    (f : F) (data : Slice) (l : FileLog) (D : List BufPart) (_ : C × O) (r : Except ErrName T) :
    FAssn :=
  R ⋆ FAssn.ex fun D' : List BufPart => FAssn.ex fun l' : FileLog =>
    ⟪D'.map (·.place) = D.map (·.place) ∧ FileGot V Er l l' (bufferBytes D') r⟫ ⋆
      Open f l' ⋆ buffersAt data.ptr D'

/-! ### The results of std's wrappers

`Io.File.writeStreaming` and `readStreaming` call `operate` and return the result of the operation,
the two error layers of the slot (`Cancelable!Operation.Result`, whose payload is again an error
union) joined into one. -/

/-- What a streaming write leaves of the log `l`, by its result `r`, when it offered `offered`: the
first `n` bytes accepted, or a cancellation or an error of `Ew` after some prefix. -/
def StreamWrote (Ew : Array ErrName) (l l' : FileLog) (offered : List UInt8) :
    Except ErrName (BitVec 64) → Prop
  | .ok n => n.toNat ≤ offered.length ∧ l' = { l with wrote := l.wrote ++ offered.take n.toNat }
  | .error e => (e = "Canceled" ∨ Ew.contains e = true) ∧
      ∃ k, l' = { l with wrote := l.wrote ++ offered.take k }

section StreamWrote

variable {Ew : Array ErrName} {l : FileLog} {offered : List UInt8} {n : BitVec 64} {e : ErrName}
  {k : Nat}

@[fsym] theorem StreamWrote.ok (h : n.toNat ≤ offered.length) :
    StreamWrote Ew l { l with wrote := l.wrote ++ offered.take n.toNat } offered (.ok n) := ⟨h, rfl⟩

@[fsym] theorem StreamWrote.canceled :
    StreamWrote Ew l { l with wrote := l.wrote ++ offered.take k } offered (.error "Canceled") :=
  ⟨.inl rfl, k, rfl⟩

@[fsym] theorem StreamWrote.failed (h : Ew.contains e = true) :
    StreamWrote Ew l { l with wrote := l.wrote ++ offered.take k } offered (.error e) :=
  ⟨.inr h, k, rfl⟩

/-! A write in parts: the write of a whole of which `i` bytes are accepted, then the rest offered. The
relation composes, so it is the invariant of a loop over writes, with the index as the result
(`ZigLean/Sep/Inv/Offer.lean`). -/

variable {l₁ l₂ : FileLog} {i j : BitVec 64} {r : Except ErrName (BitVec 64)}

@[fsym] theorem StreamWrote.start (h : j.toNat = 0) : StreamWrote Ew l l offered (.ok j) :=
  ⟨by omega, by simp [h]⟩

@[fsym] theorem StreamWrote.next (h₁ : StreamWrote Ew l l₁ offered (.ok i))
    (h₂ : StreamWrote Ew l₁ l₂ (offered.drop i.toNat) (.ok n)) (hj : j.toNat = i.toNat + n.toNat) :
    StreamWrote Ew l l₂ offered (.ok j) := by
  obtain ⟨hi, rfl⟩ := h₁
  obtain ⟨hn, rfl⟩ := h₂
  simp at hn
  exact ⟨by omega, by simp [hj, List.take_add]⟩

@[fsym] theorem StreamWrote.fails (h₁ : StreamWrote Ew l l₁ offered (.ok i))
    (h₂ : StreamWrote Ew l₁ l₂ (offered.drop i.toNat) (.error e)) :
    StreamWrote Ew l l₂ offered (.error e) := by
  obtain ⟨hi, rfl⟩ := h₁
  obtain ⟨hn, k, rfl⟩ := h₂
  exact ⟨hn, i.toNat + k, by simp [List.take_add]⟩

@[fsym] theorem StreamWrote.atMost (h : StreamWrote Ew l l₁ offered r) (hk : offered.length = k) :
    AtMost r k := by
  subst hk
  cases r with | ok => exact h.1 | error => trivial

end StreamWrote

/-- What a write of all of `offered` leaves of the log `l` (`writeStreamingAll`), by its result: all
bytes accepted, or a cancellation or an error of `Ew` after some prefix. -/
def StreamWroteAll (Ew : Array ErrName) (l l' : FileLog) (offered : List UInt8) :
    Except ErrName Unit → Prop
  | .ok _ => l' = { l with wrote := l.wrote ++ offered }
  | .error e => StreamWrote Ew l l' offered (.error e)

section StreamWroteAll

variable {Ew : Array ErrName} {l l' : FileLog} {offered : List UInt8}

@[fsym] theorem StreamWroteAll.ok {n : BitVec 64} {u : Unit}
    (h : StreamWrote Ew l l' offered (.ok n)) (hn : n.toNat = offered.length) :
    StreamWroteAll Ew l l' offered (.ok u) := by
  obtain ⟨_, rfl⟩ := h
  simp [StreamWroteAll, hn]

@[fsym] theorem StreamWroteAll.failed {e : ErrName} (h : StreamWrote Ew l l' offered (.error e)) :
    StreamWroteAll Ew l l' offered (.error e) := h

end StreamWroteAll

/-- What a streaming read leaves of the log `l` and the buffers' bytes `bs`, by its result `r`: the
first `n` bytes filled, or a cancellation or an error of `Er`, which may lose delivered bytes. -/
def StreamGot (Er : Array ErrName) (l l' : FileLog) (bs : List Byte) :
    Except ErrName (BitVec 64) → Prop
  | .ok n => ∃ got : List UInt8, got.length = n.toNat ∧ n.toNat ≤ bs.length ∧
      bs.take n.toNat = got.map wbyte ∧ l' = { l with read := l.read ++ got }
  | .error e => (e = "Canceled" ∨ Er.contains e = true) ∧ ∃ lost, l' = { l with read := l.read ++ lost }

section StreamGot

variable {Er : Array ErrName} {l : FileLog} {bs : List Byte} {n : BitVec 64} {e : ErrName}
  {got : List UInt8}

@[fsym] theorem StreamGot.ok (h : got.length = n.toNat) (hn : n.toNat ≤ bs.length)
    (hb : bs.take n.toNat = got.map wbyte) :
    StreamGot Er l { l with read := l.read ++ got } bs (.ok n) := ⟨got, h, hn, hb, rfl⟩

@[fsym] theorem StreamGot.canceled :
    StreamGot Er l { l with read := l.read ++ got } bs (.error "Canceled") := ⟨.inl rfl, got, rfl⟩

@[fsym] theorem StreamGot.failed (h : Er.contains e = true) :
    StreamGot Er l { l with read := l.read ++ got } bs (.error e) := ⟨.inr h, got, rfl⟩

end StreamGot

/-- The precondition of `fileClose`: the open files `fs` in the slice. -/
def fileClosePre [Enc F] (ctx : C) (al : Nat) (R : FAssn) (Open : F → FileLog → FAssn)
    (fs : List (F × FileLog)) (a : C × Slice) : FAssn :=
  ⟪a.1 = ctx ∧ a.2.len.toNat = fs.length⟫ ⋆
    R ⋆ filesAt a.2.ptr al (fs.map (·.1)) ⋆ eachFile Open fs

/-- The postcondition of `fileClose`: every file is closed, with the log it had. -/
def fileClosePost [Enc F] (al : Nat) (R : FAssn) (Closed : F → FileLog → FAssn)
    (fs : List (F × FileLog)) (a : C × Slice) (_ : Unit) : FAssn :=
  R ⋆ filesAt a.2.ptr al (fs.map (·.1)) ⋆ eachFile Closed fs

/-- The write step of the contract (an `fsym` rule: `fsym [FnSpec.fileWrite h]`), at the operation's
fields, which the call determines one by one. -/
theorem FnSpec.fileWrite {V : FileOps F O T} {Ew : Array ErrName} {ctx : C} {R : FAssn}
    {Open : F → FileLog → FAssn} {op : C × O → ConcM Tgt (Except ErrName T)}
    (h : ∀ q l hd D, FnSpec (fileWritePre V ctx R Open q l hd D) (fileWritePost V Ew R Open q l hd D) op)
    (f : F) (header data : Slice) (splat : BitVec 64) (l : FileLog) (hd : Option DataPart)
    (D : List DataPart) :
    CTriple (⟪D ≠ [] ∧ data.len.toNat = D.length⟫ ⋆ R ⋆ Open f l ⋆ headerAt header hd ⋆ dataAt data.ptr D)
      (op (ctx, V.write ⟨f, header, data, splat⟩))
      (fun r => R ⋆ headerAt header hd ⋆ dataAt data.ptr D ⋆ FAssn.ex fun l' : FileLog =>
        ⟪FileWrote V Ew l l' (fileBytes hd D splat.toNat) r⟫ ⋆ Open f l') :=
  ((h ⟨f, header, data, splat⟩ l hd D).call (ctx, V.write ⟨f, header, data, splat⟩)).pre fun _ hr =>
    let ⟨hD, hr⟩ := sep_lift.1 hr
    sep_lift.2 ⟨⟨rfl, rfl, hD⟩, hr⟩

/-- The read step of the contract (an `fsym` rule: `fsym [FnSpec.fileRead h]`). -/
theorem FnSpec.fileRead {V : FileOps F O T} {Er : Array ErrName} {ctx : C} {R : FAssn}
    {Open : F → FileLog → FAssn} {op : C × O → ConcM Tgt (Except ErrName T)}
    (h : ∀ f data l D, FnSpec (fileReadPre V ctx R Open f data l D) (fileReadPost V Er R Open f data l D) op)
    (f : F) (data : Slice) (l : FileLog) (D : List BufPart) :
    CTriple (⟪D ≠ [] ∧ data.len.toNat = D.length⟫ ⋆ R ⋆ Open f l ⋆ buffersAt data.ptr D)
      (op (ctx, V.read f data))
      (fun r => R ⋆ FAssn.ex fun D' : List BufPart => FAssn.ex fun l' : FileLog =>
        ⟪D'.map (·.place) = D.map (·.place) ∧ FileGot V Er l l' (bufferBytes D') r⟫ ⋆
          Open f l' ⋆ buffersAt data.ptr D') :=
  ((h f data l D).call (ctx, V.read f data)).pre fun _ hr =>
    let ⟨hD, hr⟩ := sep_lift.1 hr
    sep_lift.2 ⟨⟨rfl, rfl, hD⟩, hr⟩

/-- The close step of the contract (an `fsym` rule: `fsym [FnSpec.fileClose h]`). -/
theorem FnSpec.fileClose [Enc F] {ctx : C} {al : Nat} {R : FAssn} {Open Closed : F → FileLog → FAssn}
    {close : C × Slice → ConcM Tgt Unit}
    (h : ∀ fs, FnSpec (fileClosePre ctx al R Open fs) (fileClosePost al R Closed fs) close)
    (s : Slice) (fs : List (F × FileLog)) :
    CTriple (⟪s.len.toNat = fs.length⟫ ⋆ R ⋆ filesAt s.ptr al (fs.map (·.1)) ⋆ eachFile Open fs)
      (close (ctx, s))
      (fun _ => R ⋆ filesAt s.ptr al (fs.map (·.1)) ⋆ eachFile Closed fs) :=
  ((h fs).call (ctx, s)).pre fun _ hr =>
    let ⟨hn, hr⟩ := sep_lift.1 hr
    sep_lift.2 ⟨⟨rfl, hn⟩, hr⟩

end FileIface

end Zig
