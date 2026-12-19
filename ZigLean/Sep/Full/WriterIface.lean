import ZigLean.Sep.Full.Dispatch

/-!
# `std.Io.Writer` behind its vtable: one contract for every implementation (E03)

`std.Io.Writer` (Zig 0.15.2, 0.16.0, 0.17.1) is a header `{ vtable, buffer, end }` whose
`buffer[0..end]` holds the buffered bytes, and a vtable that the caller supplies
(`docs/interfaces.md`). Its clients (`writeAll`, `write`, `flush`, every `print`) copy into the
buffer themselves and call `drain` and `flush` when it is full or on request. The contract is
stated here once, for every implementation, in the one contract form of an interface function
(`FnSpec`, `Dispatch.lean`):

* `S : Ptr → List UInt8 → FAssn` is the implementation's **sink**: the writer at `w` has
  delivered the bytes `out`. It is a parameter, opaque to a client.
* `writerAt w vt buf pend`: the header at `w` (its vtable `vt`, its buffer slice `buf`, its
  `end` = `pend.length`) and the buffer's bytes: the buffered bytes `pend`, then the free ones.
  The **logical stream** of the writer is `out ++ pend`.
* `drain (w, data, splat)`: the parts `D` of `data` (`DataPart`: a slice, its block and its
  bytes) are read and returned unchanged; `flat D splat` are the bytes the call offers (the last
  part `splat` times). The caller calls it only when they do not fit into the buffer's free
  bytes, or with none offered and some buffered (`defaultFlush`): Zig's obligation of the caller,
  without which std's `fixedDrain` panics. On `.ok n`, `n ≤ (flat D splat).length` and the logical stream grew by
  exactly the first `n` offered bytes; on an error it is `error.WriteFailed`, the delivered bytes
  only grew, and the logical stream is a prefix of the old one followed by the offered bytes.
  The header may name another buffer afterwards (Zig: "modifies `end` and `buffer` in an
  implementation-defined manner"); the vtable stays.
* `flush w`: on `.ok` the logical stream is unchanged (an implementation may keep `end`
  nonzero, as `Allocating` does); on an error, as for `drain`.

What an implementation needs to meet it (so that `File.Writer.drain` can be proved against it
unchanged): ownership of the header and of the buffer's bytes (pre), its own state in `S` (the
file's accepted bytes and position, for `File.Writer` the `operate`/positional `Io` slots), and
never dropping a delivered byte. `drain` may return `0` (Zig: "does not indicate stream end"),
so a client's loop over it is partial correctness (`CTriple`).

A client calls through the program's dispatch (`Table.callOr t e f`, premise EXT-05) and assumes
the contract of the function that the call runs (`Table.contract_of_sel`/`_of_fresh`).
`FnSpec.writerDrain` and `FnSpec.writerFlush` are the two calls as `fsym` reads them.
-/

namespace Zig
namespace Full

open FAssn

/-- The memory byte of a stream byte. -/
def wbyte (x : UInt8) : Byte := .int (BitVec.ofNat 8 x.toNat)

/-- The header of a `std.Io.Writer` at `w` (`vtable`, `buffer`, `end` at bytes 0, 8 and 24) and
its buffer's bytes, two regions of one writable block: the buffered bytes `pend` at
`buffer[0..end]` and the free bytes `rest` at `buffer[end..]`, where a client copies to. -/
def writerAt (w vt : Ptr) (buf : Slice) (pend : List UInt8) : FAssn :=
  up (pts w 8 vt) ⋆ up (pts (w.add 8) 8 buf) ⋆ up (pts (w.add 24) 8 (BitVec.ofNat 64 pend.length)) ⋆
    FAssn.ex fun A : Nat => FAssn.ex fun S : Nat => FAssn.ex fun K : BlockKind =>
      FAssn.ex fun rest : Array Byte =>
        ⟪pend.length + rest.size = buf.len.toNat⟫ ⋆
          up (regionIn buf.ptr A S K 1 (pend.map wbyte).toArray) ⋆
          up (regionIn (buf.ptr.add pend.length) A S K 1 rest)

/-- One element of a `drain`'s `data`: the slice, its block's address, size and kind, and its
bytes. -/
structure DataPart where
  s : Slice
  A : Nat
  S : Nat
  K : BlockKind
  bytes : List UInt8

/-- The bytes that `drain (w, data, splat)` offers: every part, the last one `splat` times. -/
def flat (D : List DataPart) (splat : Nat) : List UInt8 :=
  (D.dropLast.map (·.bytes)).flatten ++ (List.replicate splat (D.getLast?.map (·.bytes) |>.getD [])).flatten

/-- One part offered once: its bytes (`write`'s call, `&.{bytes}, 1`). -/
@[simp, fsym_arith] theorem flat_single (d : DataPart) : flat [d] 1 = d.bytes := by
  simp [flat]

/-- The slices of `D` at `p` (an array of `[]const u8`, 16 bytes each) and each slice's bytes. -/
def dataAt (p : Ptr) : List DataPart → FAssn
  | [] => FAssn.emp
  | d :: ds => up (pts p 8 d.s) ⋆ ⟪d.s.len.toNat = d.bytes.length⟫ ⋆
      up (bytesAt d.s.ptr d.A d.S d.K (d.bytes.map wbyte).toArray) ⋆ dataAt (p.add 16) ds

section WriterIface

variable {Tgt : Type}

/-- The precondition of `drain` at `(w, data, splat)`: the writer holds `pend` buffered and has
delivered `out`; `data` holds the parts `D`, at least one; and the caller's obligation of
`VTable.drain` (Zig: "may not be called if the data to be written could have been stored in
`buffer` instead"): the offered bytes do not fit into the free bytes of the buffer, or, as
`defaultFlush` calls it, none are offered and some are buffered. std's `fixedDrain` relies on it
(`assert(splat >= dest.len)` for a one-byte pattern). -/
def writerDrainPre (S : Ptr → List UInt8 → FAssn) (vt : Ptr) (buf : Slice) (pend out : List UInt8)
    (D : List DataPart) (a : Ptr × Slice × BitVec 64) : FAssn :=
  ⟪D ≠ [] ∧ a.2.1.len.toNat = D.length ∧
    (buf.len.toNat < pend.length + (flat D a.2.2.toNat).length ∨
      (flat D a.2.2.toNat = [] ∧ pend ≠ []))⟫ ⋆
    writerAt a.1 vt buf pend ⋆ S a.1 out ⋆ dataAt a.2.1.ptr D

/-- The postcondition of `drain`: on `.ok n`, the logical stream grew by the first `n` offered
bytes; on an error (`WriteFailed`), it is a prefix of the old one followed by the offered bytes.
In both, the delivered bytes only grew and `data` is unchanged. -/
def writerDrainPost (S : Ptr → List UInt8 → FAssn) (vt : Ptr) (_buf : Slice) (pend out : List UInt8)
    (D : List DataPart) (a : Ptr × Slice × BitVec 64) (r : Except ErrName (BitVec 64)) : FAssn :=
  dataAt a.2.1.ptr D ⋆ FAssn.ex fun buf' : Slice => FAssn.ex fun pend' : List UInt8 =>
    FAssn.ex fun out' : List UInt8 => writerAt a.1 vt buf' pend' ⋆ S a.1 out' ⋆
      ⟪out <+: out' ∧ match r with
        | .ok n => n.toNat ≤ (flat D a.2.2.toNat).length ∧
            out' ++ pend' = out ++ pend ++ (flat D a.2.2.toNat).take n.toNat
        | .error e => e = "WriteFailed" ∧ out' ++ pend' <+: out ++ pend ++ flat D a.2.2.toNat⟫

/-- The precondition of `flush` at `w`. -/
def writerFlushPre (S : Ptr → List UInt8 → FAssn) (vt : Ptr) (buf : Slice) (pend out : List UInt8)
    (w : Ptr) : FAssn :=
  writerAt w vt buf pend ⋆ S w out

/-- The postcondition of `flush`: on `.ok` the logical stream is unchanged; on an error
(`WriteFailed`) it is a prefix of it. The delivered bytes only grew. -/
def writerFlushPost (S : Ptr → List UInt8 → FAssn) (vt : Ptr) (_buf : Slice) (pend out : List UInt8)
    (w : Ptr) (r : Except ErrName Unit) : FAssn :=
  FAssn.ex fun buf' : Slice => FAssn.ex fun pend' : List UInt8 => FAssn.ex fun out' : List UInt8 =>
    writerAt w vt buf' pend' ⋆ S w out' ⋆
      ⟪out <+: out' ∧ match r with
        | .ok () => out' ++ pend' = out ++ pend
        | .error e => e = "WriteFailed" ∧ out' ++ pend' <+: out ++ pend⟫

/-- The `drain` step of the contract (an `fsym` rule: `fsym [FnSpec.writerDrain h]`). -/
theorem FnSpec.writerDrain {S : Ptr → List UInt8 → FAssn}
    {g : Ptr × Slice × BitVec 64 → ConcM Tgt (Except ErrName (BitVec 64))}
    (h : ∀ vt buf pend out D, FnSpec (writerDrainPre S vt buf pend out D)
      (writerDrainPost S vt buf pend out D) g)
    (vt : Ptr) (buf : Slice) (pend out : List UInt8) (D : List DataPart) (a : Ptr × Slice × BitVec 64) :
    CTriple (writerDrainPre S vt buf pend out D a) (g a) (writerDrainPost S vt buf pend out D a) :=
  (h vt buf pend out D).call a

/-- The `flush` step of the contract (an `fsym` rule: `fsym [FnSpec.writerFlush h]`). -/
theorem FnSpec.writerFlush {S : Ptr → List UInt8 → FAssn} {g : Ptr → ConcM Tgt (Except ErrName Unit)}
    (h : ∀ vt buf pend out, FnSpec (writerFlushPre S vt buf pend out) (writerFlushPost S vt buf pend out) g)
    (vt : Ptr) (buf : Slice) (pend out : List UInt8) (w : Ptr) :
    CTriple (writerFlushPre S vt buf pend out w) (g w) (writerFlushPost S vt buf pend out w) :=
  (h vt buf pend out).call w

/-! ## `WriterProgress`: a drain that makes progress

Zig's interface allows `drain` to return `.ok 0` without progress ("does not indicate stream
end"), so the drain contract above admits a writer under which a client's loop never ends, and a
client proved against it alone is partial (`CTriple`). `WriterProgress` is a second contract that
an implementation may meet besides it, not a part of it (decision on PR #1151, option B): every
`.ok n` takes an offered byte (`0 < n`) or delivers a buffered one (the delivered bytes grew
strictly). This bounds successful iterations. The contract is still a `CTriple`, so it does
not establish that an individual call returns. An implementation must separately discharge
the contract. A writer that meets it meets the base contract (`FnSpec.writerDrain_of_progress`). -/

/-- Every successful drain under `WriterProgress` decreases the remaining work. An offered
byte may first be buffered and then delivered, whereas a buffered byte only needs delivery.
Even an `.ok 0` step decreases this measure by delivering buffered bytes. -/
theorem writerDrainProgress_decreases {out pend offered out' pend' : List UInt8} {n : Nat}
    (hout : out <+: out') (hn : n ≤ offered.length)
    (hstream : out' ++ pend' = out ++ pend ++ offered.take n)
    (hprogress : 0 < n ∨ out.length < out'.length) :
    2 * (offered.drop n).length + pend'.length < 2 * offered.length + pend.length := by
  have hgrow := hout.length_le
  have hlen := congrArg List.length hstream
  simp only [List.length_append, List.length_take, Nat.min_eq_left hn] at hlen
  rw [List.length_drop]
  omega

/-- The postcondition of a `drain` under `WriterProgress`: `writerDrainPost`, and every `.ok n`
has `0 < n` or delivered bytes grew strictly. -/
def writerDrainProgressPost (S : Ptr → List UInt8 → FAssn) (vt : Ptr) (_buf : Slice)
    (pend out : List UInt8) (D : List DataPart) (a : Ptr × Slice × BitVec 64)
    (r : Except ErrName (BitVec 64)) : FAssn :=
  dataAt a.2.1.ptr D ⋆ FAssn.ex fun buf' : Slice => FAssn.ex fun pend' : List UInt8 =>
    FAssn.ex fun out' : List UInt8 => writerAt a.1 vt buf' pend' ⋆ S a.1 out' ⋆
      ⟪out <+: out' ∧ match r with
        | .ok n => n.toNat ≤ (flat D a.2.2.toNat).length ∧
            out' ++ pend' = out ++ pend ++ (flat D a.2.2.toNat).take n.toNat ∧
            (0 < n.toNat ∨ out.length < out'.length)
        | .error e => e = "WriteFailed" ∧ out' ++ pend' <+: out ++ pend ++ flat D a.2.2.toNat⟫

/-- The `drain` step of `WriterProgress` (an `fsym` rule: `fsym [FnSpec.writerDrainProgress h]`). -/
theorem FnSpec.writerDrainProgress {S : Ptr → List UInt8 → FAssn}
    {g : Ptr × Slice × BitVec 64 → ConcM Tgt (Except ErrName (BitVec 64))}
    (h : ∀ vt buf pend out D, FnSpec (writerDrainPre S vt buf pend out D)
      (writerDrainProgressPost S vt buf pend out D) g)
    (vt : Ptr) (buf : Slice) (pend out : List UInt8) (D : List DataPart)
    (a : Ptr × Slice × BitVec 64) :
    CTriple (writerDrainPre S vt buf pend out D a) (g a)
      (writerDrainProgressPost S vt buf pend out D a) :=
  (h vt buf pend out D).call a

/-- A writer that meets `WriterProgress` meets the drain contract: its postcondition is a
strengthening of `writerDrainPost`. -/
theorem FnSpec.writerDrain_of_progress {S : Ptr → List UInt8 → FAssn}
    {g : Ptr × Slice × BitVec 64 → ConcM Tgt (Except ErrName (BitVec 64))}
    (h : ∀ vt buf pend out D, FnSpec (writerDrainPre S vt buf pend out D)
      (writerDrainProgressPost S vt buf pend out D) g) :
    ∀ vt buf pend out D, FnSpec (writerDrainPre S vt buf pend out D)
      (writerDrainPost S vt buf pend out D) g := by
  intro vt buf pend out D a
  refine (h vt buf pend out D a).post fun r res hq => ?_
  unfold writerDrainProgressPost at hq
  unfold writerDrainPost
  refine sep_mono (fun _ h => h) (fun r' ⟨buf', pend', out', h'⟩ => ⟨buf', pend', out', ?_⟩) hq
  refine sep_mono_right (fun _ h2 => sep_mono_right (fun _ h3 => ?_) h2) h'
  obtain ⟨⟨hout, hr⟩, he⟩ := h3
  refine ⟨⟨hout, ?_⟩, he⟩
  cases r with
  | ok n => exact ⟨hr.1, hr.2.1⟩
  | error e => exact hr

end WriterIface

end Full
end Zig
