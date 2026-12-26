import ZigLean.Sep.Fsym.AutoAll

/-!
# Vectored requests on a file (`ZigLean/Sep/Os/EnvIovec.lean`)

`writev` and `readv` on one open file of a host, walked by `fsym` in a program with one thread and in
a concurrent one: any table whose iovecs are slices of the program, in any order and number, and a
read into any buffers. Without the file's token, with a slice that the program does not hold or with
a count that is not the table's length, there is no walk.
-/

namespace SepAuto.EnvIovec

open Zig Zig.FAssn Zig.Env Zig.Env.Linux

variable {errs : List IoError} {γ : Nat} {fd fd' : BitVec 32} {l : FileLog} {iov : Ptr}
  {c : BitVec 64} {D E : List DataPart} {B : List BufPart}

/-- The program before a request: the file `fd`, the table and the bytes that it names. -/
abbrev before (errs : List IoError) (γ : Nat) (fd : BitVec 32) (l : FileLog) (iov : Ptr)
    (vs : List (Ptr × BitVec 64)) (bytes : FAssn) : FAssn :=
  hostFiles errs γ ⋆ openFile γ fd l ⋆ vecsAt iov vs ⋆ bytes

/-- After a `writev` of `E`: the file recorded a prefix of the bytes, or an error. -/
abbrev sent (errs : List IoError) (γ : Nat) (fd : BitVec 32) (l : FileLog) (iov : Ptr)
    (D E : List DataPart) (n : BitVec 64) : FAssn :=
  FAssn.ex fun l' : FileLog => ⟪FileSent errs (E.map (·.bytes)).flatten l l' n⟫ ⋆
    before errs γ fd l' iov (partVecs E) (offersAt D)

/-- After a `readv` into `B`: the buffers hold what the file recorded as received. -/
abbrev got (errs : List IoError) (γ : Nat) (fd : BitVec 32) (l : FileLog) (iov : Ptr)
    (B : List BufPart) (n : BitVec 64) : FAssn :=
  FAssn.ex fun l' : FileLog => FAssn.ex fun got : List UInt8 =>
    ⟪FileReceived errs (vecBytes (bufVecs B)) got l l' n⟫ ⋆
      before errs γ fd l' iov (bufVecs B) (rangesAt (fillParts B got))

/-- **One `writev`, then `close`**, in a program with one thread. -/
theorem writev_close (hlen : E.length = c.toNat) (hE : ∀ e ∈ E, e ∈ D) (hmax : c.toNat ≤ 1024)
    (hsum : (E.map (·.bytes)).flatten.length ≤ 2 ^ 63 - 1) :
    FTotalTriple (before errs γ fd l iov (partVecs E) (offersAt D))
      (Env.Linux.writev (fd, iov, c) >>= fun n => Env.Linux.close fd >>= fun _ => pure n)
      (fun n => FAssn.ex fun l' : FileLog => ⟪FileSent errs (E.map (·.bytes)).flatten l l' n⟫ ⋆
        (hostFiles errs γ ⋆ closedFile γ fd l' ⋆ vecsAt iov (partVecs E) ⋆ offersAt D)) := by
  fsym

/-- **`writev`** in a thread of a concurrent program, as the translator writes the call there. -/
theorem writev_thread (hlen : E.length = c.toNat) (hE : ∀ e ∈ E, e ∈ D) (hmax : c.toNat ≤ 1024)
    (hsum : (E.map (·.bytes)).flatten.length ≤ 2 ^ 63 - 1) :
    FTTotalTriple (before errs γ fd l iov (partVecs E) (offersAt D))
      (External.recorded (Env.Linux.writev (fd, iov, c))) (sent errs γ fd l iov D E) := by
  fsym

/-- **`readv`** in a thread, the same way. -/
theorem readv_thread (hlen : B.length = c.toNat) (hmax : c.toNat ≤ 1024)
    (hsum : vecBytes (bufVecs B) ≤ 2 ^ 63 - 1) :
    FTTotalTriple (before errs γ fd l iov (bufVecs B) (rangesAt B))
      (External.recorded (Env.Linux.readv (fd, iov, c))) (got errs γ fd l iov B) := by
  fsym

/-- **A splat**: two iovecs that name the same byte are one request of two bytes. -/
theorem writev_splat {d : DataPart} {x : UInt8} (hd : d.bytes = [x]) :
    FTTotalTriple (before errs γ fd l iov (partVecs [d, d]) (offersAt [d]))
      (Env.Linux.writev (fd, iov, 2)) (fun n => FAssn.ex fun l' : FileLog =>
        ⟪FileSent errs [x, x] l l' n⟫ ⋆ before errs γ fd l' iov (partVecs [d, d]) (offersAt [d])) := by
  have h : ([d, d].map (·.bytes)).flatten = [x, x] := by simp [hd]
  have := writev_thread (errs := errs) (γ := γ) (fd := fd) (l := l) (iov := iov) (c := 2) (D := [d])
    (E := [d, d]) rfl (by simp) (by decide) (by rw [h]; simp)
  rw [← h]; exact this

set_option linter.unusedVariables false

/-- Rejected: another file's token, a table that may name a slice the program does not hold, a count
that is not the table's length, and a `readv` without its buffers. -/
example (hlen : E.length = c.toNat) (hE : ∀ e ∈ E, e ∈ D) (hmax : c.toNat ≤ 1024)
    (hsum : (E.map (·.bytes)).flatten.length ≤ 2 ^ 63 - 1) (hB : B.length = c.toNat)
    (hBs : vecBytes (bufVecs B) ≤ 2 ^ 63 - 1) : True := by
  fail_if_success
    have : FTTotalTriple (before errs γ fd' l iov (partVecs E) (offersAt D))
        (Env.Linux.writev (fd, iov, c)) (sent errs γ fd' l iov D E) := by
      clear hB hBs; fsym
  fail_if_success
    have : FTTotalTriple (before errs γ fd l iov (partVecs E) (offersAt D))
        (Env.Linux.writev (fd, iov, c)) (sent errs γ fd l iov D E) := by
      clear hE hB hBs; fsym
  fail_if_success
    have : FTTotalTriple (before errs γ fd l iov (partVecs E) (offersAt D))
        (Env.Linux.writev (fd, iov, c)) (sent errs γ fd l iov D E) := by
      clear hlen hB hBs; fsym
  fail_if_success
    have : FTTotalTriple (before errs γ fd l iov (bufVecs B) FAssn.emp)
        (Env.Linux.readv (fd, iov, c)) (got errs γ fd l iov B) := by
      clear hlen hE hsum; fsym
  trivial

end SepAuto.EnvIovec
