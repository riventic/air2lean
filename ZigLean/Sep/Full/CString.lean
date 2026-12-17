import ZigLean.Sep.Full.Const
import ZigLean.Sep.AllocSpec.Region

/-!
# `<string.h>` contracts: one per function, for every implementation (X01)

A C program's `memset`, `strlen`, `memcmp`, `strcmp` and `strchr` run whatever definition the
image links: compiler_rt's or Zig's libc (`zigc`) in the program's own compilation
(`docs/c-frontend.md` §libc boundary), or another. Each function's contract is stated here once,
over the function as a parameter `f` (`docs/interfaces.md`: a client relies on the contract,
each implementation proves it). A client theorem takes the contract of the definition its call
runs as a hypothesis; a proof of an implementation discharges it.

**Read sources.** A string function reads bytes that the caller owns (a buffer: `regionIn`,
which excludes a `const` global) or bytes of a live `const` global (a string literal:
`cbytesAt`, persistent knowledge). `csrc k p A bs` is that one assertion, selected by the source
`k : CSrc` (no new resource: each case is an existing assertion), and every contract holds for
every source. A write (`memset`) needs owned bytes: a `const` global is not writable
(`Mem.accessW`), so its contract has no `const` case.

**Bytes.** `bs` are the bytes from `p` on. A C string in `bs` is a zero byte at `cstrLen bs`
with only integer bytes before it (`CStrIn bs`); `byteVals bs n` are the values of the first `n`
bytes. A comparison's result is read by its sign only (`compare r.toInt 0`), as C specifies.

All contracts are total triples (`FTotalTriple`) in the plain mode (`plain`: no step meter, no
stack budget; a loop's ticks need it), and each returns its read sources unchanged.

* `StrlenSpec f`: `f p` is `cstrLen bs`.
* `MemcmpSpec f`: `f p q n` compares the first `n` bytes of each source.
* `StrcmpSpec f`: `f p q` compares the two strings.
* `StrchrSpec f`: `f p c` points at the first byte `(c : u8)` of the string, its terminator
  included, or is null.
* `MemsetSpec f`: `f (some p) c n` writes `n` bytes `(c : u8)` from `p` into owned bytes and
  returns `some p`.

Proof-only: not reachable from `ZigLean.lean`.
-/

namespace Zig
namespace Full

open FAssn

/-- Where a C function reads bytes from: bytes of a block the caller owns (size `S`, kind `K`),
or a live `const` global (a string literal). -/
inductive CSrc where
  | owned (S : Nat) (K : BlockKind)
  | const
  deriving DecidableEq, Inhabited

/-- **The bytes `bs` from `p` (block address `A`) that a C function reads**, from the source
`k`: owned (`regionIn`, alignment 1) or a `const` global's (`cbytesAt`). -/
abbrev csrc : CSrc → Ptr → Nat → Array Byte → FAssn
  | .owned S K, p, A, bs => up (regionIn p A S K 1 bs)
  | .const, p, A, bs => cbytesAt p A bs

/-- The value of a byte: an integer byte's, else 0 (a contract reads only integer bytes). -/
def Byte.val : Byte → Nat
  | .int v => v.toNat
  | _ => 0

/-- The values of the first `n` bytes of `bs`. -/
def byteVals (bs : Array Byte) (n : Nat) : List Nat := (bs.toList.take n).map Byte.val

/-- An integer byte. -/
def Byte.isInt : Byte → Bool
  | .int _ => true
  | _ => false

/-- The first `n` bytes of `bs` are integer bytes. -/
def IntBytes (bs : Array Byte) (n : Nat) : Prop := n ≤ bs.size ∧ ∀ i < n, Byte.isInt bs[i]! = true

instance (bs : Array Byte) (n : Nat) : Decidable (IntBytes bs n) := by
  unfold IntBytes; infer_instance

/-- The index of the first zero byte of `bs` (its size if there is none). -/
def cstrLen (bs : Array Byte) : Nat := (bs.findIdx? (· == .int 0)).getD bs.size

/-- `bs` holds a C string: a zero byte, and only integer bytes before it. -/
def CStrIn (bs : Array Byte) : Prop := cstrLen bs < bs.size ∧ IntBytes bs (cstrLen bs)

instance (bs : Array Byte) : Decidable (CStrIn bs) := by
  unfold CStrIn; infer_instance

/-- Lexicographic comparison of byte values: a proper prefix is smaller. -/
def cmpVals : List Nat → List Nat → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys => if x < y then .lt else if y < x then .gt else cmpVals xs ys

/-- The first index `i ≤ cstrLen bs` whose byte is `.int c` (`strchr`: the terminator counts). -/
def cstrFind (bs : Array Byte) (c : BitVec 8) : Option Nat :=
  ((List.range (cstrLen bs + 1)).find? fun i => bs[i]! == .int c)

section Contracts

/-- **`strlen`**: the length of the string at `p`, from either source; the bytes are unchanged. -/
def StrlenSpec (f : Ptr → MemM (BitVec 64)) : Prop :=
  ∀ (k : CSrc) (p : Ptr) (A : Nat) (bs : Array Byte), CStrIn bs →
    FTotalTriple (plain ⋆ csrc k p A bs) (f p)
      (fun r => ⟪r.toNat = cstrLen bs⟫ ⋆ (plain ⋆ csrc k p A bs))

/-- **`memcmp`**: the sign of the result compares the first `n` bytes of the two sources. -/
def MemcmpSpec (f : Ptr → Ptr → BitVec 64 → MemM (BitVec 32)) : Prop :=
  ∀ (k₁ k₂ : CSrc) (p q : Ptr) (A₁ A₂ : Nat) (bs₁ bs₂ : Array Byte) (n : BitVec 64),
    IntBytes bs₁ n.toNat → IntBytes bs₂ n.toNat →
    FTotalTriple (plain ⋆ (csrc k₁ p A₁ bs₁ ⋆ csrc k₂ q A₂ bs₂)) (f p q n)
      (fun r => ⟪compare r.toInt 0 = cmpVals (byteVals bs₁ n.toNat) (byteVals bs₂ n.toNat)⟫ ⋆
        (plain ⋆ (csrc k₁ p A₁ bs₁ ⋆ csrc k₂ q A₂ bs₂)))

/-- **`strcmp`**: the sign of the result compares the two strings. -/
def StrcmpSpec (f : Ptr → Ptr → MemM (BitVec 32)) : Prop :=
  ∀ (k₁ k₂ : CSrc) (p q : Ptr) (A₁ A₂ : Nat) (bs₁ bs₂ : Array Byte), CStrIn bs₁ → CStrIn bs₂ →
    FTotalTriple (plain ⋆ (csrc k₁ p A₁ bs₁ ⋆ csrc k₂ q A₂ bs₂)) (f p q)
      (fun r => ⟪compare r.toInt 0 =
          cmpVals (byteVals bs₁ (cstrLen bs₁)) (byteVals bs₂ (cstrLen bs₂))⟫ ⋆
        (plain ⋆ (csrc k₁ p A₁ bs₁ ⋆ csrc k₂ q A₂ bs₂)))

/-- **`strchr`**: a pointer to the first byte `(c : u8)` of the string, its terminator included,
or null. -/
def StrchrSpec (f : Ptr → BitVec 32 → MemM (Option Ptr)) : Prop :=
  ∀ (k : CSrc) (p : Ptr) (A : Nat) (bs : Array Byte) (c : BitVec 32), CStrIn bs →
    FTotalTriple (plain ⋆ csrc k p A bs) (f p c)
      (fun r => ⟪r = (cstrFind bs (c.truncate 8)).map fun i => p.add i⟫ ⋆ (plain ⋆ csrc k p A bs))

/-- **`memset`**: `n` bytes `(c : u8)` from `p`, in bytes the caller owns; returns `p`. -/
def MemsetSpec (f : Option Ptr → BitVec 32 → BitVec 64 → MemM (Option Ptr)) : Prop :=
  ∀ (p : Ptr) (A S : Nat) (K : BlockKind) (bs : Array Byte) (c : BitVec 32) (n : BitVec 64),
    n.toNat ≤ bs.size →
    FTotalTriple (plain ⋆ up (regionIn p A S K 1 bs)) (f (some p) c n)
      (fun r => ⟪r = some p⟫ ⋆ (plain ⋆
        up (regionIn p A S K 1 (writeBytes bs 0 (Array.replicate n.toNat (.int (c.truncate 8)))))))

end Contracts

end Full
end Zig
