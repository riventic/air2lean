import TryLifetimes.Widths
import TryLifetimes.V0_14_1.Bits10Gen
import ZigLean.Sep.Fsym.AutoAll
import ZigLean.Sep.Mem.TryWidth

/-! L04: pointer try under another `--error-limit` (`try_widths.zig`), on the translation of the
retained export of one Zig version and one limit. Written for Zig 0.17.1 and `--error-limit 1000`
(10 bits); the modules of the other versions and of `--error-limit 100000` (17 bits) are this one
with the names replaced (`check.sh`, `scripts/fixtures.py instance`).

`pts⟨bits⟩ p a u` is an owned union whose error code has `bits` bits, `spts⟨bits⟩ p a φ u` a read
share (`ZigLean/Sep/Mem/TryWidth.lean`). The payload of `Failure!u8` lies after the code, at byte 2
or 4; the payload of `Failure!u32` before it. The statements are those of the default limit
(`Payloads.lean`): alias writes, `defer`/`errdefer`, the union rewritten by an `errdefer`, the
payload at another element type, the payload passed to a function that owns a plain `*u32`, and a
read through a shared union, also in a thread. -/

open Zig
open scoped Zig
open Zig Zig.FAssn

namespace TryLifetimes.V0_14_1.Bits10

/-- The finite domain that the AIR declares for `Failure`. -/
abbrev domain : ErrorDomain := ⟨#["Bad", "Other"], by decide, by decide⟩

/-- The alignment of `Failure!u8`: the code's. -/
abbrev align8 : Nat := errCodeAlign Bits10

/-- A present error belongs to the declared domain. -/
abbrev Admitted {α : Type} (u : Except ErrName α) : Prop :=
  (errTagOf u).all domain.names.contains = true

/-! ## Owned unions -/

theorem writeAlias8_owned (p : Ptr) (u : Except ErrName (BitVec 8)) (y : BitVec 8)
    (hdom : Admitted u) :
    FTotalTriple (up (pts⟨Bits10⟩ p align8 u)) (writeAlias8 p y)
      (fun r => ⟪r = writeView y u⟫ ⋆ up (pts⟨Bits10⟩ p align8 (writeView y u))) := by
  unfold writeAlias8; cases u <;> fsym

theorem writeAlias32_owned (p : Ptr) (u : Except ErrName (BitVec 32)) (y : BitVec 32)
    (hdom : Admitted u) :
    FTotalTriple (up (pts⟨Bits10⟩ p 4 u)) (writeAlias32 p y)
      (fun r => ⟪r = writeView y u⟫ ⋆ up (pts⟨Bits10⟩ p 4 (writeView y u))) := by
  unfold writeAlias32; cases u <;> fsym

/-- `anyerror`: no declared domain, so no premise on the error. -/
theorem writeAliasAny_owned (p : Ptr) (u : Except ErrName (BitVec 32)) (y : BitVec 32) :
    FTotalTriple (up (pts⟨Bits10⟩ p 4 u)) (writeAliasAny p y)
      (fun r => ⟪r = writeView y u⟫ ⋆ up (pts⟨Bits10⟩ p 4 (writeView y u))) := by
  unfold writeAliasAny; cases u <;> fsym

theorem cleanup8_owned (p o e : Ptr) (u : Except ErrName (BitVec 8)) (c k : BitVec 32)
    (hdom : Admitted u) (hc : c.toNat + 1 < 2 ^ 32) (hk : k.toNat + 1 < 2 ^ 32) :
    FTotalTriple (up (pts⟨Bits10⟩ p align8 u) ⋆ (up (pts o 4 c) ⋆ up (pts e 4 k)))
      (cleanup8 p o e)
      (fun r => ⟪r = u⟫ ⋆
        (up (pts⟨Bits10⟩ p align8 u) ⋆ (up (pts o 4 (c + 1)) ⋆
          up (pts e 4 (match u with | .ok _ => k | .error _ => k + 1))))) := by
  unfold cleanup8; cases u <;> fsym

/-- The whole union is rewritten on the error path, its code included. -/
theorem resetOnError32_owned (p : Ptr) (u : Except ErrName (BitVec 32)) (f : BitVec 32)
    (hdom : Admitted u) :
    FTotalTriple (up (pts⟨Bits10⟩ p 4 u)) (resetOnError32 p f)
      (fun r => ⟪r = tryViewW Bits10 (BitVec 32) p u⟫ ⋆
        up (pts⟨Bits10⟩ p 4 (match (generalizing := false) u with
          | .ok x => .ok x
          | .error _ => .ok f : Except ErrName (BitVec 32)))) := by
  unfold resetOnError32; cases u <;> fsym

/-- `*u32` as `*[4]u8` (little-endian): byte 1 becomes `y`, the result is byte 3. The payload is a
cell of its own (`errPayloadW_split`/`errPayloadW_join`). -/
theorem payloadBytes32_owned (p : Ptr) (u : Except ErrName (BitVec 32)) (y : BitVec 8)
    (hdom : Admitted u) :
    FTotalTriple (up (pts⟨Bits10⟩ p 4 u)) (payloadBytes32 p y)
      (fun r => ⟪r = match (generalizing := false) u with
          | .ok x => .ok (x.extractLsb' 24 8)
          | .error e => .error e⟫ ⋆
        up (pts⟨Bits10⟩ p 4 (match (generalizing := false) u with
          | .ok x => .ok (x.extractLsb' 16 16 ++ y ++ x.extractLsb' 0 8 : BitVec 32)
          | .error e => .error e : Except ErrName (BitVec 32)))) := by
  unfold payloadBytes32; cases u <;> fsym

/-- A function that owns a plain `*u32` and knows no union … -/
theorem increment_owned (p : Ptr) (x : BitVec 32) :
    FTotalTriple (up (pts p 4 x)) (increment p) (fun _ => up (pts p 4 (x + 1))) := by
  unfold increment; fsym

/-- … called on the payload: the caller gives it the payload's cell and gets the union back. -/
theorem incrementPayload_owned (p : Ptr) (u : Except ErrName (BitVec 32)) (hdom : Admitted u) :
    FTotalTriple (up (pts⟨Bits10⟩ p 4 u)) (incrementPayload p)
      (fun r => ⟪r = match (generalizing := false) u with
          | .ok x => .ok (x + 1)
          | .error e => .error e⟫ ⋆
        up (pts⟨Bits10⟩ p 4 (match (generalizing := false) u with
          | .ok x => .ok (x + 1)
          | .error e => .error e : Except ErrName (BitVec 32)))) := by
  unfold incrementPayload; cases u <;> fsym [increment_owned]

/-! ## A shared union -/

theorem readPayload_shared (p : Ptr) (u : Except ErrName (BitVec 32)) (φ : Frac)
    (hdom : Admitted u) :
    FTotalTriple (spts⟨Bits10⟩ p 4 φ u) (readPayload p)
      (fun r => ⟪r = u⟫ ⋆ spts⟨Bits10⟩ p 4 φ u) := by
  unfold readPayload; cases u <;> fsym

/-- In a thread, on a share that other threads read at the same time. -/
theorem readPayload_thread (p : Ptr) (u : Except ErrName (BitVec 32)) (φ : Frac)
    (hdom : Admitted u) :
    FTTotalTriple (spts⟨Bits10⟩ p 4 φ u) (readPayload p)
      (fun r => ⟪r = u⟫ ⋆ spts⟨Bits10⟩ p 4 φ u) := by
  unfold readPayload; cases u <;> fsym

/-- An alias write of an owned union in a thread. -/
theorem writeAlias8_thread (p : Ptr) (u : Except ErrName (BitVec 8)) (y : BitVec 8)
    (hdom : Admitted u) :
    FTTotalTriple (up (pts⟨Bits10⟩ p align8 u)) (writeAlias8 p y)
      (fun r => ⟪r = writeView y u⟫ ⋆ up (pts⟨Bits10⟩ p align8 (writeView y u))) := by
  unfold writeAlias8; cases u <;> fsym

/-! ## The native tests' observations, kernel-checked on concrete memories -/

private def value {α : Type} (x : MemM α) : Option (Except Error α) :=
  (x.run (mem0 .fresh)).run.map (·.map Prod.fst)

/-- The result of `f` on a union holding `v` under this limit, and the union afterwards. -/
private def aliased {α β γ : Type} [Enc α] (f : Ptr → β → MemM (Except ErrName γ))
    (v : Except ErrName α) (y : β) : MemM (Except ErrName γ × Except ErrName α) := do
  let union : Enc (Except ErrName α) := Enc.errorUnionWithW Bits10 inferInstance
  let c ← alloc .heap union.size union.align
  @store _ union union.align c v
  let r ← f c y
  pure (r, ← @load _ union union.align c)

theorem writeAlias8_native :
    value (aliased writeAlias8 (.ok (0x01 : BitVec 8)) (0xa1 : BitVec 8)) =
      some (.ok (.ok 0xa1, .ok 0xa1)) := by
  decide +kernel

theorem writeAlias8_error :
    value (aliased writeAlias8 (.error "Other" : Except ErrName (BitVec 8)) (0xa1 : BitVec 8)) =
      some (.ok (.error "Other", .error "Other")) := by
  decide +kernel

theorem payloadBytes32_native :
    value (aliased payloadBytes32 (.ok (0x01020304 : BitVec 32)) (0xaa : BitVec 8)) =
      some (.ok (.ok 0x01, .ok 0x0102aa04)) := by
  decide +kernel

theorem incrementPayload_native :
    value (aliased (fun p (_ : Unit) => incrementPayload p) (.ok (0x0102aa04 : BitVec 32)) ()) =
      some (.ok (.ok 0x0102aa05, .ok 0x0102aa05)) := by
  decide +kernel

end TryLifetimes.V0_14_1.Bits10
