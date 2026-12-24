import PointerWidth.Handles.V0_16_0.Wasi.Gen
import PointerWidth.Handles.V0_16_0.X64.Gen
import ZigLean.Mem.WidthLemmas

/-!
# T02: a `std.Thread` handle in memory under the wasm32-wasi and the x86_64 profile

`handles.zig` translated from its wasm32-wasi and x86_64-linux exports by one Zig version
(`check.sh`; written for 0.17.1, instantiated for the others by `scripts/fixtures.py instance`).
The handle is `Zig.threadEnc` of the profile's pointer width, lawful at both (`threadEnc_lawful`,
`ZigLean/Mem/WidthLemmas.lean`): 4 bytes on wasm32-wasi, 8 on x86_64. Each layout is checked through
stored values: the word after the handle, the flag of `?std.Thread` and the stride of an array.
These are statements about a handle as a value in memory. No thread is started or joined, and no
statement about wasm32 threads is made (premise ORD-06 covers wasm32 without threads only).
-/

namespace PointerWidth.Handles.V0_16_0.Proofs

open Zig PointerWidth.Handles.V0_16_0

/-- The handle is a pointer-sized word that reads back, at every width. -/
theorem handle_lawful (w : PtrWidth) (t : ThreadId) :
    ((threadEnc w).encode t).size = w.bytes ∧
      (threadEnc w).decode ((threadEnc w).encode t) = pure t :=
  ⟨(threadEnc_lawful w).size_encode t, (threadEnc_lawful w).decode_encode t⟩

section Wasi
open scoped Zig.Wasm32

/-- Blocks: a `Job` with the handle 3, a `?std.Thread` with the handle 4, the handles 5 and 6. -/
def memWasi : Mem := Mem.ofGlobals .fresh [
  (Enc.encode ({ thread := 3, done := 7 } : Wasi.Job), 4, .global),
  (Enc.encode (some 4 : Option ThreadId), 4, .global),
  (Enc.encode (5 : ThreadId) ++ Enc.encode (6 : ThreadId), 4, .global)]

theorem sizes_wasi : memWasi.blocks.toList.map (·.bytes.size) = [8, 8, 8] := by decide +kernel

/-- A stored handle reads back, and the word after it keeps its value. -/
theorem put_wasi :
    ((do Wasi.put ⟨some 0, 0⟩ 9
         pure (← Wasi.handleOf ⟨some 0, 0⟩, ← Wasi.doneOf ⟨some 0, 0⟩,
           ← load (BitVec 32) 4 ⟨some 0, 4⟩) : MemM _).run' memWasi).run =
      some (.ok (9, 7, 7)) := by decide +kernel

/-- The optional handle is taken once: the second read is null. -/
theorem take_wasi :
    ((do pure (← Wasi.take ⟨some 1, 0⟩, ← Wasi.take ⟨some 1, 0⟩) : MemM _).run' memWasi).run =
      some (.ok (some 4, none)) := by decide +kernel

/-- The second handle of an array is 4 bytes after the first. -/
theorem swap_wasi :
    ((do Wasi.swap ⟨some 2, 0⟩
         pure (← Wasi.nth ⟨some 2, 0⟩ 0, ← Wasi.nth ⟨some 2, 0⟩ 1,
           ← load ThreadId 4 ⟨some 2, 4⟩) : MemM _).run' memWasi).run =
      some (.ok (6, 5, 5)) := by decide +kernel

end Wasi

def memX64 : Mem := Mem.ofGlobals .fresh [
  (Enc.encode ({ thread := 3, done := 7 } : X64.Job), 8, .global),
  (Enc.encode (some 4 : Option ThreadId), 8, .global),
  (Enc.encode (5 : ThreadId) ++ Enc.encode (6 : ThreadId), 8, .global)]

theorem sizes_x64 : memX64.blocks.toList.map (·.bytes.size) = [16, 16, 16] := by decide +kernel

theorem put_x64 :
    ((do X64.put ⟨some 0, 0⟩ 9
         pure (← X64.handleOf ⟨some 0, 0⟩, ← X64.doneOf ⟨some 0, 0⟩,
           ← load (BitVec 32) 4 ⟨some 0, 8⟩) : MemM _).run' memX64).run =
      some (.ok (9, 7, 7)) := by decide +kernel

theorem take_x64 :
    ((do pure (← X64.take ⟨some 1, 0⟩, ← X64.take ⟨some 1, 0⟩) : MemM _).run' memX64).run =
      some (.ok (some 4, none)) := by decide +kernel

/-- The second handle of an array is 8 bytes after the first. -/
theorem swap_x64 :
    ((do X64.swap ⟨some 2, 0⟩
         pure (← X64.nth ⟨some 2, 0⟩ 0, ← X64.nth ⟨some 2, 0⟩ 1,
           ← load ThreadId 8 ⟨some 2, 8⟩) : MemM _).run' memX64).run =
      some (.ok (6, 5, 5)) := by decide +kernel

end PointerWidth.Handles.V0_16_0.Proofs
