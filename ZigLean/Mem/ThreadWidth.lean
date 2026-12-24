import ZigLean.Mem.Width

/-!
# The `std.Thread` handle at a pointer width (T02)

A `std.Thread` is one pointer or `pthread_t`: `Thread.zig`'s `WasiThreadImpl.thread` (wasm32-wasi),
`LinuxThreadImpl.thread` and `PosixThreadImpl.handle`. So its size and alignment are the target's
pointer size: 4 on wasm32-wasi, 8 on x86_64 and aarch64 (`tests/roadmap/pointer-width/handles.zig`).
`Enc ThreadId` (`ZigLean/Mem/Thread.lean`) is `threadEnc .w64` (`threadEnc_w64`,
`ZigLean/Mem/WidthLemmas.lean`); generated code for a 32-bit profile opens `Zig.Wasm32` for the
4-byte one. Only the handle as a value in memory has a width: spawning, joining and futexes stay
64-bit only (`Air2Lean/Check.lean`, `checkModelSignature`).
-/

namespace Zig

/-- `std.Thread` at the pointer width `w`: `w.bytes` bytes of the model handle `.thread tid`, which
no other type reads. -/
@[instance_reducible] def threadEnc (w : PtrWidth) : Enc ThreadId where
  size := w.bytes
  align := w.bytes
  encode tid := handleBytes (.thread tid) w.bytes
  decode bs := do
    match ← handleOfBytes w.bytes bs with
    | .thread tid => pure tid
    | _ => throw .unspecified

namespace Wasm32
scoped instance (priority := 20000) encThread : Enc ThreadId := threadEnc .w32
end Wasm32

end Zig
