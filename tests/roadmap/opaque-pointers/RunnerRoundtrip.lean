-- Appended by check.sh to the freshly emitted Roundtrip translation of `air-roundtrip/<version>`
-- (roundtrip.zig), in each allocator model: the model's transcript of `main`. The context is
-- erased to `?*anyopaque` and recovered in every vtable function; `peekCode` recovers it as a
-- `*const u16` over the error field, so after an error the model reads `.unspecified` where the
-- native run reads the error's number (expected-roundtrip.txt, its `native` line).
private def observed (x : Zig.MemM α) : IO α :=
  match (x.run (Roundtrip.mem0 .fresh)).run with
  | some (.ok (v, _)) => pure v
  | some (.error e) => throw (IO.userError s!"unexpected modeled error: {reprStr e}")
  | none => throw (IO.userError "unexpected modeled divergence")

def main : IO Unit := do
  let (a, b) ← observed (do pure ((← Roundtrip.viaSeq 2).toNat, (← Roundtrip.viaSeq 0).toNat))
  IO.println s!"viaSeq {a} {b}"
  let (a, b, c) ← observed (do
    pure ((← Roundtrip.viaLocal 3).toNat, (← Roundtrip.viaLocal 0).toNat,
      (← Roundtrip.viaLocal 200).toNat))
  IO.println s!"viaLocal {a} {b} {c}"
  IO.println s!"viaPeek {(← observed (Roundtrip.viaPeek 7)).toNat}"
  match ((Roundtrip.viaPeek 0).run (Roundtrip.mem0 .fresh)).run with
  | some (.error .unspecified) => IO.println "model viaPeek error unspecified"
  | _ => throw (IO.userError "an error code read as an integer was not .unspecified")
