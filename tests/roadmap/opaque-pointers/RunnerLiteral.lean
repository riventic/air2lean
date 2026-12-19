-- Appended to the LiteralPtrs translation of `air-literal/<version>` by check.sh: the model's
-- transcript of `main` in literal_ptrs.zig, then the write into the literal (`.illegal`: a
-- `const` global), which the native `main` does not run.
private def observed (x : Zig.MemM α) : IO α :=
  match (x.run (LiteralPtrs.mem0 .fresh)).run with
  | some (.ok (v, _)) => pure v
  | some (.error e) => throw (IO.userError s!"unexpected modeled error: {reprStr e}")
  | none => throw (IO.userError "unexpected modeled divergence")

def main : IO Unit := do
  let (a, b, c, d) ← observed (do
    pure ((← LiteralPtrs.viaAny 0).toNat, (← LiteralPtrs.viaAny 4).toNat,
      (← LiteralPtrs.viaConstCast 1).toNat, (← LiteralPtrs.viaConstCast 7).toNat))
  IO.println s!"literal {a} {b} {c} {d}"
  let h ← observed LiteralPtrs.handleValue
  IO.println s!"handle {h.toNat}"
  match ((LiteralPtrs.writeLiteral 0).run (LiteralPtrs.mem0 .fresh)).run with
  | some (.error .illegal) => IO.println "model writeLiteral illegal"
  | _ => throw (IO.userError "writeLiteral: a write into the literal must be .illegal")
