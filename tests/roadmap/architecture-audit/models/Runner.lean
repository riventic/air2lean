
-- Appended to the fresh AuditAlloc Gen.lean. Runs each probe over the translated std allocators
-- on one schedule (the probes start no thread) and prints one line each, as native.zig.
instance {n : Nat} : ToString (BitVec n) := ⟨fun v => toString v.toNat⟩

private def line {n : Nat} (name : String)
    (main : Zig.ConcM AuditAlloc.Tgt (Except Zig.ErrName (BitVec n))) : IO Unit := do
  let r := Zig.Sched.run ⟨.any, .available⟩ AuditAlloc.dispatch 10000 (fun _ => 0) main
    (AuditAlloc.mem0 .fresh #[])
  let shown := match r.run with
    | some (.ok (.ok v, _)) => toString v
    | some (.ok (.error e, _)) => s!"error.{e}"
    | some (.error e) => s!"illegal:{repr e}"
    | none => "diverges"
  IO.println s!"{name}={shown}"

def main : IO Unit := do
  line "aliasFixedBuffer" AuditAlloc.aliasFixedBuffer
  line "aliasPage" AuditAlloc.aliasPage
  line "remapFixedBuffer" AuditAlloc.remapFixedBuffer
  line "remapPage" AuditAlloc.remapPage
  line "remapArena" AuditAlloc.remapArena
