-- Appended by check.sh to the CHandles translation of `air-c-linux/<version>` and
-- `air-c-macos/<version>` (c_handles.zig without `self`), in each allocator model: a C handle type
-- that std declares (`*c.FILE`, `*c.DIR`, `c.pthread_t`) is an ordinary opaque pointer, and the
-- record that the hand model of `std.Thread` keeps where the native handle lies is no value of it.
private def run (x : Zig.MemM α) : Except Zig.Error α :=
  match (x.run (CHandles.mem0 .fresh)).run with
  | some r => r.map (·.1)
  | none => .error .panic

private def holds (what : String) (x : Zig.MemM Bool) : IO Unit :=
  match run x with
  | .ok true => pure ()
  | .ok false => throw (IO.userError s!"{what}: false")
  | .error e => throw (IO.userError s!"{what}: unexpected modeled error {reprStr e}")

private def fails (what : String) (e : Zig.Error) (x : Zig.MemM α) : IO Unit :=
  match run x with
  | .ok _ => throw (IO.userError s!"{what}: a value")
  | .error e' => unless e' = e do throw (IO.userError s!"{what}: {reprStr e'}, not {reprStr e}")

/-- Two words and the handles that point to them. -/
private def handles : Zig.MemM (Zig.Ptr × Zig.Ptr × Zig.Ptr) := do
  let x ← Zig.alloc .heap 8 8
  Zig.store 8 x (41 : BitVec 64)
  let y ← Zig.alloc .heap 8 8
  pure (x, ← CHandles.erase x, ← CHandles.erase y)

def main : IO Unit := do
  holds "sameFile" do
    let (_, a, b) ← handles
    pure ((← CHandles.sameFile a a) && !(← CHandles.sameFile a b))
  holds "dirOr" do
    let (_, a, b) ← handles
    pure ((← CHandles.dirOr none b) = b ∧ (← CHandles.dirOr (some a) b) = a)
  holds "a handle in a struct" do
    let (_, a, b) ← handles
    let r ← Zig.alloc .heap 24 8
    Zig.store 8 r ({ count := 3, handle := a, log := some a } : CHandles.Record)
    let before ← CHandles.hasLog r
    CHandles.put r b
    pure (before ∧ (← CHandles.handleIn r) = b ∧ !(← CHandles.hasLog r) ∧
      (← Zig.load CHandles.Record 8 r).count = 3)
  holds "address" do
    let (_, a, b) ← handles
    pure ((← CHandles.address a) = (← CHandles.address a) ∧
      (← CHandles.address a) ≠ (← CHandles.address b))
  holds "recover" do
    let (x, a, _) ← handles
    pure ((← CHandles.recover a) = x ∧ (← Zig.load (BitVec 64) 8 (← CHandles.recover a)) = 41)
  -- An undefined handle and the model's thread id in a `std.Thread` are no handle's value.
  fails "an undefined handle" .unspecified do
    CHandles.handleIn (← Zig.alloc .heap 24 8)
  fails "the handle in a std.Thread" .unspecified do
    let t ← Zig.alloc .heap 8 8
    Zig.store 8 t (1 : Zig.ThreadId)
    CHandles.handleOf t
  IO.println "c handles: 5 value rows, 2 unreadable"
