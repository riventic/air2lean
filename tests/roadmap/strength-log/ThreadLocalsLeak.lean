import ThreadLocals.Leak

/-! Exact original all-schedules/all-fuels no-success contract. This is not strict safety. -/

open Zig Zig.Conc ThreadLocals

namespace StrengthLog.ThreadLocalsLeak

example (env : Env) (henv : env.spawn = .available) {fuel : Nat} {o : Nat → Nat}
    {v : Except ErrName (BitVec 32)} {m : Mem} :
    (Sched.run env dispatch fuel o leaked (mem0 .fresh)).run ≠ some (.ok (v, m)) :=
  Leak.leaked_never_ok env henv

end StrengthLog.ThreadLocalsLeak
