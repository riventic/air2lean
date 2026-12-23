module

/-!
# The OS clocks (OSK-01, ENV-02)

The clocks that `std.Io.Clock` maps to, shared by the OS environment (`Zig.Os.Env.clock`,
premise OSK-01) and by the environment operations' clock read (`Zig.Env.Ops.clock`, premise
ENV-02). Data only: `ZigLean/Env/Host.lean` sits below `Zig.Mem`, so the type lives below both.
-/

@[expose] public section

namespace Zig
namespace Os

/-- The clocks that `std.Io.Clock` maps to (`Io.Threaded.clockToPosix`, Zig 0.16.0):
`real` is `CLOCK_REALTIME`; `awake` is Linux `CLOCK_MONOTONIC` and macOS `CLOCK_UPTIME_RAW` (it
stops while the system sleeps); `boot` is Linux `CLOCK_BOOTTIME` and macOS
`CLOCK_MONOTONIC_RAW`/`CLOCK_MONOTONIC` (it counts the time asleep). -/
inductive Clock where
  | real
  | awake
  | boot
  deriving DecidableEq, Repr, Inhabited

/-- The clock never goes back. `real` can be set, so it can. -/
def Clock.monotone : Clock → Bool
  | .real => false
  | .awake | .boot => true

end Os
end Zig
