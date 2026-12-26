import IoClock.V0_17_1.Threads

/-!
# Claims beyond the clock contract: they must fail (check.sh)

* `any_nonneg` says that `elapsed` is not negative on any clock of the contract. For a clock without
  order the contract gives only the range of each read, so the walk's one open goal is the claim. It is
  false: `Runs.lean`, `elapsed_back`.
* `wall_ordered` says that `wallNow` is the clock that `Io.Threaded.now` is. The walk's open goal is that
  the wall clock and the clock asked for read the same. It is false: `Limits.lean`, `wall_no_clock`.
* `own_newest` says that a thread that shares the clocks reads right after its own last reading. The open
  goal is that the reading it gets is that one. It is false: another thread may have read in between
  (`tests/roadmap/sep-full/ClockCX.lean`, `readClock_not_newest`).
* `laps_in_order` says that the thread that `laps` starts first also reads first. The open goal relates the
  two threads' readings, and nothing does.
-/

namespace IoClock.V0_17_1.Clock
open Zig Zig.FAssn Zig.Os

variable [Ext] [HasEnv]

set_option maxHeartbeats 1000000 in
theorem any_nonneg {D mono : Io_Clock → Prop} {A B : Int} {R : (Io_Clock → Int) → FAssn} (io : V0_17_1.Io)
    (f : Ptr) (hv : 0 ≤ io.vtable.off) (hAB : B - A ≤ 2 ^ 95)
    (h : ∀ lo, FnSpec (clockOrdPre D io.userdata R lo)
      (clockOrdPost mono nanos (fun _ v => A ≤ v ∧ v < B) R lo) (tbl.callOr env f))
    {c : Io_Clock} (hD : D c) (lo : Io_Clock → Int) :
    CTriple (vtR (io.vtable.add 704) [f] ⋆ R lo) (elapsed io c)
      (fun d => ⟪0 ≤ d.raw.nanoseconds.toInt⟫ ⋆ vtR (io.vtable.add 704) [f] ⋆ FAssn.ex R) := by
  fsym [FnSpec.clockOrd_any h c hD]

theorem wall_ordered (hmono : HasEnv.env.ClockMono) (hlt : ∀ k i, HasEnv.env.clock k i < timespecLimit)
    (t : Ptr) (lo : Io_Clock → Int) :
    FnSpec (clockOrdPre (fun c => (osClock c).isSome) (some t) (Clocks t) lo)
      (clockOrdPost (KindMono osClock) nanos Range (Clocks t) lo) (fun a => wallNow a.1 a.2) := by
  refine clockOrd_of_read hmono hlt (fun c k n hk => ?_) lo
  fsym [wallNow_ct (c := c) (hlt .real n)]

theorem own_newest (k : Clock) (n : Nat) :
    FTotalTriple (clockAtLeast n) (Os.readClock HasEnv.env k)
      (fun v => FAssn.ex fun j => ⟪v = HasEnv.env.clock k n⟫ ⋆ clockAtLeast j) := by
  fsym

end IoClock.V0_17_1.Clock

namespace IoClock.V0_17_1.Threads
open Zig Zig.FAssn Zig.Os Zig.Conc Zig.Conc.Proto IoClock.V0_17_1.Clock

variable [Ext] [HasEnv]

attribute [local fsym_atom] Reader
attribute [local irreducible] Io_Clock_Timestamp_now Io_Clock_Timestamp_untilNow

set_option maxHeartbeats 4000000 in
theorem laps_in_order {D mono : Io_Clock → Prop} {A B : Int} {R : (Io_Clock → Int) → FAssn} {io : V0_17_1.Io}
    {f : Ptr} (hv : 0 ≤ io.vtable.off) (hAB : B - A ≤ 2 ^ 95)
    (h : ∀ lo, FnSpec (clockOrdPre D io.userdata R lo)
      (clockOrdPost mono nanos (fun _ v => A ≤ v ∧ v < B) R lo) (tbl.callOr env f))
    (hdup : ∀ lo, EUpd (R lo) (R lo ⋆ R lo))
    (hjoin : ∀ lo lo', EUpd (R lo ⋆ R lo') (R fun c => Max.max (lo c) (lo' c))) {c : Io_Clock} (hD : D c) (hm : mono c) (lo : Io_Clock → Int)
    {F : FAssn} {G : ThreadId → Res × FJ} {m : Mem} {r : Res} {n : Nat} (hcur : m.current = 0)
    (hp : (Reader io f R lo ⋆ plain ⋆ F) r)
    (hi : (ForkJoin.proto (Contract io f R c A)).inv (upd G 0 (r, .run emp [])) m) :
    (ForkJoin.proto (Contract io f R c A)).WP 0 (laps io c)
      (fun v G m _ => (∃ l, v = .ok l ∧ l.a.nanoseconds.toInt ≤ l.b.nanoseconds.toInt) ∧
        ∃ r K, (ForkJoin.proto (Contract io f R c A)).inv (upd G 0 (r, .run K [])) m) G m n := by
  unfold laps
  fsym [ForkJoin.wp_step (C := Contract io f R c A), ForkJoin.wp_free (C := Contract io f R c A),
    ForkJoin.wp_call (C := Contract io f R c A) (now_reader hv h hD hm _),
    ForkJoin.wp_call (C := Contract io f R c A) (untilNow_reader hv hAB h hD hm ?_ ?_ _ ?_),
    ForkJoin.wp_spawn_upd (C := Contract io f R c A) (.lap _ _ _ _) (Reader.dup hdup _),
    ForkJoin.wp_join_upd (C := Contract io f R c A) (hk := .refl _) (Reader.join hjoin _ _),
    ForkJoin.wp_join_upd (C := Contract io f R c A) (hk := .swap _ _ _) (Reader.join hjoin _ _)]

end IoClock.V0_17_1.Threads
