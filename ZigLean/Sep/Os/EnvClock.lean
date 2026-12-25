import ZigLean.Sep.Os.OsRules
import ZigLean.Sep.Fsym.AutoConc
import ZigLean.Sep.Fsym.AutoThread
import ZigLean.Sep.Iface.ClockIface
import ZigLean.Os.Clock

/-!
# Reading a clock (premise OSK-01)

`Os.readClock env k` in the full-state logic, over the clock component of the environment
(`clockOwn n`: `n` clock reads have run; `ZigLean/Sep/Core/Ghost.lean`, `docs/sep-full-state.md`
§Environment fragments): the next read gives `env.clock k n`, and `clockOwn n` becomes
`clockOwn (n + 1)`. It is the clock component's own step (`Holds.putEnv` with `k := .clock`), as a host
request is the host's (`ZigLean/Sep/Os/EnvHost.lean`), and local to the thread that holds the component.

`clock_gettime` of Linux and macOS needs no rule of its own: `fsym` walks the row (`clock_gettime_eq`:
the clock that the id names, a stop, the read, the stores of the seconds and the nanoseconds), so
the `timespec` may be any memory that the caller can store an `isize` in.
-/

namespace Zig

open FAssn Conc Os

/-- The seconds of a clock reading, as a `timespec` holds them. Opaque, like `nsecOf`: a proof that
computes with a reading uses `toNat_secOf`, and no other step reduces the literal. -/
@[irreducible] def Os.secOf (v : Nat) : BitVec 64 := BitVec.ofNat 64 (v / 1000000000)

/-- The nanoseconds of a clock reading, as a `timespec` holds them. -/
@[irreducible] def Os.nsecOf (v : Nat) : BitVec 64 := BitVec.ofNat 64 (v % 1000000000)

theorem Os.toNat_secOf {v : Nat} (h : v < timespecLimit) : (secOf v).toNat = v / 1000000000 := by
  unfold timespecLimit at h
  unfold secOf; rw [BitVec.toNat_ofNat]; omega

/-- The nanoseconds of a `timespec` are normalized: below one second. -/
theorem Os.toNat_nsecOf (v : Nat) : (nsecOf v).toNat = v % 1000000000 := by
  unfold nsecOf; rw [BitVec.toNat_ofNat]; omega

/-- A clock read's run: the value, the count, and the thread leaves the SC order. -/
theorem Os.readClock_run (env : Os.Env) (k : Clock) (m : Mem) :
    (Os.readClock env k).run m = pure (env.clock k m.os.clockReads,
      (m.putEnv .clock (m.os.clockReads + 1)).leaveSc true) := rfl

/-- **The next read of the clock `k`**: `env.clock k n`. -/
@[fsym] theorem FTotalTriple.readClock {env : Os.Env} {k : Clock} {n : Nat} :
    FTotalTriple (clockOwn n) (Os.readClock env k)
      (fun v => ⟪v = env.clock k n⟫ ⋆ clockOwn (n + 1)) :=
  .of_run fun m r rF hh hp hs => by
    have hn : m.os.clockReads = n := hh.env (k := .clock) (sep_emp.mpr hp)
    obtain ⟨r₂, hb₂, rfl⟩ := envOwn_sep_elim (sep_emp.mpr hp)
    refine ⟨_, _, _, by rw [Os.readClock_run, hn],
      (hh.putEnv (k := .clock) (n + 1)).leaveSc true,
      sep_lift.mpr ⟨rfl, sep_emp.mp (envOwn_sep_intro hb₂)⟩, (hs.putEnv .clock (n + 1)).leaveSc true⟩

/-- **A clock read is local** to the thread that holds the clock component: no other thread's resource
names the count. -/
@[fsym_provider] theorem ThreadLocal.readClock {P : FAssn} {env : Os.Env} {k : Clock} {n : Nat}
    (hw : Within (clockOwn n) P) : ThreadLocal P (Os.readClock env k) := by
  intro m r rF hh hp hc ho
  obtain ⟨R, hr⟩ := hw r hp
  have hn : m.os.clockReads = n := hh.env (k := .clock) hr
  refine ⟨rfl, fun v m' e => ?_⟩
  rw [Os.readClock_run] at e
  cases e
  exact ⟨.of_same (fun _ h => h) (hsc := fun u hu => Mem.onSc_scOffIf rfl u hu), fun _ _ _ hl hn => absurd hn hl⟩

/-- A clock read into a `timespec` as the steps that `fsym` walks. -/
theorem Os.clockRead_eq {Tgt : Type} (env : Os.Env) (k : Clock) (tp : Ptr) :
    (Os.clockRead env k tp : ConcM Tgt Unit) = (ConcM.yield : ConcM Tgt Unit) >>= fun _ =>
      ConcM.liftMem (Os.readClock env k >>= fun v => store 8 tp (secOf v) >>= fun _ =>
        store 8 (tp.add 8) (nsecOf v)) := by
  unfold Os.clockRead Os.writeTimespec secOf nsecOf
  rfl

/-- **`os.linux.clock_gettime(clk, tp)`** (OSK-01) as steps, for every clock id: the ids of OSK-01's
clocks read them, and another id is outside the model. -/
@[fsym_norm] theorem Os.Linux.clock_gettime_eq {Tgt : Type} (env : Os.Env) (clk : BitVec 32) (tp : Ptr) :
    (Os.Linux.clock_gettime env clk tp : ConcM Tgt (BitVec 64)) =
      if clk = 0 then Os.clockRead env .real tp >>= fun _ => pure 0
      else if clk = 1 then Os.clockRead env .awake tp >>= fun _ => pure 0
      else if clk = 7 then Os.clockRead env .boot tp >>= fun _ => pure 0
      else throw .unspecified := by
  unfold Os.Linux.clock_gettime Os.Linux.clockOf
  by_cases h0 : clk = 0
  · simp only [h0, ↓reduceIte]
  · by_cases h1 : clk = 1
    · simp only [h1]; rfl
    · by_cases h7 : clk = 7
      · simp only [h7]; rfl
      · simp only [h0, h1, h7, ↓reduceIte]

/-- **macOS's `clock_gettime(clk, tp)`** (OSK-01) as steps, for every clock id. -/
@[fsym_norm] theorem Os.Darwin.clock_gettime_eq {Tgt : Type} (env : Os.Env) (clk : BitVec 32) (tp : Ptr) :
    (Os.Darwin.clock_gettime env clk tp : ConcM Tgt (BitVec 32)) =
      if clk = 0 then Os.clockRead env .real tp >>= fun _ => pure 0
      else if clk = 8 then Os.clockRead env .awake tp >>= fun _ => pure 0
      else if clk = 4 ∨ clk = 6 then Os.clockRead env .boot tp >>= fun _ => pure 0
      else throw .unspecified := by
  unfold Os.Darwin.clock_gettime Os.Darwin.clockOf
  by_cases h0 : clk = 0
  · simp only [h0, ↓reduceIte]
  · by_cases h8 : clk = 8
    · simp only [h8]; rfl
    · by_cases h46 : clk = 4 ∨ clk = 6
      · simp only [h0, h8, h46, ↓reduceIte]
      · simp only [h0, h8, h46, ↓reduceIte]

attribute [fsym_norm] Os.clockRead_eq

/-! ## The OS clocks as an implementation of a clock with order -/

namespace Os

variable {Tgt C K T : Type}

/-- The state of an implementation whose clock `c : K` is the OS clock `kind c`: no later read of a
monotone one gives less than `lo c`. -/
def clocksFrom (env : Env) (kind : K → Option Clock) (lo : K → Int) : FAssn :=
  FAssn.ex fun n => ⟪∀ c k, kind c = some k → k.monotone = true → ∀ i, n ≤ i → lo c ≤ env.clock k i⟫ ⋆
    clockOwn n

/-- The clock `c` of the implementation is a monotone OS clock. -/
def KindMono (kind : K → Option Clock) (c : K) : Prop := ∃ k, kind c = some k ∧ k.monotone = true

/-- A program that holds the clock component has the state, at a bound below every reading. -/
theorem clocksFrom_intro {env : Env} {kind : K → Option Clock} {n : Nat} :
    ∀ r, clockOwn n r → clocksFrom env kind (fun _ => 0) r := fun _ h =>
  ⟨n, sep_lift.2 ⟨fun _ _ _ _ _ _ => Int.natCast_nonneg _, h⟩⟩

/-- **A function that reads the OS clock `kind c` once is a clock with order** (`clockOrdPost`), when
OSK-01's monotone clocks do not go back (`Env.ClockMono`): from its exact contract, that the call at the
`n`-th read gives `env.clock k n` nanoseconds. `F` is what the function has besides the clock. -/
theorem clockOrd_of_read {env : Env} (hmono : env.ClockMono) (hlt : ∀ k i, env.clock k i < timespecLimit)
    {kind : K → Option Clock} {ns : T → Int} {ctx : C} {F : FAssn} {now : C × K → ConcM Tgt T}
    (h : ∀ c k n, kind c = some k → CTriple (clockOwn n ⋆ F) (now (ctx, c))
      (fun v => ⟪ns v = env.clock k n⟫ ⋆ clockOwn (n + 1) ⋆ F)) (lo : K → Int) :
    FnSpec (clockOrdPre (fun c => (kind c).isSome) ctx (fun lo => clocksFrom env kind lo ⋆ F) lo)
      (clockOrdPost (KindMono kind) ns (fun _ v => 0 ≤ v ∧ v < timespecLimit)
        (fun lo => clocksFrom env kind lo ⋆ F) lo) now := by
  rintro ⟨x, c⟩
  refine CTriple.lift fun ⟨hx, hc⟩ => ?_
  cases hx
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hc
  refine CTriple.pre (P := FAssn.ex fun n => ⟪∀ c k, kind c = some k → k.monotone = true → ∀ i, n ≤ i →
      lo c ≤ env.clock k i⟫ ⋆ (clockOwn n ⋆ F)) (CTriple.ex fun n => CTriple.lift fun hn =>
        (h c k n hk).post fun v r hr => ?_) fun r hr => ?_
  · obtain ⟨hv, r₁, r₂, hd, rfl, ho, hF⟩ := sep_lift.1 hr
    refine ⟨fun c' => match kind c' with
      | some k' => env.clock k' n
      | none => lo c', sep_lift.2 ⟨⟨?_, ?_, ?_⟩, r₁, r₂, hd, rfl, ⟨n + 1, sep_lift.2 ⟨?_, ho⟩⟩, hF⟩⟩
    · have := hlt k n
      show 0 ≤ ns v ∧ ns v < _
      omega
    · rintro ⟨k', hk', hm⟩
      cases hk.symm.trans hk'
      have := hn c k hk hm n (Nat.le_refl n)
      simp only [hk]
      exact ⟨by omega, by omega⟩
    · rintro c' ⟨k', hk', hm⟩
      simp only [hk']
      exact hn c' k' hk' hm n (Nat.le_refl n)
    · intro c' k' hk' hm i hi
      simp only [hk']
      exact_mod_cast hmono k' hm n i (by omega)
  · obtain ⟨r₁, r₂, hd, rfl, ⟨n, hc⟩, hF⟩ := hr
    obtain ⟨hn, hc⟩ := sep_lift.1 hc
    exact ⟨n, sep_lift.2 ⟨hn, r₁, r₂, hd, rfl, hc, hF⟩⟩

/-- A reading of an OS clock in nanoseconds fits a `timespec`. A structure, so that `fsym` keeps it as one
fact about the timestamp. -/
structure Reading (v : Int) : Prop where
  nonneg : 0 ≤ v
  lt : v < timespecLimit

/-- **The same function is a clock without order** (`clockReadOn`/`clockReadIn`), whether or not a clock goes
back. The state is the count of the reads, whatever it is, and `F`. -/
theorem clockRead_of_read {env : Env} (hlt : ∀ k i, env.clock k i < timespecLimit)
    {kind : K → Option Clock} {ns : T → Int} {ctx : C} {F : FAssn} {now : C × K → ConcM Tgt T}
    (h : ∀ c k n, kind c = some k → CTriple (clockOwn n ⋆ F) (now (ctx, c))
      (fun v => ⟪ns v = env.clock k n⟫ ⋆ clockOwn (n + 1) ⋆ F)) :
    FnSpec (clockReadOn (fun c => (kind c).isSome) ctx (FAssn.ex clockOwn ⋆ F))
      (clockReadIn (fun _ v => Reading (ns v)) (FAssn.ex clockOwn ⋆ F)) now := by
  rintro ⟨x, c⟩
  refine CTriple.lift fun ⟨hx, hc⟩ => ?_
  cases hx
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hc
  refine CTriple.pre (P := FAssn.ex fun n => clockOwn n ⋆ F) (CTriple.ex fun n =>
    (h c k n hk).post fun v r hr => ?_) fun r ⟨r₁, r₂, hd, he, ⟨n, hn⟩, hF⟩ =>
      ⟨n, r₁, r₂, hd, he, hn, hF⟩
  obtain ⟨hv, r₁, r₂, hd, he, ho, hF⟩ := sep_lift.1 hr
  have := hlt k n
  exact sep_lift.2 ⟨⟨by omega, by omega⟩, r₁, r₂, hd, he, ⟨_, ho⟩, hF⟩

end Os

end Zig
