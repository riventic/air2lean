import ZigLean.Sep.Core.StackDepth

/-!
# The memory's authority over the counter cell (`docs/sep-full-state.md` §Authoritative counters)

`Ghost.ac` is one authoritative counter cell (`ZigLean/Sep/Core/ACell.lean`) with the keys
`AKey`. `MemAuth m c` is what the memory `m` demands of the whole cell `c` (a resource and its
frame together); it is the last conjunct of `GOk`, so every judgment keeps it against every
frame:

* `stack`: the stack tokens (`StackAuth`, `ZigLean/Sep/Core/StackDepth.lean`).
* `tick`: **the step meter** (`TickAuth`, §Step ticks): the credits (`cred`) are a frame-authority
  key, and the memory meters the authority `●L`: the credits held plus the steps run so far
  (`Mem.ticks`) are at most `L`. The receipts (`spent`) are at most the steps run. Plain mode
  (`unmetered`) and a meter exclude each other. So no judgment that ticks without paying a
  credit can keep `TickAuth` against a frame that holds `●L` with every credit out.
* `noStack`: the plain-mode fact `noStack` (no thread has a stack budget) is true.
* `onlyAuth`: only the authority keys (`AKey.hasAuth`: `cred` and `turn`) have a frame authority, so
  a step that adds a fragment of another key (a receipt, `noStack`, `unmetered`, a `duty`) stays
  valid.
* `cur`: the token `cur t` (`curCell`, the one exclusive fragment of the key `cur`) names the
  running thread (`m.current = t`). At most one exists, so a thread holds it only while it runs:
  the thread rules hand it to a thread's step and take it back (`docs/sep-full-state.md` §Stack
  depth, the current thread).

`MemAuth m c d` also reads **the environment cell** `d` (`Ghost.env`, `EnvCell`;
`docs/sep-full-state.md` §Environment fragments; maintainer decisions 2026-11-25 for the device
state, 2026-12-17, option (B) of PR #1135, for the family, and 2026-12-25, option (R) of PR #1496,
for the shared kind). Its fragments name a component `k` (`EnvKey`: the device state `Mem.dev`, the
installed host `Mem.host`, the clock-read count `Mem.os.clockReads`, the `threadlocal` instances
`Mem.tlsOf` of a thread; `Mem.env`) and are of two kinds (`EnvPart`). `env` says of each component
(`EnvKey.Auth`):

* `own v`, **exclusive**: at most one, and the memory's value is `v`. The component's own primitive (a
  device step, a host request, a clock read) changes it together with the fragment
  (`MemAuth.putEnv`). A thread's instances have no such fragment (`EnvKey.Exclusive`).
* `seen v`, **shared**: any number, the memory's value is `v` or later (`EnvKey.Le`), and nobody holds
  the component exclusively. The component's own primitive may move the value on under it: the
  fragments of every other holder stay true (`MemAuth.putSeen`).

**A thread's instances are knowledge**: the thread registers them once, at its start, so what a
fragment says of them stays true for good. Nobody owns the component, so a shared fragment can be
made in every memory (`MemAuth.see`), and the registration needs none (`MemAuth.moveOn`).

No other step changes a component. The step, the drop and the adequacy add are proved once for every
component; `devOwn`, `hostOwn`, `clockOwn`, `clockAtLeast` and `tlsRec` (`ZigLean/Sep/Core/Ghost.lean`)
are the instances.

`MemAuth.Keep m m'` is the per-primitive obligation: a step from `m` to `m'` keeps every stack
authority, leaves `Mem.ticks` and the whole environment `Mem.env` (one equation for every
component), keeps `noStack` and the current thread. Every primitive but `Zig.tick`, the stack
pushes and pops and the environment components' own primitives proves it once
(`MemAuth.Keep.of_blocks`, `MemAuth.Keep.shape`, the `alloc` and `free` instances); the rules that
re-establish `GOk` take it. A scheduler stop changes the current thread: it keeps `MemAuth` only
where no `cur` token is held (`MemAuth.stop`).

The ghost parts that hold exclusive stack tokens are linear: `StackAuth` demands each of them.
Every other part of the cell can be dropped (`MemAuth.drop`), and so can an environment fragment
(`MemAuth.dropEnv`).
-/

namespace Zig

/-- No thread has a stack budget (`Mem.stacks`, MM-18): every generated `mem0`, and every memory
without `Mem.withStack`. No primitive gives a thread a budget. -/
def Mem.NoStack (m : Mem) : Prop := ∀ t, (m.stackOf t).budget = none

theorem Mem.noStack_of_stacks {m : Mem} (h : m.stacks = #[]) : m.NoStack := fun t => by
  simp [Mem.stackOf, h]; rfl
section

/-- **The step meter** (module doc): the credits held plus the steps run are at most a frame
authority `●L`; the receipts are at most the steps run; plain mode excludes a meter. -/
structure TickAuth (m : Mem) (c : KCell) : Prop where
  meter : ∀ L, 0 < c.auth .cred L → c.frag .cred + m.ticks ≤ L
  spent : c.frag .spent ≤ m.ticks
  plain : 0 < c.frag .unmetered → ∀ L, c.auth .cred L = 0

/-- **The two kinds of environment fragments** (module doc): the component's value, held exclusively, or
a value that the component has reached, which any number of holders share. -/
inductive EnvPart (V : Type) where
  | own (v : V)
  | seen (v : V)

/-- **A fragment of the environment** (module doc): a component and a fragment of it. -/
abbrev EnvFrag := (k : EnvKey) × EnvPart k.Val

/-- **The environment cell** (`docs/sep-full-state.md` §Environment fragments): how many times each
fragment is held. Composition adds the counts; the memory admits the cells of `EnvKey.Auth`
(`MemAuth.env`). -/
abbrev EnvCell := EnvFrag → Nat

/-- The empty environment cell. -/
def EnvCell.unit : EnvCell := fun _ => 0

@[simp] theorem EnvCell.unit_apply (f : EnvFrag) : EnvCell.unit f = 0 := rfl

open Classical in
/-- The cell of one fragment `f` (`envOwn`, `envSeen`). -/
noncomputable def EnvCell.one (f : EnvFrag) : EnvCell := fun f' => if f' = f then 1 else 0

@[simp] theorem EnvCell.one_self (f : EnvFrag) : EnvCell.one f f = 1 := by simp [EnvCell.one]

theorem EnvCell.one_ne {f x : EnvFrag} (h : x ≠ f) : EnvCell.one f x = 0 := by simp [EnvCell.one, h]

/-- **The order in which a component moves on**: the count of clock reads grows (OSK-01). No premise
orders the states of the device or of the host, so a shared fragment of them fixes the value. A thread
registers its `threadlocal` instances once: a fragment of a registered thread fixes them, and `#[]`
says nothing. -/
def EnvKey.Le : (k : EnvKey) → k.Val → k.Val → Prop
  | .dev, a, b => a = b
  | .host, a, b => a = b
  | .clock, a, b => @LE.le Nat _ a b
  | .tls _, a, b => a = #[] ∨ a = b

/-- **The components that a resource can hold exclusively**: all but a thread's `threadlocal`
instances, which any resource may know (module doc). -/
def EnvKey.Exclusive : EnvKey → Prop
  | .tls _ => False
  | _ => True

/-- A component that can be held exclusively is one of every memory. -/
theorem EnvKey.Exclusive.in {m : Mem} : ∀ {k : EnvKey}, k.Exclusive → k.In m
  | .dev, _ => trivial
  | .host, _ => trivial
  | .clock, _ => trivial

theorem EnvKey.Le.refl : ∀ {k : EnvKey} (a : k.Val), k.Le a a
  | .dev, _ => rfl
  | .host, _ => rfl
  | .clock, a => Nat.le_refl (show Nat from a)
  | .tls _, _ => .inr rfl

theorem EnvKey.Le.trans : ∀ {k : EnvKey} {a b c : k.Val}, k.Le a b → k.Le b c → k.Le a c
  | .dev, _, _, _, h, h' => Eq.trans h h'
  | .host, _, _, _, h, h' => Eq.trans h h'
  | .clock, _, _, _, h, h' => Nat.le_trans h h'
  | .tls _, _, _, _, .inl h, _ => .inl h
  | .tls _, _, _, _, .inr h, h' => h ▸ h'

/-- **What a component of value `x` demands of its fragments** `c` (module doc). -/
structure EnvKey.Auth (k : EnvKey) (x : k.Val) (c : EnvPart k.Val → Nat) : Prop where
  own : ∀ v, 0 < c (.own v) → k.Exclusive ∧ c (.own v) = 1 ∧ x = v
  seen : ∀ v, 0 < c (.seen v) → k.Le v x ∧ ∀ w, c (.own w) = 0

namespace EnvKey.Auth

variable {k : EnvKey} {x x' v : k.Val} {c c' e : EnvPart k.Val → Nat} {p : EnvPart k.Val}

/-- No fragment: every value is authorized. -/
theorem free (h : ∀ p, c p = 0) : k.Auth x c :=
  ⟨fun v hv => absurd hv (by rw [h]; exact Nat.lt_irrefl 0), fun v hv => absurd hv (by rw [h]; exact Nat.lt_irrefl 0)⟩

theorem mono (h : k.Auth x c) (hle : ∀ p, c' p ≤ c p) : k.Auth x c' := by
  refine ⟨fun v hv => ?_, fun v hv => ?_⟩
  · obtain ⟨h0, h1, h2⟩ := h.own v (Nat.lt_of_lt_of_le hv (hle _))
    exact ⟨h0, by have := hle (.own v); omega, h2⟩
  · obtain ⟨h1, h2⟩ := h.seen v (Nat.lt_of_lt_of_le hv (hle _))
    exact ⟨h1, fun w => Nat.le_zero.mp (h2 w ▸ hle (.own w))⟩

/-- **The exclusive fragment is the only one of its component**, of the component's value. -/
theorem of_own (h : k.Auth x c) (hc : ∀ q, c q = EnvCell.one ⟨k, .own v⟩ ⟨k, q⟩ + e q) :
    k.Exclusive ∧ x = v ∧ ∀ q, e q = 0 := by
  have h1 : 0 < c (.own v) := by rw [hc, EnvCell.one_self]; omega
  obtain ⟨hk, h2, rfl⟩ := h.own v h1
  refine ⟨hk, rfl, fun q => Nat.eq_zero_of_not_pos fun hq => ?_⟩
  cases q with
  | own w =>
    obtain ⟨-, h3, rfl⟩ := h.own w (by rw [hc]; omega)
    rw [hc, EnvCell.one_self] at h3; omega
  | seen w =>
    have := (h.seen w (by rw [hc]; omega)).2 x
    omega

/-- **A shared fragment is below the component's value, and beside it nobody holds the component
exclusively.** -/
theorem of_seen (h : k.Auth x c) (hc : ∀ q, c q = EnvCell.one ⟨k, .seen v⟩ ⟨k, q⟩ + e q) :
    k.Le v x ∧ (∀ w, e (.own w) = 0) ∧ k.Auth x e := by
  obtain ⟨h1, h2⟩ := h.seen v (by rw [hc, EnvCell.one_self]; omega)
  exact ⟨h1, fun w => by have := h2 w; rw [hc] at this; omega, h.mono fun q => by rw [hc]; omega⟩

/-- The exclusive fragment alone. -/
theorem own_only (hk : k.Exclusive) (hc : ∀ q, c q = EnvCell.one ⟨k, .own v⟩ ⟨k, q⟩) : k.Auth v c := by
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · by_cases hx : (⟨k, .own w⟩ : EnvFrag) = ⟨k, .own v⟩
    · cases hx; exact ⟨hk, by rw [hc, EnvCell.one_self], rfl⟩
    · rw [hc, EnvCell.one_ne hx] at hw; exact absurd hw (Nat.lt_irrefl 0)
  · rw [hc, EnvCell.one_ne (by intro h; cases h)] at hw; exact absurd hw (Nat.lt_irrefl 0)

/-- **The component moves on under shared fragments**: those of the rest stay, and one of any value up
to the new one can stand beside them. -/
theorem add_seen (h : k.Auth x e) (h0 : ∀ w, e (.own w) = 0) (hx : k.Le x x') (hv : k.Le v x')
    (hc : ∀ q, c q = EnvCell.one ⟨k, .seen v⟩ ⟨k, q⟩ + e q) : k.Auth x' c := by
  have h1 : ∀ w, c (.own w) = 0 := fun w => by
    rw [hc, EnvCell.one_ne (by intro h; cases h), h0]
  refine ⟨fun w hw => absurd hw (by rw [h1]; exact Nat.lt_irrefl 0), fun w hw => ⟨?_, h1⟩⟩
  by_cases hq : (⟨k, .seen w⟩ : EnvFrag) = ⟨k, .seen v⟩
  · cases hq; exact hv
  · rw [hc, EnvCell.one_ne hq, Nat.zero_add] at hw
    exact (h.seen w hw).1.trans hx

/-- Nobody holds a component exclusively that cannot be. -/
theorem no_own (h : k.Auth x c) (hk : ¬ k.Exclusive) (w : k.Val) : c (.own w) = 0 :=
  Nat.eq_zero_of_not_pos fun hw => hk (h.own w hw).1

/-- **A component that nobody can own moves on** under whatever fragments of it are out. -/
theorem moveOn (h : k.Auth x c) (hk : ¬ k.Exclusive) (hx : k.Le x x') : k.Auth x' c :=
  ⟨fun w hw => absurd (h.own w hw).1 hk, fun w hw => ⟨(h.seen w hw).1.trans hx, (h.seen w hw).2⟩⟩

end EnvKey.Auth

/-- **The memory's authority over the counter cell and the environment cell** (module doc). -/
structure MemAuth (m : Mem) (c : KCell) (d : EnvCell) : Prop where
  stack : StackAuth m c
  tick : TickAuth m c
  noStack : 0 < c.frag .noStack → m.NoStack
  onlyAuth : ∀ k L, k.hasAuth = false → c.auth k L = 0
  cur : ∀ v, 0 < c.ex .cur v → v = (m.current, 0)
  /-- The environment fragments, component by component. -/
  env : ∀ k : EnvKey, k.Auth (m.env k) fun p => d ⟨k, p⟩

/-- **A step keeps the memory's authority** (module doc): the per-primitive obligation. -/
structure MemAuth.Keep (m m' : Mem) : Prop where
  stack : ∀ c, StackAuth m c → StackAuth m' c
  ticks : m'.ticks = m.ticks
  noStack : m.NoStack → m'.NoStack
  current : m'.current = m.current
  /-- Every environment component stays (one equation for all of them, `Mem.env_eq_iff`). -/
  env : m'.env = m.env

namespace MemAuth

variable {m m' m'' : Mem} {c : KCell} {d : EnvCell}

theorem keep (h : MemAuth m c d) (hk : Keep m m') : MemAuth m' c d :=
  ⟨hk.stack c h.stack, ⟨fun L hL => by rw [hk.ticks]; exact h.tick.meter L hL,
    by rw [hk.ticks]; exact h.tick.spent, h.tick.plain⟩, fun hp => hk.noStack (h.noStack hp),
    h.onlyAuth, fun v hv => by rw [hk.current]; exact h.cur v hv,
    by rw [hk.env]; exact h.env⟩

/-- **Another environment cell** that the memory authorizes (`env`), beside the same counter
cell. -/
theorem withEnv {d' : EnvCell} (h : MemAuth m c d)
    (hd : ∀ k : EnvKey, k.Auth (m.env k) fun p => d' ⟨k, p⟩) : MemAuth m c d' :=
  ⟨h.stack, h.tick, h.noStack, h.onlyAuth, h.cur, hd⟩

/-- **An environment fragment can be dropped.** -/
theorem dropEnv {d' : EnvCell} (h : MemAuth m c d) (hle : ∀ f, d' f ≤ d f) : MemAuth m c d' :=
  h.withEnv fun k => (h.env k).mono fun _ => hle _

/-- The empty environment cell is authorized in every memory. -/
theorem env_unit (m : Mem) (k : EnvKey) : k.Auth (m.env k) fun p => EnvCell.unit ⟨k, p⟩ :=
  .free fun _ => rfl

/-- **An exclusive fragment is the only one of its component**: next to `⟨k, own v⟩`, the rest `e`
of an authorized cell holds no fragment of `k`, and `v` is the memory's value of `k`. -/
theorem env_only {d e : EnvCell} {k : EnvKey} {v : k.Val} (h : MemAuth m c d)
    (hd : ∀ x, d x = EnvCell.one ⟨k, .own v⟩ x + e x) : m.env k = v ∧ ∀ p, e ⟨k, p⟩ = 0 :=
  ((h.env k).of_own fun _ => hd _).2

/-- A component with an exclusive fragment can be held exclusively. -/
theorem exclusive_of_own {d e : EnvCell} {k : EnvKey} {v : k.Val} (h : MemAuth m c d)
    (hd : ∀ x, d x = EnvCell.one ⟨k, .own v⟩ x + e x) : k.Exclusive :=
  ((h.env k).of_own (e := fun p => e ⟨k, p⟩) fun _ => hd _).1

/-- **A shared fragment** `⟨k, seen v⟩` of an authorized cell: the memory's value of `k` is `v` or later,
and the rest `e` does not hold `k` exclusively. -/
theorem env_seen {d e : EnvCell} {k : EnvKey} {v : k.Val} (h : MemAuth m c d)
    (hd : ∀ x, d x = EnvCell.one ⟨k, .seen v⟩ x + e x) : k.Le v (m.env k) ∧ ∀ w, e ⟨k, .own w⟩ = 0 :=
  have h := (h.env k).of_seen (e := fun p => e ⟨k, p⟩) fun _ => hd _
  ⟨h.1, h.2.1⟩

/-- **One component changes**, with its fragments: the memory with `k` set to `v'` authorizes the same
counter cell, and an environment cell that differs only in the fragments of `k`, if `v'` authorizes
those. Every rule of the environment cell is an instance. -/
theorem changeEnv {d' : EnvCell} (k : EnvKey) (v' : k.Val) (h : MemAuth m c d) (hin : k.In m)
    (hk : k.Auth v' fun p => d' ⟨k, p⟩) (hne : ∀ k' p, k' ≠ k → d' ⟨k', p⟩ = d ⟨k', p⟩) :
    MemAuth (m.putEnv k v') c d' :=
  ⟨h.stack.keep_shape (by simp) (by simp) (by simp) fun _ blk' hb' =>
      ⟨blk', by simpa using hb', rfl, rfl, rfl, rfl⟩,
    ⟨by simpa using h.tick.meter, by simpa using h.tick.spent, h.tick.plain⟩,
    fun hp t => by simpa [Mem.stackOf] using h.noStack hp t, h.onlyAuth,
    fun v hv => by simpa using h.cur v hv, fun k' => by
      by_cases e : k' = k
      · subst e; rw [Mem.env_putEnv_self m _ v' hin]; exact hk
      · rw [Mem.env_putEnv_ne m v' e]
        exact (h.env k').mono fun p => Nat.le_of_eq (hne k' p e)⟩

/-- `changeEnv` where one fragment of `k`, beside the rest `e`, is replaced by another. -/
theorem replaceEnv {d d' e : EnvCell} {k : EnvKey} {p p' : EnvPart k.Val} (v' : k.Val) (h : MemAuth m c d)
    (hin : k.In m) (hd : ∀ x, d x = EnvCell.one ⟨k, p⟩ x + e x) (hd' : ∀ x, d' x = EnvCell.one ⟨k, p'⟩ x + e x)
    (hk : k.Auth v' fun q => d' ⟨k, q⟩) : MemAuth (m.putEnv k v') c d' :=
  h.changeEnv k v' hin hk fun k' q hne => by
    have h1 : ∀ p₀ : EnvPart k.Val, EnvCell.one ⟨k, p₀⟩ ⟨k', q⟩ = 0 := fun _ =>
      EnvCell.one_ne fun he => hne (congrArg Sigma.fst he)
    rw [hd, hd', h1, h1]

/-- **A component nobody owns may change**: next to a cell without a fragment of `k`, the memory
with `k` set to any `v'` authorizes the same cells. -/
theorem putEnv_free (k : EnvKey) (v' : k.Val) (h : MemAuth m c d) (h0 : ∀ p, d ⟨k, p⟩ = 0)
    (hin : k.In m := by trivial) : MemAuth (m.putEnv k v') c d :=
  h.changeEnv k v' hin (.free h0) fun _ _ _ => rfl

/-- **A component that nobody can own moves on** (a thread registers its `threadlocal` instances)
under every fragment of it that is out. -/
theorem moveOn (k : EnvKey) (v' : k.Val) (h : MemAuth m c d) (hk : ¬ k.Exclusive)
    (hle : k.Le (m.env k) v') (hin : k.In m) : MemAuth (m.putEnv k v') c d :=
  h.changeEnv k v' hin ((h.env k).moveOn hk hle) fun _ _ _ => rfl

/-- **A component's own step** (a device step, a host request, a clock read): the memory with `k`
set to `v'` in place of `v` authorizes the cell with the fragment `⟨k, own v'⟩` in place of
`⟨k, own v⟩`; every other component's fragments stay authorized. -/
theorem putEnv {d d' e : EnvCell} {k : EnvKey} {v : k.Val} (v' : k.Val) (h : MemAuth m c d)
    (hd : ∀ x, d x = EnvCell.one ⟨k, .own v⟩ x + e x)
    (hd' : ∀ x, d' x = EnvCell.one ⟨k, .own v'⟩ x + e x) : MemAuth (m.putEnv k v') c d' :=
  have hk := h.exclusive_of_own hd
  h.replaceEnv v' hk.in hd hd' (.own_only hk fun q => by rw [hd', (h.env_only hd).2 q, Nat.add_zero])

/-- **A component's own step under a shared fragment**: the value moves on, from the memory's to `v'`.
The stepper's fragment becomes one of the new value, and every other shared one stays. -/
theorem putSeen {d d' e : EnvCell} {k : EnvKey} {v : k.Val} (v' : k.Val) (h : MemAuth m c d)
    (hle : k.Le (m.env k) v') (hd : ∀ x, d x = EnvCell.one ⟨k, .seen v⟩ x + e x)
    (hd' : ∀ x, d' x = EnvCell.one ⟨k, .seen v'⟩ x + e x) (hin : k.In m := by trivial) :
    MemAuth (m.putEnv k v') c d' :=
  have hs := (h.env k).of_seen (e := fun p => e ⟨k, p⟩) fun _ => hd _
  h.replaceEnv v' hin hd hd' (hs.2.2.add_seen hs.2.1 hle (.refl v') fun _ => hd' _)

/-- **The owner shares the component**, for good: the exclusive fragment becomes a shared one. -/
theorem shareEnv {d d' e : EnvCell} {k : EnvKey} {v : k.Val} (h : MemAuth m c d)
    (hd : ∀ x, d x = EnvCell.one ⟨k, .own v⟩ x + e x)
    (hd' : ∀ x, d' x = EnvCell.one ⟨k, .seen v⟩ x + e x) : MemAuth m c d' := by
  obtain ⟨hv, h0⟩ := h.env_only hd
  have h1 := h.replaceEnv (m.env k) (h.exclusive_of_own hd).in hd hd' ((EnvKey.Auth.free h0).add_seen (x := m.env k)
    (fun _ => h0 _) (.refl _) (hv ▸ .refl _) fun _ => hd' _)
  rwa [Mem.putEnv_env] at h1

/-- A shared fragment of a value up to the memory's can be added where nobody holds the component
exclusively. -/
theorem addSeen_of {d d' : EnvCell} {k : EnvKey} {w : k.Val} (h : MemAuth m c d) (hw : k.Le w (m.env k))
    (h0 : ∀ u, d ⟨k, .own u⟩ = 0) (hd' : ∀ x, d' x = EnvCell.one ⟨k, .seen w⟩ x + d x) :
    MemAuth m c d' := h.withEnv fun k' => by
  by_cases e : k' = k
  · subst e; exact (h.env k').add_seen h0 (.refl _) hw fun _ => hd' _
  · exact (h.env k').mono fun q => by
      rw [hd', EnvCell.one_ne fun he => e (congrArg Sigma.fst he), Nat.zero_add]; exact Nat.le_refl _

/-- **A shared fragment is duplicable, and any earlier value can be claimed instead**: next to
`⟨k, seen v⟩`, in the cell or in its frame, stands `⟨k, seen w⟩` for every `w` up to `v`. -/
theorem addSeen {d d' e : EnvCell} {k : EnvKey} {v w : k.Val} (h : MemAuth m c d) (hw : k.Le w v)
    (hd : ∀ x, d x = EnvCell.one ⟨k, .seen v⟩ x + e x)
    (hd' : ∀ x, d' x = EnvCell.one ⟨k, .seen w⟩ x + d x) : MemAuth m c d' := by
  obtain ⟨hv, h0⟩ := h.env_seen hd
  exact h.addSeen_of (hw.trans hv) (fun u => by rw [hd, EnvCell.one_ne (by intro h; cases h), h0]) hd'

/-- **What a component is that nobody can own is known to everybody**: a shared fragment of the memory's
value, or of an earlier one, can be added next to every cell. -/
theorem see {d d' : EnvCell} {k : EnvKey} {w : k.Val} (h : MemAuth m c d) (hk : ¬ k.Exclusive)
    (hw : k.Le w (m.env k)) (hd' : ∀ x, d' x = EnvCell.one ⟨k, .seen w⟩ x + d x) : MemAuth m c d' :=
  h.addSeen_of hw (fun u => (h.env k).no_own hk u) hd'

/-- **The exclusive fragment of the memory's value of `k` can be added** next to a cell without a
fragment of `k`. -/
theorem addEnv {d d' : EnvCell} (k : EnvKey) (h : MemAuth m c d) (h0 : ∀ p, d ⟨k, p⟩ = 0)
    (hd' : ∀ x, d' x = EnvCell.one ⟨k, .own (m.env k)⟩ x + d x) (hk : k.Exclusive := by trivial) :
    MemAuth m c d' := by
  have h1 := h.changeEnv k (m.env k) (d' := d') hk.in (.own_only hk fun q => by rw [hd', h0, Nat.add_zero])
    fun k' q hne => by rw [hd', EnvCell.one_ne fun he => hne (congrArg Sigma.fst he), Nat.zero_add]
  rwa [Mem.putEnv_env] at h1

theorem Keep.refl (m : Mem) : Keep m m := ⟨fun _ h => h, rfl, id, rfl, rfl⟩

theorem Keep.trans (h₁ : Keep m m') (h₂ : Keep m' m'') : Keep m m'' :=
  ⟨fun c h => h₂.stack c (h₁.stack c h), h₂.ticks.trans h₁.ticks, fun h => h₂.noStack (h₁.noStack h),
    h₂.current.trans h₁.current, h₂.env.trans h₁.env⟩

/-- A step that keeps the stack states, the blocks, the address space, the step count, the
current thread and the environment. -/
theorem Keep.of_blocks (hb : m'.blocks = m.blocks) (hst : m'.stacks = m.stacks)
    (hlim : m'.place.addrLimit = m.place.addrLimit) (ht : m'.ticks = m.ticks)
    (hc : m'.current = m.current := by first | rfl | assumption | simp)
    (hd : m'.env = m.env := by first | rfl | assumption | simp) : Keep m m' :=
  ⟨fun _ h => h.keep_shape hst hlim (by rw [hb]) fun b blk' hb' =>
      ⟨blk', by rw [← hb]; exact hb', rfl, rfl, rfl, rfl⟩,
    ht, fun h t => by simp only [Mem.stackOf, hst]; exact h t, hc, hd⟩

theorem Keep.of_aux (hb : m'.blocks = m.blocks) (h : m.Aux m')
    (hc : m'.current = m.current := by first | rfl | assumption | simp) : Keep m m' :=
  Keep.of_blocks hb h.1 (by rw [h.2.1]) h.ticks hc h.env

/-- A step that keeps the stack states, the address space, the step count, and every block's
liveness, address, size and kind (stores, loads, recorded accesses). -/
theorem Keep.shape (hst : m'.stacks = m.stacks) (hlim : m'.place.addrLimit = m.place.addrLimit)
    (hsz : m'.blocks.size = m.blocks.size)
    (hb : ∀ (b : Nat) (blk' : Block), m'.blocks[b]? = some blk' → ∃ blk, m.blocks[b]? = some blk ∧
      blk'.live = blk.live ∧ blk'.addr = blk.addr ∧ blk'.bytes.size = blk.bytes.size ∧
        blk'.kind = blk.kind)
    (ht : m'.ticks = m.ticks) (hc : m'.current = m.current := by first | rfl | assumption | simp)
    (hd : m'.env = m.env := by first | rfl | assumption | simp) : Keep m m' :=
  ⟨fun _ h => h.keep_shape hst hlim hsz hb, ht, fun h t => by simp only [Mem.stackOf, hst]; exact h t,
    hc, hd⟩

/-- Replacing block `b` by one with the same liveness, address, size and kind (a store). -/
theorem Keep.set {b : BlockId} {blk nb : Block} (hb : m.blocks[b]? = some blk)
    (h : m'.blocks = m.blocks.set! b nb) (hl : nb.live = blk.live) (ha : nb.addr = blk.addr)
    (hs : nb.bytes.size = blk.bytes.size) (hk : nb.kind = blk.kind) (hst : m'.stacks = m.stacks)
    (hlim : m'.place.addrLimit = m.place.addrLimit) (ht : m'.ticks = m.ticks)
    (hc : m'.current = m.current := by first | rfl | assumption | simp)
    (hd : m'.env = m.env := by first | rfl | assumption | simp) : Keep m m' := by
  have hlt : b < m.blocks.size := (Array.getElem?_eq_some_iff.mp hb).1
  refine Keep.shape hst hlim (by rw [h]; simp [Array.set!_eq_setIfInBounds]) (fun b' blk' hb' => ?_) ht hc hd
  rw [h, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at hb'
  by_cases e : b = b'
  · subst e
    simp only [hlt, ↓reduceIte, Option.some.injEq] at hb'
    subst hb'
    exact ⟨blk, hb, hl, ha, hs, hk⟩
  · simp only [e, ↓reduceIte] at hb'
    exact ⟨blk', hb', rfl, rfl, rfl, rfl⟩

/-- A step that keeps the stack states and the step count, and changes blocks only within
`StackAuth.keep`'s premises (a new or moved block is clear of every reserve, an old one keeps its
place or is clear). -/
theorem Keep.of_stackKeep (hst : m'.stacks = m.stacks)
    (hlim : m.place.addrLimit ≤ m'.place.addrLimit) (hsz : m.blocks.size ≤ m'.blocks.size)
    (hold : ∀ (b : Nat) (blk' : Block), m'.blocks[b]? = some blk' → blk'.live = true →
      b < m.blocks.size → ∃ blk, m.blocks[b]? = some blk ∧ blk.live = true ∧
        ((∀ t S, (m.stackOf t).budget = some S → blk'.clearOf (m.stackOf t).base S = true) ∨
          (blk.addr = blk'.addr ∧ blk'.bytes.size ≤ blk.bytes.size ∧
            blk.kind.liveLo ≤ blk'.kind.liveLo)))
    (hnew : ∀ (b : Nat) (blk' : Block), m'.blocks[b]? = some blk' → m.blocks.size ≤ b →
      ∀ t S, (m.stackOf t).budget = some S → blk'.clearOf (m.stackOf t).base S = true)
    (ht : m'.ticks = m.ticks) (hcur : m'.current = m.current := by first | rfl | assumption | simp)
    (hd : m'.env = m.env := by first | rfl | assumption | simp) : Keep m m' :=
  ⟨fun _ h => h.keep hst hlim hsz hold hnew, ht, fun h t => by simp only [Mem.stackOf, hst]; exact h t,
    hcur, hd⟩

/-- Pushing a block clear of every reserve (a new mapping, a moved one). -/
theorem Keep.push {nb : Block} (h : m'.blocks = m.blocks.push nb) (hst : m'.stacks = m.stacks)
    (hlim : m'.place.addrLimit = m.place.addrLimit) (ht : m'.ticks = m.ticks)
    (hc : ∀ t S, (m.stackOf t).budget = some S → nb.clearOf (m.stackOf t).base S = true)
    (hcur : m'.current = m.current := by first | rfl | assumption | simp)
    (hd : m'.env = m.env := by first | rfl | assumption | simp) : Keep m m' := by
  refine Keep.of_stackKeep hst (by omega) (by rw [h]; simp) (fun b blk' hb' hl hbs => ?_)
    (fun b blk' hb' hbs t S hS => ?_) ht hcur hd
  · rw [h, Array.getElem?_push, if_neg (Nat.ne_of_lt hbs)] at hb'
    exact ⟨blk', hb', hl, .inr ⟨rfl, Nat.le_refl _, Nat.le_refl _⟩⟩
  · have hlt := (Array.getElem?_eq_some_iff.mp hb').1
    rw [h, Array.size_push] at hlt
    obtain rfl : b = m.blocks.size := by omega
    rw [h, Array.getElem?_push_size] at hb'
    cases hb'
    exact hc t S hS

/-- **A block at `Mem.newAddr` is clear of every reserve** (the placement's address avoids them,
`Mem.placeOk`; the fallback lies above `Mem.top`). -/
theorem _root_.Zig.Mem.newAddr_reservesClear {nb : Block} {N align : Nat} (ha : nb.addr = m.newAddr N align)
    (hN : nb.bytes.size ≤ N) :
    ∀ t S, (m.stackOf t).budget = some S → nb.clearOf (m.stackOf t).base S = true := fun t S hS => by
  have := allocAddr_apart_none (m := m) (kind := .heap) (size := N) (align := align) rfl t S hS
  rw [Mem.allocAddr_heap] at this
  exact clearOf_of_apart (by rw [ha]; omega)

/-- In a memory without stack budgets, a step that keeps the step count and gives no thread a
budget keeps the authority: there are no stack tokens to keep. -/
theorem Keep.of_noStack (hm : m.NoStack) (hm' : m'.NoStack) (ht : m'.ticks = m.ticks)
    (hc : m'.current = m.current := by first | rfl | assumption | simp)
    (hd : m'.env = m.env := by first | rfl | assumption | simp) : Keep m m' :=
  ⟨fun c h => by
    refine ⟨fun t => ?_, fun t _ S _ _ h' => by rw [hm' t] at h'; cases h'⟩
    have := h.thread t
    unfold ThreadOk at this ⊢
    rw [hm t] at this; rw [hm' t]; exact this, ht, fun _ => hm', hc, hd⟩

/-- `alloc` of a block that no stack budget charges. -/
theorem Keep.allocOther {kind : BlockKind} {size align : Nat} (hk : m.stackBudget? kind = none) :
    Keep m (m.afterAlloc kind size align) :=
  ⟨fun _ h => h.allocOther hk, rfl, fun h t => by
    have hst : (m.afterAlloc kind size align).stacks = m.stacks := by
      simp [Mem.afterAlloc, Mem.stacksAfterAlloc, hk]
    simp only [Mem.stackOf, hst]; exact h t, rfl, rfl⟩

/-- A live block replaced in place by one that is clear of every reserve or occupies no more
than it did (`StackAuth.keep`'s condition on an old block). -/
theorem Keep.setLive {b : BlockId} {blk nb : Block} (hb : m.blocks[b]? = some blk)
    (hl : blk.live = true) (h : m'.blocks = m.blocks.set! b nb)
    (hn : (∀ t S, (m.stackOf t).budget = some S → nb.clearOf (m.stackOf t).base S = true) ∨
      (blk.addr = nb.addr ∧ nb.bytes.size ≤ blk.bytes.size ∧ blk.kind.liveLo ≤ nb.kind.liveLo))
    (hax : m.Aux m') (hc : m'.current = m.current := by first | rfl | assumption | simp) :
    Keep m m' := by
  have hlt : b < m.blocks.size := (Array.getElem?_eq_some_iff.mp hb).1
  refine Keep.of_stackKeep hax.1 (by rw [hax.2.1]; exact Nat.le_refl _) (by rw [h]; simp)
    (fun b' blk' hb' hl' _ => ?_)
    (fun b' blk' hb' hbs => absurd (Array.getElem?_eq_some_iff.mp hb').1 (by rw [h]; simp; omega))
    hax.ticks hc hax.env
  rw [h, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at hb'
  by_cases e : b = b'
  · subst e
    simp only [hlt, ↓reduceIte, Option.some.injEq] at hb'
    subst hb'
    exact ⟨blk, hb, hl, hn⟩
  · simp only [e, ↓reduceIte] at hb'
    exact ⟨blk', hb', hl', .inr ⟨rfl, Nat.le_refl _, Nat.le_refl _⟩⟩

/-- A block replaced in place by one that occupies less (same address, at most as many bytes, a
mapping start at least as high: a trim or a prefix `munmap`, an `mremap` shrink). -/
theorem Keep.shrink {b : BlockId} {blk nb : Block} (hb : m.blocks[b]? = some blk)
    (hl : blk.live = true) (h : m'.blocks = m.blocks.set! b nb) (ha : nb.addr = blk.addr)
    (hs : nb.bytes.size ≤ blk.bytes.size) (hlo : blk.kind.liveLo ≤ nb.kind.liveLo)
    (hax : m.Aux m') (hc : m'.current = m.current := by first | rfl | assumption | simp) :
    Keep m m' :=
  Keep.setLive hb hl h (.inr ⟨ha.symm, hs, hlo⟩) hax hc

/-- A block whose live bytes are clear of every reserve may grow in place (an `mremap` growth:
`Mem.mappingRoom` checks the reserves). -/
theorem Keep.growClear {b : BlockId} {blk nb : Block} (hb : m.blocks[b]? = some blk)
    (hl : blk.live = true) (h : m'.blocks = m.blocks.set! b nb)
    (hc : ∀ t S, (m.stackOf t).budget = some S → nb.clearOf (m.stackOf t).base S = true)
    (hax : m.Aux m') (hcur : m'.current = m.current := by first | rfl | assumption | simp) :
    Keep m m' :=
  Keep.setLive hb hl h (.inl hc) hax hcur

/-- A block whose live bytes lie apart from a reserve is clear of it. -/
theorem _root_.Zig.Block.clearOf_of_liveApart {blk : Block} {base S : Nat}
    (h : blk.bytes.size ≤ blk.kind.liveLo ∨ S = 0 ∨ blk.addr + blk.bytes.size ≤ base ∨
      base + S ≤ blk.addr + blk.kind.liveLo) :
    blk.clearOf base S = true := by
  cases hc : blk.clearOf base S
  · obtain ⟨-, h2, h3, h4, h5⟩ := Block.clearOf_false_iff.mp hc
    omega
  · rfl

/-- `Mem.reservesFree` as a statement about each reserve. -/
theorem _root_.Zig.Mem.reservesFree_apart {A n : Nat} (h : m.reservesFree A n = true) (t S : Nat)
    (hS : (m.stackOf t).budget = some S) :
    n = 0 ∨ S = 0 ∨ A + n ≤ (m.stackOf t).base ∨ (m.stackOf t).base + S ≤ A :=
  reserveClear_budget (all_getD h rfl t) hS

/-- A block ends (a dead block holds no reserve). -/
theorem Keep.kill {b : BlockId} {blk : Block} (hb : m.blocks[b]? = some blk)
    (h : m'.blocks = m.blocks.set! b { blk with live := false }) (hst : m'.stacks = m.stacks)
    (hlim : m'.place.addrLimit = m.place.addrLimit) (ht : m'.ticks = m.ticks)
    (hc : m'.current = m.current := by first | rfl | assumption | simp)
    (hd : m'.env = m.env := by first | rfl | assumption | simp) : Keep m m' := by
  refine Keep.of_stackKeep hst (by omega) (by rw [h]; simp) (fun b' blk' hb' hl _ => ?_)
    (fun b' blk' hb' hbs => absurd (Array.getElem?_eq_some_iff.mp hb').1 (by rw [h]; simp; omega)) ht hc
    hd
  rw [h] at hb'
  rcases getElem?_set!_dead hb hb' with ⟨-, hd⟩ | ⟨-, hb''⟩
  · rw [hd] at hl; cases hl
  · exact ⟨blk', hb'', hl, .inr ⟨rfl, Nat.le_refl _, Nat.le_refl _⟩⟩

/-- `free`. -/
theorem Keep.free {p : Ptr} {x : Unit} (hrun : ((Zig.free p).run m).run = some (.ok (x, m'))) :
    Keep m m' := by
  obtain ⟨b, blk, -, -, -, rfl⟩ := free_ok_live hrun
  exact ⟨fun _ h => h.free hrun, rfl, id, rfl, rfl⟩

/-- **`StackAuth` reads only the exclusive fragments of the threads' keys** (`sp`, `blk`, `frm`). -/
theorem _root_.Zig.StackAuth.congrTid {c c' : KCell} (h : StackAuth m c)
    (he : ∀ k v t, k.tid = some t → c'.ex k v = c.ex k v) : StackAuth m c' :=
  ⟨fun t => (h.thread t).transfer rfl (Nat.le_refl _) (Nat.le_refl _)
    (fun _ blk' hb' hl _ => ⟨blk', hb', hl, .inr ⟨rfl, Nat.le_refl _, Nat.le_refl _⟩⟩)
    (fun _ _ hb' hbs => absurd (Array.getElem?_eq_some_iff.mp hb').1 (by omega))
    (fun k v hk => he k v t hk), h.apart⟩

/-- **`StackAuth` reads only the exclusive fragments.** -/
theorem _root_.Zig.StackAuth.congr {c c' : KCell} (h : StackAuth m c)
    (he : ∀ k v, c'.ex k v = c.ex k v) : StackAuth m c' :=
  h.congrTid fun k v _ _ => he k v

/-- **The memory reads only the keys of `AKey.memRead`**: a cell with the same exclusive fragments
and the same counts at those keys is authorized too, whatever turns, duties and turn authorities it
holds. The memory `m` is arbitrary, so no memory step has a say in them. -/
theorem congrRead {c' : KCell} (h : MemAuth m c d) (hx : ∀ k v, c'.ex k v = c.ex k v)
    (hf : ∀ k, k.memRead = true → c'.frag k = c.frag k)
    (ha : ∀ k L, k.memRead = true → c'.auth k L = c.auth k L)
    (hn : ∀ k L, k.memRead = false → k.hasAuth = false → c'.auth k L = 0) : MemAuth m c' d := by
  refine ⟨h.stack.congr hx, ⟨fun L hL => ?_, ?_, fun hp L => ?_⟩, fun hp => ?_, fun k L hk => ?_,
    fun v hv => h.cur v (by rwa [← hx]), h.env⟩
  · rw [ha _ _ rfl] at hL; rw [hf _ rfl]; exact h.tick.meter L hL
  · rw [hf _ rfl]; exact h.tick.spent
  · rw [hf _ rfl] at hp; rw [ha _ _ rfl]; exact h.tick.plain hp L
  · rw [hf _ rfl] at hp; exact h.noStack hp
  · cases hr : k.memRead
    · exact hn k L hr hk
    · rw [ha k L hr]; exact h.onlyAuth k L hk

/-- **The memory does not read the authority of an authority key outside `AKey.memRead`** (`turn`):
two cells that differ only in it are authorized in the same memories. -/
theorem auth_congr {k : AKey} (hr : k.memRead = false) (hk : k.hasAuth = true) {c' : KCell}
    (hx : ∀ k v, c'.ex k v = c.ex k v) (hf : ∀ k, c'.frag k = c.frag k)
    (ha : ∀ k' L, k' ≠ k → c'.auth k' L = c.auth k' L) : MemAuth m c' d ↔ MemAuth m c d := by
  have h1 : ∀ k' : AKey, k'.memRead = true → k' ≠ k := by
    rintro _ h rfl; rw [hr] at h; cases h
  have h2 : ∀ k' : AKey, k'.hasAuth = false → k' ≠ k := by
    rintro _ h rfl; rw [hk] at h; cases h
  exact ⟨fun h => h.congrRead (fun k v => (hx k v).symm) (fun k _ => (hf k).symm)
      (fun k' L h' => (ha k' L (h1 k' h')).symm)
      fun k' L _ h' => (ha k' L (h2 k' h')).symm.trans (h.onlyAuth k' L h'),
    fun h => h.congrRead hx (fun k _ => hf k) (fun k' L h' => ha k' L (h1 k' h'))
      fun k' L _ h' => (ha k' L (h2 k' h')).trans (h.onlyAuth k' L h')⟩

/-- **No memory step changes the authority of `turn`**: every memory authorizes a cell with `●N` of
such a key exactly when it authorizes the cell without it. So whatever a step does to the memory
and to the rest of the cell, `●N` stays next to it with the same value. (`cred` is read, and a step
ends its authority: `tests/roadmap/sep-full/TicksCX.lean`, `meter_cx`.) -/
theorem auth_iff {k : AKey} (hr : k.memRead = false) (hk : k.hasAuth = true) (N : Nat) :
    MemAuth m ((ACell.authAt k N).add c) d ↔ MemAuth m c d :=
  auth_congr hr hk (by simp) (by simp) fun k' L h => by simp [h]

/-- **The memory does not read turns and duties**: `n` counted fragments of a key that it does not
read, next to an authorized cell, are authorized. -/
theorem addFrag (h : MemAuth m c d) {k : AKey} (hr : k.memRead = false) (n : Nat) :
    MemAuth m ((ACell.fragAt k n).add c) d :=
  h.congrRead (by simp)
    (fun k' h' => by
      have : k' ≠ k := by rintro rfl; rw [hr] at h'; cases h'
      simp [this])
    (by simp) fun k' L _ h' => by simpa using h.onlyAuth k' L h'

/-- **Dropping a part without exclusive fragments keeps the authority** (credits, receipts,
the plain-mode facts, turns, duties, an authority: everything but the stack tokens and `cur`). -/
theorem drop {a b : KCell} (h : MemAuth m (a.add b) d) (hb : ∀ k v, b.ex k v = 0) :
    MemAuth m a d := by
  obtain ⟨hs, ⟨h1, h2, h3⟩, h4, h5, h6, h7⟩ := h
  refine ⟨hs.congr fun k v => by simp [hb], ⟨fun L hL => ?_, ?_, fun hp L => ?_⟩, fun hp => h4 ?_,
    fun k L hk => ?_, fun v hv => h6 v (by simp; omega), h7⟩
  · have := h1 L (by simp; omega); simp at this; omega
  · have := h2; simp at this; omega
  · have := h3 (by simp; omega) L; simp at this; omega
  · simp; omega
  · have := h5 k L hk; simp at this; omega

/-- **The running thread's token**: next to a cell without a `cur` token, the memory authorizes
`cur m.current`. -/
theorem addCur (h : MemAuth m c d) : MemAuth m ((curCell m.current).add c) d := by
  obtain ⟨hs, ⟨h1, h2, h3⟩, h4, h5, h6, h7⟩ := h
  refine ⟨hs.congrTid fun k v t hk => ?_, ⟨fun L hL => ?_, by simpa [curCell] using h2,
    fun hp L => ?_⟩, fun hp => h4 (by simpa [curCell] using hp), fun k L hk => by simp [curCell, h5 k L hk],
    fun v hv => ?_, h7⟩
  · have : k ≠ .cur := by rintro rfl; cases hk
    simp [curCell, this]
  · have := h1 L (by simpa [curCell] using hL); simpa [curCell] using this
  · simpa [curCell] using h3 (by simpa [curCell] using hp) L
  · by_cases e : v = (m.current, 0)
    · rw [e]
    · exact h6 v (by simpa [curCell, e] using hv)

/-- **A `cur` token can be dropped**: the memory demands none. -/
theorem dropCur {t : ThreadId} (h : MemAuth m ((curCell t).add c) d) : MemAuth m c d := by
  obtain ⟨hs, ⟨h1, h2, h3⟩, h4, h5, h6, h7⟩ := h
  refine ⟨hs.congrTid fun k v t' hk => ?_, ⟨fun L hL => ?_, by simpa [curCell] using h2,
    fun hp L => ?_⟩, fun hp => h4 (by simpa [curCell] using hp), fun k L hk => by
      simpa [curCell] using h5 k L hk, fun v hv => h6 v (by simp; omega), h7⟩
  · have : k ≠ .cur := by rintro rfl; cases hk
    simp [curCell, this]
  · have := h1 L (by simpa [curCell] using hL); simpa [curCell] using this
  · simpa [curCell] using h3 (by simpa [curCell] using hp) L

/-- **Only the stack tokens change** (a stack push or pop): a cell with the same counted
fragments, authorities and `cur` token, whose stack tokens the new memory authorizes, in a
memory with the same step count and current thread. -/
theorem restack {c' : KCell} (h : MemAuth m c d) (hs : StackAuth m' c') (ht : m'.ticks = m.ticks)
    (hc : m'.current = m.current) (hns : m.NoStack → m'.NoStack) (hf : ∀ k, c'.frag k = c.frag k)
    (ha : ∀ k n, c'.auth k n = c.auth k n) (hx : ∀ v, c'.ex .cur v = c.ex .cur v)
    (hd : m'.env = m.env := by first | rfl | assumption | simp) : MemAuth m' c' d :=
  ⟨hs, ⟨fun L hL => by rw [ht, hf]; exact h.tick.meter L (by rw [← ha]; exact hL),
    by rw [ht, hf]; exact h.tick.spent, fun hp L => by
      rw [ha]; exact h.tick.plain (by rw [← hf]; exact hp) L⟩,
    fun hp => hns (h.noStack (by rw [← hf]; exact hp)), fun k L hk => by rw [ha]; exact h.onlyAuth k L hk,
    fun v hv => by rw [hc]; exact h.cur v (by rw [← hx]; exact hv),
    by rw [hd]; exact h.env⟩

/-- **A scheduler stop**: a memory with another current thread authorizes a cell without a `cur`
token (a thread holds `cur` only while it runs). -/
theorem stop (h : MemAuth m c d) (hc : ∀ v, c.ex .cur v = 0) (t : ThreadId) :
    MemAuth { m with current := t } c d :=
  ⟨h.stack.keep_shape rfl rfl rfl fun _ blk' hb' => ⟨blk', hb', rfl, rfl, rfl, rfl⟩,
    ⟨h.tick.meter, h.tick.spent, h.tick.plain⟩, h.noStack, h.onlyAuth,
    fun v hv => absurd (hc v) (by omega), h.env⟩

/-- **The start**: in a memory without stack budgets the empty cells are authorized. -/
theorem unit (hm : m.NoStack) : MemAuth m ACell.unit EnvCell.unit :=
  ⟨StackAuth.of_noBudget hm fun _ _ _ => rfl, ⟨fun _ h => absurd h (by simp), by simp,
    fun h => absurd h (by simp)⟩, fun h => absurd h (by simp), fun _ _ _ => rfl,
    fun _ h => absurd h (by simp), env_unit m⟩

end MemAuth

end
end Zig
