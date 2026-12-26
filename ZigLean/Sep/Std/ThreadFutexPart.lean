import ZigLean.Sep.Std.ThreadFutex
import ZigLean.Sep.Std.ThreadedSyscall

/-!
# std's futex wait as steps of the thread on its part

The futex wait of std (`ThreadFutex.lean`) for a protocol in which the waiting thread is at the states
`put r` for its part `r` before the OS wait and at `put' r` after it. The client gives the thread's
steps on its part at these states and the OS wait at every part; the code pushes its `timespec` block
on the part (Linux), stores the timeout in it if there is one, sleeps with it there and frees it, which
gives the part back exactly. The rules for a lock's word, for a word next to a lock
(`ThreadFutexLock.lean`) and for a word of a protocol without a lock (`ThreadFutexSched.lean`) are
instances.

* `FutexWaitCode.part_wp`: the uncancelable wait, which has no timeout.
* `FutexCancelCode`, `FutexCancelCode.part_wp`: the cancelable wait of `Io.Threaded` for every
  timeout, which runs the same code inside a syscall registration (`SyscallCode`), by a thread that
  `Io.Threaded` did not start (`SyscallCode.Ready`). No request reaches such a thread, so the wait
  returns `ok`; that is its result for a timeout too.
-/

namespace Zig

open Conc Proto

variable {Tgt γ : Type} {P : Proto Tgt γ} {t : ThreadId} {G : ThreadId → γ} {m : Mem} {n : Nat}

section Sys

variable {put put' : Res → γ} {r₀ : Res} {p : Ptr} {e : BitVec 32} {D : Nat → Prop} {c : Nat}
  {ns : Option (BitVec 64)} {Sc : Type} {start : ConcM Tgt (Except ErrName Sc)} {finish : Sc → ConcM Tgt Unit} {idle : Sc}
  (hfin : finish idle = pure ())
  (hcur : m.current = t) (hi : P.inv (upd G t (put r₀)) m)
  (hpart : ∀ {α : Type} {x : MemM α} {Pa : FAssn} {Qa : α → FAssn} {r : Res} {G₁ : ThreadId → γ}
    {m₁ : Mem} {d : Nat} {Q₁ : α → (ThreadId → γ) → Mem → Nat → Prop},
    FTTriple (Pa ⋆ Zig.cur t) x (fun a => Qa a ⋆ Zig.cur t) → m₁.current = t → Pa r →
    P.inv (upd G₁ t (put r)) m₁ →
    (∀ a m' r', (x.run m₁).run = some (.ok (a, m')) → Qa a r' → m'.current = t →
      P.inv (upd G₁ t (put r')) m' → Q₁ a G₁ m' d) →
    P.WP t (ConcM.liftMem x : ConcM Tgt α) Q₁ G₁ m₁ d)
  (hword : ∀ r G₁ m₁, P.inv (upd G₁ t (put r)) m₁ → m₁.wordAt p = true)
  (hwait : ∀ r {G₁ : ThreadId → γ} {m₁ : Mem}
    {Q₁ : Os.WaitResult → (ThreadId → γ) → Mem → Nat → Prop},
    m₁.current = t → P.inv (upd G₁ t (put r)) m₁ →
    (∀ d, D d → ∀ w G₂ m₂, (ns.isSome = false → w ≠ .timedOut) → m₂.current = t →
      P.inv (upd G₂ t (put' r)) m₂ → Q₁ w G₂ m₂ d) →
    P.WP t (Os.futexWait p e ns.isSome : ConcM Tgt Os.WaitResult) Q₁ G₁ m₁ n)
  (hstart : ∀ {r : Res} {G₁ : ThreadId → γ} {m₁ : Mem}
    {Q₁ : Except ErrName Sc → (ThreadId → γ) → Mem → Nat → Prop},
    stackPre c t r → (∀ b, idleCell b r₀ → idleCell b r) → m₁.threads = m.threads →
    m₁.current = t → P.inv (upd G₁ t (put r)) m₁ →
    (∀ m₂, m₂.current = t → P.inv (upd G₁ t (put r)) m₂ → Q₁ (.ok idle) G₁ m₂ n) →
    P.WP t start Q₁ G₁ m₁ n)
  (hpart' : ∀ {α : Type} {x : MemM α} {Pa : FAssn} {Qa : α → FAssn} {r : Res} {G₁ : ThreadId → γ}
    {m₁ : Mem} {d : Nat} {Q₁ : α → (ThreadId → γ) → Mem → Nat → Prop},
    FTTriple (Pa ⋆ Zig.cur t) x (fun a => Qa a ⋆ Zig.cur t) → m₁.current = t → Pa r →
    P.inv (upd G₁ t (put' r)) m₁ →
    (∀ a m' r', (x.run m₁).run = some (.ok (a, m')) → Qa a r' → m'.current = t →
      P.inv (upd G₁ t (put' r')) m' → Q₁ a G₁ m' d) →
    P.WP t (ConcM.liftMem x : ConcM Tgt α) Q₁ G₁ m₁ d)
  (hres : ∀ {w G₁ m₁ d} {Q₁ : BitVec 32 → (ThreadId → γ) → Mem → Nat → Prop}, D d →
    m₁.current = t → P.inv (upd G₁ t (put' r₀)) m₁ →
    (∀ d', D d' → ∀ s G₂ m₂, Os.Darwin.WaitCode w s → m₂.current = t →
      P.inv (upd G₂ t (put' r₀)) m₂ → Q₁ s G₂ m₂ d') →
    P.WP t (Os.Darwin.ulockResult w : ConcM Tgt (BitVec 32)) Q₁ G₁ m₁ d)

include hfin hcur hi hpart hword hwait hstart

include hpart' in
/-- **The Linux wait for every timeout inside a registration that starts with `idle`** (`hstart`,
`hfin`), as steps on the thread's part: from `put r₀` to `put' r₀`, at a depth of `D`. -/
theorem LinuxWaitCode.part_wp (K : LinuxWaitCode Tgt)
    {rest : Ptr → Unit → Sc → BitVec 64 → K.Er → ConcM Tgt (Except ErrName Unit)}
    (hto : ns.isSome = true → LinuxWaitCode.TimedOutOk K.errno K.success K.intr K.again rest)
    (hpre : stackPre (24 + c) t r₀) {Q : Except ErrName Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ d, D d → ∀ G₁ m', m'.current = t → P.inv (upd G₁ t (put' r₀)) m' → Q (.ok ()) G₁ m' d) :
    P.WP t (LinuxWaitCode.sysOf start finish K.errno K.success K.intr K.again rest ns p e) Q G m n := by
  obtain ⟨TR, -, halloc, hfree, hin, hsub⟩ :=
    stackPre.elim (n := 16) (a := 8) (by decide) (by decide) (Nat.le_add_right 24 c) hpre
  rw [show 24 + c - stackCharge 16 8 = c from Nat.add_sub_cancel_left ..] at hin
  -- the block: any bytes, and the timeout's once they are stored
  let Set (bs : Array Byte) : Prop := bs.size = 16 ∧ ∀ d, ns = some d → bs = timespecOf d
  refine K.sys_wp hto
    (fun G' m' n' => n' = n ∧ m'.current = t ∧ m'.threads = m.threads ∧
      P.inv (upd G' t (put r₀)) m')
    (fun v G' m' n' => v = .ok () ∧ D n' ∧ m'.current = t ∧ P.inv (upd G' t (put' r₀)) m')
    (fun q G' m' n' => n' = n ∧ m'.current = t ∧ m'.threads = m.threads ∧ ∃ bs r, bs.size = 16 ∧
      SPart 16 8 TR q bs r ∧ P.inv (upd G' t (put r)) m')
    (fun q G' m' n' => n' = n ∧ m'.current = t ∧ m'.threads = m.threads ∧ ∃ bs r, Set bs ∧
      SPart 16 8 TR q bs r ∧ P.inv (upd G' t (put r)) m')
    (fun a q G' m' n' => a = idle ∧ n' = n ∧ m'.current = t ∧ ∃ bs r, Set bs ∧
      SPart 16 8 TR q bs r ∧ P.inv (upd G' t (put r)) m')
    (fun a q G' m' n' => a = idle ∧ D n' ∧ m'.current = t ∧ ∃ bs r, bs.size = 16 ∧
      SPart 16 8 TR q bs r ∧ P.inv (upd G' t (put' r)) m')
    (fun v q G' m' n' => v = .ok () ∧ D n' ∧ m'.current = t ∧ ∃ bs r, bs.size = 16 ∧
      SPart 16 8 TR q bs r ∧ P.inv (upd G' t (put' r)) m')
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ⟨rfl, hcur, rfl, hi⟩ fun v G' m' n' ⟨hv, hn, hc, hi'⟩ => hv ▸ h n' hn G' m' hc hi'
  · -- the push of the `timespec` block
    rintro G' m' n' Q' ⟨rfl, hc, hth, hi'⟩ hk
    exact hpart halloc hc rfl hi' fun q m'' r' hr hq hc' hi'' =>
      hk q G' m'' _ ⟨rfl, hc', (allocStack_runFacts hr).2.2.2.2.2.1.trans hth, _, r', by simp, hq, hi''⟩
  · -- its undefined bytes
    rintro q G' m' n' Q' ⟨rfl, hc, hth, bs, r, hbs, hq, hi'⟩ hk
    exact hpart (SPart.storeBytes_all (bs' := Array.replicate 16 Byte.undef) (by decide) hbs
        (by simp) (Nat.dvd_refl 8)).frame hc hq hi' fun _ m'' r' hr hq' hc' hi'' =>
      hk G' m'' _ ⟨rfl, hc', by
        obtain ⟨_, _, _, -, -, -, rfl⟩ := storeBytes_ok hr
        exact hth, _, r', by simp, hq', hi''⟩
  · -- the timeout
    rintro q G' m' n' Q' ⟨rfl, hc, hth, bs, r, hbs, hq, hi'⟩ hk
    cases ns with
    | none => exact WP.pure' (hk G' m' _ ⟨rfl, hc, hth, bs, r, ⟨hbs, fun _ h => nomatch h⟩, hq, hi'⟩)
    | some d =>
      exact hpart (SPart.storeBytes_all (bs' := timespecOf d) (by decide) hbs
          (timespecBytes_size _ _) (Nat.dvd_refl 8)).frame hc hq hi' fun _ m'' r' hr hq' hc' hi'' =>
        hk G' m'' _ ⟨rfl, hc', by
          obtain ⟨_, _, _, -, -, -, rfl⟩ := storeBytes_ok hr
          exact hth, _, r', ⟨timespecBytes_size _ _, fun _ h => by cases h; rfl⟩, hq', hi''⟩
  · -- the registration
    rintro q G' m' n' Q' ⟨rfl, hc, hth, bs, r, hbs, hq, hi'⟩ hk _
    obtain ⟨x, hdx, hx⟩ := hsub q bs r hq
    exact hstart (hin q bs r hq) (fun _ h => h.of_sub hx hdx) hth hc hi' fun m₂ hc₂ hi₂ =>
      hk idle G' m₂ _ ⟨rfl, rfl, hc₂, bs, r, hbs, hq, hi₂⟩
  · rintro a q G' m' n' ⟨_, _, _, _, r, _, _, hi'⟩
    exact hword r _ _ hi'
  · -- the kernel's read of the timeout
    rintro hs a q G' m' n' Q' ⟨rfl, rfl, hc, bs, r, hbs, hq, hi'⟩ hk
    obtain ⟨d, rfl⟩ := Option.isSome_iff_exists.mp hs
    obtain rfl := hbs.2 d rfl
    exact hpart SPart.readTimespec.frame hc hq hi' fun v m'' r' _ hq' hc' hi'' =>
      let ⟨hv, hq'⟩ := sep_lift.mp hq'
      hk v G' m'' _ hv ⟨rfl, rfl, hc', _, r', hbs, hq', hi''⟩
  · -- the OS wait, with the block on the part
    rintro a q G' m' n' Q' ⟨rfl, rfl, hc, bs, r, hbs, hq, hi'⟩ hk
    exact hwait r hc hi' fun d hd w G₂ m₂ hw hc₂ hi₂ =>
      hk w G₂ m₂ d hw ⟨rfl, hd, hc₂, bs, r, hbs.1, hq, hi₂⟩
  · rintro a q G' m' n' Q' ⟨rfl, hB⟩ hk
    rw [hfin]
    exact WP.pure' (hk _ _ _ ⟨rfl, hB⟩)
  · -- the `free` of the block: the part is the caller's again
    rintro v q G' m' n' Q' ⟨hv, hn, hc, bs, r, hbs, hq, hi'⟩ hk
    exact hpart' (hfree q bs hbs) hc hq hi' fun _ m'' r' _ hq' hc' hi'' =>
      hk G' m'' _ ⟨hv, hn, hc', by rwa [show r' = r₀ from hq'] at hi''⟩

omit hpart in
include hres in
/-- **The macOS wait for every timeout inside a registration that starts with `idle`**
(`LinuxWaitCode.part_wp`): the code owns no block. -/
theorem DarwinWaitCode.part_wp (K : DarwinWaitCode Tgt)
    {rest : Sc → BitVec 32 → BitVec 32 → K.Er → ConcM Tgt (Except ErrName Unit)}
    (hto : ns.isSome = true → DarwinWaitCode.TimedOutOk K.errOf K.intr K.fault rest)
    (hpre : stackPre c t r₀) {Q : Except ErrName Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ d, D d → ∀ G₁ m', m'.current = t → P.inv (upd G₁ t (put' r₀)) m' → Q (.ok ()) G₁ m' d) :
    P.WP t (DarwinWaitCode.sysOf start finish K.errOf K.intr K.fault rest ns p e) Q G m n := by
  refine K.sys_wp hto (fun G' m' n' => G' = G ∧ m' = m ∧ n' = n)
    (fun v G' m' n' => v = .ok () ∧ D n' ∧ m'.current = t ∧ P.inv (upd G' t (put' r₀)) m')
    (fun a G' m' n' => a = idle ∧ n' = n ∧ m'.current = t ∧ P.inv (upd G' t (put r₀)) m')
    (fun a G' m' n' => a = idle ∧ D n' ∧ m'.current = t ∧ P.inv (upd G' t (put' r₀)) m')
    (fun a _ G' m' n' => a = idle ∧ D n' ∧ m'.current = t ∧ P.inv (upd G' t (put' r₀)) m')
    ?_ ?_ ?_ ?_ ?_ ⟨rfl, rfl, rfl⟩ fun v G' m' n' ⟨hv, hn, hc, hi'⟩ => hv ▸ h n' hn G' m' hc hi'
  · rintro G' m' n' Q' ⟨rfl, rfl, rfl⟩ hk _
    exact hstart hpre (fun _ h => h) rfl hcur hi fun m₂ hc₂ hi₂ => hk idle _ m₂ _ ⟨rfl, rfl, hc₂, hi₂⟩
  · rintro a G' m' n' ⟨_, _, _, hi'⟩
    exact hword r₀ _ _ hi'
  · rintro a G' m' n' Q' ⟨rfl, rfl, hc, hi'⟩ hk
    exact hwait r₀ hc hi' fun d hd w G₂ m₂ hto hc₂ hi₂ => hk w G₂ m₂ d hto ⟨rfl, hd, hc₂, hi₂⟩
  · rintro a w G' m' n' Q' ⟨rfl, hd, hc, hi'⟩ hk
    exact hres hd hc hi' fun d' hd' s G₂ m₂ hs hc₂ hi₂ => hk s G₂ m₂ d' hs ⟨rfl, hd', hc₂, hi₂⟩
  · rintro a G' m' n' Q' ⟨rfl, hB⟩ hk
    rw [hfin]
    exact WP.pure' (hk _ _ _ ⟨rfl, hB⟩)

omit hfin hstart hwait in
include hpart' hres in
/-- **std's untimed futex wait**, on either OS, as steps on the thread's part, which admits the
`timespec` block (`stackPre 24`): from `put r₀` to `put' r₀`, at a depth of `D`. -/
theorem FutexWaitCode.part_wp (C : FutexWaitCode Tgt)
    (hwait : ∀ r {G₁ : ThreadId → γ} {m₁ : Mem}
      {Q₁ : Os.WaitResult → (ThreadId → γ) → Mem → Nat → Prop},
      m₁.current = t → P.inv (upd G₁ t (put r)) m₁ →
      (∀ d, D d → ∀ w G₂ m₂, w ≠ .timedOut → m₂.current = t → P.inv (upd G₂ t (put' r)) m₂ →
        Q₁ w G₂ m₂ d) → P.WP t (Os.futexWait p e false : ConcM Tgt Os.WaitResult) Q₁ G₁ m₁ n)
    (hpre : stackPre 24 t r₀) {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ d, D d → ∀ G₁ m', m'.current = t → P.inv (upd G₁ t (put' r₀)) m' → Q () G₁ m' d) :
    P.WP t (C.wait p e) Q G m n := by
  have hend : ∀ {kok : Except ErrName Unit → ConcM Tgt Unit} {kerr}, kok (.ok ()) = pure () →
      ∀ d, D d → ∀ G₁ m', m'.current = t → P.inv (upd G₁ t (put' r₀)) m' →
      P.WP t (if Zig.isNonErr (.ok () : Except ErrName Unit) then kok (.ok ()) else kerr) Q G₁ m' d :=
    fun {kok kerr} hkok d hd G₁ m' hc hi => by
      show P.WP t (kok (.ok ())) _ _ _ _
      rw [hkok]; exact WP.pure' (h d hd G₁ m' hc hi)
  have hwait' : ∀ r {G₁ : ThreadId → γ} {m₁ : Mem}
      {Q₁ : Os.WaitResult → (ThreadId → γ) → Mem → Nat → Prop},
      m₁.current = t → P.inv (upd G₁ t (put r)) m₁ →
      (∀ d, D d → ∀ w G₂ m₂, ((none : Option (BitVec 64)).isSome = false → w ≠ .timedOut) →
        m₂.current = t → P.inv (upd G₂ t (put' r)) m₂ → Q₁ w G₂ m₂ d) →
      P.WP t (Os.futexWait p e false : ConcM Tgt Os.WaitResult) Q₁ G₁ m₁ n :=
    fun r _ _ _ hc hi hk => hwait r hc hi fun d hd w G₂ m₂ hw => hk d hd w G₂ m₂ fun _ => hw
  cases C with
  | linux K =>
    obtain ⟨kok, kerr, hw, hkok⟩ := K.wait_eq
    obtain ⟨rest, he⟩ := K.impl_eq
    show P.WP t (K.wait p e) Q G m n
    rw [hw, LinuxWaitCode.waitOf, he, LinuxWaitCode.implOf_eq]
    exact WP.bind (K.part_wp (c := 0) (ns := none) (idle := ()) rfl hcur hi hpart hword hwait'
      (fun _ _ _ hc hi hk => WP.pure' (hk _ hc hi)) hpart' (fun h => nomatch h) hpre (hend hkok))
  | darwin K =>
    obtain ⟨kok, kerr, hw, hkok⟩ := K.wait_eq
    obtain ⟨rest, he⟩ := K.impl_eq
    show P.WP t (K.wait p e) Q G m n
    rw [hw, LinuxWaitCode.waitOf, he, DarwinWaitCode.implOf_eq]
    exact WP.bind (K.part_wp (c := 24) (ns := none) (idle := ()) rfl hcur hi hword hwait'
      (fun _ _ _ hc hi hk => WP.pure' (hk _ hc hi)) hres (fun h => nomatch h) hpre (hend hkok))

end Sys

/-- **`Io.Threaded`'s cancelable futex wait** in a program's generated code, for its syscall
registration `S` and every timeout in nanoseconds or none: its target's wait inside the registration
(`sysOf`), whose `switch` returns at a timeout (`TimedOutOk`). -/
inductive FutexCancelCode {Tgt : Type} (S : SyscallCode Tgt) where
  | linux (K : LinuxWaitCode Tgt)
      (impl : Option (BitVec 64) → Ptr → BitVec 32 → ConcM Tgt (Except ErrName Unit))
      (impl_eq : ∀ ns, ∃ rest, LinuxWaitCode.TimedOutOk K.errno K.success K.intr K.again rest ∧
        ∀ p e, impl ns p e = LinuxWaitCode.sysOf S.start S.finish K.errno K.success K.intr K.again
          rest ns p e)
  | darwin (K : DarwinWaitCode Tgt)
      (impl : Option (BitVec 64) → Ptr → BitVec 32 → ConcM Tgt (Except ErrName Unit))
      (impl_eq : ∀ ns, ∃ rest, DarwinWaitCode.TimedOutOk K.errOf K.intr K.fault rest ∧
        ∀ p e, impl ns p e = DarwinWaitCode.sysOf S.start S.finish K.errOf K.intr K.fault rest ns p e)

namespace FutexCancelCode

/-- The wait. -/
def wait {S : SyscallCode Tgt} : FutexCancelCode S → Option (BitVec 64) → Ptr → BitVec 32 →
    ConcM Tgt (Except ErrName Unit)
  | .linux _ impl _ | .darwin _ impl _ => impl

variable {S : SyscallCode Tgt} {put put' : Res → γ} {r₀ : Res} {p : Ptr} {e : BitVec 32}
  {D : Nat → Prop} {ns : Option (BitVec 64)}

/-- **`Io.Threaded`'s cancelable futex wait by a thread that is not registered** (`Ready`), on
either OS and for every timeout, as steps on the thread's part (`FutexWaitCode.part_wp`), which admits
the `timespec` block and the blocks of `Syscall.start`. It returns `ok`: no request reaches such a
thread. -/
theorem part_wp (C : FutexCancelCode S) (hpre : stackPre (24 + S.room) t r₀) (hrdy : S.Ready t r₀ m)
    (hcur : m.current = t) (hi : P.inv (upd G t (put r₀)) m)
    (hpart : ∀ {α : Type} {x : MemM α} {Pa : FAssn} {Qa : α → FAssn} {r : Res} {G₁ : ThreadId → γ}
      {m₁ : Mem} {d : Nat} {Q₁ : α → (ThreadId → γ) → Mem → Nat → Prop},
      FTTriple (Pa ⋆ Zig.cur t) x (fun a => Qa a ⋆ Zig.cur t) → m₁.current = t → Pa r →
      P.inv (upd G₁ t (put r)) m₁ →
      (∀ a m' r', (x.run m₁).run = some (.ok (a, m')) → Qa a r' → m'.current = t →
        P.inv (upd G₁ t (put r')) m' → Q₁ a G₁ m' d) →
      P.WP t (ConcM.liftMem x : ConcM Tgt α) Q₁ G₁ m₁ d)
    (hword : ∀ r G₁ m₁, P.inv (upd G₁ t (put r)) m₁ → m₁.wordAt p = true)
    (hwait : ∀ r {G₁ : ThreadId → γ} {m₁ : Mem}
      {Q₁ : Os.WaitResult → (ThreadId → γ) → Mem → Nat → Prop},
      m₁.current = t → P.inv (upd G₁ t (put r)) m₁ →
      (∀ d, D d → ∀ w G₂ m₂, (ns.isSome = false → w ≠ .timedOut) → m₂.current = t →
        P.inv (upd G₂ t (put' r)) m₂ → Q₁ w G₂ m₂ d) →
      P.WP t (Os.futexWait p e ns.isSome : ConcM Tgt Os.WaitResult) Q₁ G₁ m₁ n)
    (hpart' : ∀ {α : Type} {x : MemM α} {Pa : FAssn} {Qa : α → FAssn} {r : Res} {G₁ : ThreadId → γ}
      {m₁ : Mem} {d : Nat} {Q₁ : α → (ThreadId → γ) → Mem → Nat → Prop},
      FTTriple (Pa ⋆ Zig.cur t) x (fun a => Qa a ⋆ Zig.cur t) → m₁.current = t → Pa r →
      P.inv (upd G₁ t (put' r)) m₁ →
      (∀ a m' r', (x.run m₁).run = some (.ok (a, m')) → Qa a r' → m'.current = t →
        P.inv (upd G₁ t (put' r')) m' → Q₁ a G₁ m' d) →
      P.WP t (ConcM.liftMem x : ConcM Tgt α) Q₁ G₁ m₁ d)
    (hres : ∀ {w G₁ m₁ d} {Q₁ : BitVec 32 → (ThreadId → γ) → Mem → Nat → Prop}, D d →
      m₁.current = t → P.inv (upd G₁ t (put' r₀)) m₁ →
      (∀ d', D d' → ∀ s G₂ m₂, Os.Darwin.WaitCode w s → m₂.current = t →
        P.inv (upd G₂ t (put' r₀)) m₂ → Q₁ s G₂ m₂ d') →
      P.WP t (Os.Darwin.ulockResult w : ConcM Tgt (BitVec 32)) Q₁ G₁ m₁ d)
    {Q : Except ErrName Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ d, D d → ∀ G₁ m', m'.current = t → P.inv (upd G₁ t (put' r₀)) m' → Q (.ok ()) G₁ m' d) :
    P.WP t (C.wait ns p e) Q G m n := by
  cases C with
  | linux K impl he =>
    obtain ⟨rest, hto, he⟩ := he ns
    show P.WP t (impl ns p e) Q G m n
    rw [he]
    exact K.part_wp S.finish_idle hcur hi hpart hword hwait (fun hpre hsub hth hc hi hk =>
      S.start_wp hc hpre (hrdy.of_threads S hth hsub) hi hpart hk) hpart' (fun _ => hto) hpre h
  | darwin K impl he =>
    obtain ⟨rest, hto, he⟩ := he ns
    show P.WP t (impl ns p e) Q G m n
    rw [he]
    exact K.part_wp (c := 24 + S.room) S.finish_idle hcur hi hword hwait
      (fun hpre hsub hth hc hi hk => S.start_wp hc (hpre.mono (Nat.le_add_left ..))
        (hrdy.of_threads S hth hsub) hi hpart hk) hres (fun _ => hto) hpre h

end FutexCancelCode

end Zig
