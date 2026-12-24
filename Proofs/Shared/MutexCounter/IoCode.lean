import Proofs.Shared.Counted.Loop
import Proofs.Shared.MutexCounter.Protocol

/-!
# The `std.Io` `mutexCounter`, once for every translation and every implementation

`mutexCounter` of `examples/sync` as a code structure (`IoMutexCounterCode`), as
`ThreadMutexCounterCode` (`Proofs/Shared/MutexCounter/ThreadCode.lean`) is for the `std.Thread` program:
the program's generated functions with their unfolding equations over a normal form (`work`: the
counted loop of `Proofs/Shared/Counted/Loop.lean`, between the mutex's `lock` and `unlock`; `main`: its
`mainOf` with the tail `tailOf`), and the mutex the code calls as its contract (`MutexImpl`).
The walks (`loop_body`, `work_wp`, `main_wp`) and the results (`run_spec`, `run_safe`) are
stated once, for every instance: they use only the contract's rules and the protocol's steps
(`Proofs/Shared/MutexCounter/Protocol.lean`) and never unfold an implementation. An instance supplies a
translation's names (its spawn target, locals, exits, the value its `main` stores into the mutex
with its bytes) and the code equations; it proves nothing about the protocol.

**The program's `Io`** has any 16-byte type `ι`: the handle `Io` of a program whose `std.Io` calls
are the model's, or a program's own translated `std.Io` (its userdata and its vtable pointer). The
program starts with its globals `gs`, whose memory holds the mutex's environment for that `Io`
(`MutexImpl.env`; for std's translated `Io.Mutex`: a vtable whose futex slots meet the futex
contract). The protocol keeps the globals in its rest and gives the environment to the mutex's
rules (`gives`). A mutex whose environment asks for nothing runs from no globals.

The `std.Io` `Counter`'s layout (`ioLo`): `io` at 0, the mutex at 16 (stored with alignment 4),
the counter at 20; the mutex's contended value is 2.
-/

namespace Zig
namespace MutexCounter

open Conc Conc.Proto Zig Zig.FAssn

/-- The `std.Io` `Counter`'s layout (module doc), in the block `b`, with the value `io` in its
`io` prefix, for a mutex with the environment `env`. -/
def ioLo {ι : Type} [Enc ι] (b : BlockId) (io : ι) (env : FAssn) : Layout where
  size := 24
  align := 8
  io := 16
  mo := 16
  c := 2
  b := b
  ioB bs := Enc.decode bs = pure io
  env := env
  c_ok := by decide
  ok := by decide

namespace IoMutexCounterCode

/-- The `Counter`'s block after `main`'s stores of `io` (its bytes `e`), the mutex and the counter
(their bytes `z`), field by field, as `inv_start` reads it. -/
theorem bs0_facts {e z : Array Byte} (he : e.size = 16) (hz : z.size = 4) :
    let bs := writeBytes (writeBytes (writeBytes (Array.replicate 24 Byte.undef) 0 e) 16 z) 20 z
    bs.size = 24 ∧ (bs.extract 16 bs.size).extract 0 4 = z ∧
      (bs.extract 16 bs.size).extract 4 (bs.extract 16 bs.size).size = z ∧
      bs.extract 0 16 = e := by
  intro bs
  have h1 : (writeBytes (Array.replicate 24 Byte.undef) 0 e).size = 24 := by
    rw [writeBytes_size _ _ _ (by simp; omega)]; simp
  have h2 := (writeBytes_size _ 16 z (by rw [h1]; omega)).trans h1
  have h3 : bs.size = 24 := (writeBytes_size _ 20 z (by rw [h2]; omega)).trans h2
  refine ⟨h3, ?_, ?_, ?_⟩
  · rw [Array.extract_extract, h3]
    show bs.extract 16 20 = z
    rw [extract_writeBytes_other (by rw [h2]; omega) (by omega) (by omega) (by omega),
      extract_writeBytes_written (by rw [h1]; omega) rfl (by omega)]
  · rw [Array.extract_extract, h3]
    simp only [Array.size_extract, h3]
    show bs.extract 20 24 = z
    rw [extract_writeBytes_written (by rw [h2]; omega) rfl (by omega)]
  · rw [extract_writeBytes_other (by rw [h2]; omega) (by omega) (by omega) (by omega),
      extract_writeBytes_other (by rw [h1]; omega) (by omega) (by omega) (by omega),
      extract_writeBytes_written (by simp; omega) rfl (by omega)]

variable {Tgt ι σ E : Type}

/-- `main` after its spawn, in normal form: `work` on the `Counter`, the join of the kid and the
load of the counter. -/
def tailOf (work : Ptr → ConcM Tgt Unit) (ret : Except ErrName (BitVec 32) → E) (_ : ι)
    (p : Ptr) (tid : ThreadId) : CM Tgt σ E := do
  let _ ← callC (work p)
  let _ ← joinC tid
  let pn ← callMC (ptrProject p (·.add 20))
  let v ← Zig.load (BitVec 32) 4 pn
  pure (ret (.ok v))

end IoMutexCounterCode

/-- The `std.Io` `mutexCounter`'s code in a program's generated code (module doc). -/
structure IoMutexCounterCode (Tgt : Type) (ι : Type := Io) [Enc ι] [LawfulEnc ι] where
  /-- `io` fills the `Counter` up to the mutex. -/
  ι_size : Enc.size ι = 16 := by rfl
  /-- The mutex the code calls; its contended value is the layout's. -/
  M : MutexImpl Tgt ι
  hM : M.c = 2
  /-- The mutex's start value, which `main` stores: the free lock word. -/
  μ : Type
  [enc : Enc μ]
  zM : μ
  zM_bytes : Enc.encode zM = Enc.encode (0 : BitVec 32)
  /-- `work`: the counted loop between the mutex's `lock` and `unlock`. -/
  W : Counted.Code Tgt M.lock M.unlock 16 20
  /-- The kid's spawn target and its inverse (`workOf`: a target's `Counter`); the kid's target
  runs `work`. -/
  sw : Ptr → Tgt
  workOf : Tgt → Option Ptr
  hsw : ∀ p, workOf (sw p) = some p := by intros; rfl
  /-- The program's `threadlocal` globals (`tlsInit`): the kid makes and frees its instances. -/
  tls : List (BlockId × Array Byte × Nat) := []
  tls_ok : ∀ x ∈ tls, 0 < x.2.2 ∧ 0 < x.2.1.size := by nofun
  dispatch : Tgt → ConcM Tgt Unit
  dispatch_eq : ∀ tgt p, workOf tgt = some p →
      dispatch tgt = ConcM.withTls tls ((fun _ => ()) <$> W.work p) := by
    intro tgt p h; cases tgt <;> cases h; rfl
  /-- `main`: the `Counter` (24 bytes) with the mutex's start value, then `tailOf`. -/
  Mn : Counted.Main Tgt (ι := ι) 24 16 20 4 sw zM (IoMutexCounterCode.tailOf W.work)

namespace IoMutexCounterCode

attribute [instance] IoMutexCounterCode.enc

variable {Tgt ι : Type} [Enc ι] [LawfulEnc ι] (K : IoMutexCounterCode Tgt ι) (b : BlockId) (io : ι)

/-- The layout of the instance's run at `io` whose `Counter` is block `b`. -/
abbrev lo : Layout := ioLo b io (K.M.env io)

/-- The instance's protocol. -/
abbrev P : Proto Tgt Gh := proto (K.lo b io) K.workOf

/-! ## `work` -/

variable (ids : Array (BlockId × BlockId))

/-- `work`'s fact after `k` runs of its loop: thread `t` did `k` increments and is out of the
lock's code. -/
def workAt (rp : Res) (t : ThreadId) (k : Nat) (G : ThreadId → Gh) (m : Mem) : Prop :=
  (K.P b io).inv (upd G t (gOut ids rp k)) m

/-- One run of `work`'s loop: `io`, `lock`, the increment of the counter, `io`, `unlock`. Walked
by `fsym` in its `WP` mode, with the protocol's steps and the mutex contract's rules. -/
theorem loop_body (rp : Res) (hp : rp.Plain) (t : ThreadId) (s : K.W.σ) (G : ThreadId → Gh)
    (m : Mem) (d : Nat) (h : K.W.Inv t (K.workAt b io ids rp t) s G m d) :
    (K.P b io).WP t ((K.W.body (K.lo b io).st.ptr).run s) (fun r G' m' d' =>
      if K.W.again r.1 then K.W.Inv t (K.workAt b io ids rp t) r.2 G' m' d' ∧
        (d' < d ∨ d' = d ∧ (fun _ => 0) r.2 < (fun (_ : K.W.σ) => 0) s)
      else K.W.Post t (K.workAt b io ids rp t) r G' m' d') G m d := by
  obtain ⟨hc, k, (hi : (K.P b io).inv (upd G t (gOut ids rp k)) m), hk, hle⟩ := h
  rw [K.W.body_eq, Counted.bodyOf]
  fsym [(fits (Lo := K.lo b io) (workOf := K.workOf)).wp_tick_plain,
    WP.liftMem_pure (projI (Lo := K.lo b io) (workOf := K.workOf) _ _) rfl,
    (fits (Lo := K.lo b io) (workOf := K.workOf)).wp_readIoV (K.lo b io).st (T := ι) (v := io)
      (a := 8) K.ι_size.symm (by rw [K.ι_size]; decide) (fun _ _ h => h) (Nat.dvd_refl 8)
      (fun _ _ _ hu => hu.ioPart) (fun _ _ _ hu => hu.io) (fun _ _ _ hu ht _ => U_rec _ hu ht),
    K.M.lock_wp (fits (Lo := K.lo b io) (workOf := K.workOf)) rfl rfl K.hM.symm _ (gOut ids rp k) _ _
      trivial hp io (gives (Lo := K.lo b io)),
    K.M.unlock_wp (fits (Lo := K.lo b io) (workOf := K.workOf)) rfl rfl K.hM.symm _
      (gHold ids rp (k + 1) _) _ _ (K.M.unlock_unmetered_pre _ _ hp.unmetered) io
      (gives (Lo := K.lo b io)),
    (fits (Lo := K.lo b io) (workOf := K.workOf)).wp_hold (g' := gHold ids rp k),
    (fits (Lo := K.lo b io) (workOf := K.workOf)).wp_hold (g' := gHold ids rp (k + 1)),
    U_hold (Lo := K.lo b io), shape_next, sum_le4, sum_next, set_out, set_hold, ph_out, ph_hold,
    K.W.kB_mid, K.W.kB_stop, Counted.stepOf, K.W.cnt_setCnt, K.W.again_rep, K.W.again_stop,
    Counted.Code.Inv, Counted.Code.Post, workAt]

/-- **`work`**: two runs of its loop (`Counted.Code.work_wp`). -/
theorem work_wp (rp : Res) (hp : rp.Plain) (t : ThreadId) (G : ThreadId → Gh) (m : Mem)
    (d : Nat) (hi : (K.P b io).inv (upd G t (gOut ids rp 0)) m) (hc : m.current = t) :
    (K.P b io).WP t (K.W.work (K.lo b io).st.ptr) (fun _ G' m' _ => m'.current = t ∧
      (K.P b io).inv (upd G' t (gOut ids rp 2)) m') G m d :=
  K.W.work_wp (K.P b io) t (K.workAt b io ids rp t) _ (K.loop_body b io ids rp hp t) G m d hi hc

/-- **The kid with its `threadlocal` instances**: it makes them (`FLock.Fits.wp_tlsEnter`), runs
`work` with them in its part, and frees them (`wp_tlsExit`). -/
theorem kid_wp (rp : Res) (hp : plain rp) (G : ThreadId → Gh) (m : Mem) (d : Nat)
    (hi : (K.P b io).inv (upd G 1 (gOut #[] rp 0)) m) (hc : m.current = 1) :
    (K.P b io).WP 1 (ConcM.withTls K.tls ((fun _ => ()) <$> K.W.work (K.lo b io).st.ptr))
      ((K.P b io).QKid 1) G m d := by
  have hF := fits (Lo := K.lo b io) (workOf := K.workOf)
  have htls := K.tls_ok
  revert htls
  generalize K.tls = tls
  intro htls
  cases tls with
  | nil =>
    exact WP.map (WP.mono (fun _ _ _ _ h => qkid (FAssn.Unshared.plain rp hp) h.2)
      (K.work_wp b io #[] rp (Res.plain_of hp) 1 G m d hi hc))
  | cons x tls =>
    refine WP.bind (hF.wp_tlsEnter (R := plain) rfl htls (g := gOut #[] rp 0) (nofun) hp hc hi
      fun ids m₁ r hr hc₁ hi₁ => WP.bind (WP.map (WP.mono (fun _ G₂ m₂ _ h => ?_)
        (K.work_wp b io ids r ?_ 1 G _ d ?_ hc₁))))
    · obtain ⟨hc₂, hi₂⟩ := h
      have hids : m₂.tlsOf 1 = ids := by
        obtain ⟨_, -, hU⟩ := id hi₂
        exact shape_tls hU.shape (k := 2) (by show (upd G₂ 1 _ 1).2 = _; rw [upd_self]; rfl)
      exact hF.wp_tlsExit (R := plain) rfl (g := gOut ids r 2) (nofun)
        (by rw [hids]; exact sep_comm (sep_mono_right (fun _ h => h.dying htls) hr)) hc₂ hi₂
        fun m₃ r₃ hr₃ _ hi₃ => qkid (rp := r₃) (FAssn.Unshared.plain r₃ hr₃) hi₃
    · obtain ⟨r₁, r₂, -, rfl, h, -⟩ := hr
      exact (Res.plain_of h).rsum_left r₂
    · exact inv_setTls (ids := #[]) (rp := r) hi₁ ids

/-- **The spawn targets**: a target the protocol admits is the kid's on the `Counter`, so
`dispatch` runs `work`, then the kid's end (`kid_wp`). -/
theorem dispatch_wp (tgt : Tgt) (g : Gh) (hg : (K.P b io).init tgt g) (u : ThreadId)
    (G : ThreadId → Gh) (m : Mem) (d : Nat) (hu : 0 < u) (hgu : G u = g)
    (hi : (K.P b io).inv G m) :
    (K.P b io).WP u (K.dispatch tgt) ((K.P b io).QKid u) G { m with current := u } d := by
  obtain ⟨hp, rp, hplain, rfl⟩ := hg
  have hu1 : u = 1 := by
    obtain ⟨rX, -, hU⟩ := id hi
    have := (shape_work hU.shape (t := u) (k := 0) (by show (G u).2 = _; rw [hgu])).1
    unfold ThreadId at *; omega
  subst hu1
  rw [K.dispatch_eq tgt _ hp]
  exact K.kid_wp b io rp hplain G _ d
    (by rw [show gOut #[] rp 0 = G 1 from hgu.symm, upd_same]
        exact fits.inv_cur 1 hi (by rw [hgu]; nofun)) rfl

/-! ## `main` -/

/-- **`main`**, from the start memory `m₀` of a translation with the globals `gs`, which hold the
mutex's environment: the `Counter` (the block after the globals, a stack block) and its stores in
the plain mode; the protocol's start at the spawn; `work`; the join of the kid, the load of the
counter (4) and the free. -/
theorem main_wp {σ₀ : Placement} {gs : List (Array Byte × Nat × BlockKind)}
    (hfit : Mem.GlobalsFit gs) (hE : (Mem.ofGlobals σ₀ gs).Knows (K.M.env io)) {m₀ : Mem}
    (hm₀ : m₀ = Mem.ofGlobalsTls σ₀ gs K.tls) (d : Nat) :
    (K.P gs.length io).WP 0 (K.Mn.main io) QM G0 { m₀ with current := 0 } d := by
  obtain ⟨rB, ids, hB, ho, hpl, hth, hat, hq, hb⟩ := FOwned.start_globalsTls hfit hE hm₀
  clear hm₀ hE
  have hts : 0 < m₀.threads.size := by rw [hth]; exact Nat.one_pos
  have hzM : (Enc.encode K.zM).size = 4 := by rw [K.zM_bytes]; decide +kernel
  have hio : (Enc.encode io).size = 16 := by rw [LawfulEnc.size_encode, K.ι_size]
  obtain ⟨hs, hW, hC, hI⟩ := bs0_facts hio (LawfulEnc.size_encode (0 : BitVec 32))
  rw [K.Mn.main_eq, Counted.mainOf]
  fsym [FTriple.allocStack',
    inv_start (Lo := K.lo gs.length io) (workOf := K.workOf) hB (hs := hs) (hW := hW) (hC := hC)
      (hIo := (congrArg (Enc.decode (α := ι)) hI).trans (LawfulEnc.decode_encode io)),
    inv_spawn (Lo := K.lo gs.length io) (workOf := K.workOf), K.work_wp gs.length io #[],
    inv_end (Lo := K.lo gs.length io) (workOf := K.workOf),
    wp_join (Lo := K.lo gs.length io) (workOf := K.workOf),
    WP.liftMem_pure (StructLo.proj (S := (K.lo gs.length io).st) _ _) rfl,
    Mem.Freeable.of_clocksLe, joinedAll_of_threads, StructLo.BlkOk, Layout.st,
    K.hsw, K.Mn.c_init, K.zM_bytes, K.Mn.fin_ret, tailOf, hb]

/-! ## The results, for every instance -/

section Results

variable (env : Env) (henv : env.spawn = .available) {σ₀ : Placement} {fuel : Nat}
  {o : Nat → Nat} {gs : List (Array Byte × Nat × BlockKind)} (hfit : Mem.GlobalsFit gs)
  (io : ι) (hE : (Mem.ofGlobals σ₀ gs).Knows (K.M.env io))

include henv hfit hE

/-- **`mutexCounter` gives 4 under every schedule** (every oracle `o`, every `fuel`), from globals
that hold the mutex's environment. -/
theorem run_spec {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env K.dispatch fuel o (K.Mn.main io) (Mem.ofGlobalsTls σ₀ gs K.tls)).run =
      some (.ok (v, m))) : v = .ok 4 := by
  obtain ⟨_, _, hv, -⟩ := (K.P gs.length io).run_sound env (Proto.of_available henv) K.dispatch G0
    (K.dispatch_wp _ io) (fun _ _ _ _ _ hq => hq.2) (Mem.ofGlobalsTls_size ..)
    (K.main_wp io hfit hE rfl) h
  exact hv

/-- **No run of `mutexCounter` gives an error**, from such globals: no data race on the counter, no
deadlock at the futex, no illegal call through the vtable, no panic, under every schedule. -/
theorem run_safe {e : Error} : e ≠ .stackOverflow →
    (Sched.run env K.dispatch fuel o (K.Mn.main io) (Mem.ofGlobalsTls σ₀ gs K.tls)).run ≠
      some (.error e) :=
  (K.P gs.length io).run_safe env (Proto.of_available henv) K.dispatch G0 rfl
    (K.dispatch_wp _ io) (fun _ _ _ _ hq => hq.2) (Mem.ofGlobalsTls_size ..)
    (K.main_wp io hfit hE rfl)

end Results

end IoMutexCounterCode

end MutexCounter
end Zig
