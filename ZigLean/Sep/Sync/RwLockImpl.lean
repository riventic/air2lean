import ZigLean.Sep.Sync.RwLock
import ZigLean.Sep.Sync.Sem
import ZigLean.Sep.Thread.Share
import ZigLean.Sep.Sync.LockPair

/-!
# The reader/writer lock contract, over full-state resources

What a client of `std.Io.RwLock` may assume, for every implementation proved against it (CLAUDE.md
"Build generic, prove individual items against it", `docs/interfaces.md`): `RwLockImpl Tgt` is the
code of the four uncancelable entry points `lockUncancelable`, `unlock`, `lockSharedUncancelable`
and `unlockShared` in a program's generated code, with the four rules a client uses. It is built
like `MutexImpl` (`ZigLean/Sep/Sync/Mutex.lean`) and `SemImpl` (`ZigLean/Sep/Sync/Sem.lean`): the
component `FRw` and the protocol `FRw.Fits` are stated once for the `Io.RwLock` family; a client
relies only on the rules; an implementation (a Zig version and target) proves them by walking its
code with the rules of its outer mutex (`MutexImpl`), its semaphore (`SemImpl`) and the atomic
rules, with the state word's value equations of `RwState.Family` (`ZigLean/Sep/Sync/RwLock.lean`).

## The component (`FRw γ X Y M L C S`)

- **Layout.** The state word (`u64`, `RwState`'s ABI64 encoding: readers at bits 32..62, pending
  writers at bits 1..31, writing at bit 0) is at `p`; the semaphore `S` at `p + 8` (its mutex `L`
  and condition `C` inside it); the outer mutex `M` at `p + 32`. `M` and `L` are one two-lock pair
  over the protocol's ghost value (`FLock.Pair`, `ZigLean/Sep/Sync/LockPair.lean`): they see the
  same part of a thread. `M` protects nothing (`M.R = emp`): it only serialises writers and slow
  readers.
- **Places** (`RwPh`). A client sees `out`, `rd q H` (a reader holding the share `q` of the heap
  `H`) and `wr` (the writer, holding the protected resource exclusively and the outer mutex). The
  implementation's places are `wi` (a writer's intent counted, `+2`, until its `-1`), `ww`
  (writing set, readers draining; the writer holds `M` and may sleep at the semaphore) and `rp`
  (the last reader, posting the whole resource to the waiting writer).
- **The protected resource** `R : (ThreadId → X) → FAssn` reads the client parts `x` only. Its
  heaps carry no knowledge and no ghost state (`R_plain`, the premise of `EUpd.share_whole`) and
  have one domain (`R_fixed`, the premise of `EUpd.shared_join`). A reader's share is a part
  `share H q` that joins the caller's part (`M.part`, which is `L.part`); the writer's `r` joins it
  too. The client reads the share's bytes with the share load rule (`sload`, `load_sbytesAt`).
- **The semaphore's count and pool.** The count is `1` exactly when the resource is posted
  (`RwPosted`: a writer at `ww`, no reader at `rd` and none at `rp`), and then the pool is the whole
  resource (`R`); else the count is `0` and the pool empty (`cnt_posted`, `cnt_idle`,
  `pool_posted`, `pool_idle`). So the last reader hands the resource to the sleeping writer through
  the semaphore (`SemImpl.post_wp`, `SemImpl.wait_wp`), which orders its reads before the writer.
  Only a writer at `ww` waits at the semaphore (`wx_iff`).

## The invariant (`FRw.Inv G rX m`, in the outer mutex's rest `rX`)

- The word is `Ok` and its newest message is `RwState.encode nrd nwi writing` of the threads'
  places (`nrd`: at `rd`; `nwi`: at `wi`; `writing`: a thread at `ww` or `wr`), both counts below
  `RwState.countBound`. Every message encodes counts below it (`msgs`: a reader's fast path adds
  to a value it read, which may be older than the newest).
- At most one thread is at `ww` or `wr`, and it holds the outer mutex. A writer at `wr` has no
  reader; a last reader at `rp r` has a writer at `ww` and no other reader, and the resource `r` it
  carries has `R` at the current client parts (`rpR`; decision 2026-11-08 on #732, R-C: it posts
  `r` after other threads' steps, and the posted pool is `R` at the post's client parts).
- `rX` is the word's cells, the free resource `rF` (which owns no byte of the word, not even by a
  share, so a read of the word touches none of its bytes: `Inv.load`) and the rest of the rest.
  While a writer holds the resource, the last reader carries it or it is posted (`Busy`), `rF` is
  `rnil`. Else with no reader `rF` has `R`; with readers `rF` is the share `1 - Σ q` of the one
  heap `H` with `R` that every reader's share is of (`Σ q < 1`, so a new reader can take a part
  of it: `Inv.addR`).
- **Ownership** (`Owns`): each access to `rF`'s bytes happened before every thread that has not
  ended or before the release clock of the word's newest message (the word's RMW chain), or is a
  read of a shared byte below the clock of a reader still at `rd` (its own reads, which its
  `unlockShared`'s release RMW orders before the word). With no reader left, every access is
  ordered: the writer's acquire RMW takes `rF` exclusively (`docs/sep-full-state.md` §Read shares).

## The protocol (`FRw.Fits P UM US okM okS`)

The protocol keeps the outer mutex with the rwlock as its primitive (`M.Fits W.prim P UM _`: the
rwlock's and the semaphore's places next to `M`, the rwlock's own steps `Step` keep `UM`) and the
semaphore next to its mutex (`S.Fits P US _`), each at the client's `okM`/`okS` where its code
runs (below, "Where each lock's code runs"). Both views are views of one invariant `P.inv`
(`FLock.Fits.inv`, `FSem.Fits`'s): building both for one protocol is the two-lock product of `M`
and `L` (ledger `two-lock-product`, item (5)), which this contract takes as its interface and does
not construct. The client also shows that a writer asleep at the semaphore is not in a deadlock
(`wlive`, the semaphore's `hlive`; the outer mutex's `holdLive` covers it at `M`'s `holdsAway`),
and that `UM` is stable over the writer's nap (at `ww`) and unnap (at `wr`, after its take) at `M`
around its semaphore wait (`mnap`, `munnap`: a holder in the futex queue is at `holdsAway`;
decision on #667, a nesting protocol proves the nap's stability for its own `U`), that the
semaphore's view `US` is stable over the writer's take (`ww → wr`, `utake`) and the last reader's
give (`rp → out`, `upost`), and that only the writer at `ww` is in the semaphore's wait (`wtw`;
decision 2026-11-08 on #729).

**Where each lock's code runs** (maintainer decisions 2026-11-09 on #737). A futex wait in one
lock's code queues the thread, and the other lock's queue admits a waiter at another futex only
`away` from it or holding it at `holdsAway` (`LockWord.Queue`). So the two views are stated at
those places (option (i)): the outer mutex's `ok` is the client's `okM` with `L.ph = away`, the
semaphore's is `okS` with `M.ph = away` or `holdsAway` (`okM`, `okS` read neither lock's place:
`okM_l`, `okS_m`, so without it a thread at the other lock's `out` would run the code:
after `lock`'s `+2` at `L.out`, the outer mutex's failed first try and its futex wait leave the
semaphore's mutex's queue invariant false; rejected (ii): the callers' `okM`/`okS` at the
relabeled ghost value). The callers stay at `Out`; the
implementation relabels the thread `out → away` at the semaphore's mutex around each call of the
outer mutex and at the outer mutex around the last reader's post, and back (option (b)), and the
client shows its views stable over these relabels (`laway`, `lunaway`, `maway`, `munaway`, the
`hU` of `FLock.Fits.goAway`/`unaway`; rejected (a): callers at `away`). The writer's wait at the
semaphore runs at the outer mutex's `holdsAway` (`mnap`).

**The outer mutex's code at the calm places** (maintainer decision 2026-11-09, seventh RwLock
obstruction, part (a), option A; #744). The implementation runs the outer mutex's code only at the
primitive's calm places (`prim.calm`: `out`, `wi` or `rd`, out of the semaphore's code): `lock`
at `wi`, the slow reader's lock at `out`, the writer's unlock at `out` after its `and ~1`, the slow
reader's unlock at `rd`. So the outer mutex's `ok` is `okM` at `L.away` and a calm place, and the
instance shows the calm place at each call (`Fits.okM_away`, `Fits.okM_awaySet`). Without it the view is
vacuous for writers: `okM` is blind to the rwlock's place (`okM_set`), so the writer at `wr`
holding the outer mutex (the post of `lock_wp`), relabelled `away` from the semaphore's mutex
(`laway`), is `ok`, and `FLock.Fits.stable` asks `UM` after any release step of the outer mutex
from there; `UM` keeps the rwlock's invariant (`prim.Sub`), whose `Inv.wm` (a writer holds the
outer mutex) is false after it. So no `UM` meets the view, and `P.inv` holds at no post of
`lock_wp` (kernel control `tests/roadmap/sync-contracts/RwLockFitsCX.lean`, `writer_release`).
Rejected: (B) dropping or weakening `Inv.wm` (the writer's exclusivity needs it); (C) `laway`
only at the calm places (a rwlock `Step` `wi → wr` at `L.away` still reaches the writer at `wr`
with `ok`).

**The rwlock's own steps as the code takes them** (coordinator decision 2026-11-09 on #738).
`M.Fits.kstep` keeps `P.inv`, and so the semaphore's view, over every `Step`. So `Step` states
what each op at the word keeps: `t` is out of the semaphore's code, the resource is posted after
the step exactly when before it, and the free resources are the invariants' own (`Split`, unique by
`Split.unique`). Without them `Step` admits moves no op makes, and no protocol meets `Fits`:
(A) the writer at `ww` in the semaphore's wait relabelled `wi` breaks `wtw`; (B) the writer's `-1`
with no reader labelled `ww` makes the state `RwPosted` (count 1) while the count cell holds 0, so
the semaphore's mutex's `R` fails; (C) a split whose `rF` is the semaphore's resource moves the count
cell into `t`'s part. Rejected: (2') a list of the code's moves of `W.ph` (less abstract: it
enumerates the code); (3') a frame form of the split (every instance would prove its uniqueness).

## Facts for every implementation

Stated once here; an instance walks its code with them:

- **The protocol.** `Fits.inRest` (the state word in the outer mutex's rest, for the generic word
  rules at `M`), `Fits.napW` / `Fits.unnapW` (the writer's nap and unnap), `Fits.wstep` (a step of
  the rwlock's own code keeps the protocol: `FLock.Fits.kstep` at `Step`), `Fits.atWord` (an
  atomic op at the word moves `t` to a new place), `Fits.lAway` / `Fits.lUnaway` /
  `Fits.mAway` / `Fits.mUnaway` (the relabels around the other lock's code; `Fits.lBack`, the
  relabel back after an outer-mutex call, exact by `FLock.Pair.set_around`), `Fits.okM_away` /
  `Fits.okS_away` (each view's `ok` after the relabel; the outer mutex's at a calm place,
  `calm_set`, `Fits.okM_awaySet`), `Fits.okM_m` / `Fits.okM_part` (`okM` through the outer
  mutex's `set` and `setPart`, out of the semaphore's code; `Fits.okM_map`) and `Fits.winv` / `Fits.sinv` (the rwlock's and the semaphore's
  invariants in a state of the protocol).
- **The counts over one thread's change**: `nrd_upd`, `nwi_upd` over `cnt_upd`; `writing_upd`,
  `fsum_upd`, `xs_set` over `upd_map`; for a move of `t` to `b`, `nrd_mv`, `nwi_mv`, `fsum_mv`
  (the counts move), `nrd_keep`, `nwi_keep`, `fsum_keep`, `writing_mv`, `xs_mv` (they stay),
  `ph_mv`, `ph_mv_iff`, `none_mv`, `eq_mv` (a place property at the other threads),
  `Inv.one_mv`, `Inv.wm_mv` (the writing bit's facts after a move to a non-writer place).
- **The invariant after each op at the word**, the `hI` of `Fits.atWord`: `Inv.load` (a load, a
  failed weak CAS); `Inv.addW` (`+2`, `out → wi`), `Inv.enterW` (`-1` with readers, `wi → ww`),
  `Inv.takeW` (`-1` with no reader, `wi → wr`, `t` takes the free resource) and `Inv.giveW`
  (`and ~1`, `wr → out`, `t` gives it back) for the writer; `Inv.addR` (`+2^32`, `out → rd q H`,
  a share split) and `Inv.subR` (`-2^32`, the share joined; `out`, or the last reader at `rp`)
  for the reader. Their shared part is `Inv.ofRmwMv` (the free resource may change). Each also
  gives `Moves`: the resource is posted after the op exactly when before it, and the rest before
  and after are the invariants' own splits (`Split`) with one rest of the rest, as `Step` takes
  them; `Split.unique` (over `rsum_cancel` and `Ghost.sharesOf_cancel`) says the split of a rest is
  unique. `Inv.frame`: the invariant next to a resource apart from its rest (either lock's side in
  the two-lock product, `FLock.Pair.U`); `Inv.lockStep` (with `Owns.lockStep`): the invariant
  over a step of another lock's code (`LockWord.Step`); `Inv.stepIn` (with `Owns.stepIn` and
  `FreeRes.bytes`): the invariant over a step on a thread's own part (`FStepIn`, reading only
  shares, a byte of the readers' heap only by a reader), both over `Inv.keep`;
  `Split.frame`/`unframe`,
  `Inv.split`/`unframe`/`owns_split` and `lR_eq` (the semaphore's mutex's resource over a step
  that keeps `RwPosted`)
  for the product's views (`ZigLean/Sep/Sync/RwLockProd.lean`).
- **Ownership through the word** (`Owns`): `Owns.step` (a release write at the word), `Owns.mono`
  (fewer bytes), `Owns.ofThread` (a resource `t` gives to the rest), `Owns.toThread` (the free
  resource `t` takes with an acquire RMW, no other reader left: `FLock.Inv.takeRest`'s premise)
  and `Owns.toReader` (a reader's share after its acquire).
- **The rules of the ops at the word** (for the walks of the entry points): `wp_addW` (`+2`),
  `wp_decW` (`-1`: `ww` with readers, else `wr` with the free resource in `t`'s part), `wp_giveW`
  (`and ~1`: the resource back to the rest) and `wp_loadW` (a load) for the writer; `wp_casR` (the
  fast weak CAS `+2^32`) and `wp_addR` (the slow `+2^32` under the outer mutex), both `out → rd q H`
  with the share `q` in `t`'s part (`Fits.enterR`), and `wp_subR` (`-2^32`: `out`, or the last
  reader at `rp` with the resource) for the reader. Each is the generic word rule at the outer
  mutex with `Fits.atWord` and the op's lemma; the code's literal operand is a default premise
  (`by decide`). Each takes `t` out of the semaphore's code (`S.place.ph g = (.out, .out)`, from
  the entry points' `Out` by `splace_out`, kept through the locks' relabels by `Fits.splace_m`,
  `Fits.splace_l`, `sp_ph`). The part facts a give needs come from the outer mutex's invariant
  (`FLock.Inv.partApart`); a reader takes a share into a part that may hold shares of the same
  bytes with `FLock.Inv.takeRestR` and `FLock.Inv.ownsShare` (the rest keeps a positive share).
- **The writer's wait at the semaphore** (`wp_waitW`, `lock`'s drain path): with a Plain part,
  which the semaphore's wait admits and keeps (`SemImpl.wait_plain_*`), the writer at `ww` naps
  the outer mutex, takes the posted resource and is back at `wr` holding it and the outer mutex.

## The rules (`RwLockImpl`)

For every protocol with the component that counts no turns (`P.cost = none`), a caller out of
every component's code with a part that pays the code's ticks and blocking: the three blocking
entry points (`lock`, `lockShared` and `unlockShared`, which take the outer mutex or post at the
semaphore, whose mutex `lock` admits a Plain caller, `MutexImpl.lock_wp`) admit a Plain part;
`unlock`, which takes no mutex, admits a part with a positive unmetered fragment:

- `lockShared_wp`: the caller gets a positive share `q` of a heap `H` with `R`, in its part, at
  `rd q H`. **Room** (`hroom`, ledger `rwlock-reader-admission-room`, maintainer decision
  2026-11-06): fewer than `2^31 - 1` other readers. Without it the `2^31`-th reader's add sets
  bit 63, the word decodes no readers, and a writer holds `R` exclusively while the readers hold
  shares of it (`tests/roadmap/sync-contracts/RwLockState.lean`, `drain_overflow`).
- `unlockShared_wp`: the reader at `rd q H` with the share in its part is back `out` without it.
- `lock_wp`: the caller gets `r` with `R` in its part, at `wr`, holding the outer mutex. **Room**:
  fewer than `2^31 - 1` other pending writers (`encode 0 (2^31-1) false + 2` carries into the
  readers). `r` has `R` at the client parts of some state with the caller's own part,
  `∃ G₀, R (xs (upd G₀ t g)) r` (maintainer decision 2026-11-08 on #732, option A): on the drain
  path the writer takes `r` at the semaphore, whose code steps again before `lock` returns, and
  `R (xs ·)` is not stable over the other threads' steps while a writer is at `wr` (they may change
  their client parts). It is the dual of `unlock_wp`'s premise `∀ G, R (xs (upd G t g)) r`.
- `unlock_wp`: the writer at `wr` whose part holds `r` with `R` at its current client part (a
  writer changes the protected value by changing `x` before `unlock`) is back `out` without it and
  without the outer mutex.

A client with a fixed set of threads discharges both `hroom` premises from its thread count.

## Scope (fail closed)

`tryLockShared` is in the extension `RwLockTryImpl`, for the implementations proved to have it
(`ZigLean/Sep/Std/ThreadRwLock.lean`). `tryLock` and the cancelable `lock` / `lockShared` have no
rule here, so a client that calls them cannot be walked and its proof fails closed
(`ZigLean/Sep/Sync/RwLock.lean`, module doc: their two open protocol obligations, and why the
`tryLock` of 0.14.1 to 0.16.0 can have none). The proof that a version's `Io.RwLock` code satisfies
`RwLockImpl` is the instance's (`ZigLean/Sep/Std/IoRwLock.lean`); a client builds `FRw.Fits` for its protocol from the two-lock
product (ledger `two-lock-product`, item (5)). No instance and no client is in this module.
-/

namespace Zig

open FAssn Conc Proto

/-- Where a thread is in the reader/writer lock's own code (module doc). -/
inductive RwPh where
  | out
  /-- A reader holding the share `q` of the heap `H`. -/
  | rd (q : Frac) (H : FHeap)
  /-- The last reader, carrying the whole resource `r` to the waiting writer (the place records
  it, as `rd` records its heap, so that the invariant states `R` of it: `Inv.rpR`). -/
  | rp (r : Res)
  /-- A writer whose intent is counted (`+2`), before its `-1`. -/
  | wi
  /-- The writer with writing set, readers draining. -/
  | ww
  /-- The writer, holding the resource. -/
  | wr

namespace RwPh

/-- At `rd`. -/
def isRd : RwPh → Bool
  | .rd _ _ => true
  | _ => false

/-- At `ww` or `wr`: the writing bit's holder. -/
def isW : RwPh → Bool
  | .ww | .wr => true
  | _ => false

/-- At `rp`. -/
def isRp : RwPh → Bool
  | .rp _ => true
  | _ => false

/-- At `wi`. -/
def isWi : RwPh → Bool
  | .wi => true
  | _ => false

/-- A reader's fraction (`Frac.zero` elsewhere). -/
def frac : RwPh → Frac
  | .rd q _ => q
  | _ => Frac.zero

end RwPh

/-- The resource is posted to the waiting writer (module doc): a writer at `ww`, no reader at
`rd` and none at `rp`. -/
def RwPosted {γ : Type} (ph : γ → RwPh) (G : ThreadId → γ) : Prop :=
  (∃ u, ph (G u) = .ww) ∧ (∀ u, (ph (G u)).isRd = false) ∧ ∀ u, (ph (G u)).isRp = false

/-- **A reader/writer lock** (module doc) with the outer mutex `M`, the semaphore `S` (its mutex
`L`, its condition `C`), the client parts `x` and the protected resource `R`. -/
structure FRw (γ X Y : Type) (M L : FLock γ) (C : FCond γ) (S : FSem γ Y L C)
    extends FPlace γ RwPh where
  p : Ptr
  /-- The state word. -/
  st : Word 64 8
  ptr_st : st.ptr = p
  ptr_s : S.p = p.add 8
  ptr_m : M.ptr = p.add 32
  /-- The outer mutex is a lock with a word. -/
  hasWord : M.HasWord := by infer_instance
  /-- The outer mutex and the semaphore's mutex are one pair over the ghost value. -/
  pair : M.Pair L
  /-- The outer mutex protects nothing. -/
  mR : ∀ G, M.R G = emp
  /-- The client's part of a ghost value, which the resource reads. -/
  x : γ → X
  R : (ThreadId → X) → FAssn
  R_plain : ∀ xs r, R xs r → r.know = Know.none ∧ r.gh = Ghost.unit
  R_fixed : ∀ xs, (R xs).FixedDom
  /-- The client's part is not a place or a part. -/
  x_set : ∀ g a, x (set g a) = x g
  x_m : ∀ g q h, x (M.set g q h) = x g
  x_part : ∀ g r, x (M.setPart g r) = x g
  x_l : ∀ g q h, x (L.set g q h) = x g
  x_c : ∀ g c, x (C.set g c) = x g
  x_s : ∀ g s, x (S.set g s) = x g
  /-- The rwlock's place is independent of the semaphore's mutex, condition and own place (its
  independence of the outer mutex is `M.Fits W.prim`'s). -/
  lph : ∀ g a, L.ph (set g a) = L.ph g
  lheld : ∀ g a, L.held (set g a) = L.held g
  ph_l : ∀ g q h, ph (L.set g q h) = ph g
  set_l : ∀ g a q h, set (L.set g q h) a = L.set (set g a) q h
  ph_sp : ∀ g q, ph (S.place.set g q) = ph g
  sp_ph : ∀ g a, S.place.ph (set g a) = S.place.ph g
  set_sp : ∀ g a q, S.place.set (set g a) q = set (S.place.set g q) a
  /-- The semaphore's count and pool (module doc). -/
  cnt_posted : ∀ G, RwPosted ph G → S.cnt G = 1
  cnt_idle : ∀ G, ¬ RwPosted ph G → S.cnt G = 0
  pool_posted : ∀ G, RwPosted ph G → S.Pool (S.xs G) = R fun u => x (G u)
  pool_idle : ∀ G, ¬ RwPosted ph G → S.Pool (S.xs G) = emp
  /-- Only the writer at `ww` waits at the semaphore. -/
  wx_iff : ∀ g, S.wx g ↔ ph g = .ww

namespace FRw

variable {γ X Y : Type} {M L : FLock γ} {C : FCond γ} {S : FSem γ Y L C} (W : FRw γ X Y M L C S)

/-- The client parts of the ghost values. -/
def xs (G : ThreadId → γ) : ThreadId → X := fun u => W.x (G u)

/-- The readers among the threads of `m`. -/
def nrd (G : ThreadId → γ) (m : Mem) : Nat :=
  tsum m.threads.size fun u => if (W.ph (G u)).isRd then 1 else 0

/-- The pending writers among the threads of `m`. -/
def nwi (G : ThreadId → γ) (m : Mem) : Nat :=
  tsum m.threads.size fun u => if (W.ph (G u)).isWi then 1 else 0

/-- A thread of `m` holds the writing bit. -/
def writing (G : ThreadId → γ) (m : Mem) : Bool :=
  (List.range m.threads.size).any fun u => (W.ph (G u)).isW

/-- The readers' fractions. -/
def fsum (G : ThreadId → γ) (m : Mem) : Rat :=
  ftot (fun u => (W.ph (G u)).frac) m.threads.size

/-- The resource is away from the rest: the writer holds it, the last reader carries it, or it is
posted. -/
def Busy (G : ThreadId → γ) : Prop :=
  (∃ u, W.ph (G u) = .wr) ∨ (∃ u, (W.ph (G u)).isRp = true) ∨ RwPosted W.ph G

/-- **The free resource** `rF` in the rest (module doc). -/
def FreeRes (G : ThreadId → γ) (m : Mem) (rF : Res) : Prop :=
  (W.Busy G → rF = rnil) ∧
  (¬ W.Busy G → W.nrd G m = 0 → W.R (W.xs G) rF) ∧
  (¬ W.Busy G → W.nrd G m ≠ 0 → ∃ H f, W.R (W.xs G) ⟨H, Know.none, Ghost.unit⟩ ∧
    0 < f.val ∧ f.val + W.fsum G m = 1 ∧ rF = shareRes H f ∧
    ∀ u q H', W.ph (G u) = .rd q H' → H' = H ∧ 0 < q.val)

/-- **The free resource is owned through the word** (module doc). -/
def Owns (G : ThreadId → γ) (m : Mem) (r : Res) : Prop :=
  ∀ e ∈ m.footprint, (e.Touches r.excl ∨ e.Touches r.shared ∨ m.blocks.size ≤ e.block) →
    LockWord.LiveLe (M.pl G) m e.clock ∨
    VClock.le e.clock ((W.st.hist m).back!).relClock = true ∨
    (e.kind.isWrite = false ∧ e.Touches r.shared ∧
      ∃ u, (W.ph (G u)).isRd = true ∧ VClock.le e.clock (m.clocks[u]!) = true)

/-- **The invariant's split of the rest beside the word's cells** (`Inv.rest` without the
ownership): the free resource `rF`, which owns no byte of the word, and the rest of the rest `rO`,
apart from it. -/
def Split (G : ThreadId → γ) (m : Mem) (rF rO : Res) : Prop :=
  (∀ l, W.st.In l → rF.owned l = none ∧ rO.heap l = none) ∧ FHeap.Disjoint rF.heap rO.heap ∧
    W.FreeRes G m rF

/-- **What an op at the word keeps of the rest beside its cells** (the facts of `Step` an op lemma
gives, `Fits.atWord`): the resource is posted after it exactly when before it, and the rest `rY`
before and `rY'` after are the invariants' splits (`Split`) with one rest of the rest. -/
def Moves (G : ThreadId → γ) (m : Mem) (rY : Res) (G' : ThreadId → γ) (m' : Mem) (rY' : Res) :
    Prop :=
  (RwPosted W.ph G' ↔ RwPosted W.ph G) ∧
    ∃ rF rF' rO, rY = rsum rF rO ∧ rY' = rsum rF' rO ∧ W.Split G m rF rO ∧ W.Split G' m' rF' rO

/-- **The reader/writer invariant** in the outer mutex's rest `rX` (module doc). -/
structure Inv (G : ThreadId → γ) (rX : Res) (m : Mem) : Prop where
  ok : W.st.Ok m fun u => M.ph (G u) ≠ .gone
  /-- A thread in the rwlock's code exists. -/
  ex : ∀ u, W.ph (G u) ≠ .out → u < m.threads.size
  room : W.nrd G m < RwState.countBound ∧ W.nwi G m < RwState.countBound
  /-- The word's newest message encodes the places. -/
  word : ∃ e, (W.st.hist m).back? = some e ∧
    e.Val (RwState.encode (W.nrd G m) (W.nwi G m) (W.writing G m))
  /-- Every message encodes counts below the bound (a reader's fast path adds to a value it read,
  which may be older than the newest). -/
  msgs : ∀ j < (W.st.hist m).size, ∃ r w a, r < RwState.countBound ∧ w < RwState.countBound ∧
    (W.st.hist m)[j]!.Val (RwState.encode r w a)
  /-- At most one thread holds the writing bit, and it holds the outer mutex. -/
  one : ∀ u v, (W.ph (G u)).isW → (W.ph (G v)).isW → u = v
  wm : ∀ u, (W.ph (G u)).isW → (M.ph (G u)).held = true
  /-- The writer at `wr` has no reader. -/
  wr : ∀ u, W.ph (G u) = .wr → W.nrd G m = 0
  /-- The last reader at `rp` is the only one in the readers' code, with a writer at `ww`. -/
  rp : ∀ u, (W.ph (G u)).isRp = true → W.nrd G m = 0 ∧ (∃ w, W.ph (G w) = .ww) ∧
    ∀ v, (W.ph (G v)).isRp = true → v = u
  /-- The resource the last reader carries has `R` at the current client parts (module doc;
  decision R-C on #732). -/
  rpR : ∀ u r, W.ph (G u) = .rp r → W.R (W.xs G) r
  /-- The rest: the word's cells, the free resource, the rest of the rest. -/
  rest : ∃ rF rO, rX = rsum (W.st.cellsR m) (rsum rF rO) ∧
    (∀ l, W.st.In l → rF.owned l = none ∧ rO.heap l = none) ∧
    FHeap.Disjoint rF.heap rO.heap ∧ W.FreeRes G m rF ∧ W.Owns G m rF

/-- The rwlock's and the semaphore's places of a thread. -/
def place : FPlace γ (RwPh × (CPh × SPh)) where
  ph g := (W.ph g, S.place.ph g)
  set g q := W.set (S.place.set g q.2) q.1
  ph_set g q := by
    show (W.ph (W.set (S.place.set g q.2) q.1), S.place.ph (W.set (S.place.set g q.2) q.1)) = q
    rw [W.ph_set, W.sp_ph, S.place.ph_set]
  set_set g q q' := by
    show W.set (S.place.set (W.set (S.place.set g q.2) q.1) q'.2) q'.1 =
      W.set (S.place.set g q'.2) q'.1
    rw [W.set_sp, W.set_set, S.place.set_set]
  set_self g := by
    show W.set (S.place.set g (S.place.ph g)) (W.ph g) = g
    rw [S.place.set_self, W.set_self]

/-- **The rwlock's own steps** by thread `t` (module doc): an atomic step at the state word, which
may move the free resource between the rest and `t`'s part and change `t`'s place in the rwlock's
code; `t`'s places in the mutexes' and the semaphore's code, the client parts and the other threads
stay, the rest of the rest stays, and both the outer mutex's invariant and the rwlock's hold before
and after it. The step changes only the word's bytes (`RestStep`) and is an `FStepIn` in every
frame without them (the word rules' `Word.atomicRmw_fstep`, …), the facts `FLock.Inv.wordStep`
and `FLock.Pair.Keeps.wordStep` take, so a lock kept in the rest stays kept
(`FLock.Pair.U_wordStep`; decision 2026-11-09, option (b), on #737).

**As the code takes it** (module doc, coordinator decision 2026-11-09 on #738, counterexamples
A/B/C there): `t` is out of the semaphore's code, the resource is posted after the step exactly
when before it, and the rest beside the word's cells is the two invariants' splits (`Split`,
unique: `Split.unique`) with one rest of the rest. `t` is out of the outer mutex's code or holds
it (the fast paths and the slow ones; never on its lock path, where a reader would sleep behind
the writer that waits for it), and it comes to `rd q H` only from `out` (maintainer decision
2026-11-24, ninth and tenth obstruction of ledger #two-lock-product). -/
def Step (t : ThreadId) (G : ThreadId → γ) (rX : Res) (m : Mem) (G' : ThreadId → γ) (rX' : Res)
    (m' : Mem) : Prop :=
  M.Inv G rX m ∧ W.Inv G rX m ∧ M.Inv G' rX' m' ∧ W.Inv G' rX' m' ∧ m.current = t ∧
  (RestStep W.st.In m m' ∧ ∀ hF : Heap, (∀ l, W.st.In l → hF l = none) → FStepIn hF m m') ∧
  (∀ u, u ≠ t → G' u = G u) ∧ (∀ u, W.x (G' u) = W.x (G u)) ∧
  M.ph (G' t) = M.ph (G t) ∧ M.held (G' t) = M.held (G t) ∧
  L.ph (G' t) = L.ph (G t) ∧ L.held (G' t) = L.held (G t) ∧
  S.place.ph (G' t) = S.place.ph (G t) ∧ S.place.ph (G t) = (.out, .out) ∧
  (M.ph (G t) = .out ∨ M.ph (G t) = .holds) ∧
  (∀ q H, W.ph (G' t) = .rd q H → W.ph (G t) = .rd q H ∨ W.ph (G t) = .out) ∧
  (RwPosted W.ph G' ↔ RwPosted W.ph G) ∧
  ∃ rF rF' rO, rX = rsum (W.st.cellsR m) (rsum rF rO) ∧
    rX' = rsum (W.st.cellsR m') (rsum rF' rO) ∧ W.Split G m rF rO ∧ W.Split G' m' rF' rO

/-- **The rwlock as a primitive next to its outer mutex** `M` (module doc): its places with the
semaphore's; a thread runs `M`'s code at `out` (a slow reader's lock, a writer's unlock tail), `wi`
(a writer's lock) or `rd` (a slow reader's unlock), out of the semaphore's code, and it enters
`M`'s code (calls `M.lock`) only at `out` and `wi` (`FPrim.enter`, decision (b)A on the seventh
obstruction: so a slow reader at `rd` just out of `M.unlock` never steps into `M`'s wait); no
role; the rest keeps the rwlock's invariant; a step is the rwlock's own (`Step`). -/
abbrev prim : FPrim γ where
  Ph := RwPh × (CPh × SPh)
  pl := W.place
  out := (.out, (.out, .out))
  calm q := (q.1 = .out ∨ q.1 = .wi ∨ q.1.isRd = true) ∧ q.2 = (.out, .out)
  enter q := q.1 = .out ∨ q.1 = .wi
  Role := Empty
  role i := nomatch i
  Sub G rX m := W.Inv G rX m
  Apart := W.st.ApartL M.toLockWord
  Step := W.Step

/-- A thread out of the rwlock's code and of its components' code, holding nothing. -/
def Out (g : γ) : Prop :=
  W.ph g = .out ∧ M.ph g = .out ∧ M.held g = rnil ∧ L.ph g = .out ∧ L.held g = rnil ∧
    C.ph g = .out ∧ S.ph g = .out

/-- **A protocol with the reader/writer lock** (module doc): the outer mutex with the rwlock as
its primitive, the semaphore next to its mutex (the two-lock product's interface), and the
writer's liveness at the semaphore. -/
structure Fits {Tgt : Type} (P : Proto Tgt γ) (UM US : (ThreadId → γ) → Res → Mem → Prop)
    (okM okS : γ → Prop) : Prop where
  /-- **Each lock's view at the place where the code runs it** (module doc, "Where each lock's
  code runs"; decision (i) on #737): the outer mutex's code `away` from the semaphore's mutex and
  at the rwlock's calm places (`prim.calm`; module doc, "The outer mutex's code at the calm
  places"), the semaphore's code `away` from the outer mutex or holding it at `holdsAway`
  (`LockWord.Queue`). -/
  m : M.Fits W.prim P UM (fun g => okM g ∧ L.ph g = .away ∧ W.prim.calm (W.place.ph g))
  s : S.Fits P US (fun g => okS g ∧ (M.ph g = .away ∨ M.ph g = .holdsAway))
  /-- The client's `okM` and `okS` do not read the rwlock's place (the outer mutex's view reads it
  only through the calm places, `m`): the writer moves `wr → out` before its outer unlock and
  `ww → wr` in the semaphore's wait, so `okM` and `okS` hold there as before. -/
  okM_set : ∀ g a, okM (W.set g a) ↔ okM g
  okS_set : ∀ g a, okS (W.set g a) ↔ okS g
  /-- Neither lock's code is `ok` of the other's view: a thread's place, held resource and part in
  one lock do not change whether it may run the other's code. -/
  okS_m : ∀ g q h, okS (M.set g q h) ↔ okS g
  okS_part : ∀ g r, okS (M.setPart g r) ↔ okS g
  okM_l : ∀ g q h, okM (L.set g q h) ↔ okM g
  /-- **The writer's nap and unnap around its semaphore wait** (`FLock.Fits.nap`/`unnap`'s `hU`
  at the outer mutex): the writer at `ww` holds the outer mutex while it may sleep in the
  semaphore's code, and a holder in the futex queue is at `holdsAway` (`LockWord.WInv.notQ`,
  `WInv.nap`). `UM`'s stability over this relabel is the nesting protocol's obligation (decision
  on #667): `FLock.Fits.stable` does not give it, since a nap is no step of the outer mutex's
  code and meets no release premise. The unnap's other premise (the writer is not in the futex
  queue) follows from the semaphore's mutex's view (`Fits.unnapW`). The nap is at `ww` and the
  unnap at `wr`, as the code runs: the writer's take inside the semaphore's wait moves it
  `ww → wr` (`utake`), so it is back from the wait at `wr`. (Decision 2026-11-08, correcting the
  form of #724, which stated the unnap at `ww`, where no path unnaps.) -/
  mnap : ∀ G rX m t g, W.ph g = .ww → L.ph g = .out → M.ph g = .holds →
    UM (upd G t g) rX m → M.Inv (upd G t g) rX m →
    UM (upd G t (M.set g .holdsAway (M.held g))) rX m
  munnap : ∀ G rX m t g, W.ph g = .wr → L.ph g = .out → M.ph g = .holdsAway →
    UM (upd G t g) rX m → M.Inv (upd G t g) rX m →
    UM (upd G t (M.set g .holds (M.held g))) rX m
  /-- **Away from one lock around the other's code** (`FLock.Fits.goAway`/`unaway`'s `hU`; the
  places of `m` and `s`): the implementation moves a thread `out → away` at the semaphore's mutex
  around each call of the outer mutex (its `lock` and `unlock`; it holds the outer mutex or not),
  and `out → away` at the outer mutex around the last reader's post at the semaphore. Each view's
  stability over the other lock's relabel is the nesting protocol's obligation, as `mnap`/`munnap`
  (module doc; decision (b) on #737). -/
  laway : ∀ G rX m t g, L.ph g = .out → (M.ph g = .out ∨ M.ph g = .holds) →
    US (upd G t g) rX m → L.WInv (L.pl (upd G t g)) m → US (upd G t (L.set g .away rnil)) rX m
  lunaway : ∀ G rX m t g, L.ph g = .away → (M.ph g = .out ∨ M.ph g = .holds) →
    US (upd G t g) rX m → L.WInv (L.pl (upd G t g)) m → US (upd G t (L.set g .out rnil)) rX m
  maway : ∀ G rX m t g, M.ph g = .out → L.ph g = .out →
    UM (upd G t g) rX m → M.WInv (M.pl (upd G t g)) m → UM (upd G t (M.set g .away rnil)) rX m
  munaway : ∀ G rX m t g, M.ph g = .away → L.ph g = .out →
    UM (upd G t g) rX m → M.WInv (M.pl (upd G t g)) m → UM (upd G t (M.set g .out rnil)) rX m
  /-- **The writer's take at the semaphore** (`SemImpl.wait_wp_resource`'s `hU` at the
  semaphore's view `US`, the pool `S.Pool` as `T`): at its store of the count the writer moves
  `ww → wr` and the posted resource joins its part (staying at `ww` keeps `RwPosted`, so the count
  could not drop: `cnt_posted`). `US`'s stability over this change is the nesting protocol's
  obligation (maintainer decision 2026-11-08 on #729, option A, consistent with `mnap` and the
  decisions on #667 and #724): `FLock.Fits.kstep` at `M` covers only the rwlock's own steps, and
  `FLock.Inv` does not determine its rest, so the outer mutex's view cannot supply it. -/
  utake : ∀ G rX m t g h₁ h₂ r sh sc, W.ph g = .ww → S.cnt (upd G t g) ≠ 0 →
    S.Pool (S.xs (upd G t g)) r → FHeap.Disjoint (L.part g).heap r.heap →
    US (upd G t (S.set (L.set g .holds h₁) (.pst sh sc))) rX m →
    L.Inv (upd G t (S.set (L.set (L.setPart (W.set g .wr) (rsum (L.part g) r)) .holds h₂)
      (.pst sh sc))) rX m →
    S.Inv (upd G t (S.set (L.set (L.setPart (W.set g .wr) (rsum (L.part g) r)) .holds h₂)
      (.pst sh sc))) m →
    C.Inv L (upd G t (S.set (L.set (L.setPart (W.set g .wr) (rsum (L.part g) r)) .holds h₂)
      (.pst sh sc))) m →
    US (upd G t (S.set (L.set (L.setPart (W.set g .wr) (rsum (L.part g) r)) .holds h₂)
      (.pst sh sc))) rX m
  /-- **The last reader's give at the semaphore** (`SemImpl.post_wp_resource`'s `hU` at `US`): at
  its store of the count the last reader moves `rp → out` and its part keeps `r₀` (the whole
  resource goes to the pool; at `rp` the state is not `RwPosted`, so the count could not rise:
  `cnt_idle`). The nesting protocol's obligation (decision 2026-11-08 on #729, as `utake`). -/
  upost : ∀ G rX m t g r₀ rc h₁ h₂ sh sc, W.ph g = .rp rc →
    US (upd G t (S.set (L.set g .holds h₁) (.pst sh sc))) rX m →
    L.Inv (upd G t (S.set (L.set (W.set (L.setPart g r₀) .out) .holds h₂) (.pst sh sc))) rX m →
    S.Inv (upd G t (S.set (L.set (W.set (L.setPart g r₀) .out) .holds h₂) (.pst sh sc))) m →
    C.Inv L (upd G t (S.set (L.set (W.set (L.setPart g r₀) .out) .holds h₂) (.pst sh sc))) m →
    US (upd G t (S.set (L.set (W.set (L.setPart g r₀) .out) .holds h₂) (.pst sh sc))) rX m
  /-- **Only the writer at `ww` is in the semaphore's wait** (for the take's condition room,
  `SemImpl.wait_wp`'s `hroom`: a waiter registered at the condition is at `wt`, `FSem.Inv.wt`, so
  at `ww`, and `Inv.one` leaves at most one). `wx_iff` gives `ww` only at the entry (`FSem.Go`);
  that it lasts is the nesting protocol's obligation (decision 2026-11-08 on #729). -/
  wtw : ∀ G m u, P.inv G m → S.ph (G u) = .wt → W.ph (G u) = .ww
  /-- **The writer asleep at the semaphore is not in a deadlock** (`SemImpl.wait_wp`'s `hlive` for
  the writer at `ww`). -/
  wlive : ∀ t G₁ m₁, W.ph (G₁ t) = .ww → (∃ i jr e, C.ph (G₁ t) = .reg i jr false e) →
    L.ph (G₁ t) = .away → P.inv G₁ m₁ → FCond.sOf (C.lastS m₁) = 0 →
    (∀ v, (C.ph (G₁ v)).sig = false) → S.cnt G₁ = 0 → P.Live t G₁ m₁

/-! ## Facts of the invariant -/

variable {W}

/-- With every thread out of the rwlock's code there is no reader. -/
theorem nrd_out {G : ThreadId → γ} {m : Mem} (h : ∀ u, W.ph (G u) = .out) : W.nrd G m = 0 :=
  tsum_eq_zero fun u _ => by simp [h u, RwPh.isRd]

/-- With no thread at `rd` there is no reader. -/
theorem nrd_noRd {G : ThreadId → γ} {m : Mem} (h : ∀ u, (W.ph (G u)).isRd = false) :
    W.nrd G m = 0 :=
  tsum_eq_zero fun u _ => by simp [h u]

/-- With every thread out of the rwlock's code there is no pending writer. -/
theorem nwi_out {G : ThreadId → γ} {m : Mem} (h : ∀ u, W.ph (G u) = .out) : W.nwi G m = 0 :=
  tsum_eq_zero fun u _ => by simp [h u, RwPh.isWi]

/-- With every thread out of the rwlock's code no thread is writing. -/
theorem writing_out {G : ThreadId → γ} {m : Mem} (h : ∀ u, W.ph (G u) = .out) :
    W.writing G m = false := by
  simp [writing, h, RwPh.isW]

/-- With every thread out of the rwlock's code the resource is not away from the rest. -/
theorem not_busy_out {G : ThreadId → γ} (h : ∀ u, W.ph (G u) = .out) : ¬ W.Busy G := by
  rintro (⟨u, hu⟩ | ⟨u, hu⟩ | ⟨⟨u, hu⟩, -, -⟩) <;> rw [h u] at hu <;> cases hu

/-- The newest write, as the last index. -/
theorem last_of_back {a : Array Word.Entry} {e : Word.Entry} (h : a.back? = some e) :
    a[a.size - 1]! = e := by
  simp only [Array.back?] at h
  simp [getElem!_def, h]

/-- **A fresh lock** (non-vacuity of the invariant): every thread out of its code, the word's one
message `RwState.encode 0 0 false` (the value `0`), and the free resource with `R`, owned through
the word, in the rest. -/
theorem Inv.start {G : ThreadId → γ} {m : Mem} {rF rO : Res}
    (hok : W.st.Ok m fun u => M.ph (G u) ≠ .gone) (hout : ∀ u, W.ph (G u) = .out)
    (hW : (W.st.hist m).size = 1) (hW0 : (W.st.hist m)[0]!.Val (RwState.encode 0 0 false))
    (hR : W.R (W.xs G) rF) (hoff : ∀ l, W.st.In l → rF.heap l = none ∧ rO.heap l = none)
    (hd : FHeap.Disjoint rF.heap rO.heap) (hown : W.Owns G m rF) :
    W.Inv G (rsum (W.st.cellsR m) (rsum rF rO)) m where
  ok := hok
  ex u hu := absurd (hout u) hu
  room := by rw [nrd_out hout, nwi_out hout]; exact ⟨Nat.two_pow_pos _, Nat.two_pow_pos _⟩
  word := by
    rw [nrd_out hout, nwi_out hout, writing_out hout]
    cases e : (W.st.hist m).back? with
    | none => simp [Array.back?, hW] at e
    | some x => exact ⟨x, rfl, by rw [← last_of_back e, hW]; exact hW0⟩
  msgs j hj := by
    obtain rfl : j = 0 := by omega
    exact ⟨0, 0, false, Nat.two_pow_pos _, Nat.two_pow_pos _, hW0⟩
  one u _ hu := by rw [hout u] at hu; cases hu
  wm u hu := by rw [hout u] at hu; cases hu
  wr u hu := by rw [hout u] at hu; cases hu
  rp u hu := by rw [hout u] at hu; cases hu
  rpR u _ hu := by rw [hout u] at hu; cases hu
  rest := ⟨rF, rO, rfl,
    fun l hl => ⟨Res.owned_plain (W.R_plain _ _ hR).2 (hoff l hl).1, (hoff l hl).2⟩, hd,
    ⟨fun hb => absurd hb (not_busy_out hout), fun _ _ => hR,
      fun _ hn => absurd (nrd_out hout) hn⟩, hown⟩

/-- **The free resource reads the places and the client parts only** (`Inv.congr`). -/
theorem FreeRes.congr {G G' : ThreadId → γ} {m : Mem} {rF : Res} (hf : W.FreeRes G m rF)
    (hph : ∀ u, W.ph (G' u) = W.ph (G u)) (hx : ∀ u, W.x (G' u) = W.x (G u)) :
    W.FreeRes G' m rF := by
  have hnrd : W.nrd G' m = W.nrd G m := by simp only [nrd, hph]
  have hfs : W.fsum G' m = W.fsum G m := by simp only [fsum, hph]
  have hxs : W.xs G' = W.xs G := funext hx
  have hbusy : W.Busy G' ↔ W.Busy G := by simp only [Busy, RwPosted, hph]
  obtain ⟨hf1, hf2, hf3⟩ := hf
  exact ⟨fun hb => hf1 (hbusy.mp hb), fun hb h0 => by
      rw [hxs]; exact hf2 (fun h => hb (hbusy.mpr h)) (by rwa [← hnrd]),
    fun hb h0 => by
      obtain ⟨H, f, hR, hf, hs, hr, hq⟩ := hf3 (fun h => hb (hbusy.mpr h)) (by rwa [← hnrd])
      exact ⟨H, f, by rw [hxs]; exact hR, hf, by rw [hfs]; exact hs, hr,
        fun u q H' hu => hq u q H' (by rwa [← hph u])⟩⟩

theorem Split.congr {G G' : ThreadId → γ} {m : Mem} {rF rO : Res} (hs : W.Split G m rF rO)
    (hph : ∀ u, W.ph (G' u) = W.ph (G u)) (hx : ∀ u, W.x (G' u) = W.x (G u)) :
    W.Split G' m rF rO :=
  ⟨hs.1, hs.2.1, hs.2.2.congr hph hx⟩

theorem Moves.congr {G G₁ G₂ : ThreadId → γ} {m m' : Mem} {rY rY' : Res}
    (h : W.Moves G m rY G₁ m' rY') (hph : ∀ u, W.ph (G₂ u) = W.ph (G₁ u))
    (hx : ∀ u, W.x (G₂ u) = W.x (G₁ u)) : W.Moves G m rY G₂ m' rY' := by
  obtain ⟨hp, rF, rF', rO, h1, h2, hs, hs'⟩ := h
  refine ⟨Iff.trans ?_ hp, rF, rF', rO, h1, h2, hs, hs'.congr hph hx⟩
  simp only [RwPosted, hph]

/-- **Not posted** (`RwPosted`): a thread at `rd` or at `rp`, a reader counted, or no writer at
`ww`. -/
theorem not_posted_rd {G : ThreadId → γ} {u : ThreadId} (h : (W.ph (G u)).isRd = true) :
    ¬ RwPosted W.ph G := fun ⟨_, hr, _⟩ => by rw [hr u] at h; cases h

theorem not_posted_rp {G : ThreadId → γ} {u : ThreadId} (h : (W.ph (G u)).isRp = true) :
    ¬ RwPosted W.ph G := fun ⟨_, _, hp⟩ => by rw [hp u] at h; cases h

theorem not_posted_nrd {G : ThreadId → γ} {m : Mem} (h : W.nrd G m ≠ 0) : ¬ RwPosted W.ph G :=
  fun ⟨_, hall, _⟩ => h (nrd_noRd hall)

theorem not_posted_noW {G : ThreadId → γ} (h : ∀ u, (W.ph (G u)).isW = false) :
    ¬ RwPosted W.ph G := fun ⟨⟨u, hu⟩, _⟩ => by have := h u; rw [hu] at this; cases this

/-- **The invariant reads the places and the client parts only**: a change of the ghost values
that keeps every thread's rwlock place, outer-mutex place and client part keeps it (a move of a
resource between a thread's part and the rest changes the part: `Fits.atWord`). -/
theorem Inv.congr {G G' : ThreadId → γ} {rX : Res} {m : Mem} (hI : W.Inv G rX m)
    (hph : ∀ u, W.ph (G' u) = W.ph (G u)) (hm : ∀ u, M.ph (G' u) = M.ph (G u))
    (hx : ∀ u, W.x (G' u) = W.x (G u)) : W.Inv G' rX m := by
  have hpl : M.pl G' = M.pl G := funext hm
  have hnrd : W.nrd G' m = W.nrd G m := by simp only [nrd, hph]
  have hnwi : W.nwi G' m = W.nwi G m := by simp only [nwi, hph]
  have hwr : W.writing G' m = W.writing G m := by simp only [writing, hph]
  have hxs : W.xs G' = W.xs G := funext hx
  obtain ⟨rF, rO, he, hoff, hd, hfr, how⟩ := hI.rest
  exact {
    ok := by simp only [hm]; exact hI.ok
    ex := fun u h => hI.ex u (by rwa [← hph u])
    room := by rw [hnrd, hnwi]; exact hI.room
    word := by rw [hnrd, hnwi, hwr]; exact hI.word
    msgs := hI.msgs
    one := fun u v hu hv => hI.one u v (by rwa [← hph u]) (by rwa [← hph v])
    wm := fun u hu => by rw [hm u]; exact hI.wm u (by rwa [← hph u])
    wr := fun u hu => by rw [hnrd]; exact hI.wr u (by rwa [← hph u])
    rp := fun u hu => by
      obtain ⟨h1, ⟨w, hw⟩, h3⟩ := hI.rp u (by rwa [← hph u])
      exact ⟨by rw [hnrd]; exact h1, ⟨w, by rw [hph w]; exact hw⟩,
        fun v hv => h3 v (by rwa [← hph v])⟩
    rpR := fun u r hu => by rw [hxs]; exact hI.rpR u r (by rwa [← hph u])
    rest := ⟨rF, rO, he, hoff, hd, hfr.congr hph hx, by simpa only [Owns, hpl, hph] using how⟩ }

/-- **The invariant next to a resource apart from its rest** (ledger #two-lock-product, item (5)):
a resource `r` apart from the rest `rX` joins the rest of the rest. In the two-lock product the
outer mutex's rest is the semaphore's mutex's side next to the common rest (`FLock.Pair.U`), and
the semaphore's mutex's rest is the outer mutex's side next to it, so the invariant at the common
rest gives it in both views. -/
theorem Inv.frame {G : ThreadId → γ} {rX r : Res} {m : Mem} (hI : W.Inv G rX m)
    (hd : FHeap.Disjoint r.heap rX.heap) : W.Inv G (rsum r rX) m := by
  obtain ⟨rF, rO, he, hoff, hdFO, hfr, how⟩ := hI.rest
  subst he
  have hd1 := FHeap.disjoint_union_right.mp hd
  have hd2 := FHeap.disjoint_union_right.mp hd1.2
  have hoffr : ∀ l, W.st.In l → r.heap l = none := fun l hl =>
    (hd1.1 l).resolve_right (cellsAt_some hl (hI.ok.cellIn hl))
  refine { hI with rest := ⟨rF, rsum r rO, ?_, fun l hl => ⟨(hoff l hl).1, ?_⟩,
    FHeap.disjoint_union_right.mpr ⟨hd2.1.symm, hdFO⟩, hfr, how⟩ }
  · rw [← rsum_assoc, rsum_comm hd1.1, rsum_assoc, ← rsum_assoc (a := r), rsum_comm hd2.1,
      rsum_assoc]
  · show (r.heap ∪ rO.heap) l = none
    rw [FHeap.union_apply, hoffr l hl, (hoff l hl).2]
    rfl

/-! ## Counts over one thread's change -/

/-- The client parts do not read the rwlock's place. -/
theorem xs_set (G : ThreadId → γ) (t : ThreadId) (g : γ) (a : RwPh) :
    W.xs (upd G t (W.set g a)) = W.xs (upd G t g) :=
  upd_map W.x G t (W.x_set g a)

/-- One thread's change moves a count of the places with `p` by its own (`tsum_upd`). -/
theorem cnt_upd (p : RwPh → Bool) (G : ThreadId → γ) {N t : Nat} (ht : t < N) (g g' : γ) :
    tsum N (fun u => if p (W.ph (upd G t g' u)) then 1 else 0) + (if p (W.ph g) then 1 else 0) =
      tsum N (fun u => if p (W.ph (upd G t g u)) then 1 else 0) +
        (if p (W.ph g') then 1 else 0) := by
  have h := tsum_upd (g := fun u => if p (W.ph (upd G t g u)) then 1 else 0)
    (g' := fun u => if p (W.ph (upd G t g' u)) then 1 else 0) ht fun u e => by
      show (if p (W.ph (upd G t g' u)) then 1 else 0) = (if p (W.ph (upd G t g u)) then 1 else 0)
      rw [upd_ne _ _ e, upd_ne _ _ e]
  simpa only [upd_self] using h

/-- One thread's change moves the readers' count by its own. -/
theorem nrd_upd (G : ThreadId → γ) {m : Mem} {t : ThreadId} (ht : t < m.threads.size)
    (g g' : γ) :
    W.nrd (upd G t g') m + (if (W.ph g).isRd then 1 else 0) =
      W.nrd (upd G t g) m + (if (W.ph g').isRd then 1 else 0) :=
  cnt_upd (W := W) RwPh.isRd G ht g g'

/-- One thread's change moves the pending writers' count by its own. -/
theorem nwi_upd (G : ThreadId → γ) {m : Mem} {t : ThreadId} (ht : t < m.threads.size)
    (g g' : γ) :
    W.nwi (upd G t g') m + (if (W.ph g).isWi then 1 else 0) =
      W.nwi (upd G t g) m + (if (W.ph g').isWi then 1 else 0) :=
  cnt_upd (W := W) RwPh.isWi G ht g g'

/-- A change that keeps whether the thread holds the writing bit keeps `writing`. -/
theorem writing_upd (G : ThreadId → γ) (m : Mem) (t : ThreadId) {g g' : γ}
    (h : (W.ph g').isW = (W.ph g).isW) : W.writing (upd G t g') m = W.writing (upd G t g) m :=
  congrArg (fun F => (List.range m.threads.size).any F) (upd_map (fun g => (W.ph g).isW) G t h)

/-- One thread's change moves the readers' fractions by its own. -/
theorem fsum_upd (G : ThreadId → γ) {m : Mem} {t : ThreadId} (ht : t < m.threads.size)
    (g g' : γ) :
    W.fsum (upd G t g') m + (W.ph g).frac.val = W.fsum (upd G t g) m + (W.ph g').frac.val := by
  have h := ftot_upd (f := fun u => (W.ph (upd G t g' u)).frac)
    (g := fun u => (W.ph (upd G t g u)).frac) (fun u e => by simp only [upd_ne _ _ e]) ht
  simp only [upd_self] at h
  exact h

/-- **`t` moves to `b`**: the readers' count by its old and new place (`nrd_upd`). -/
theorem nrd_mv (G : ThreadId → γ) {m : Mem} {t : ThreadId} (ht : t < m.threads.size) (b : RwPh) :
    W.nrd (upd G t (W.set (G t) b)) m + (if (W.ph (G t)).isRd then 1 else 0) =
      W.nrd G m + (if b.isRd then 1 else 0) := by
  have h := nrd_upd (W := W) G ht (G t) (W.set (G t) b)
  rwa [upd_same, W.ph_set] at h

/-- The pending writers' count after `t` moves to `b` (`nwi_upd`). -/
theorem nwi_mv (G : ThreadId → γ) {m : Mem} {t : ThreadId} (ht : t < m.threads.size) (b : RwPh) :
    W.nwi (upd G t (W.set (G t) b)) m + (if (W.ph (G t)).isWi then 1 else 0) =
      W.nwi G m + (if b.isWi then 1 else 0) := by
  have h := nwi_upd (W := W) G ht (G t) (W.set (G t) b)
  rwa [upd_same, W.ph_set] at h

/-- The readers' fractions after `t` moves to `b` (`fsum_upd`). -/
theorem fsum_mv (G : ThreadId → γ) {m : Mem} {t : ThreadId} (ht : t < m.threads.size)
    (b : RwPh) :
    W.fsum (upd G t (W.set (G t) b)) m + (W.ph (G t)).frac.val = W.fsum G m + b.frac.val := by
  have h := fsum_upd (W := W) G ht (G t) (W.set (G t) b)
  rwa [upd_same, W.ph_set] at h

/-- A move of `t` that keeps its fraction keeps the readers' fractions. -/
theorem fsum_keep (G : ThreadId → γ) (m : Mem) {t : ThreadId} {b : RwPh}
    (h : b.frac = (W.ph (G t)).frac) : W.fsum (upd G t (W.set (G t) b)) m = W.fsum G m := by
  rw [show W.fsum (upd G t (W.set (G t) b)) m = W.fsum (upd G t (G t)) m from
    congrArg (ftot · m.threads.size) (upd_map (fun g => (W.ph g).frac) G t
      (by simp only [W.ph_set]; exact h)), upd_same]

/-- A move of `t` that keeps whether it holds the writing bit keeps `writing`. -/
theorem writing_mv (G : ThreadId → γ) (m : Mem) {t : ThreadId} {b : RwPh}
    (h : b.isW = (W.ph (G t)).isW) : W.writing (upd G t (W.set (G t) b)) m = W.writing G m := by
  rw [writing_upd (W := W) G m t (g := G t) (g' := W.set (G t) b) (by rw [W.ph_set]; exact h),
    upd_same]

/-- A place property after `t` moves to `b`, which `b` lacks, is another thread's before. The
default proof of `¬ p b` (`rintro ⟨⟩`) can assign `b` when it is still a metavariable, so a caller
fixes `b` first: here every op lemma passes `b` to `Inv.ofRmwMv` explicitly. -/
theorem ph_mv {G : ThreadId → γ} {t u : ThreadId} {b : RwPh} (p : RwPh → Prop)
    (h : p (W.ph (upd G t (W.set (G t) b) u))) (hb : ¬ p b := by rintro ⟨⟩) :
    u ≠ t ∧ p (W.ph (G u)) := by
  by_cases e : u = t
  · subst e; rw [upd_self, W.ph_set] at h; exact absurd h hb
  · rw [upd_ne _ _ e] at h; exact ⟨e, h⟩

/-- After `t` moves to a place without the writing bit, at most one thread holds it (`Inv.one`). -/
theorem Inv.one_mv {G : ThreadId → γ} {rX : Res} {m : Mem} {t : ThreadId} {b : RwPh}
    (hI : W.Inv G rX m) (hb : b.isW = false) :
    ∀ u v, (W.ph (upd G t (W.set (G t) b) u)).isW → (W.ph (upd G t (W.set (G t) b) v)).isW →
      u = v := fun u v hu hv =>
  hI.one u v (ph_mv (·.isW = true) hu (by simp [hb])).2 (ph_mv (·.isW = true) hv (by simp [hb])).2

/-- After `t` moves to a place without the writing bit, its holder holds the outer mutex
(`Inv.wm`). -/
theorem Inv.wm_mv {G : ThreadId → γ} {rX : Res} {m : Mem} {t : ThreadId} {b : RwPh}
    (hI : W.Inv G rX m) (hb : b.isW = false) :
    ∀ u, (W.ph (upd G t (W.set (G t) b) u)).isW → (M.ph (upd G t (W.set (G t) b) u)).held = true :=
  fun u hu => by
    obtain ⟨e, hu⟩ := ph_mv (·.isW = true) hu (by simp [hb])
    rw [upd_ne _ _ e]; exact hI.wm u hu

/-- A thread in the rwlock's code exists, after `t` (which exists) moves. -/
theorem ex_mv {G : ThreadId → γ} {m : Mem} {t : ThreadId} {b : RwPh} (ht : t < m.threads.size)
    (hex : ∀ u, W.ph (G u) ≠ .out → u < m.threads.size) :
    ∀ u, W.ph (upd G t (W.set (G t) b) u) ≠ .out → u < m.threads.size := fun u hu => by
  by_cases e : u = t
  · subst e; exact ht
  · rw [upd_ne _ _ e] at hu; exact hex u hu

/-- A move of `t` keeps the client parts (`xs_set`). -/
theorem xs_mv (G : ThreadId → γ) (t : ThreadId) (b : RwPh) :
    W.xs (upd G t (W.set (G t) b)) = W.xs G := by
  rw [xs_set, upd_same]

/-- A move of `t` that keeps whether it is a reader keeps the readers' count. -/
theorem nrd_keep (G : ThreadId → γ) (m : Mem) {t : ThreadId} {b : RwPh}
    (h : b.isRd = (W.ph (G t)).isRd) : W.nrd (upd G t (W.set (G t) b)) m = W.nrd G m := by
  rw [show W.nrd (upd G t (W.set (G t) b)) m = W.nrd (upd G t (G t)) m from
    congrArg (tsum m.threads.size) (upd_map (fun g => if (W.ph g).isRd then 1 else 0) G t
      (by simp only [W.ph_set, h])), upd_same]

/-- A move of `t` that keeps whether it is a pending writer keeps the pending writers' count. -/
theorem nwi_keep (G : ThreadId → γ) (m : Mem) {t : ThreadId} {b : RwPh}
    (h : b.isWi = (W.ph (G t)).isWi) : W.nwi (upd G t (W.set (G t) b)) m = W.nwi G m := by
  rw [show W.nwi (upd G t (W.set (G t) b)) m = W.nwi (upd G t (G t)) m from
    congrArg (tsum m.threads.size) (upd_map (fun g => if (W.ph g).isWi then 1 else 0) G t
      (by simp only [W.ph_set, h])), upd_same]

/-- A thread of `m` holding the writing bit sets `writing`. -/
theorem writing_of {G : ThreadId → γ} {m : Mem} {u : ThreadId} (hu : u < m.threads.size)
    (h : (W.ph (G u)).isW = true) : W.writing G m = true :=
  List.any_eq_true.mpr ⟨u, List.mem_range.mpr hu, h⟩

/-- A place property no thread has, and `b` lacks, no thread has after `t` moves to `b` (pass
`b` as for `ph_mv`). -/
theorem none_mv {G : ThreadId → γ} {t : ThreadId} {b : RwPh} (p : RwPh → Prop)
    (h : ∀ u, ¬ p (W.ph (G u))) (hb : ¬ p b := by rintro ⟨⟩) :
    ∀ u, ¬ p (W.ph (upd G t (W.set (G t) b) u)) := fun u hu => h u (ph_mv p hu hb).2

/-- With no thread at a place property, only `t` has it after it moves. -/
theorem eq_mv {G : ThreadId → γ} {t : ThreadId} {b : RwPh} (p : RwPh → Prop)
    (h : ∀ u, ¬ p (W.ph (G u))) : ∀ u, p (W.ph (upd G t (W.set (G t) b) u)) → u = t :=
  fun u hu => Classical.byContradiction fun e => h u (by rwa [upd_ne _ _ e] at hu)

/-- A reader of `m` is counted. -/
theorem nrd_pos {G : ThreadId → γ} {m : Mem} {u : ThreadId} (hu : u < m.threads.size)
    (h : (W.ph (G u)).isRd = true) : W.nrd G m ≠ 0 := by
  have h1 : (fun v => if (W.ph (G v)).isRd then 1 else 0) u ≤ W.nrd G m :=
    le_tsum (fun v => if (W.ph (G v)).isRd then 1 else 0) hu
  simp [h] at h1
  omega

/-- With no reader counted, no thread is at `rd` (each thread in the code exists). -/
theorem noRd_of {G : ThreadId → γ} {m : Mem} (hex : ∀ u, W.ph (G u) ≠ .out → u < m.threads.size)
    (h0 : W.nrd G m = 0) : ∀ u, (W.ph (G u)).isRd = false := fun u => by
  cases e : (W.ph (G u)).isRd
  · rfl
  · exact absurd h0 (nrd_pos (hex u fun h => by rw [h] at e; cases e) e)

/-- With no thread at `rd`, the readers' fractions are zero. -/
theorem fsum_noRd {G : ThreadId → γ} {m : Mem} (h : ∀ u, (W.ph (G u)).isRd = false) :
    W.fsum G m = 0 :=
  ftot_zero (fun u => by
    have hu := h u
    cases e : W.ph (G u) <;> first | rfl | (rw [e] at hu; cases hu)) _

/-- A reader's fraction is below the readers' fractions. -/
theorem frac_le_fsum {G : ThreadId → γ} {m : Mem} {u : ThreadId} (hu : u < m.threads.size) :
    (W.ph (G u)).frac.val ≤ W.fsum G m :=
  le_ftot (fun v => (W.ph (G v)).frac) hu

/-- A reader with a positive share makes the readers' fractions positive. -/
theorem fsum_pos {G : ThreadId → γ} {m : Mem} {u : ThreadId} {q : Frac} {H : FHeap}
    (hu : u < m.threads.size) (h : W.ph (G u) = .rd q H) (hq : 0 < q.val) : 0 < W.fsum G m := by
  have := frac_le_fsum (W := W) (G := G) hu
  rw [h] at this
  simp only [RwPh.frac] at this
  grind

/-- The counts read the threads only. -/
theorem nrd_threads {G : ThreadId → γ} {m m' : Mem} (h : m'.threads = m.threads) :
    W.nrd G m' = W.nrd G m := by unfold nrd; rw [h]

theorem nwi_threads {G : ThreadId → γ} {m m' : Mem} (h : m'.threads = m.threads) :
    W.nwi G m' = W.nwi G m := by unfold nwi; rw [h]

theorem writing_threads {G : ThreadId → γ} {m m' : Mem} (h : m'.threads = m.threads) :
    W.writing G m' = W.writing G m := by unfold writing; rw [h]

theorem fsum_threads {G : ThreadId → γ} {m m' : Mem} (h : m'.threads = m.threads) :
    W.fsum G m' = W.fsum G m := by unfold fsum; rw [h]

/-- At most as many readers as threads (`RwLockImpl.lockShared_wp`'s room, for a program with a
fixed set of threads). -/
theorem nrd_le (G : ThreadId → γ) (m : Mem) : W.nrd G m ≤ m.threads.size :=
  tsum_ite_le _ fun u => (W.ph (G u)).isRd = true

/-- At most as many pending writers as threads (`RwLockImpl.lock_wp`'s room). -/
theorem nwi_le (G : ThreadId → γ) (m : Mem) : W.nwi G m ≤ m.threads.size :=
  tsum_ite_le _ fun u => (W.ph (G u)).isWi = true

/-- A move of `t` to a place that agrees on `p` with its old one keeps `p` at every thread. -/
theorem ph_mv_iff {G : ThreadId → γ} {t u : ThreadId} {b : RwPh} (p : RwPh → Prop)
    (hb : p b ↔ p (W.ph (G t))) : p (W.ph (upd G t (W.set (G t) b) u)) ↔ p (W.ph (G u)) := by
  by_cases e : u = t
  · subst e; rw [upd_self, W.ph_set]; exact hb
  · rw [upd_ne _ _ e]

/-- A move of `t` between `out` and `wi` keeps whether the resource is away and posted. -/
theorem busy_calm {G : ThreadId → γ} {t : ThreadId} {a : RwPh} (ha : a = .out ∨ a = .wi)
    (h₀ : W.ph (G t) = .out ∨ W.ph (G t) = .wi) :
    (W.Busy (upd G t (W.set (G t) a)) ↔ W.Busy G) ∧
      (RwPosted W.ph (upd G t (W.set (G t) a)) ↔ RwPosted W.ph G) := by
  -- `out` and `wi` agree on each place property `Busy` and `RwPosted` read
  have hc : ∀ p : RwPh → Prop, (p .out ↔ p .wi) → ∀ u,
      p (W.ph (upd G t (W.set (G t) a) u)) ↔ p (W.ph (G u)) := fun p hp _ =>
    ph_mv_iff p (by rcases ha with rfl | rfl <;> rcases h₀ with h | h <;> rw [h] <;> simp [hp])
  have hpost : RwPosted W.ph (upd G t (W.set (G t) a)) ↔ RwPosted W.ph G :=
    and_congr (exists_congr (hc (· = .ww) (by simp)))
      (and_congr (forall_congr' (hc (fun b => b.isRd = false) Iff.rfl))
        (forall_congr' (hc (fun b => b.isRp = false) Iff.rfl)))
  exact ⟨or_congr (exists_congr (hc (· = .wr) (by simp)))
    (or_congr (exists_congr (hc (fun b => b.isRp = true) Iff.rfl)) hpost), hpost⟩

/-! ## Ownership over a step at the state word -/

/-- **Ownership survives a release write at the state word** (`Owns`): an old access keeps its
clause (the threads' clocks and the newest release clock grow, `hcl`, `hrel`; a reader that leaves
`rd` is one the new release clock covers, `hrd`), and a new access is the writer's, before its new
clock (`hfp`: `Word.atomicRmw_fpNew`), which the new message's release clock covers (`hnew`:
`Word.rmwEnt` of a release RMW merges the writer's clock). -/
theorem Owns.step {G G' : ThreadId → γ} {m m' : Mem} {r : Res} {t : ThreadId}
    (ho : W.Owns G m r)
    (hfp : ∀ e ∈ m'.footprint, e ∈ m.footprint ∨ VClock.le e.clock (m'.clocks[t]!) = true)
    (hth : m'.threads = m.threads)
    (hcl : ∀ u : ThreadId, VClock.le (m.clocks[u]!) (m'.clocks[u]!) = true)
    (hbs : m.blocks.size ≤ m'.blocks.size)
    (hrel : VClock.le ((W.st.hist m).back!).relClock ((W.st.hist m').back!).relClock = true)
    (hnew : VClock.le (m'.clocks[t]!) ((W.st.hist m').back!).relClock = true)
    (hM : ∀ u, M.ph (G' u) ≠ .gone → M.ph (G u) ≠ .gone)
    (hrd : ∀ u, (W.ph (G u)).isRd = true → (W.ph (G' u)).isRd = true ∨
      VClock.le (m.clocks[u]!) ((W.st.hist m').back!).relClock = true) :
    W.Owns G' m' r := by
  intro e he hT
  rcases hfp e he with he₀ | hc
  · have hT₀ : e.Touches r.excl ∨ e.Touches r.shared ∨ m.blocks.size ≤ e.block :=
      hT.imp_right (Or.imp_right fun h => Nat.le_trans hbs h)
    rcases ho e he₀ hT₀ with h | h | ⟨hw, hs, u, hu, hcu⟩
    · exact .inl (LockWord.LiveLe.weaken hM (LockWord.LiveLe.mono hth (fun u _ => hcl u) h))
    · exact .inr (.inl (VClock.le_trans h hrel))
    · rcases hrd u hu with hu' | hu'
      · exact .inr (.inr ⟨hw, hs, u, hu', VClock.le_trans hcu (hcl u)⟩)
      · exact .inr (.inl (VClock.le_trans hcu hu'))
  · exact .inr (.inl (VClock.le_trans hc hnew))

/-- **Ownership of a resource with fewer bytes** (`Owns`): each byte `r'` owns, `r` owns; while a
reader is in its code, each shared byte of `r` is shared in `r'`. -/
theorem Owns.mono {G : ThreadId → γ} {m : Mem} {r r' : Res} (ho : W.Owns G m r)
    (hT : ∀ l, r'.owned l ≠ none → r.owned l ≠ none)
    (hS : (∃ u, (W.ph (G u)).isRd = true) → ∀ l, r.shared l ≠ none → r'.shared l ≠ none) :
    W.Owns G m r' := by
  intro e he hT'
  have hsplit : ∀ x, r'.owned (e.block, x) ≠ none → e.off ≤ x → x < e.off + e.len →
      e.Touches r.excl ∨ e.Touches r.shared ∨ m.blocks.size ≤ e.block := fun x h h1 h2 =>
    or_assoc.mp (.inl (FootprintEntry.Touches.excl_or_shared ⟨x, h1, h2, hT _ h⟩))
  have hT₀ : e.Touches r.excl ∨ e.Touches r.shared ∨ m.blocks.size ≤ e.block := by
    rcases hT' with ⟨x, h1, h2, h3⟩ | ⟨x, h1, h2, h3⟩ | h
    · exact hsplit x (Res.owned_of_excl h3) h1 h2
    · exact hsplit x (Res.owned_of_shared h3) h1 h2
    · exact .inr (.inr h)
  rcases ho e he hT₀ with h | h | ⟨hw, ⟨x, h1, h2, h3⟩, u, hu, hc⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨hw, ⟨x, h1, h2, hS ⟨u, hu⟩ _ h3⟩, u, hu, hc⟩)

/-- **A resource `t` owns, given to the rest by a release RMW of `t`** (`unlock`'s `and ~1`): its
accesses happened before `t`'s clock (`Mem.Owns`), which the RMW's release clock covers. A part
with `R` has no shared byte (`R_plain`). -/
theorem Owns.ofThread {G : ThreadId → γ} {m m' : Mem} {r : Res} {t : ThreadId}
    (ho : m.Owns t r.excl) (hsh : ∀ l, r.shared l = none)
    (hfp : ∀ e ∈ m'.footprint, e ∈ m.footprint ∨ VClock.le e.clock (m'.clocks[t]!) = true)
    (hcl : VClock.le (m.clocks[t]!) (m'.clocks[t]!) = true)
    (hbs : m.blocks.size ≤ m'.blocks.size)
    (hnew : VClock.le (m'.clocks[t]!) ((W.st.hist m').back!).relClock = true) :
    W.Owns G m' r := by
  intro e he hT
  refine .inr (.inl ?_)
  rcases hfp e he with he₀ | hc
  · have hT' : e.Touches r.excl ∨ m.blocks.size ≤ e.block := by
      rcases hT with h | ⟨x, -, -, h3⟩ | h
      · exact .inl h
      · exact absurd (hsh _) h3
      · exact .inr (Nat.le_trans hbs h)
    exact VClock.le_trans (VClock.le_trans (ho e he₀ hT') hcl) hnew
  · exact VClock.le_trans hc hnew

/-- **The free resource, taken by `t` with an acquire RMW while no other reader is left** (the
writer's `-1` with no reader, the last reader's `-2^32` before a writer): an access is before every
live thread, before the word's release clock (which the acquire brings to `t`), or `t`'s own, so
`t` owns it (`FLock.Inv.takeRest`'s premise). -/
theorem Owns.toThread {G : ThreadId → γ} {m m' : Mem} {r : Res} {t : ThreadId}
    (ho : W.Owns G m r) (hnr : ∀ u, (W.ph (G u)).isRd = true → u = t)
    (ht : t < m.threads.size) (hg : M.ph (G t) ≠ .gone)
    (hacq : VClock.le ((W.st.hist m).back!).relClock (m'.clocks[t]!) = true)
    (hfp : ∀ e ∈ m'.footprint, e ∈ m.footprint ∨ VClock.le e.clock (m'.clocks[t]!) = true)
    (hcl : VClock.le (m.clocks[t]!) (m'.clocks[t]!) = true)
    (hbs : m.blocks.size ≤ m'.blocks.size) :
    m'.Owns t r.owned := by
  intro e he hT
  rcases hfp e he with he₀ | hc
  · have hT' : e.Touches r.excl ∨ e.Touches r.shared ∨ m.blocks.size ≤ e.block :=
      or_assoc.mp (hT.imp FootprintEntry.Touches.excl_or_shared (Nat.le_trans hbs))
    rcases ho e he₀ hT' with h | h | ⟨-, -, u, hu, hc⟩
    · exact VClock.le_trans (h t ht hg) hcl
    · exact VClock.le_trans h hacq
    · rw [hnr u hu] at hc; exact VClock.le_trans hc hcl
  · exact hc

/-- **A reader's share of the free resource, read-owned by `t` after an acquire RMW** (the reader's
`+2^32`): every write to a byte of `r` is before every live thread or before the word's release
clock, which the acquire brings to `t` (reads of other readers need no order), so `t` may read
each byte of `r` that `r'` owns (`Mem.OwnsR`, for `Mem.OwnsRes` of `t`'s new part). -/
theorem Owns.toReader {G : ThreadId → γ} {m m' : Mem} {r r' : Res} {t : ThreadId}
    (ho : W.Owns G m r) (hT : ∀ l, r'.owned l ≠ none → r.owned l ≠ none)
    (ht : t < m.threads.size) (hg : M.ph (G t) ≠ .gone)
    (hacq : VClock.le ((W.st.hist m).back!).relClock (m'.clocks[t]!) = true)
    (hfp : ∀ e ∈ m'.footprint, e ∈ m.footprint ∨ VClock.le e.clock (m'.clocks[t]!) = true)
    (hcl : VClock.le (m.clocks[t]!) (m'.clocks[t]!) = true)
    (hbs : m.blocks.size ≤ m'.blocks.size) :
    m'.OwnsR t r'.owned := by
  intro e he hw hT'
  rcases hfp e he with he₀ | hc
  · have hT₀ : e.Touches r.excl ∨ e.Touches r.shared ∨ m.blocks.size ≤ e.block :=
      or_assoc.mp (hT'.imp (fun ⟨x, h1, h2, h3⟩ =>
        FootprintEntry.Touches.excl_or_shared ⟨x, h1, h2, hT _ h3⟩) (Nat.le_trans hbs))
    rcases ho e he₀ hT₀ with h | h | ⟨hr, -⟩
    · exact VClock.le_trans (h t ht hg) hcl
    · exact VClock.le_trans h hacq
    · rw [hw] at hr; cases hr
  · exact hc

/-! ## The invariant after the rwlock's own ops

Each op at the state word is one of the atomic word rules at the outer mutex (`wp_wordRmw`,
`wp_wordWeakCas`): its continuation has the rest as the word's cells and a rest `rY` without the
word's bytes, which the invariant splits (`Inv.restY`); the lemmas below give the rwlock's
invariant after the op, the `hI` of `Fits.atWord`. -/

/-- **The rest beside the word's cells** is the free resource and the rest of the rest. -/
theorem Inv.restY {G : ThreadId → γ} {rY : Res} {m : Mem}
    (hI : W.Inv G (rsum (W.st.cellsR m) rY) m) (hY : ∀ l, W.st.In l → rY.heap l = none) :
    ∃ rF rO, rY = rsum rF rO ∧ (∀ l, W.st.In l → rF.owned l = none ∧ rO.heap l = none) ∧
      FHeap.Disjoint rF.heap rO.heap ∧ W.FreeRes G m rF ∧ W.Owns G m rF := by
  obtain ⟨rF, rO, he, hoff, hd, hfr, how⟩ := hI.rest
  refine ⟨rF, rO, cellsAt_cancel he hY fun l hl => ?_, hoff, hd, hfr, how⟩
  show (rF.heap ∪ rO.heap) l = none
  rw [FHeap.union_apply, Res.heap_of_owned (hoff l hl).1, (hoff l hl).2]
  rfl

/-- The value of the word's newest write, from the invariant. -/
theorem Inv.old {G : ThreadId → γ} {rX : Res} {m : Mem} {old : BitVec 64} (hI : W.Inv G rX m)
    (hv : (W.st.hist m)[(W.st.hist m).size - 1]!.Val old) :
    old = RwState.encode (W.nrd G m) (W.nwi G m) (W.writing G m) := by
  obtain ⟨e, hb, hev⟩ := hI.word
  rw [last_of_back hb] at hv
  unfold Word.Entry.Val at hv hev
  rw [hv] at hev
  cases hev; rfl

/-- A state value that encodes counts below the bound (every message's, `Inv.msgs`). -/
def MsgOk (b : BitVec 64) : Prop :=
  ∃ r w a, r < RwState.countBound ∧ w < RwState.countBound ∧ b = RwState.encode r w a

/-- The value of any message of the word is `MsgOk` (a read's, `wp_loadW`). -/
theorem Inv.msgOk {G : ThreadId → γ} {rX : Res} {m : Mem} {j : Nat} {b : BitVec 64}
    (hI : W.Inv G rX m) (hj : j < (W.st.hist m).size) (hv : (W.st.hist m)[j]!.Val b) :
    MsgOk b := by
  obtain ⟨r, w, a, hr, hw, hev⟩ := hI.msgs j hj
  unfold Word.Entry.Val at hv hev
  rw [hv] at hev
  cases hev
  exact ⟨r, w, a, hr, hw, rfl⟩

/-- The free resource reads the threads only. -/
theorem FreeRes.threads {G : ThreadId → γ} {m m' : Mem} {rF : Res} (h : m'.threads = m.threads)
    (hf : W.FreeRes G m rF) : W.FreeRes G m' rF := by
  unfold FreeRes at hf ⊢
  rw [nrd_threads h, fsum_threads h]
  exact hf

/-- **Ownership over a step of another lock's code** (`Owns`; the outer mutex's or the
semaphore's mutex's step, `LockWord.Step`): an old access keeps its clause (the clocks grow, a
reader stays one, no thread ends), and a new access is at the lock's word, of which `r` owns no
byte (`hoff`), in a block that exists (`hbl`). -/
theorem Owns.lockStep {K : LockWord} {G G' : ThreadId → γ} {m m' : Mem} {r : Res} {t : ThreadId}
    (ho : W.Owns G m r) (hs : K.Step t m m') (hoff : K.Off r.owned)
    (hbl : [K.HasWord] → K.b < m.blocks.size) (hhist : W.st.hist m' = W.st.hist m)
    (hph : ∀ u, W.ph (G' u) = W.ph (G u)) (hM : ∀ u, M.ph (G' u) ≠ .gone → M.ph (G u) ≠ .gone) :
    W.Owns G' m' r := by
  intro e he hT
  by_cases hm : e ∈ m.footprint
  · have hT₀ : e.Touches r.excl ∨ e.Touches r.shared ∨ m.blocks.size ≤ e.block := by
      rwa [← hs.bsize]
    rcases ho e hm hT₀ with h | h | ⟨hw, hsh, u, hu, hc⟩
    · exact .inl (hs.liveLe hM h)
    · exact .inr (.inl (by rw [hhist]; exact h))
    · exact .inr (.inr ⟨hw, hsh, u, by rw [hph u]; exact hu, VClock.le_trans hc (hs.clocks u)⟩)
  · exfalso
    rcases hT with htc | htc | h
    · exact hs.fpOff hoff.excl he hm htc
    · exact hs.fpOff hoff.shared he hm htc
    · rcases hs.fp e he with h' | ⟨hb, -⟩
      · exact hm h'
      · have := hs.hasWord he hm
        rw [hs.bsize, hb] at h; exact absurd hbl (Nat.not_lt.mpr h)

/-- **The semaphore's count reads only the rwlock's places** (`cnt_posted`, `cnt_idle`). -/
theorem cnt_congr {G G' : ThreadId → γ} (hph : ∀ u, W.ph (G' u) = W.ph (G u)) :
    S.cnt G' = S.cnt G := by
  have hp : RwPosted W.ph G' ↔ RwPosted W.ph G := by simp only [RwPosted, hph]
  by_cases h : RwPosted W.ph G
  · rw [W.cnt_posted _ h, W.cnt_posted _ (hp.mpr h)]
  · rw [W.cnt_idle _ h, W.cnt_idle _ fun h' => h (hp.mp h')]

/-- No holder of the writing bit is out of the outer mutex's code or `away` from it (`Inv.wm`). -/
theorem Inv.not_isW {G : ThreadId → γ} {rX : Res} {m : Mem} {u : ThreadId} (hI : W.Inv G rX m)
    (hm : M.ph (G u) = .out ∨ M.ph (G u) = .away) : (W.ph (G u)).isW = false := by
  cases e : (W.ph (G u)).isW
  · rfl
  · have := hI.wm u e
    rcases hm with e' | e' <;> rw [e'] at this <;> cases this

/-- **The counts read no thread out of the rwlock's code**: over a thread table with one more
thread, when each thread in the code is in the old one (`Inv.ex`). -/
theorem counts_grow {G : ThreadId → γ} {m m' : Mem}
    (hex : ∀ u, W.ph (G u) ≠ .out → u < m.threads.size)
    (hsz : m'.threads.size = m.threads.size + 1) :
    W.nrd G m' = W.nrd G m ∧ W.nwi G m' = W.nwi G m ∧ W.writing G m' = W.writing G m ∧
      W.fsum G m' = W.fsum G m := by
  have hN : W.ph (G m.threads.size) = .out :=
    Classical.byContradiction fun h => Nat.lt_irrefl _ (hex _ h)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [nrd, hsz, tsum_succ, hN, RwPh.isRd]
  · simp [nwi, hsz, tsum_succ, hN, RwPh.isWi]
  · simp [writing, hsz, List.range_succ, hN, RwPh.isW]
  · simp [fsum, hsz, ftot, hN, RwPh.frac, Frac.zero, Rat.add_zero]

/-- **The invariant over a step that keeps the state word and the counts** (the one proof of
`Inv.keepR`, `Inv.keep` and `Inv.grow`): no thread is lost (`hsz`) and the counts over the new
thread table are the old ones (`hcnt`: the same number of threads, or one more, `counts_grow`);
the word stays `Ok` at the threads that have not ended after the step, its history and cells
stay, the places stay, the resource holds at the new client parts (`hR`), the writer's hold of
the outer mutex stays, and the free resource stays owned through the word. -/
theorem Inv.keepCounts {G G' : ThreadId → γ} {rX : Res} {m m' : Mem} (hI : W.Inv G rX m)
    (hsz : m.threads.size ≤ m'.threads.size)
    (hcnt : W.nrd G m' = W.nrd G m ∧ W.nwi G m' = W.nwi G m ∧ W.writing G m' = W.writing G m ∧
      W.fsum G m' = W.fsum G m)
    (hok : W.st.Ok m' fun u => M.ph (G' u) ≠ .gone) (hhist : W.st.hist m' = W.st.hist m)
    (hcells : W.st.cellsR m' = W.st.cellsR m)
    (hph : ∀ u, W.ph (G' u) = W.ph (G u)) (hR : ∀ r, W.R (W.xs G) r → W.R (W.xs G') r)
    (hwm : ∀ u, (W.ph (G u)).isW = true → (M.ph (G' u)).held = true)
    (how : ∀ rF rO, rX = rsum (W.st.cellsR m) (rsum rF rO) → W.FreeRes G m rF → W.Owns G m rF →
      W.Owns G' m' rF) : W.Inv G' rX m' := by
  obtain ⟨hn1, hn2, hn3, hn4⟩ := hcnt
  have hnrd : W.nrd G' m' = W.nrd G m := by rw [← hn1]; simp only [nrd, hph]
  have hnwi : W.nwi G' m' = W.nwi G m := by rw [← hn2]; simp only [nwi, hph]
  have hwr : W.writing G' m' = W.writing G m := by rw [← hn3]; simp only [writing, hph]
  have hfs : W.fsum G' m' = W.fsum G m := by rw [← hn4]; simp only [fsum, hph]
  have hbusy : W.Busy G' ↔ W.Busy G := by simp only [Busy, RwPosted, hph]
  obtain ⟨rF, rO, he, hoffF, hd, hfr, ho⟩ := hI.rest
  obtain ⟨hf1, hf2, hf3⟩ := hfr
  exact {
    ok := hok
    ex := fun u h => Nat.lt_of_lt_of_le (hI.ex u (by rwa [← hph u])) hsz
    room := by rw [hnrd, hnwi]; exact hI.room
    word := by rw [hnrd, hnwi, hwr, hhist]; exact hI.word
    msgs := by rw [hhist]; exact hI.msgs
    one := fun u v hu hv => hI.one u v (by rwa [← hph u]) (by rwa [← hph v])
    wm := fun u hu => hwm u (by rwa [← hph u])
    wr := fun u hu => by rw [hnrd]; exact hI.wr u (by rwa [← hph u])
    rp := fun u hu => by
      obtain ⟨h1, ⟨w, hw⟩, h3⟩ := hI.rp u (by rwa [← hph u])
      exact ⟨by rw [hnrd]; exact h1, ⟨w, by rw [hph w]; exact hw⟩,
        fun v hv => h3 v (by rwa [← hph v])⟩
    rpR := fun u r hu => hR r (hI.rpR u r (by rwa [← hph u]))
    rest := ⟨rF, rO, by rw [hcells]; exact he, hoffF, hd,
      ⟨fun hb => hf1 (hbusy.mp hb),
        fun hb h0 => hR _ (hf2 (fun h => hb (hbusy.mpr h)) (by rwa [← hnrd])),
        fun hb h0 => by
          obtain ⟨H, f, hRr, hf, hs, hr, hq⟩ :=
            hf3 (fun h => hb (hbusy.mpr h)) (by rwa [← hnrd])
          exact ⟨H, f, hR _ hRr, hf, by rw [hfs]; exact hs, hr,
            fun u q H' hu => hq u q H' (by rwa [← hph u])⟩⟩,
      how rF rO he ⟨hf1, hf2, hf3⟩ ho⟩ }

/-- **The invariant over a step that keeps the state word and the number of threads, at client
parts that keep the resource** (`Inv.keep` with the thread table and the client parts free: a join
marks a thread joined, and a thread's end or join changes its client part): the word stays `Ok`,
its history and cells stay, the places stay, the resource stays at the new client parts (`hR`),
the writer's hold of the outer mutex stays, and the free resource stays owned through the word
(`Inv.keepCounts`). -/
theorem Inv.keepR {G G' : ThreadId → γ} {rX : Res} {m m' : Mem} (hI : W.Inv G rX m)
    (hok : W.st.Ok m' fun u => M.ph (G' u) ≠ .gone) (hhist : W.st.hist m' = W.st.hist m)
    (hcells : W.st.cellsR m' = W.st.cellsR m) (hth : m'.threads.size = m.threads.size)
    (hph : ∀ u, W.ph (G' u) = W.ph (G u)) (hR : ∀ r, W.R (W.xs G) r → W.R (W.xs G') r)
    (hwm : ∀ u, (W.ph (G u)).isW = true → (M.ph (G' u)).held = true)
    (how : ∀ rF rO, rX = rsum (W.st.cellsR m) (rsum rF rO) → W.FreeRes G m rF → W.Owns G m rF →
      W.Owns G' m' rF) : W.Inv G' rX m' :=
  hI.keepCounts (Nat.le_of_eq hth.symm)
    ⟨by simp only [nrd, hth], by simp only [nwi, hth], by simp only [writing, hth],
      by simp only [fsum, hth]⟩
    hok hhist hcells hph hR hwm how

/-- **The invariant over a step that keeps the state word** (the shared part of `Inv.lockStep` and
`Inv.stepIn`): the word stays `Ok` (at the threads that have not ended after the step), its
history and cells stay, the threads, the places and the client parts stay, the writer's hold of
the outer mutex stays, and the free resource stays owned through the word (`Inv.keepR` at the same
thread table and client parts). -/
theorem Inv.keep {G G' : ThreadId → γ} {rX : Res} {m m' : Mem} (hI : W.Inv G rX m)
    (hok : W.st.Ok m' fun u => M.ph (G' u) ≠ .gone) (hhist : W.st.hist m' = W.st.hist m)
    (hcells : W.st.cellsR m' = W.st.cellsR m) (hth : m'.threads = m.threads)
    (hph : ∀ u, W.ph (G' u) = W.ph (G u)) (hx : ∀ u, W.x (G' u) = W.x (G u))
    (hwm : ∀ u, (W.ph (G u)).isW = true → (M.ph (G' u)).held = true)
    (how : ∀ rF rO, rX = rsum (W.st.cellsR m) (rsum rF rO) → W.FreeRes G m rF → W.Owns G m rF →
      W.Owns G' m' rF) : W.Inv G' rX m' :=
  have hxs : W.xs G' = W.xs G := funext hx
  hI.keepR hok hhist hcells (congrArg Array.size hth) hph (fun r h => by rw [hxs]; exact h) hwm how

/-- **The invariant over a step that adds a thread and keeps the state word** (a spawn; as
`Inv.keepR`, with the thread table growing by one; `Inv.keepCounts` with `counts_grow`): the word
stays `Ok` at the threads that have not ended after the step, its history and cells stay, the
places stay, the resource holds at the new client parts (`hR`), the writer's hold of the outer
mutex stays, and the free resource stays owned through the word. -/
theorem Inv.grow {G G' : ThreadId → γ} {rX : Res} {m m' : Mem} (hI : W.Inv G rX m)
    (hsz : m'.threads.size = m.threads.size + 1)
    (hok : W.st.Ok m' fun u => M.ph (G' u) ≠ .gone) (hhist : W.st.hist m' = W.st.hist m)
    (hcells : W.st.cellsR m' = W.st.cellsR m)
    (hph : ∀ u, W.ph (G' u) = W.ph (G u))
    (hR : ∀ r, W.R (W.xs G) r → W.R (W.xs G') r)
    (hwm : ∀ u, (W.ph (G u)).isW = true → (M.ph (G' u)).held = true)
    (how : ∀ rF, W.Owns G m rF → W.Owns G' m' rF) : W.Inv G' rX m' :=
  hI.keepCounts (by rw [hsz]; exact Nat.le_succ _) (counts_grow hI.ex hsz) hok hhist hcells hph
    hR hwm fun rF _ _ _ ho => how rF ho

/-- **The invariant over a step of another lock's code** (`LockWord.Step` of a word `K` apart from
the state word: the outer mutex's or the semaphore's mutex's, in a client's rest over that lock's
`FLock.Fits.stable`): the state word, its history and cells stay; the places and the client parts
stay, no thread ends and the writer's hold of the outer mutex stays (`hph`, `hx`, `hM`, `hwm`);
the rest owns no byte of `K`'s word, which exists (`hoff`, `hbl`). -/
theorem Inv.lockStep {K : LockWord} {G G' : ThreadId → γ} {rX : Res} {m m' : Mem} {t : ThreadId}
    (hI : W.Inv G rX m) (hs : K.Step t m m') (hap : W.st.ApartL K)
    (hoff : K.Off rX.owned) (hbl : [K.HasWord] → K.b < m.blocks.size)
    (hph : ∀ u, W.ph (G' u) = W.ph (G u)) (hx : ∀ u, W.x (G' u) = W.x (G u))
    (hM : ∀ u, M.ph (G' u) ≠ .gone → M.ph (G u) ≠ .gone)
    (hwm : ∀ u, (W.ph (G u)).isW = true → (M.ph (G' u)).held = true) : W.Inv G' rX m' := by
  obtain ⟨hok, hhist⟩ := hI.ok.lockStep hs hap
  refine hI.keep (hok.anti hM) hhist (cellsAt_congr fun l hl => hs.heap (hap.not_in hl))
    hs.threads hph hx hwm fun rF rO he _ how => how.lockStep hs (fun x h1 h2 => ?_) hbl hhist hph hM
  have h := hoff x h1 h2
  rw [he] at h
  exact Classical.byContradiction fun hn => (Res.owned_sep rfl rfl).mpr
    (.inr ((Res.owned_sep rfl rfl).mpr (.inl hn))) h

/-- **The free resource's bytes** (`FreeRes`): an exclusive byte is a cell (the resource with `R`
has no share: `R_plain`), and there is none while a reader is in (the free resource is then `rnil`
or a share below the whole of the readers' heap); a shared byte is a byte of a reader's heap. -/
theorem FreeRes.bytes {G : ThreadId → γ} {m : Mem} {rF : Res} (hf : W.FreeRes G m rF)
    (hex : ∀ u, W.ph (G u) ≠ .out → u < m.threads.size) :
    (∀ l, rF.excl l ≠ none → rF.heap l ≠ none ∧ ∀ u, (W.ph (G u)).isRd = false) ∧
      ∀ l, rF.shared l ≠ none → ∃ u q H, W.ph (G u) = .rd q H ∧ H l ≠ none := by
  by_cases hb : W.Busy G
  · rw [hf.1 hb]
    exact ⟨fun l h => (((Res.excl_eq_erase (r := rnil)).1 l).mp h rfl).elim,
      fun l h => absurd ((Res.excl_eq_erase (r := rnil)).2 l) h⟩
  by_cases h0 : W.nrd G m = 0
  · have hx := Res.excl_eq_erase (r := rF) (by rw [(W.R_plain _ _ (hf.2.1 hb h0)).2]; rfl)
    exact ⟨fun l h => ⟨(hx.1 l).mp h, noRd_of hex h0⟩, fun l h => absurd (hx.2 l) h⟩
  obtain ⟨H, f, -, hf0, hs, rfl, hq⟩ := hf.2.2 hb h0
  -- a reader is in, with a positive share of `H`, so the free share is below the whole
  obtain ⟨u, hu⟩ : ∃ u, (W.ph (G u)).isRd = true := Classical.byContradiction fun hn =>
    h0 (nrd_noRd fun v => Bool.eq_false_iff.mpr fun h => hn ⟨v, h⟩)
  obtain ⟨q, H', hu'⟩ : ∃ q H', W.ph (G u) = .rd q H' := by
    cases e : W.ph (G u) <;> rw [e] at hu <;> first | exact ⟨_, _, rfl⟩ | cases hu
  obtain ⟨hH, hq0⟩ := hq u q H' hu'
  have hf1 : f.val < 1 := by
    have := fsum_pos (hex u (by rw [hu']; nofun)) hu' hq0
    grind
  refine ⟨fun l h => ?_, fun l h =>
    ⟨u, q, H, by rw [hu', hH], (shareRes_owned hf0).mp (Res.owned_of_shared h)⟩⟩
  exact absurd (Res.excl_shared_disj h)
    (shareRes_shared hf0 hf1 ((shareRes_owned hf0).mp (Res.owned_of_excl h)))

/-- **The free resource has no cell at a byte that no resource with `R` has** (`FreeRes`: `rnil`,
a resource with `R`, or a share, which has no cell). -/
theorem FreeRes.heap_none {G : ThreadId → γ} {m : Mem} {rF : Res} (hf : W.FreeRes G m rF)
    {l : Zig.Loc} (hR : ∀ xs r, W.R xs r → r.heap l = none) : rF.heap l = none := by
  by_cases hb : W.Busy G
  · rw [hf.1 hb]; rfl
  by_cases h0 : W.nrd G m = 0
  · exact hR _ _ (hf.2.1 hb h0)
  obtain ⟨H, f, -, -, -, rfl, -⟩ := hf.2.2 hb h0
  rfl

/-- **The free resource claims no block's extent** (`FreeRes`: `rnil`, a resource with `R`, which
has no ghost state, `R_plain`, or a share). -/
theorem FreeRes.extent {G : ThreadId → γ} {m : Mem} {rF : Res} (hf : W.FreeRes G m rF)
    (b : BlockId) : rF.gh.extent b = ECell.unit := by
  by_cases hb : W.Busy G
  · rw [hf.1 hb]; rfl
  by_cases h0 : W.nrd G m = 0
  · rw [(W.R_plain _ _ (hf.2.1 hb h0)).2]; rfl
  obtain ⟨H, f, -, -, -, rfl, -⟩ := hf.2.2 hb h0
  rfl

/-- **The free resource knows nothing** (`FreeRes.extent`'s cases: `R_plain`). -/
theorem FreeRes.know {G : ThreadId → γ} {m : Mem} {rF : Res} (hf : W.FreeRes G m rF) :
    rF.know = Know.none := by
  by_cases hb : W.Busy G
  · rw [hf.1 hb]
  by_cases h0 : W.nrd G m = 0
  · exact (W.R_plain _ _ (hf.2.1 hb h0)).1
  obtain ⟨H, f, -, -, -, rfl, -⟩ := hf.2.2 hb h0
  rfl

/-- **Ownership over a step on a thread's own part** (`Owns`; `FStepIn`, the step relation of
`FTTriple`, in a frame `hF` with `r`'s bytes, reading only the frame's shares `hR`): an old access
or a narrowing of one keeps its clause (the clocks grow, the word's history stays; a narrowed
reader's read touches a shared byte, since `r` has no exclusive byte while a reader is in, `hexR`,
and its bytes are in blocks of `m`, `hbl`); a new access is the stepping thread's, before its new
clock, and touches only bytes it may read: none of `r`'s exclusive bytes (`hex`), and a shared
byte only if it is a reader (`hrd`). -/
theorem Owns.stepIn {G G' : ThreadId → γ} {m m' : Mem} {r : Res} {hF hR : Heap}
    (ho : W.Owns G m r) (hs : FStepIn hF m m' hR)
    (hsub : ∀ l, r.owned l ≠ none → hF l ≠ none) (hbl : ∀ l, r.owned l ≠ none → m.heap l ≠ none)
    (hhist : W.st.hist m' = W.st.hist m)
    (hph : ∀ u, W.ph (G' u) = W.ph (G u)) (hM : ∀ u, M.ph (G' u) ≠ .gone → M.ph (G u) ≠ .gone)
    (hex : ∀ l, r.excl l ≠ none → hR l = none)
    (hexR : (∃ u, (W.ph (G u)).isRd = true) → ∀ l, r.excl l = none)
    (hrd : ∀ l, r.shared l ≠ none → hR l ≠ none → (W.ph (G m.current)).isRd = true) :
    W.Owns G' m' r := by
  intro e he hT
  have hold : ∀ e₀ ∈ m.footprint, e.Narrows e₀ → LockWord.LiveLe (M.pl G') m' e.clock ∨
      VClock.le e.clock ((W.st.hist m').back!).relClock = true ∨
      (e.kind.isWrite = false ∧ e.Touches r.shared ∧
        ∃ u, (W.ph (G' u)).isRd = true ∧ VClock.le e.clock (m'.clocks[u]!) = true) := by
    intro e₀ he₀ hn
    have hT₀ : e₀.Touches r.excl ∨ e₀.Touches r.shared ∨ m.blocks.size ≤ e₀.block :=
      hT.imp hn.touches (Or.imp hn.touches fun h => hn.2.1 ▸ Nat.le_trans hs.blocks h)
    rcases ho e₀ he₀ hT₀ with h | h | ⟨hw, ⟨x, -, -, hx⟩, u, hu, hc⟩
    · exact .inl (LockWord.LiveLe.weaken hM
        (LockWord.LiveLe.mono hs.threads (fun u _ => hs.clock u) (h.le hn.clock)))
    · exact .inr (.inl (by rw [hhist]; exact VClock.le_trans hn.clock h))
    · refine .inr (.inr ⟨by rw [hn.2.2.1]; exact hw, ?_, u, by rw [hph u]; exact hu,
        VClock.le_trans (VClock.le_trans hn.clock hc) (hs.clock u)⟩)
      rcases hT with ⟨y, -, -, hy⟩ | hsh | hb
      · exact absurd (hexR ⟨u, hu⟩ _) hy
      · exact hsh
      · obtain ⟨c, hc'⟩ := Option.ne_none_iff_exists'.mp (hbl _ (Res.owned_of_shared hx))
        obtain ⟨blk, hblk, -⟩ := Mem.heap_some hc'
        have hlt := (Array.getElem?_eq_some_iff.mp hblk).1
        rw [← hn.2.1] at hlt
        exact absurd (Nat.lt_of_lt_of_le hlt hs.blocks) (Nat.not_lt.mpr hb)
  rcases hs.fpc e he with ⟨e₀, he₀, hn⟩ | hc
  · exact hold e₀ he₀ hn
  rcases hs.fp e he with ⟨e₀, he₀, hn⟩ | ⟨-, hrs, hb, -⟩
  · exact hold e₀ he₀ hn
  rcases hT with ⟨x, h1, h2, h3⟩ | ⟨x, h1, h2, h3⟩ | hb'
  · exact absurd (hex _ h3) (hrs x h1 h2 (hsub _ (Res.owned_of_excl h3))).2
  · obtain ⟨hw, hr⟩ := hrs x h1 h2 (hsub _ (Res.owned_of_shared h3))
    exact .inr (.inr ⟨hw, ⟨x, h1, h2, h3⟩, m.current, by rw [hph]; exact hrd _ h3 hr, hc⟩)
  · exact absurd hb (Nat.not_lt.mpr hb')

/-- **The invariant over a step on a thread's own part** (`FStepIn` in a frame `hF` with the rest's
bytes, reading only the frame's shares `hR`, none of the rest's cells: a client's own step,
`FLock.Inv.wp_liftPart`'s continuation, and in a client's rest over a lock's `FLock.Fits.kstep`
the holder's step `FSem.Move.hold` and a primitive's step on its own part): the state word's
cells stay exactly (`hcells`: the rest is exact in them, so a step that keeps them only up to
`Cell.norm` needs the client's pin of the word's block), so its history does; the rest's
bytes are live (`hbl`); a step that may read a byte of a reader's heap is a reader's (`hrd`: the
client's "only readers share the readers' heap", decision 2026-11-09 on the sixth obstruction);
the places and the client parts stay, no thread ends and the writer's hold of the outer mutex
stays (`hph`, `hx`, `hM`, `hwm`). -/
theorem Inv.stepIn {G G' : ThreadId → γ} {rX : Res} {m m' : Mem} {hF hR : Heap}
    (hI : W.Inv G rX m) (hs : FStepIn hF m m' hR)
    (hsub : ∀ l, rX.owned l ≠ none → hF l ≠ none) (hbl : ∀ l, rX.owned l ≠ none → m.heap l ≠ none)
    (hcells : ∀ l, W.st.In l → m'.heap l = m.heap l) (hRx : ∀ l, rX.heap l ≠ none → hR l = none)
    (hrd : ∀ u q H l, W.ph (G u) = .rd q H → H l ≠ none → hR l ≠ none →
      (W.ph (G m.current)).isRd = true)
    (hph : ∀ u, W.ph (G' u) = W.ph (G u)) (hx : ∀ u, W.x (G' u) = W.x (G u))
    (hM : ∀ u, M.ph (G' u) ≠ .gone → M.ph (G u) ≠ .gone)
    (hwm : ∀ u, (W.ph (G u)).isW = true → (M.ph (G' u)).held = true) : W.Inv G' rX m' := by
  -- the step in the frame of the word's cells, where it reads nothing
  have hcX : ∀ l, (W.st.cellsR m).owned l ≠ none → rX.heap l ≠ none := fun l h e => by
    obtain ⟨rF, rO, he, -⟩ := hI.rest
    rw [he] at e
    exact h (Res.owned_plain rfl (rsum_heap_none.mp e).1)
  have hs' : FStepIn (W.st.cellsR m).owned m m' :=
    hs.weakenR (fun l h => hsub l (Res.owned_of_heap (hcX l h)))
      fun l h hr => absurd (hRx l (hcX l h)) hr
  have hwF : ∀ l, W.st.In l → (W.st.cellsR m).owned l ≠ none := fun l hl =>
    Res.owned_of_heap (cellsAt_some hl (hI.ok.cellIn hl))
  have hnorm : ∀ l, W.st.In l → (m'.heap l).map Cell.norm = (m.heap l).map Cell.norm :=
    fun l hl => by rw [hcells l hl]
  have hhist := Word.hist_fstep hI.ok hs' hwF hnorm
  refine hI.keep ((hI.ok.fstep hs' hwF hnorm).anti hM) hhist (cellsAt_congr hcells) hs.threads
    hph hx hwm fun rF rO he hfr how => ?_
  -- the free resource's bytes are bytes of the rest
  have hF₁ : ∀ l, rF.owned l ≠ none → rX.owned l ≠ none := fun l h => by
    rw [he]; exact (Res.owned_sep rfl rfl).mpr (.inr ((Res.owned_sep rfl rfl).mpr (.inl h)))
  obtain ⟨hxc, hsh⟩ := hfr.bytes hI.ex
  refine how.stepIn hs (fun l h => hsub l (hF₁ l h)) (fun l h => hbl l (hF₁ l h)) hhist hph hM
    (fun l h => hRx l fun e => (hxc l h).1 ?_)
    (fun ⟨u, hu⟩ l => Classical.byContradiction fun h => by
      have := (hxc l h).2 u; rw [hu] at this; cases this)
    fun l h hr => by obtain ⟨u, q, H, hu, hH⟩ := hsh l h; exact hrd u q H l hu hH hr
  rw [he] at e
  exact (rsum_heap_none.mp (rsum_heap_none.mp e).2).1

/-- **The free resource owns no byte that no resource with `R` has a cell at** (`FreeRes`: `rnil`,
a resource with `R`, which has no share, `R_plain`, or a share of a heap with `R`). -/
theorem FreeRes.owned_none {G : ThreadId → γ} {m : Mem} {rF : Res} (hf : W.FreeRes G m rF)
    {l : Zig.Loc} (hR : ∀ xs r, W.R xs r → r.heap l = none) : rF.owned l = none := by
  by_cases hb : W.Busy G
  · rw [hf.1 hb]; exact Res.owned_plain rfl rfl
  by_cases h0 : W.nrd G m = 0
  · exact Res.owned_plain (W.R_plain _ _ (hf.2.1 hb h0)).2 (hR _ _ (hf.2.1 hb h0))
  obtain ⟨H, f, hRH, hf0, -, rfl, -⟩ := hf.2.2 hb h0
  exact Classical.byContradiction fun h => (shareRes_owned hf0).mp h (hR _ _ hRH)

/-- **A change of the futex queue, the woken threads and the current thread keeps the invariant**
(a stop, a futex wait's sleep or return, a futex wake): it reads none of them. -/
theorem Inv.queue {G : ThreadId → γ} {rX : Res} {m : Mem} (hI : W.Inv G rX m) (c : ThreadId)
    (ws : Array (ThreadId × FutexKey)) (wk : Array ThreadId)
    {so : Array ThreadId} {cp : Array (ThreadId × BlockId × Nat)} :
    W.Inv G rX { m with current := c, waiters := ws, woken := wk, scOff := so, compared := cp } := by
  have hok := hI.ok.fields_native
    (m' := { m with current := c, waiters := ws, woken := wk, scOff := so, compared := cp })
    rfl rfl rfl rfl fun _ => VClock.le_refl _
  exact hI.keep hok.1 hok.2 rfl rfl (fun _ => rfl) (fun _ => rfl) hI.wm fun _ _ _ _ ho => ho

/-- **The invariant over a native step at another shared word** (the bytes `A`, apart from the
state word: an atomic op at a word of the semaphore's condition; `FLock.Pair.Keeps.wordStep`
takes the same two facts): the step changes only the bytes `A` (`RestStep`) and is an `FStepIn`
in every frame without them, no resource with `R` has a cell at them (`hRA`), so the free
resource owns none (`FreeRes.owned_none`), and the rest's bytes are live (`hbl`). The places
and the client parts stay, no thread ends and the writer's hold of the outer mutex stays. -/
theorem Inv.wordStep {A : Zig.Loc → Prop} [DecidablePred A] {G G' : ThreadId → γ} {rX : Res}
    {m m' : Mem} (hI : W.Inv G rX m) (hr : RestStep A m m')
    (hs : ∀ hF : Heap, (∀ l, A l → hF l = none) → FStepIn hF m m')
    (hA : ∀ l, A l → ¬ W.st.In l) (hRA : ∀ xs r l, W.R xs r → A l → r.heap l = none)
    (hbl : ∀ l, rX.owned l ≠ none → m.heap l ≠ none)
    (hph : ∀ u, W.ph (G' u) = W.ph (G u)) (hx : ∀ u, W.x (G' u) = W.x (G u))
    (hM : ∀ u, M.ph (G' u) ≠ .gone → M.ph (G u) ≠ .gone)
    (hwm : ∀ u, (W.ph (G u)).isW = true → (M.ph (G' u)).held = true) : W.Inv G' rX m' := by
  have hst : ∀ l, W.st.In l → m'.heap l = m.heap l := fun l hl => hr.heap l fun h => hA l h hl
  have hs' : FStepIn (W.st.cellsR m).owned m m' :=
    hs _ fun l hl => cellsAt_owned_none fun h => hA l hl h
  have hwF : ∀ l, W.st.In l → (W.st.cellsR m).owned l ≠ none := fun l hl =>
    Res.owned_of_heap (cellsAt_some hl (hI.ok.cellIn hl))
  have hnorm : ∀ l, W.st.In l → (m'.heap l).map Cell.norm = (m.heap l).map Cell.norm :=
    fun l hl => by rw [hst l hl]
  have hhist := Word.hist_fstep hI.ok hs' hwF hnorm
  refine hI.keep ((hI.ok.fstep hs' hwF hnorm).anti hM) hhist (cellsAt_congr hst) hr.threads
    hph hx hwm fun rF rO he hfr how => ?_
  have hF₁ : ∀ l, rF.owned l ≠ none → rX.owned l ≠ none := fun l h => by
    rw [he]; exact (Res.owned_sep rfl rfl).mpr (.inr ((Res.owned_sep rfl rfl).mpr (.inl h)))
  have hoff : ∀ l, A l → rF.owned l = none := fun l hl =>
    hfr.owned_none fun xs r h => hRA xs r l h hl
  obtain ⟨hxc, -⟩ := hfr.bytes hI.ex
  refine how.stepIn (hF := fun l => if A l then none else m.heap l)
    (hs _ fun l hl => by simp only [hl, ↓reduceIte]) (fun l h => ?_)
    (fun l h => hbl l (hF₁ l h)) hhist hph hM (fun _ _ => rfl)
    (fun ⟨u, hu⟩ l => Classical.byContradiction fun h => by
      have := (hxc l h).2 u; rw [hu] at this; cases this)
    fun _ _ hr' => absurd rfl hr'
  have hnA : ¬ A l := fun ha => h (hoff l ha)
  simp only [hnA, ↓reduceIte]
  exact hbl l (hF₁ l h)

/-- **The invariant at a rest without the cells of bytes `A`** (`Inv.frame`'s converse at
cells: bytes apart from the state word, where no resource with `R` has a cell): the cells are in
the rest of the rest (`cellsAt_out`). -/
theorem Inv.dropCells {A : Zig.Loc → Prop} [DecidablePred A] {G : ThreadId → γ} {rY : Res}
    {m m₀ : Mem} (hI : W.Inv G (rsum (cellsAt A m₀) rY) m) (hY : ∀ l, A l → rY.heap l = none)
    (hA : ∀ l, A l → ¬ W.st.In l) (hRA : ∀ xs r l, W.R xs r → A l → r.heap l = none) :
    W.Inv G rY m := by
  obtain ⟨rF, rO, he, hoff, hd, hfr, how⟩ := hI.rest
  obtain ⟨rO₀, hO, -, hYe⟩ := cellsAt_out (he.trans rsum_assoc.symm) hY fun l hl =>
    rsum_heap_none.mpr ⟨cellsAt_none fun h => hA l hl h,
      hfr.heap_none fun xs r h => hRA xs r l h hl⟩
  subst hO
  refine { hI with rest := ⟨rF, rO₀, hYe.trans rsum_assoc,
    fun l hl => ⟨(hoff l hl).1, (rsum_heap_none.mp (hoff l hl).2).2⟩,
    (FHeap.disjoint_union_right.mp hd).2, hfr, how⟩ }

/-- **The invariant after a release RMW of `t` at the state word that moves `t` to `b`** (the
shared part of the op lemmas): the op's word facts (`wp_wordRmw`, `Word.atomicRmw_fpNew`), the
new value as the encoding of the new places, the room, the writer and last-reader facts, and the
free resource for the new places (all at the threads of `m`). The rest of the rest `rO` stays; the
free resource `rF` (the invariant's, `Inv.restY`) may become `rF'` (moved to or from `t`'s part, a
share split or joined), given its ownership after the op from the old one's (`Owns.step`: a
thread leaving `rd` is the RMW's, which its release clock covers; then `Owns.mono`,
`Owns.ofThread`). A successful weak CAS pushes the same entry (`wp_wordWeakCas`). -/
theorem Inv.ofRmwMv {G : ThreadId → γ} {rF rO rF' : Res} {m m' : Mem} {t : ThreadId}
    {b : RwPh} {ord : AtomicOrder} {new : BitVec 64}
    (hI : W.Inv G (rsum (W.st.cellsR m) (rsum rF rO)) m) (ht : t < m.threads.size)
    (hmph : ∀ a, M.ph (W.set (G t) a) = M.ph (G t))
    (hrest : RestStep W.st.In m m') (hok : W.st.Ok m' fun u => M.ph (G u) ≠ .gone)
    (hh : W.st.hist m' = (W.st.hist m).push
      (Word.rmwEnt m' t ord (W.st.hist m)[(W.st.hist m).size - 1]! new))
    (hrel : ord.isRel = true)
    (hfp : ∀ e ∈ m'.footprint, e ∈ m.footprint ∨ VClock.le e.clock (m'.clocks[t]!) = true)
    (hroom : W.nrd (upd G t (W.set (G t) b)) m < RwState.countBound ∧
      W.nwi (upd G t (W.set (G t) b)) m < RwState.countBound)
    (hval : new = RwState.encode (W.nrd (upd G t (W.set (G t) b)) m)
      (W.nwi (upd G t (W.set (G t) b)) m) (W.writing (upd G t (W.set (G t) b)) m))
    (hone : ∀ u v, (W.ph (upd G t (W.set (G t) b) u)).isW → (W.ph (upd G t (W.set (G t) b) v)).isW →
      u = v)
    (hwm : ∀ u, (W.ph (upd G t (W.set (G t) b) u)).isW →
      (M.ph (upd G t (W.set (G t) b) u)).held = true)
    (hwr : ∀ u, W.ph (upd G t (W.set (G t) b) u) = .wr → W.nrd (upd G t (W.set (G t) b)) m = 0)
    (hrp : ∀ u, (W.ph (upd G t (W.set (G t) b) u)).isRp = true →
      W.nrd (upd G t (W.set (G t) b)) m = 0 ∧ (∃ w, W.ph (upd G t (W.set (G t) b) w) = .ww) ∧
      ∀ v, (W.ph (upd G t (W.set (G t) b) v)).isRp = true → v = u)
    (hoff : ∀ l, W.st.In l → rO.heap l = none) (how : W.Owns G m rF)
    (hoff' : ∀ l, W.st.In l → rF'.owned l = none) (hd' : FHeap.Disjoint rF'.heap rO.heap)
    (hfr' : W.FreeRes (upd G t (W.set (G t) b)) m rF')
    (hown : W.Owns (upd G t (W.set (G t) b)) m' rF → W.Owns (upd G t (W.set (G t) b)) m' rF')
    (hrpR : ∀ r, b = .rp r → W.R (W.xs G) r := by intro _ h; cases h) :
    W.Inv (upd G t (W.set (G t) b)) (rsum (W.st.cellsR m') (rsum rF' rO)) m' ∧
      W.Split (upd G t (W.set (G t) b)) m' rF' rO := by
  have hth := hrest.threads
  have hne : ∀ u, u ≠ t → upd G t (W.set (G t) b) u = G u := fun u hu => upd_ne _ _ hu
  have hMph : ∀ u, M.ph (upd G t (W.set (G t) b) u) = M.ph (G u) := fun u => by
    by_cases e : u = t
    · subst e; rw [upd_self, hmph]
    · rw [hne u e]
  refine ⟨⟨?_, fun u hu => by rw [hth]; exact ex_mv ht hI.ex u hu,
    by rw [nrd_threads hth, nwi_threads hth]; exact hroom, ?_, ?_, hone,
    hwm, fun u hu => by rw [nrd_threads hth]; exact hwr u hu,
    fun u hu => by rw [nrd_threads hth]; exact hrp u hu, fun u r hu => ?_,
    ⟨rF', rO, rfl, fun l hl => ⟨hoff' l hl, hoff l hl⟩, hd', hfr'.threads hth, hown ?_⟩⟩,
    fun l hl => ⟨hoff' l hl, hoff l hl⟩, hd', hfr'.threads hth⟩
  · have : (fun u => M.ph (upd G t (W.set (G t) b) u) ≠ .gone) = fun u => M.ph (G u) ≠ .gone :=
      funext fun u => by rw [hMph]
    rw [this]; exact hok
  · refine ⟨Word.rmwEnt m' t ord (W.st.hist m)[(W.st.hist m).size - 1]! new, by rw [hh]; simp, ?_⟩
    rw [nrd_threads hth, nwi_threads hth, writing_threads hth, ← hval]
    exact W.st.enc_val new
  · intro j hj
    rw [hh, Array.size_push] at hj
    rw [hh]
    rcases Nat.lt_or_ge j (W.st.hist m).size with hj' | hj'
    · rw [Word.get_push_lt hj']; exact hI.msgs j hj'
    · obtain rfl : j = (W.st.hist m).size := by omega
      rw [Word.get_push_eq]
      exact ⟨_, _, W.writing (upd G t (W.set (G t) b)) m, hroom.1, hroom.2,
        by rw [← hval]; exact W.st.enc_val new⟩
  · rw [xs_mv]
    by_cases e : u = t
    · subst e; rw [upd_self, W.ph_set] at hu; exact hrpR r hu
    · rw [hne u e] at hu; exact hI.rpR u r hu
  · have hnew : VClock.le (m'.clocks[t]!) ((W.st.hist m').back!).relClock = true := by
      rw [hh, Array.back!_push]; exact Word.rmwEnt_rel hrel
    refine Owns.step how hfp hth hrest.clocks (Nat.le_of_eq hrest.bsize.symm)
      (by rw [hh, Array.back!_push]; exact Word.rmwEnt_relLe) hnew
      (fun u hu => by rwa [hMph] at hu) (fun u hu => ?_)
    by_cases e : u = t
    · subst e; exact .inr (VClock.le_trans (hrest.clocks u) hnew)
    · rw [hne u e]; exact .inl hu

/-- **A read of the state word** (`lockSharedUncancelable`'s load, its weak CAS's failure:
`wp_wordLoad`, `wp_wordWeakCas`): the places, the messages and the rest stay. A new access reads
the word's bytes (`RestStep.fp`), which the free resource does not own (`Inv.rest`). -/
theorem Inv.load {G : ThreadId → γ} {rY : Res} {m m' : Mem}
    (hI : W.Inv G (rsum (W.st.cellsR m) rY) m) (hY : ∀ l, W.st.In l → rY.heap l = none)
    (hrest : RestStep W.st.In m m') (hok : W.st.Ok m' fun u => M.ph (G u) ≠ .gone)
    (hh : W.st.hist m' = W.st.hist m) :
    W.Inv G (rsum (W.st.cellsR m') rY) m' ∧ W.Moves G m rY G m' rY := by
  have hth := hrest.threads
  obtain ⟨rF, rO, rfl, hoff, hd, hfr, how⟩ := hI.restY hY
  refine ⟨?_, Iff.rfl, rF, rF, rO, rfl, rfl, ⟨hoff, hd, hfr⟩, hoff, hd, hfr.threads hth⟩
  refine ⟨hok, fun u hu => by rw [hth]; exact hI.ex u hu,
    by rw [nrd_threads hth, nwi_threads hth]; exact hI.room,
    by rw [hh, nrd_threads hth, nwi_threads hth, writing_threads hth]; exact hI.word,
    by rw [hh]; exact hI.msgs, hI.one, hI.wm, fun u hu => by rw [nrd_threads hth]; exact hI.wr u hu,
    fun u hu => by rw [nrd_threads hth]; exact hI.rp u hu, hI.rpR,
    rF, rO, rfl, hoff, hd, hfr.threads hth, fun e he hT => ?_⟩
  rcases hrest.fp e he with he₀ | ⟨hw, hb⟩
  · rw [hrest.bsize] at hT
    rcases how e he₀ hT with h | h | ⟨hw, hs, u, hu, hc⟩
    · exact .inl (LockWord.LiveLe.mono hth (fun u _ => hrest.clocks u) h)
    · exact .inr (.inl (by rw [hh]; exact h))
    · exact .inr (.inr ⟨hw, hs, u, hu, VClock.le_trans hc (hrest.clocks u)⟩)
  · exfalso
    rcases hT with ⟨x, h1, h2, h3⟩ | ⟨x, h1, h2, h3⟩ | h
    · exact Res.owned_of_excl h3 (hoff _ (hw x h1 h2)).1
    · exact Res.owned_of_shared h3 (hoff _ (hw x h1 h2)).1
    · rw [hrest.bsize] at h; exact absurd h (Nat.not_le.mpr hb)

/-- **A writer's intent** (`lockUncancelable`'s `+2`, `out → wi`): the word counts one more pending
writer; the readers, the writing bit, the free resource and its ownership stay. The room is
`lock_wp`'s. -/
theorem Inv.addW {G : ThreadId → γ} {rY : Res} {m m' : Mem} {t : ThreadId}
    {ord : AtomicOrder} {old : BitVec 64}
    (hI : W.Inv G (rsum (W.st.cellsR m) rY) m) (hY : ∀ l, W.st.In l → rY.heap l = none)
    (hout : W.ph (G t) = .out) (ht : t < m.threads.size)
    (hmph : ∀ a, M.ph (W.set (G t) a) = M.ph (G t))
    (hroom : W.nwi G m + 1 < RwState.countBound)
    (hrest : RestStep W.st.In m m') (hok : W.st.Ok m' fun u => M.ph (G u) ≠ .gone)
    (hv : (W.st.hist m)[(W.st.hist m).size - 1]!.Val old)
    (hh : W.st.hist m' = (W.st.hist m).push
      (Word.rmwEnt m' t ord (W.st.hist m)[(W.st.hist m).size - 1]! (old + 2)))
    (hrel : ord.isRel = true)
    (hfp : ∀ e ∈ m'.footprint, e ∈ m.footprint ∨ VClock.le e.clock (m'.clocks[t]!) = true) :
    W.Inv (upd G t (W.set (G t) .wi)) (rsum (W.st.cellsR m') rY) m' ∧
      W.Moves G m rY (upd G t (W.set (G t) .wi)) m' rY := by
  have hnrd := nrd_keep (W := W) G m (t := t) (b := .wi) (by rw [hout]; rfl)
  have hnwi : W.nwi (upd G t (W.set (G t) .wi)) m = W.nwi G m + 1 := by
    simpa [hout, RwPh.isWi] using nwi_mv (W := W) G ht .wi
  have hwr := writing_mv (W := W) G m (t := t) (b := .wi) (by rw [hout]; rfl)
  have hfs := fsum_keep (W := W) G m (t := t) (b := .wi) (by rw [hout]; rfl)
  have hxs := xs_mv (W := W) G t .wi
  obtain ⟨hbusy, hpost⟩ := busy_calm (W := W) (G := G) (t := t) (.inr rfl) (.inl hout)
  obtain ⟨rF, rO, rfl, hoff, hd, hfr, how⟩ := hI.restY hY
  refine (fun h => ⟨h.1, hpost, rF, rF, rO, rfl, rfl, ⟨hoff, hd, hfr⟩, h.2⟩)
    (hI.ofRmwMv (b := .wi) ht hmph hrest hok hh hrel hfp
    ⟨by rw [hnrd]; exact hI.room.1, by rw [hnwi]; exact hroom⟩
    (by rw [hnrd, hnwi, hwr, hI.old hv]; exact RwState.Family.add_writer 31 1 _ _ _)
    (hI.one_mv rfl) (hI.wm_mv rfl) (fun u hu => ?_) (fun u hu => ?_)
    (fun l hl => (hoff l hl).2) how (fun l hl => (hoff l hl).1) hd ?_ id)
  · rw [hnrd]; exact hI.wr u (ph_mv (· = .wr) hu).2
  · obtain ⟨h0, ⟨w, hw⟩, hone⟩ := hI.rp u (ph_mv (·.isRp = true) hu).2
    have hw' : w ≠ t := fun e => by subst e; rw [hout] at hw; cases hw
    exact ⟨by rw [hnrd]; exact h0, ⟨w, by rw [upd_ne _ _ hw']; exact hw⟩,
      fun v hv => hone v (ph_mv (·.isRp = true) hv).2⟩
  · refine ⟨fun hb => hfr.1 (hbusy.mp hb), fun hb hn => ?_, fun hb hn => ?_⟩
    · rw [hxs]; exact hfr.2.1 (fun h => hb (hbusy.mpr h)) (by rwa [hnrd] at hn)
    · obtain ⟨H, f, hR, hf, hsum, hrF, hall⟩ :=
        hfr.2.2 (fun h => hb (hbusy.mpr h)) (by rwa [hnrd] at hn)
      exact ⟨H, f, by rw [hxs]; exact hR, hf, by rw [hfs]; exact hsum, hrF,
        fun u q H' hu => hall u q H' (ph_mv (· = .rd q H') hu).2⟩

/-- With no thread at `wr` or `rp` and readers present, the resource is not away. -/
theorem not_busy_rd {G : ThreadId → γ} {m : Mem} (hwr : ∀ u, W.ph (G u) ≠ .wr)
    (hrp : ∀ u, (W.ph (G u)).isRp ≠ true) (hnr : W.nrd G m ≠ 0) : ¬ W.Busy G := by
  rintro (⟨u, hu⟩ | ⟨u, hu⟩ | ⟨-, hall, -⟩)
  · exact hwr u hu
  · exact hrp u hu
  · exact hnr (nrd_noRd hall)

/-- **A reader's heap has `R` at the current client parts**: with a reader the resource is not away
(`Inv.wr`, `Inv.rp`: neither a writer at `wr` nor a last reader at `rp` has a reader), so the free
resource is a share of the readers' one heap, which has `R` (`FreeRes`'s third clause). A reader's
`lockShared` returns this at its return's client parts. -/
theorem Inv.rdR {G : ThreadId → γ} {rX : Res} {m : Mem} {u : ThreadId} {q : Frac} {H : FHeap}
    (hI : W.Inv G rX m) (hu : W.ph (G u) = .rd q H) :
    W.R (W.xs G) ⟨H, Know.none, Ghost.unit⟩ := by
  have hn : W.nrd G m ≠ 0 :=
    nrd_pos (hI.ex u (by rw [hu]; nofun)) (by rw [hu]; rfl)
  obtain ⟨rF, rO, -, -, -, hF, -⟩ := hI.rest
  obtain ⟨H', f, hR, -, -, -, hall⟩ :=
    hF.2.2 (not_busy_rd (fun v hv => hn (hI.wr v hv)) (fun v hv => hn (hI.rp v hv).1) hn) hn
  obtain ⟨rfl, -⟩ := hall u q H hu
  exact hR

/-- With no thread holding the writing bit and none at `rp`, the resource is not away. -/
theorem not_busy_noW {G : ThreadId → γ} (hnoW : ∀ u, (W.ph (G u)).isW = false)
    (hrp : ∀ u, (W.ph (G u)).isRp ≠ true) : ¬ W.Busy G := by
  rintro (⟨u, hu⟩ | ⟨u, hu⟩ | ⟨⟨u, hu⟩, -, -⟩)
  · have := hnoW u; rw [hu] at this; cases this
  · exact hrp u hu
  · have := hnoW u; rw [hu] at this; cases this

/-- With no thread holding the writing bit there is no writer at `wr`, no last reader at `rp`
(`Inv.rp`: it has a writer at `ww`), the writing bit is clear and the resource is not away. -/
theorem Inv.noW {G : ThreadId → γ} {rX : Res} {m : Mem} (hI : W.Inv G rX m)
    (hnoW : ∀ u, (W.ph (G u)).isW = false) :
    (∀ u, W.ph (G u) ≠ .wr) ∧ (∀ u, (W.ph (G u)).isRp ≠ true) ∧ W.writing G m = false ∧
      ¬ W.Busy G := by
  have hnowr : ∀ u, W.ph (G u) ≠ .wr := fun u hu => by
    have := hnoW u; rw [hu] at this; cases this
  have hnorp : ∀ u, (W.ph (G u)).isRp ≠ true := fun u hu => by
    obtain ⟨-, ⟨w, hw⟩, -⟩ := hI.rp u hu
    have := hnoW w; rw [hw] at this; cases this
  exact ⟨hnowr, hnorp, by simp [writing, hnoW], not_busy_noW hnoW hnorp⟩

/-- With no thread holding the writing bit, only `t` holds it after it moves. -/
theorem isW_mv {G : ThreadId → γ} {t : ThreadId} {b : RwPh}
    (hnoW : ∀ u, (W.ph (G u)).isW = false) :
    ∀ u, (W.ph (upd G t (W.set (G t) b) u)).isW = true → u = t :=
  eq_mv (·.isW = true) fun u (hu : (W.ph (G u)).isW = true) => by rw [hnoW u] at hu; cases hu

/-- **A writer enters with readers present** (`lockUncancelable`'s `-1` holding the outer mutex,
`wi → ww`, when the old value has readers): the pending writers drop by one, the writing bit is
set, and the free resource stays with the readers. No thread held the writing bit (`hnoW`: the
outer mutex's holder is `t`, `Inv.wm`). -/
theorem Inv.enterW {G : ThreadId → γ} {rY : Res} {m m' : Mem} {t : ThreadId}
    {ord : AtomicOrder} {old : BitVec 64}
    (hI : W.Inv G (rsum (W.st.cellsR m) rY) m) (hY : ∀ l, W.st.In l → rY.heap l = none)
    (hwi : W.ph (G t) = .wi) (ht : t < m.threads.size)
    (hmph : ∀ a, M.ph (W.set (G t) a) = M.ph (G t)) (hMt : (M.ph (G t)).held = true)
    (hnoW : ∀ u, (W.ph (G u)).isW = false) (hnr : W.nrd G m ≠ 0)
    (hrest : RestStep W.st.In m m') (hok : W.st.Ok m' fun u => M.ph (G u) ≠ .gone)
    (hv : (W.st.hist m)[(W.st.hist m).size - 1]!.Val old)
    (hh : W.st.hist m' = (W.st.hist m).push
      (Word.rmwEnt m' t ord (W.st.hist m)[(W.st.hist m).size - 1]! (old + -1)))
    (hrel : ord.isRel = true)
    (hfp : ∀ e ∈ m'.footprint, e ∈ m.footprint ∨ VClock.le e.clock (m'.clocks[t]!) = true) :
    W.Inv (upd G t (W.set (G t) .ww)) (rsum (W.st.cellsR m') rY) m' ∧
      W.Moves G m rY (upd G t (W.set (G t) .ww)) m' rY := by
  have hGt : W.ph (upd G t (W.set (G t) .ww) t) = .ww := by rw [upd_self, W.ph_set]
  have hW := isW_mv (W := W) (t := t) (b := .ww) hnoW
  obtain ⟨hnowr, hnorp, hwr₀, hnb⟩ := hI.noW hnoW
  have hnrd := nrd_keep (W := W) G m (t := t) (b := .ww) (by rw [hwi]; rfl)
  have hnwi : W.nwi (upd G t (W.set (G t) .ww)) m + 1 = W.nwi G m := by
    simpa [hwi, RwPh.isWi] using nwi_mv (W := W) G ht .ww
  have hwr : W.writing (upd G t (W.set (G t) .ww)) m = true := writing_of ht (by rw [hGt]; rfl)
  have hfs := fsum_keep (W := W) G m (t := t) (b := .ww) (by rw [hwi]; rfl)
  have hxs := xs_mv (W := W) G t .ww
  have hnowr' : ∀ u, W.ph (upd G t (W.set (G t) .ww) u) ≠ .wr := none_mv (· = .wr) hnowr
  have hnorp' : ∀ u, (W.ph (upd G t (W.set (G t) .ww) u)).isRp ≠ true :=
    none_mv (·.isRp = true) hnorp
  obtain ⟨rF, rO, rfl, hoff, hd, hfr, how⟩ := hI.restY hY
  refine (fun h => ⟨h.1, iff_of_false (not_posted_nrd (m := m) (by rw [hnrd]; exact hnr))
      (not_posted_noW hnoW), rF, rF, rO, rfl, rfl, ⟨hoff, hd, hfr⟩, h.2⟩)
    (hI.ofRmwMv (b := .ww) ht hmph hrest hok hh hrel hfp
    ⟨by rw [hnrd]; exact hI.room.1, by have := hI.room.2; omega⟩
    (by rw [hnrd, hwr, hI.old hv, hwr₀, ← hnwi]; exact RwState.Family.enter_writer 31 1 _ _)
    (fun u v hu hv => by rw [hW u hu, hW v hv])
    (fun u hu => by rw [hW u hu, upd_self, hmph]; exact hMt)
    (fun u hu => absurd hu (hnowr' u)) (fun u hu => absurd hu (hnorp' u))
    (fun l hl => (hoff l hl).2) how (fun l hl => (hoff l hl).1) hd ?_ id)
  · obtain ⟨H, f, hR, hf, hsum, hrF, hall⟩ := hfr.2.2 hnb hnr
    exact ⟨fun hb => absurd hb (not_busy_rd hnowr' hnorp' (by rw [hnrd]; exact hnr)),
      fun _ hn => absurd (by rwa [hnrd] at hn) hnr,
      fun _ _ => ⟨H, f, by rw [hxs]; exact hR, hf, by rw [hfs]; exact hsum, hrF,
        fun u q H' hu => hall u q H' (ph_mv (· = .rd q H') hu).2⟩⟩

/-- The empty resource owns no byte. -/
theorem rnil_owned (l : Loc) : rnil.owned l = none := Res.owned_plain rfl rfl

/-- **Two shares of one heap are its share of their sum** (`Ghost.sharesOf_add`; here, since
`Share.lean` does not import `rsum`). -/
theorem shareRes_add (H : FHeap) (q₁ q₂ : Frac) :
    rsum (shareRes H q₁) (shareRes H q₂) = shareRes H (q₁.add q₂) := by
  simp only [rsum, shareRes, FHeap.union_empty, Know.none_union, Ghost.sharesOf_add]

/-- **A resource without knowledge cancels** from sums with resources apart from its heap, when
its ghost state cancels (with `rsum` from `ThreadOwned.lean`; here beside its use). -/
theorem rsum_cancel {a b c : Res} (hk : a.know = Know.none)
    (hg : ∀ g₁ g₂ : Ghost, a.gh.add g₁ = a.gh.add g₂ → g₁ = g₂)
    (hb : FHeap.Disjoint a.heap b.heap) (hc : FHeap.Disjoint a.heap c.heap)
    (h : rsum a b = rsum a c) : b = c := by
  obtain ⟨bh, bk, bg⟩ := b
  obtain ⟨ch, ck, cg⟩ := c
  simp only [rsum, hk, Know.none_union, Res.mk.injEq] at h
  obtain ⟨hh, rfl, he⟩ := h
  have : bh = ch := funext fun l => by
    have hl := congrFun hh l
    rw [FHeap.union_apply, FHeap.union_apply] at hl
    cases e : a.heap l with
    | none => rw [e] at hl; exact hl
    | some _ =>
      have hbl : bh l = none := (hb l).resolve_left (by rw [e]; simp)
      have hcl : ch l = none := (hc l).resolve_left (by rw [e]; simp)
      rw [hbl, hcl]
  rw [this, hg _ _ he]

/-- **The invariant's split of the rest is unique** (`Split`, `Step`'s free resources): two splits
of one resource at one state are one. The free resource is `rnil` when busy, `R`'s heap with no
reader (`R_fixed`: one domain, `R_plain`: no knowledge or ghost state), and the readers' heap's
remaining share with readers (their heap, and `1` less their fractions); the rest of the rest is
what remains beside it (`rsum_cancel`, `Ghost.sharesOf_cancel`). -/
theorem Split.unique {G : ThreadId → γ} {m : Mem} {rF₁ rO₁ rF₂ rO₂ : Res}
    (h₁ : W.Split G m rF₁ rO₁) (h₂ : W.Split G m rF₂ rO₂) (he : rsum rF₁ rO₁ = rsum rF₂ rO₂) :
    rF₁ = rF₂ ∧ rO₁ = rO₂ := by
  obtain ⟨-, hd₁, hb₁, hz₁, hn₁⟩ := h₁
  obtain ⟨-, hd₂, hb₂, hz₂, hn₂⟩ := h₂
  have key : rF₁ = rF₂ ∧ rF₁.know = Know.none ∧
      ∀ g₁ g₂ : Ghost, rF₁.gh.add g₁ = rF₁.gh.add g₂ → g₁ = g₂ := by
    by_cases hb : W.Busy G
    · rw [hb₁ hb, hb₂ hb]
      exact ⟨rfl, rfl, Ghost.unit_cancel⟩
    by_cases hnr : W.nrd G m = 0
    · have hR₁ := hz₁ hb hnr
      have hR₂ := hz₂ hb hnr
      obtain ⟨H₁, k₁, g₁⟩ := rF₁
      obtain ⟨H₂, k₂, g₂⟩ := rF₂
      obtain ⟨hk₁, hg₁⟩ := W.R_plain _ _ hR₁
      obtain ⟨hk₂, hg₂⟩ := W.R_plain _ _ hR₂
      change k₁ = Know.none at hk₁
      change g₁ = Ghost.unit at hg₁
      change k₂ = Know.none at hk₂
      change g₂ = Ghost.unit at hg₂
      subst hk₁ hg₁ hk₂ hg₂
      have hH : H₁ = H₂ := funext fun l => by
        have hl := congrFun (congrArg Res.heap he) l
        change (H₁ l).or (rO₁.heap l) = (H₂ l).or (rO₂.heap l) at hl
        have hs := W.R_fixed _ H₁ H₂ hR₁ hR₂ l
        cases e₁ : H₁ l <;> cases e₂ : H₂ l
        · rfl
        · rw [e₁, e₂] at hs; simp at hs
        · rw [e₁, e₂] at hs; simp at hs
        · rw [e₁, e₂] at hl; exact hl
      subst hH
      exact ⟨rfl, rfl, Ghost.unit_cancel⟩
    · obtain ⟨Ha, fa, -, -, hsa, rfl, hra⟩ := hn₁ hb hnr
      obtain ⟨Hb, fb, -, -, hsb, rfl, hrb⟩ := hn₂ hb hnr
      obtain ⟨u, -, hu⟩ := exists_of_tsum_pos (Nat.pos_of_ne_zero hnr)
      have hrd : ∃ q H', W.ph (G u) = .rd q H' := by
        rcases h : W.ph (G u) with _ | ⟨q, H'⟩ | _ | _ | _ | _ <;>
          first | exact ⟨q, H', rfl⟩ | simp [h, RwPh.isRd] at hu
      obtain ⟨q, H', hq⟩ := hrd
      obtain ⟨rfl, -⟩ := hra u q H' hq
      obtain ⟨rfl, -⟩ := hrb u q H' hq
      obtain rfl : fa = fb := Frac.eq (by grind)
      exact ⟨rfl, rfl, fun _ _ => Ghost.sharesOf_cancel⟩
  obtain ⟨rfl, hk, hg⟩ := key
  exact ⟨rfl, rsum_cancel hk hg hd₁ hd₂ he⟩

/-- A resource apart from the free resource and off the word joins the rest of the rest. -/
theorem Split.frame {G : ThreadId → γ} {m : Mem} {rF rO r : Res} (hs : W.Split G m rF rO)
    (hw : ∀ l, W.st.In l → r.heap l = none) (hd : FHeap.Disjoint rF.heap r.heap) :
    W.Split G m rF (rsum r rO) :=
  ⟨fun l hl => ⟨(hs.1 l hl).1, rsum_heap_none.mpr ⟨hw l hl, (hs.1 l hl).2⟩⟩,
    FHeap.disjoint_union_right.mpr ⟨hd, hs.2.1⟩, hs.2.2⟩

/-- A part of the rest of the rest leaves it. -/
theorem Split.unframe {G : ThreadId → γ} {m : Mem} {rF rO r : Res}
    (hs : W.Split G m rF (rsum r rO)) : W.Split G m rF rO :=
  ⟨fun l hl => ⟨(hs.1 l hl).1, (rsum_heap_none.mp (hs.1 l hl).2).2⟩,
    (FHeap.disjoint_union_right.mp hs.2.1).2, hs.2.2⟩

/-- The rest beside the word's cells has none of their bytes. -/
theorem Split.off {G : ThreadId → γ} {m : Mem} {rF rO : Res} (hs : W.Split G m rF rO) :
    ∀ l, W.st.In l → (rsum rF rO).heap l = none := fun l hl =>
  rsum_heap_none.mpr ⟨Res.heap_of_owned (hs.1 l hl).1, (hs.1 l hl).2⟩

/-- **The invariant's split of its rest** (`Inv.rest`, `Split`). -/
theorem Inv.split {G : ThreadId → γ} {rX : Res} {m : Mem} (hI : W.Inv G rX m) :
    ∃ rF rO, rX = rsum (W.st.cellsR m) (rsum rF rO) ∧ W.Split G m rF rO ∧ W.Owns G m rF :=
  let ⟨rF, rO, he, hoff, hd, hfr, how⟩ := hI.rest
  ⟨rF, rO, he, ⟨hoff, hd, hfr⟩, how⟩

/-- **The invariant at another rest** with a split of its own: the invariant reads its rest only
through the split and the free resource's ownership. -/
theorem Inv.unframe {G : ThreadId → γ} {rX : Res} {m : Mem} {rF rO : Res} (hI : W.Inv G rX m)
    (hs : W.Split G m rF rO) (how : W.Owns G m rF) :
    W.Inv G (rsum (W.st.cellsR m) (rsum rF rO)) m :=
  { hI with rest := ⟨rF, rO, rfl, hs.1, hs.2.1, hs.2.2, how⟩ }

/-- **Two splits of one rest are one** (`Split.unique` beside the word's cells, `cellsAt_cancel`). -/
theorem Split.unique_cells {G : ThreadId → γ} {m : Mem} {rF₁ rO₁ rF₂ rO₂ : Res}
    (h₁ : W.Split G m rF₁ rO₁) (h₂ : W.Split G m rF₂ rO₂)
    (he : rsum (W.st.cellsR m) (rsum rF₁ rO₁) = rsum (W.st.cellsR m) (rsum rF₂ rO₂)) :
    rF₁ = rF₂ ∧ rO₁ = rO₂ :=
  h₁.unique h₂ (cellsAt_cancel he h₁.off h₂.off)

/-- The free resource the invariant owns through the word is any split's (`Split.unique_cells`). -/
theorem Inv.owns_split {G : ThreadId → γ} {rX : Res} {m : Mem} {rF rO : Res} (hI : W.Inv G rX m)
    (he : rX = rsum (W.st.cellsR m) (rsum rF rO)) (hs : W.Split G m rF rO) : W.Owns G m rF := by
  obtain ⟨rF₁, rO₁, he₁, hs₁, how⟩ := hI.split
  obtain ⟨rfl, -⟩ := hs₁.unique_cells hs (he₁.symm.trans he)
  exact how

/-- **The semaphore's mutex's resource is the same over a step that keeps `RwPosted` and the
client parts**: the count and the pool read only these (`cnt_posted`, `cnt_idle`, `pool_posted`,
`pool_idle`). -/
theorem lR_eq {G G' : ThreadId → γ} (hpost : RwPosted W.ph G' ↔ RwPosted W.ph G)
    (hx : ∀ u, W.x (G' u) = W.x (G u)) : L.R G' = L.R G := by
  rw [S.R_cnt, S.R_cnt]
  by_cases hP : RwPosted W.ph G
  · have hP' := hpost.mpr hP
    rw [W.cnt_posted G hP, W.cnt_posted G' hP', W.pool_posted G hP, W.pool_posted G' hP']
    simp only [hx]
  · have hP' : ¬ RwPosted W.ph G' := fun h => hP (hpost.mp h)
    rw [W.cnt_idle G hP, W.cnt_idle G' hP', W.pool_idle G hP, W.pool_idle G' hP']

/-- **The semaphore's mutex's resource at client parts that keep the resource**: the places stay,
so the count stays (`cnt_congr`), and the pool is the resource exactly while it is posted
(`pool_posted`, `pool_idle`; `lR_eq` asks for the same client parts). -/
theorem lR_keep {G G' : ThreadId → γ} (hph : ∀ u, W.ph (G' u) = W.ph (G u))
    (hR : ∀ r, W.R (W.xs G) r → W.R (W.xs G') r) (r : Res) (h : L.R G r) : L.R G' r := by
  have hp : RwPosted W.ph G' ↔ RwPosted W.ph G := by simp only [RwPosted, hph]
  rw [S.R_cnt G] at h
  rw [S.R_cnt G', cnt_congr hph]
  refine sep_mono_right (fun r' h' => ?_) h
  by_cases hq : RwPosted W.ph G
  · rw [W.pool_posted _ hq] at h'
    rw [W.pool_posted _ (hp.mpr hq)]
    exact hR _ h'
  · rw [W.pool_idle _ hq] at h'
    rw [W.pool_idle _ fun h => hq (hp.mp h)]
    exact h'

/-- With no reader counted, no thread is at `rd` (`Inv.ex`: a thread in the code exists). -/
theorem Inv.noRd {G : ThreadId → γ} {rX : Res} {m : Mem} (hI : W.Inv G rX m)
    (h0 : W.nrd G m = 0) : ∀ u, (W.ph (G u)).isRd = false := noRd_of hI.ex h0

/-- **A writer enters with no reader** (`lockUncancelable`'s `-1` holding the outer mutex,
`wi → wr`, when the old value has no reader): the writing bit is set and the free resource `rF`,
which has `R`, goes to `t`, which owns it after the acquire (`Owns.toThread`, the premise of
`FLock.Inv.takeRest`); the rest keeps the rest of the rest `rO`. -/
theorem Inv.takeW {G : ThreadId → γ} {rY : Res} {m m' : Mem} {t : ThreadId}
    {ord : AtomicOrder} {old : BitVec 64}
    (hI : W.Inv G (rsum (W.st.cellsR m) rY) m) (hY : ∀ l, W.st.In l → rY.heap l = none)
    (hwi : W.ph (G t) = .wi) (ht : t < m.threads.size)
    (hmph : ∀ a, M.ph (W.set (G t) a) = M.ph (G t)) (hMt : (M.ph (G t)).held = true)
    (hg : M.ph (G t) ≠ .gone) (hnoW : ∀ u, (W.ph (G u)).isW = false) (hnr : W.nrd G m = 0)
    (hrest : RestStep W.st.In m m') (hok : W.st.Ok m' fun u => M.ph (G u) ≠ .gone)
    (hv : (W.st.hist m)[(W.st.hist m).size - 1]!.Val old)
    (hh : W.st.hist m' = (W.st.hist m).push
      (Word.rmwEnt m' t ord (W.st.hist m)[(W.st.hist m).size - 1]! (old + -1)))
    (hrel : ord.isRel = true)
    (hacq : VClock.le ((W.st.hist m).back!).relClock (m'.clocks[t]!) = true)
    (hfp : ∀ e ∈ m'.footprint, e ∈ m.footprint ∨ VClock.le e.clock (m'.clocks[t]!) = true) :
    ∃ rF rO, rY = rsum rF rO ∧ W.R (W.xs G) rF ∧ m'.Owns t rF.owned ∧
      FHeap.Disjoint rF.heap rO.heap ∧
      W.Inv (upd G t (W.set (G t) .wr)) (rsum (W.st.cellsR m') rO) m' ∧
      W.Moves G m rY (upd G t (W.set (G t) .wr)) m' rO := by
  have hGt : W.ph (upd G t (W.set (G t) .wr) t) = .wr := by rw [upd_self, W.ph_set]
  have hW := isW_mv (W := W) (t := t) (b := .wr) hnoW
  obtain ⟨-, hnorp, hwr₀, hnb⟩ := hI.noW hnoW
  have hnrd := nrd_keep (W := W) G m (t := t) (b := .wr) (by rw [hwi]; rfl)
  have hnwi : W.nwi (upd G t (W.set (G t) .wr)) m + 1 = W.nwi G m := by
    simpa [hwi, RwPh.isWi] using nwi_mv (W := W) G ht .wr
  have hwr : W.writing (upd G t (W.set (G t) .wr)) m = true := writing_of ht (by rw [hGt]; rfl)
  have hrd := hI.noRd hnr
  obtain ⟨rF, rO, rfl, hoff, hd, hfr₀, how⟩ := hI.restY hY
  refine ⟨rF, rO, rfl, hfr₀.2.1 hnb hnr,
    how.toThread (fun u hu => by rw [hrd u] at hu; cases hu) ht hg hacq hfp (hrest.clocks t)
      (Nat.le_of_eq hrest.bsize.symm), hd, ?_⟩
  have hnp : ¬ RwPosted W.ph (upd G t (W.set (G t) .wr)) := fun ⟨⟨u, hu⟩, _⟩ => by
    have := hW u (by rw [hu]; rfl)
    subst this; rw [hGt] at hu; cases hu
  obtain ⟨hI', hS'⟩ := hI.ofRmwMv (rF' := rnil) (b := .wr) ht hmph hrest hok hh hrel hfp
    ⟨by rw [hnrd]; exact hI.room.1, by have := hI.room.2; omega⟩
    (by rw [hnrd, hwr, hI.old hv, hwr₀, ← hnwi]; exact RwState.Family.enter_writer 31 1 _ _)
    (fun u v hu hv => by rw [hW u hu, hW v hv])
    (fun u hu => by rw [hW u hu, upd_self, hmph]; exact hMt)
    (fun _ _ => by rw [hnrd]; exact hnr)
    (fun u hu => absurd (ph_mv (·.isRp = true) hu).2 (hnorp u))
    (fun l hl => (hoff l hl).2) how (fun l _ => rnil_owned l) (fun _ => .inl rfl)
    ⟨fun _ => rfl, fun hb _ => absurd (.inl ⟨t, hGt⟩) hb, fun hb _ => absurd (.inl ⟨t, hGt⟩) hb⟩
    (fun ho => ho.mono (fun l h => absurd (rnil_owned l) h)
      (fun ⟨u, hu⟩ _ _ => by
        have := (ph_mv (·.isRd = true) hu).2
        rw [hrd u] at this; cases this))
  rw [rnil_rsum] at hI'
  exact ⟨hI', iff_of_false hnp (not_posted_noW hnoW), rF, rnil, rO, rfl, (rnil_rsum _).symm,
    ⟨hoff, hd, hfr₀⟩, hS'⟩

/-- **The writer leaves** (`unlock`'s `and ~1`, `wr → out`): the writing bit is cleared and the
resource `r` with `R` (at the current client parts) that `t` owns goes back to the rest
(`Owns.ofThread`); the free resource was empty (`Busy`). `r` is apart from the rest and the word
(the outer mutex's invariant, `FLock.Inv.giveRest`). -/
theorem Inv.giveW {G : ThreadId → γ} {rY r : Res} {m m' : Mem} {t : ThreadId}
    {ord : AtomicOrder} {old : BitVec 64}
    (hI : W.Inv G (rsum (W.st.cellsR m) rY) m) (hY : ∀ l, W.st.In l → rY.heap l = none)
    (hwr : W.ph (G t) = .wr) (ht : t < m.threads.size)
    (hmph : ∀ a, M.ph (W.set (G t) a) = M.ph (G t))
    (hR : W.R (W.xs G) r) (hown : m.Owns t r.excl)
    (hoffr : ∀ l, W.st.In l → r.heap l = none) (hdr : FHeap.Disjoint r.heap rY.heap)
    (hrest : RestStep W.st.In m m') (hok : W.st.Ok m' fun u => M.ph (G u) ≠ .gone)
    (hv : (W.st.hist m)[(W.st.hist m).size - 1]!.Val old)
    (hh : W.st.hist m' = (W.st.hist m).push
      (Word.rmwEnt m' t ord (W.st.hist m)[(W.st.hist m).size - 1]! (old &&& RwState.clearWriting)))
    (hrel : ord.isRel = true)
    (hfp : ∀ e ∈ m'.footprint, e ∈ m.footprint ∨ VClock.le e.clock (m'.clocks[t]!) = true) :
    W.Inv (upd G t (W.set (G t) .out)) (rsum (W.st.cellsR m') (rsum r rY)) m' ∧
      W.Moves G m rY (upd G t (W.set (G t) .out)) m' (rsum r rY) := by
  have hW : ∀ u, (W.ph (G u)).isW = true → u = t := fun u hu =>
    hI.one u t hu (by rw [hwr]; rfl)
  have hW' : ∀ u, (W.ph (upd G t (W.set (G t) .out) u)).isW = false := fun u => by
    cases h : (W.ph (upd G t (W.set (G t) .out) u)).isW
    · rfl
    · obtain ⟨e, hu⟩ := ph_mv (·.isW = true) h; exact absurd (hW u hu) e
  have hnrd := nrd_keep (W := W) G m (t := t) (b := .out) (by rw [hwr]; rfl)
  have hnwi := nwi_keep (W := W) G m (t := t) (b := .out) (by rw [hwr]; rfl)
  have hwr₀ : W.writing G m = true := writing_of ht (by rw [hwr]; rfl)
  have hwr' : W.writing (upd G t (W.set (G t) .out)) m = false := by simp [writing, hW']
  have hxs := xs_mv (W := W) G t .out
  have hnorp : ∀ u, (W.ph (G u)).isRp ≠ true := fun u hu => by
    obtain ⟨-, ⟨w, hw⟩, -⟩ := hI.rp u hu
    have := hW w (by rw [hw]; rfl)
    subst this; rw [hwr] at hw; cases hw
  have hnorp' : ∀ u, (W.ph (upd G t (W.set (G t) .out) u)).isRp ≠ true :=
    none_mv (·.isRp = true) hnorp
  have hnb' := not_busy_noW hW' hnorp'
  have h0 : W.nrd G m = 0 := hI.wr t hwr
  obtain ⟨rF, rO, rfl, hoff, hd, hfr₀, how⟩ := hI.restY hY
  have hrF : rF = rnil := hfr₀.1 (.inl ⟨t, hwr⟩)
  subst hrF
  have hnew : VClock.le (m'.clocks[t]!) ((W.st.hist m').back!).relClock = true := by
    rw [hh, Array.back!_push]; exact Word.rmwEnt_rel hrel
  rw [rnil_rsum] at hdr ⊢
  have hnp : ¬ RwPosted W.ph G := fun ⟨⟨u, hu⟩, _⟩ => by
    have := hW u (by rw [hu]; rfl)
    subst this; rw [hwr] at hu; cases hu
  refine (fun h => ⟨h.1, iff_of_false (not_posted_noW hW') hnp, rnil, r, rO, (rnil_rsum _).symm,
      rfl, ⟨hoff, hd, hfr₀⟩, h.2⟩)
    (hI.ofRmwMv (rF' := r) (b := .out) ht hmph hrest hok hh hrel hfp
    ⟨by rw [hnrd]; exact hI.room.1, by rw [hnwi]; exact hI.room.2⟩
    (by rw [hnrd, hnwi, hwr', hI.old hv, hwr₀]; exact RwState.Family.clear_writer 31 1 _ _)
    (hI.one_mv rfl) (hI.wm_mv rfl) (fun u hu => by have := hW' u; rw [hu] at this; cases this)
    (fun u hu => absurd hu (hnorp' u))
    (fun l hl => (hoff l hl).2) how
    (fun l hl => Res.owned_plain (W.R_plain _ _ hR).2 (hoffr l hl)) hdr
    ⟨fun hb => absurd hb hnb', fun _ _ => by rw [hxs]; exact hR,
      fun _ hn => absurd (by rw [hnrd]; exact h0) hn⟩
    (fun _ => Owns.ofThread hown
      (Res.excl_eq_erase (r := r) (by rw [(W.R_plain _ _ hR).2]; rfl)).2 hfp (hrest.clocks t)
      (Nat.le_of_eq hrest.bsize.symm) hnew))

/-- **A reader enters** (`lockSharedUncancelable`'s `+2^32`, `out → rd q H`: its weak CAS on the
fast path, whose success pushes the RMW's entry, `wp_wordWeakCas`; or its RMW under the outer
mutex). No thread holds the writing bit (`hnoW`: the fast path's old value has none,
`RwState.Family.read_guard`; on the slow path `t` holds the outer mutex, `Inv.wm`), so the
resource is free in the rest: `R` with no reader yet (then `H` is its heap and `f = 1`), else the
share `f` of the readers' heap `H`. `t` takes a part `q` of it and the rest keeps `f'`, with
`q + f' = f` (a split, `sheap_add`; from `R` after `EUpd.share_whole`). The room is
`lockShared_wp`'s. -/
theorem Inv.addR {G : ThreadId → γ} {rY : Res} {m m' : Mem} {t : ThreadId}
    {ord : AtomicOrder} {old : BitVec 64}
    (hI : W.Inv G (rsum (W.st.cellsR m) rY) m) (hY : ∀ l, W.st.In l → rY.heap l = none)
    (hout : W.ph (G t) = .out) (ht : t < m.threads.size)
    (hmph : ∀ a, M.ph (W.set (G t) a) = M.ph (G t))
    (hnoW : ∀ u, (W.ph (G u)).isW = false) (hroom : W.nrd G m + 1 < RwState.countBound)
    (hrest : RestStep W.st.In m m') (hok : W.st.Ok m' fun u => M.ph (G u) ≠ .gone)
    (hv : (W.st.hist m)[(W.st.hist m).size - 1]!.Val old)
    (hh : W.st.hist m' = (W.st.hist m).push (Word.rmwEnt m' t ord
      (W.st.hist m)[(W.st.hist m).size - 1]! (old + BitVec.ofNat 64 RwState.readerUnit)))
    (hrel : ord.isRel = true)
    (hfp : ∀ e ∈ m'.footprint, e ∈ m.footprint ∨ VClock.le e.clock (m'.clocks[t]!) = true) :
    ∃ rF rO H f, rY = rsum rF rO ∧ FHeap.Disjoint rF.heap rO.heap ∧ W.Owns G m rF ∧
      W.R (W.xs G) ⟨H, Know.none, Ghost.unit⟩ ∧ 0 < f.val ∧
      (W.nrd G m = 0 → rF = ⟨H, Know.none, Ghost.unit⟩ ∧ f = Frac.one) ∧
      (W.nrd G m ≠ 0 → rF = shareRes H f) ∧
      ∀ q f', 0 < q.val → 0 < f'.val → q.add f' = f →
        W.Inv (upd G t (W.set (G t) (.rd q H)))
          (rsum (W.st.cellsR m') (rsum (shareRes H f') rO)) m' ∧
        W.Moves G m rY (upd G t (W.set (G t) (.rd q H))) m' (rsum (shareRes H f') rO) := by
  obtain ⟨hnowr, hnorp, -, hnb⟩ := hI.noW hnoW
  obtain ⟨rF, rO, rfl, hoff, hdFO, hfr₀, how⟩ := hI.restY hY
  -- the free resource: `R` with no reader, else the readers' share
  obtain ⟨H, f, hR, hf, hsum, hall, hcase, hTo, hSh⟩ : ∃ H f,
      W.R (W.xs G) ⟨H, Know.none, Ghost.unit⟩ ∧ 0 < f.val ∧ f.val + W.fsum G m = 1 ∧
      (∀ u q' H', W.ph (G u) = .rd q' H' → H' = H ∧ 0 < q'.val) ∧
      ((W.nrd G m = 0 → rF = ⟨H, Know.none, Ghost.unit⟩ ∧ f = Frac.one) ∧
        (W.nrd G m ≠ 0 → rF = shareRes H f)) ∧
      (∀ l, H l ≠ none → rF.owned l ≠ none) ∧ (∀ l, rF.shared l ≠ none → H l ≠ none) := by
    by_cases h0 : W.nrd G m = 0
    · have hR := hfr₀.2.1 hnb h0
      have hrd := hI.noRd h0
      obtain ⟨hk, hg⟩ := W.R_plain _ _ hR
      obtain ⟨H, k, g⟩ := rF
      dsimp only at hk hg
      subst hk hg
      refine ⟨H, Frac.one, hR, by show (0 : Rat) < 1; decide,
        by rw [fsum_noRd hrd]; show (1 : Rat) + 0 = 1; grind, fun u q' H' hu => ?_,
        ⟨fun _ => ⟨rfl, rfl⟩, fun h => absurd h0 h⟩, fun l h => Res.owned_of_heap h,
        fun l h => (h ((Res.excl_eq_erase (r := ⟨H, Know.none, Ghost.unit⟩)).2 l)).elim⟩
      have := hrd u; rw [hu] at this; cases this
    · obtain ⟨H, f, hR, hf, hsum, hrF, hall⟩ := hfr₀.2.2 hnb h0
      subst hrF
      exact ⟨H, f, hR, hf, hsum, hall, ⟨fun h => absurd h h0, fun _ => rfl⟩,
        fun l h => (shareRes_owned hf).mpr h,
        fun l h => (shareRes_owned hf).mp (Res.owned_of_shared h)⟩
  refine ⟨rF, rO, H, f, rfl, hdFO, how, hR, hf, hcase.1, hcase.2, fun q f' hq hf' hqf => ?_⟩
  have hqf' : q.val + f'.val = f.val := congrArg Frac.val hqf
  have hGt : W.ph (upd G t (W.set (G t) (.rd q H)) t) = .rd q H := by rw [upd_self, W.ph_set]
  have hnrd : W.nrd (upd G t (W.set (G t) (.rd q H))) m = W.nrd G m + 1 := by
    simpa [hout, RwPh.isRd] using nrd_mv (W := W) G ht (.rd q H)
  have hnwi := nwi_keep (W := W) G m (t := t) (b := .rd q H) (by rw [hout]; rfl)
  have hwr := writing_mv (W := W) G m (t := t) (b := .rd q H) (by rw [hout]; rfl)
  have hfs : W.fsum (upd G t (W.set (G t) (.rd q H))) m = W.fsum G m + q.val := by
    have h := fsum_mv (W := W) G ht (.rd q H)
    rw [hout] at h
    simp only [RwPh.frac] at h
    have h0 : Frac.zero.val = 0 := rfl
    grind
  have hfle : f.val ≤ 1 := by
    have h0 : 0 ≤ W.fsum G m := ftot_nonneg _ _
    grind
  have hf'1 : f'.val < 1 := by grind
  have hxs := xs_mv (W := W) G t (.rd q H)
  have hnowr' : ∀ u, W.ph (upd G t (W.set (G t) (.rd q H)) u) ≠ .wr := none_mv (· = .wr) hnowr
  have hnorp' : ∀ u, (W.ph (upd G t (W.set (G t) (.rd q H)) u)).isRp ≠ true :=
    none_mv (·.isRp = true) hnorp
  have hnb' := not_busy_rd (m := m) hnowr' hnorp' (by rw [hnrd]; omega)
  refine (fun h => ⟨h.1, iff_of_false (not_posted_rd (u := t) (by rw [hGt]; rfl))
      (not_posted_noW hnoW), rF, shareRes H f', rO, rfl, rfl, ⟨hoff, hdFO, hfr₀⟩, h.2⟩)
    (hI.ofRmwMv (rF' := shareRes H f') (b := .rd q H) ht hmph hrest hok hh hrel hfp
    ⟨by rw [hnrd]; exact hroom, by rw [hnwi]; exact hI.room.2⟩
    (by rw [hnrd, hnwi, hwr, hI.old hv]; exact RwState.Family.add_reader 31 1 _ _ _)
    (hI.one_mv rfl) (hI.wm_mv rfl) (fun u hu => absurd hu (hnowr' u)) (fun u hu => absurd hu (hnorp' u))
    (fun l hl => (hoff l hl).2) how
    (fun l hl => Classical.byContradiction fun h =>
      hTo l ((shareRes_owned hf').mp h) (hoff l hl).1)
    (fun _ => .inl rfl)
    ⟨fun hb => absurd hb hnb', fun _ hn => absurd hn (by rw [hnrd]; omega),
      fun _ _ => ⟨H, f', by rw [hxs]; exact hR, hf', by rw [hfs]; grind, rfl,
        fun u q' H' hu => ?_⟩⟩
    (fun ho => ho.mono (fun l h => hTo l ((shareRes_owned hf').mp h))
      (fun _ l h => shareRes_shared hf' hf'1 (hSh l h))))
  by_cases e : u = t
  · subst e; rw [hGt] at hu; cases hu; exact ⟨rfl, hq⟩
  · rw [upd_ne _ _ e] at hu; exact hall u q' H' hu

/-- **A reader leaves** (`unlockShared`'s `-2^32`, from `rd q H`): its share `q` joins the readers'
share `f` of `H` in the rest (`sheap_add`; every reader's share is of `H`, `FreeRes`). The three
outcomes, by the old value (`RwState.Family.last_reader_guard`, `writing_guard`):
- other readers remain (`nrd ≠ 1`): `t` is `out`, the rest has the share `f + q`;
- `t` was the last reader and no writer is writing: `t` is `out`, `f + q = 1`, and the whole
  share is `R` in the rest again (`EUpd.unshare_whole`), apart from the rest of the rest;
- `t` was the last reader before a writer at `ww`: `t` is at `rp` and takes the share `f` too, to
  post the whole resource to the writer.

As the last reader `t` owns the rest's share `f` after the acquire (`Owns.toThread`: the other
readers' reads are before the release clock), so it may take it and join the whole (`wp_subR`). -/
theorem Inv.subR {G : ThreadId → γ} {rY : Res} {m m' : Mem} {t : ThreadId}
    {ord : AtomicOrder} {old : BitVec 64} {q : Frac} {H : FHeap}
    (hI : W.Inv G (rsum (W.st.cellsR m) rY) m) (hY : ∀ l, W.st.In l → rY.heap l = none)
    (hrd : W.ph (G t) = .rd q H) (ht : t < m.threads.size)
    (hmph : ∀ a, M.ph (W.set (G t) a) = M.ph (G t))
    (hrest : RestStep W.st.In m m') (hok : W.st.Ok m' fun u => M.ph (G u) ≠ .gone)
    (hv : (W.st.hist m)[(W.st.hist m).size - 1]!.Val old)
    (hh : W.st.hist m' = (W.st.hist m).push (Word.rmwEnt m' t ord
      (W.st.hist m)[(W.st.hist m).size - 1]! (old - BitVec.ofNat 64 RwState.readerUnit)))
    (hrel : ord.isRel = true)
    (hfp : ∀ e ∈ m'.footprint, e ∈ m.footprint ∨ VClock.le e.clock (m'.clocks[t]!) = true) :
    ∃ rO f, rY = rsum (shareRes H f) rO ∧ 0 < f.val ∧ W.R (W.xs G) ⟨H, Know.none, Ghost.unit⟩ ∧
      (W.nrd G m ≠ 1 → W.Inv (upd G t (W.set (G t) .out))
        (rsum (W.st.cellsR m') (rsum (shareRes H (f.add q)) rO)) m' ∧
        W.Moves G m rY (upd G t (W.set (G t) .out)) m' (rsum (shareRes H (f.add q)) rO)) ∧
      (W.nrd G m = 1 → f.add q = Frac.one) ∧
      (W.nrd G m = 1 → M.ph (G t) ≠ .gone →
        VClock.le ((W.st.hist m).back!).relClock (m'.clocks[t]!) = true →
        m'.Owns t (shareRes H f).owned) ∧
      (W.nrd G m = 1 → W.writing G m = false → FHeap.Disjoint H rO.heap →
        W.Inv (upd G t (W.set (G t) .out))
          (rsum (W.st.cellsR m') (rsum ⟨H, Know.none, Ghost.unit⟩ rO)) m' ∧
        W.Moves G m rY (upd G t (W.set (G t) .out)) m' (rsum ⟨H, Know.none, Ghost.unit⟩ rO)) ∧
      (W.nrd G m = 1 → W.writing G m = true →
        W.Inv (upd G t (W.set (G t) (.rp ⟨H, Know.none, Ghost.unit⟩)))
          (rsum (W.st.cellsR m') rO) m' ∧
        W.Moves G m rY (upd G t (W.set (G t) (.rp ⟨H, Know.none, Ghost.unit⟩))) m' rO) := by
  have hnr : W.nrd G m ≠ 0 := nrd_pos ht (by rw [hrd]; rfl)
  have hnowr : ∀ u, W.ph (G u) ≠ .wr := fun u hu => hnr (hI.wr u hu)
  have hnorp : ∀ u, (W.ph (G u)).isRp ≠ true := fun u hu => hnr (hI.rp u hu).1
  have hnp0 : ¬ RwPosted W.ph G := not_posted_rd (u := t) (by rw [hrd]; rfl)
  obtain ⟨rF, rO, rfl, hoff, hdF, hfr₀, how⟩ := hI.restY hY
  obtain ⟨H₀, f, hR, hf, hsum, hrF, hall⟩ := hfr₀.2.2 (not_busy_rd hnowr hnorp hnr) hnr
  obtain ⟨rfl, -⟩ := hall t q H hrd
  subst hrF
  have hoffH : ∀ l, W.st.In l → H l = none := fun l hl =>
    Classical.byContradiction fun h => (shareRes_owned hf).mpr h (hoff l hl).1
  have hfqv : (f.add q).val = f.val + q.val := rfl
  -- `t` leaves `rd` for a place outside the counts
  have hmv : ∀ b : RwPh, b.isRd = false → b.isWi = false → b.isW = false → b.frac.val = 0 →
      W.nrd (upd G t (W.set (G t) b)) m + 1 = W.nrd G m ∧
      W.nwi (upd G t (W.set (G t) b)) m = W.nwi G m ∧
      W.writing (upd G t (W.set (G t) b)) m = W.writing G m ∧
      W.fsum (upd G t (W.set (G t) b)) m + q.val = W.fsum G m := fun b h1 h2 h3 h4 => by
    have e1 := nrd_mv (W := W) G ht b
    have e2 := nwi_mv (W := W) G ht b
    have e3 := fsum_mv (W := W) G ht b
    rw [hrd, h1] at e1
    rw [hrd, h2] at e2
    rw [hrd, h4] at e3
    simp only [RwPh.frac] at e3
    refine ⟨by simpa [RwPh.isRd] using e1, by simpa [RwPh.isWi] using e2,
      writing_mv (W := W) G m (by rw [hrd, h3]; rfl), by grind⟩
  have hval : ∀ b : RwPh, W.nrd (upd G t (W.set (G t) b)) m + 1 = W.nrd G m →
      W.nwi (upd G t (W.set (G t) b)) m = W.nwi G m →
      W.writing (upd G t (W.set (G t) b)) m = W.writing G m →
      old - BitVec.ofNat 64 RwState.readerUnit = RwState.encode (W.nrd (upd G t (W.set (G t) b)) m)
        (W.nwi (upd G t (W.set (G t) b)) m) (W.writing (upd G t (W.set (G t) b)) m) :=
    fun b hn hw hg => by
      rw [hI.old hv, ← hn, hw, hg]; exact RwState.Family.sub_reader 31 1 _ _ _
  obtain ⟨hn1, hw1, hg1, hs1⟩ := hmv .out rfl rfl rfl rfl
  have hxs1 := xs_mv (W := W) G t .out
  have hex1 := ex_mv (W := W) (b := .out) ht hI.ex
  have hroom1 : W.nrd (upd G t (W.set (G t) .out)) m < RwState.countBound ∧
      W.nwi (upd G t (W.set (G t) .out)) m < RwState.countBound :=
    ⟨by have := hI.room.1; omega, by rw [hw1]; exact hI.room.2⟩
  -- out of the readers' code, no writer, and no last reader before one
  have hnb1 : (W.nrd G m = 1 → W.writing G m = false) →
      ¬ W.Busy (upd G t (W.set (G t) .out)) := fun h1 => by
    rintro (⟨u, hu⟩ | ⟨u, hu⟩ | ⟨⟨w, hw⟩, hall', -⟩)
    · exact hnowr u (ph_mv (· = .wr) hu).2
    · exact hnorp u (ph_mv (·.isRp = true) hu).2
    · have h0 : W.nrd (upd G t (W.set (G t) .out)) m = 0 := nrd_noRd hall'
      obtain ⟨-, hw⟩ := ph_mv (· = .ww) hw
      have hwx : W.writing G m = true :=
        writing_of (hI.ex w (by rw [hw]; nofun)) (by rw [hw]; rfl)
      rw [h1 (by omega)] at hwx; cases hwx
  -- with `t` the last reader, no reader is left after it
  have hlast : W.nrd G m = 1 →
      (∀ u, (W.ph (upd G t (W.set (G t) .out) u)).isRd = false) ∧ f.add q = Frac.one ∧
        ∀ u, (W.ph (G u)).isRd = true → u = t := fun h1 => by
    have hnoRd := noRd_of hex1 (by omega)
    refine ⟨hnoRd, Frac.eq ?_, fun u hu => Classical.byContradiction fun e => by
      have := hnoRd u; rw [upd_ne _ _ e, hu] at this; cases this⟩
    have := fsum_noRd hnoRd (m := m)
    show f.val + q.val = 1
    grind
  have hS0 : W.Split G m (shareRes H f) rO := ⟨hoff, hdF, hfr₀⟩
  refine ⟨rO, f, rfl, hf, hR, fun hA => ?_, fun h1 => (hlast h1).2.1,
    fun h1 hg hacq => how.toThread (hlast h1).2.2 ht hg hacq hfp (hrest.clocks t)
      (Nat.le_of_eq hrest.bsize.symm), fun h1 hwf hdH => ?_, fun h1 hwt => ?_⟩
  · -- other readers remain: the joined share stays in the rest
    have hfq : 0 < (f.add q).val := by rw [hfqv]; have := q.nonneg; grind
    refine (fun h => ⟨h.1, iff_of_false (not_posted_nrd (m := m) (by omega)) hnp0, shareRes H f,
        shareRes H (f.add q), rO, rfl, rfl, hS0, h.2⟩)
      (hI.ofRmwMv (rF' := shareRes H (f.add q)) (b := .out) ht hmph hrest hok hh hrel hfp
      hroom1 (hval .out hn1 hw1 hg1) (hI.one_mv rfl) (hI.wm_mv rfl)
      (fun u hu => absurd (ph_mv (· = .wr) hu).2 (hnowr u))
      (fun u hu => absurd (ph_mv (·.isRp = true) hu).2 (hnorp u))
      (fun l hl => (hoff l hl).2) how
      (fun l hl => Classical.byContradiction fun h => (shareRes_owned hfq).mp h (hoffH l hl))
      (fun _ => .inl rfl)
      ⟨fun hb => absurd hb (hnb1 fun h => absurd h hA),
        fun _ hn => absurd (by omega : W.nrd G m = 1) hA,
        fun _ _ => ⟨H, f.add q, by rw [hxs1]; exact hR, hfq, by rw [hfqv]; grind, rfl,
          fun u q' H' hu => hall u q' H' (ph_mv (· = .rd q' H') hu).2⟩⟩
      (fun ho => ho.mono (fun l h => (shareRes_owned hf).mpr ((shareRes_owned hfq).mp h))
        (fun ⟨u, hu⟩ l h => shareRes_shared hfq ?_
          ((shareRes_owned hf).mp (Res.owned_of_shared h)))))
    -- a reader is left, with a positive share
    have hpos : 0 < W.fsum (upd G t (W.set (G t) .out)) m := by
      cases e : W.ph (upd G t (W.set (G t) .out) u) <;> rw [e] at hu <;> try cases hu
      rename_i q' H'
      exact fsum_pos (hex1 u (by rw [e]; nofun)) e (hall u q' H' (ph_mv (· = .rd q' H') e).2).2
    grind
  · -- the last reader with no writer: the whole share is `R` in the rest
    obtain ⟨hnoRd, hone1, -⟩ := hlast h1
    have hnp : ¬ RwPosted W.ph (upd G t (W.set (G t) .out)) := fun ⟨⟨w, hw⟩, _⟩ => by
      obtain ⟨-, hw⟩ := ph_mv (· = .ww) hw
      have := writing_of (hI.ex w (by rw [hw]; nofun)) (by rw [hw]; rfl)
      rw [hwf] at this; cases this
    refine (fun h => ⟨h.1, iff_of_false hnp hnp0, shareRes H f, ⟨H, Know.none, Ghost.unit⟩, rO,
        rfl, rfl, hS0, h.2⟩)
      (hI.ofRmwMv (rF' := ⟨H, Know.none, Ghost.unit⟩) (b := .out) ht hmph hrest hok hh hrel
      hfp hroom1 (hval .out hn1 hw1 hg1) (hI.one_mv rfl) (hI.wm_mv rfl)
      (fun u hu => absurd (ph_mv (· = .wr) hu).2 (hnowr u))
      (fun u hu => absurd (ph_mv (·.isRp = true) hu).2 (hnorp u))
      (fun l hl => (hoff l hl).2) how (fun l hl => Res.owned_plain rfl (hoffH l hl)) hdH
      ⟨fun hb => absurd hb (hnb1 fun _ => hwf), fun _ _ => by rw [hxs1]; exact hR,
        fun _ hn => absurd (by omega) hn⟩
      (fun ho => ho.mono
        (fun l h => (shareRes_owned hf).mpr fun e => h (Res.owned_plain rfl e))
        (fun ⟨u, hu⟩ => absurd hu (by rw [hnoRd u]; decide))))
  · -- the last reader before a writer: `t` takes the free share to post the whole resource
    obtain ⟨-, -, honly⟩ := hlast h1
    obtain ⟨hn2, hw2, hg2, -⟩ := hmv (.rp ⟨H, Know.none, Ghost.unit⟩) rfl rfl rfl rfl
    have hGt : (W.ph (upd G t (W.set (G t) (.rp ⟨H, Know.none, Ghost.unit⟩)) t)).isRp = true := by
      rw [upd_self, W.ph_set]; rfl
    have h0 : W.nrd (upd G t (W.set (G t) (.rp ⟨H, Know.none, Ghost.unit⟩))) m = 0 := by omega
    obtain ⟨hI', hS'⟩ := hI.ofRmwMv (rF' := rnil) (b := .rp ⟨H, Know.none, Ghost.unit⟩) ht hmph hrest hok hh
      hrel hfp
      ⟨by rw [h0]; exact Nat.two_pow_pos _, by rw [hw2]; exact hI.room.2⟩
      (hval _ hn2 hw2 hg2) (hI.one_mv rfl) (hI.wm_mv rfl) (fun _ _ => h0)
      (fun u hu => by
        have hut : u = t := eq_mv (·.isRp = true) hnorp u hu
        obtain ⟨w, -, hw⟩ := List.any_eq_true.mp hwt
        have hww : W.ph (G w) = .ww := by
          cases e : W.ph (G w) <;> rw [e] at hw <;>
            first | rfl | exact absurd e (hnowr w) | cases hw
        have hwt' : w ≠ t := fun e => by subst e; rw [hrd] at hww; cases hww
        exact ⟨h0, ⟨w, by rw [upd_ne _ _ hwt']; exact hww⟩, fun v hv => by
          rw [hut]
          exact eq_mv (·.isRp = true) hnorp v hv⟩)
      (fun l hl => (hoff l hl).2) how (fun l _ => rnil_owned l) (fun _ => .inl rfl)
      ⟨fun _ => rfl, fun hb _ => absurd (.inr (.inl ⟨t, hGt⟩)) hb,
        fun hb _ => absurd (.inr (.inl ⟨t, hGt⟩)) hb⟩
      (fun ho => ho.mono (fun l h => absurd (rnil_owned l) h)
        (fun ⟨u, hu⟩ => by
          obtain ⟨e, hu⟩ := ph_mv (·.isRd = true) hu
          exact absurd (honly u hu) e))
      (fun r h => by cases h; exact hR)
    rw [rnil_rsum] at hI'
    exact ⟨hI', iff_of_false (not_posted_rp hGt) hnp0, shareRes H f, rnil, rO, rfl,
      (rnil_rsum _).symm, hS0, hS'⟩

/-! ## The invariant over the semaphore's take and give

The writer's take (`ww → wr`) and the last reader's give (`rp → out`) at the semaphore change no
memory the rwlock's invariant reads and leave the resource away from its rest (`Busy`) before and
after, so the free resource stays `rnil` (`FreeRes`): only the places move (`FRw.Fits`' `utake`
and `upost`, at the client's base rest). -/

/-- **A relabel of the places while the resource is away** (`Busy` before and after): each thread
keeps whether it is a reader, a pending writer and the writing bit's holder, no thread enters the
rwlock's code, the outer mutex's places stay, a writer at `wr` after it has no reader, and no
thread is at `rp` after it (the free resource is `rnil`, so the invariant reads no share and no
client part). -/
theorem Inv.relabelBusy {G G' : ThreadId → γ} {rX : Res} {m : Mem} (hI : W.Inv G rX m)
    (hrd : ∀ u, (W.ph (G' u)).isRd = (W.ph (G u)).isRd)
    (hwi : ∀ u, (W.ph (G' u)).isWi = (W.ph (G u)).isWi)
    (hw : ∀ u, (W.ph (G' u)).isW = (W.ph (G u)).isW)
    (hex : ∀ u, W.ph (G' u) ≠ .out → W.ph (G u) ≠ .out) (hm : ∀ u, M.ph (G' u) = M.ph (G u))
    (hwr : ∀ u, W.ph (G' u) = .wr → W.nrd G m = 0) (hnrp : ∀ u, (W.ph (G' u)).isRp = false)
    (hb : W.Busy G) (hb' : W.Busy G') : W.Inv G' rX m := by
  have hpl : M.pl G' = M.pl G := funext hm
  have hnrd : W.nrd G' m = W.nrd G m := by simp only [nrd, hrd]
  have hnwi : W.nwi G' m = W.nwi G m := by simp only [nwi, hwi]
  have hwrt : W.writing G' m = W.writing G m := by simp only [writing, hw]
  obtain ⟨rF, rO, he, hoff, hd, hfr₀, how⟩ := hI.rest
  obtain rfl : rF = rnil := hfr₀.1 hb
  exact {
    ok := by simp only [hm]; exact hI.ok
    ex := fun u h => hI.ex u (hex u h)
    room := by rw [hnrd, hnwi]; exact hI.room
    word := by rw [hnrd, hnwi, hwrt]; exact hI.word
    msgs := hI.msgs
    one := fun u v hu hv => hI.one u v (by rwa [← hw u]) (by rwa [← hw v])
    wm := fun u hu => by rw [hm u]; exact hI.wm u (by rwa [← hw u])
    wr := fun u hu => by rw [hnrd]; exact hwr u hu
    rp := fun u hu => by rw [hnrp u] at hu; cases hu
    rpR := fun u r hu => by have := hnrp u; rw [hu] at this; cases this
    rest := ⟨rnil, rO, he, hoff, hd,
      ⟨fun _ => rfl, fun h => absurd hb' h, fun h => absurd hb' h⟩,
      by simpa only [Owns, hpl, hrd] using how⟩ }

/-- **The writer's take at the semaphore** (`FRw.Fits.utake`, `ww → wr` while the resource is
posted): `t` moves from `g` at `ww` to `g'` at `wr` with the same outer-mutex place (its part
gains the posted resource, which the invariant does not read). -/
theorem Inv.take {G : ThreadId → γ} {rX : Res} {m : Mem} {t : ThreadId} {g g' : γ}
    (hI : W.Inv (upd G t g) rX m) (hpost : RwPosted W.ph (upd G t g)) (hww : W.ph g = .ww)
    (hwr : W.ph g' = .wr) (hM : M.ph g' = M.ph g) : W.Inv (upd G t g') rX m := by
  -- a property of the places that `ww` and `wr` share holds after the move as before it
  have hph : ∀ {α : Type} (p : RwPh → α), p .wr = p .ww →
      ∀ u, p (W.ph (upd G t g' u)) = p (W.ph (upd G t g u)) :=
    fun p h => congrFun (upd_map (fun g => p (W.ph g)) G t (by rw [hwr, hww]; exact h))
  refine hI.relabelBusy (hph RwPh.isRd rfl) (hph RwPh.isWi rfl) (hph RwPh.isW rfl)
    (fun u h => ?_) (congrFun (upd_map M.ph G t hM)) (fun _ _ => nrd_noRd hpost.2.1)
    (fun u => by rw [hph RwPh.isRp rfl u]; exact hpost.2.2 u) (.inr (.inr hpost))
    (.inl ⟨t, by rw [upd_self]; exact hwr⟩)
  by_cases e : u = t
  · subst e; rw [upd_self, hww]; nofun
  · rwa [upd_ne _ _ e] at h ⊢

/-- **The last reader's give at the semaphore** (`FRw.Fits.upost`, `rp → out`): `t` moves from
`g` at `rp` to `g'` at `out` with the same outer-mutex place (its part has given
the whole resource to the pool, which the invariant does not read). The resource is then posted to
the writer at `ww` (`Inv.rp`: no reader is left). -/
theorem Inv.post {G : ThreadId → γ} {rX : Res} {m : Mem} {t : ThreadId} {g g' : γ}
    (hI : W.Inv (upd G t g) rX m) (hrp : (W.ph g).isRp = true) (hout : W.ph g' = .out)
    (hM : M.ph g' = M.ph g) : W.Inv (upd G t g') rX m ∧ RwPosted W.ph (upd G t g') := by
  have hrpt : (W.ph (upd G t g t)).isRp = true := by rw [upd_self]; exact hrp
  obtain ⟨h0, ⟨w, hw⟩, honly⟩ := hI.rp t hrpt
  obtain ⟨r, hr⟩ : ∃ r, W.ph g = .rp r := by
    cases e : W.ph g <;> rw [e] at hrp <;> first | exact ⟨_, rfl⟩ | cases hrp
  have hph : ∀ {α : Type} (p : RwPh → α), p .out = p (.rp r) →
      ∀ u, p (W.ph (upd G t g' u)) = p (W.ph (upd G t g u)) :=
    fun p h => congrFun (upd_map (fun g => p (W.ph g)) G t (by rw [hout, hr]; exact h))
  have hwt : w ≠ t := fun e => by subst e; rw [upd_self, hr] at hw; cases hw
  have hrd := hph RwPh.isRd rfl
  have hnrp : ∀ u, (W.ph (upd G t g' u)).isRp = false := fun u => by
    by_cases e : u = t
    · subst e; rw [upd_self, hout]; rfl
    · rw [upd_ne _ _ e]
      cases h : (W.ph (G u)).isRp
      · rfl
      · exact absurd (honly u (by rw [upd_ne _ _ e]; exact h)) e
  have hpost : RwPosted W.ph (upd G t g') :=
    ⟨⟨w, by rwa [upd_ne _ _ hwt] at hw ⊢⟩, fun u => by rw [hrd u]; exact hI.noRd h0 u, hnrp⟩
  refine ⟨hI.relabelBusy hrd (hph RwPh.isWi rfl) (hph RwPh.isW rfl)
    (fun u h => ?_) (congrFun (upd_map M.ph G t hM)) (fun _ _ => h0) hnrp
    (.inr (.inl ⟨t, hrpt⟩)) (.inr (.inr hpost)), hpost⟩
  by_cases e : u = t
  · subst e; rw [upd_self, hr]; nofun
  · rwa [upd_ne _ _ e] at h ⊢

/-! ## The protocol's facts for every implementation -/

section Proto

variable {Tgt : Type} {P : Proto Tgt γ} {UM US : (ThreadId → γ) → Res → Mem → Prop}
  {okM okS : γ → Prop}

/-- **The state word lies in the outer mutex's rest** (`Word.InRest`, for the generic word rules
at `M`: `FLock.wp_wordLoad`, `wp_wordRmw`, `wp_wordWeakCas`), live for the threads not gone from
`M` (`Inv.ok`, `Inv.rest`). -/
theorem Fits.inRest (hW : W.Fits P UM US okM okS) :
    W.st.InRest UM fun g => M.ph g ≠ .gone := by
  intro G rX m hU
  have hI : W.Inv G rX m := hW.m.sub G rX m hU
  obtain ⟨rF, rO, he, hoff, -⟩ := hI.rest
  refine ⟨hI.ok, rsum rF rO, he, fun l hl => ?_⟩
  show (rF.heap ∪ rO.heap) l = none
  rw [FHeap.union_apply, Res.heap_of_owned (hoff l hl).1, (hoff l hl).2]
  rfl

/-- **The writer's nap** before its semaphore wait (`FLock.Fits.nap` at the outer mutex, with
`mnap`). -/
theorem Fits.napW (hW : W.Fits P UM US okM okS) {G : ThreadId → γ} {m : Mem} {t : ThreadId}
    {g : γ} (hw : W.ph g = .ww) (hl : L.ph g = .out) (hg : M.ph g = .holds)
    (hi : P.inv (upd G t g) m) : P.inv (upd G t (M.set g .holdsAway (M.held g))) m :=
  FLock.Fits.nap hW.m hg hi fun rX hU hI => hW.mnap G rX m t g hw hl hg hU hI

/-- **The writer's unnap** after its semaphore wait (`FLock.Fits.unnap` at the outer mutex, with
`munnap`), at `wr` after the take: out of the semaphore's mutex's code, the writer is not in the
futex queue (`LockWord.WInv.notQ` in the semaphore's mutex's view of the same invariant). -/
theorem Fits.unnapW (hW : W.Fits P UM US okM okS) {G : ThreadId → γ} {m : Mem} {t : ThreadId}
    {g : γ} (hw : W.ph g = .wr) (hl : L.ph g = .out) (hg : M.ph g = .holdsAway)
    (hi : P.inv (upd G t g) m) : P.inv (upd G t (M.set g .holds (M.held g))) m := by
  obtain ⟨rX, hL, -⟩ := (hW.s.inv _ _).mp hi
  exact FLock.Fits.unnap hW.m hg hi (hL.notQ_outHolds (by rw [upd_self]; exact .inl hl))
    fun rX hU hI => hW.munnap G rX m t g hw hl hg hU hI

/-- **Away from the semaphore's mutex** before a call of the outer mutex (`FLock.Fits.goAway` at
the semaphore's mutex, with `laway`). -/
theorem Fits.lAway (hW : W.Fits P UM US okM okS) {G : ThreadId → γ} {m : Mem} {t : ThreadId}
    {g : γ} (hl : L.ph g = .out) (hm : M.ph g = .out ∨ M.ph g = .holds)
    (hi : P.inv (upd G t g) m) : P.inv (upd G t (L.set g .away rnil)) m :=
  FLock.Fits.goAway hW.s.toFits hl hi fun rX hU hw => hW.laway G rX m t g hl hm hU hw

/-- **Back at the semaphore's mutex** after a call of the outer mutex (`FLock.Fits.unaway`, with
`lunaway`): out of the outer mutex's futex wait, the thread is not in the futex queue. -/
theorem Fits.lUnaway (hW : W.Fits P UM US okM okS) {G : ThreadId → γ} {m : Mem} {t : ThreadId}
    {g : γ} (hl : L.ph g = .away) (hm : M.ph g = .out ∨ M.ph g = .holds)
    (hi : P.inv (upd G t g) m) : P.inv (upd G t (L.set g .out rnil)) m := by
  obtain ⟨rX, hM, -⟩ := (hW.m.inv _ _).mp hi
  exact FLock.Fits.unaway hW.s.toFits hl hi (hM.notQ_outHolds (by rw [upd_self]; exact hm))
    fun rX hU hw => hW.lunaway G rX m t g hl hm hU hw

/-- **Away from the outer mutex** before the last reader's post at the semaphore
(`FLock.Fits.goAway` at the outer mutex, with `maway`). -/
theorem Fits.mAway (hW : W.Fits P UM US okM okS) {G : ThreadId → γ} {m : Mem} {t : ThreadId}
    {g : γ} (hm : M.ph g = .out) (hl : L.ph g = .out)
    (hi : P.inv (upd G t g) m) : P.inv (upd G t (M.set g .away rnil)) m :=
  FLock.Fits.goAway hW.m hm hi fun rX hU hw => hW.maway G rX m t g hm hl hU hw

/-- **Back at the outer mutex** after the post (`FLock.Fits.unaway`, with `munaway`): out of the
semaphore's mutex's code, the thread is not in the futex queue. -/
theorem Fits.mUnaway (hW : W.Fits P UM US okM okS) {G : ThreadId → γ} {m : Mem} {t : ThreadId}
    {g : γ} (hm : M.ph g = .away) (hl : L.ph g = .out)
    (hi : P.inv (upd G t g) m) : P.inv (upd G t (M.set g .out rnil)) m := by
  obtain ⟨rX, hL, -⟩ := (hW.s.inv _ _).mp hi
  exact FLock.Fits.unaway hW.m hm hi (hL.notQ_outHolds (by rw [upd_self]; exact .inl hl))
    fun rX hU hw => hW.munaway G rX m t g hm hl hU hw

/-- The semaphore's `ok` after the relabel `away` from the outer mutex (`Fits.mAway`). -/
theorem Fits.okS_away (hW : W.Fits P UM US okM okS) {g : γ} (h : okS g) :
    okS (M.set g .away rnil) ∧ (M.ph (M.set g .away rnil) = .away ∨
      M.ph (M.set g .away rnil) = .holdsAway) :=
  ⟨(hW.okS_m _ _ _).mpr h, .inl (M.ph_set _ _ _)⟩

/-- **Back at the semaphore's mutex after a call of the outer mutex** (`Fits.lUnaway`): the
relabel back gives the exact ghost value of the call's post (`FLock.Pair.set_around`). -/
theorem Fits.lBack (hW : W.Fits P UM US okM okS) {G : ThreadId → γ} {m : Mem} {t : ThreadId}
    {g : γ} {q : LPh} {h : Res} (hl : L.ph g = .out) (hlh : L.held g = rnil)
    (hq : q = .out ∨ q = .holds) (hi : P.inv (upd G t (M.set (L.set g .away rnil) q h)) m) :
    P.inv (upd G t (M.set g q h)) m := by
  have := hW.lUnaway (by rw [W.pair.ph_ab, L.ph_set]) (by rw [M.ph_set]; exact hq) hi
  rwa [W.pair.set_around hl hlh] at this

/-- **A step of the rwlock's own code keeps the protocol** (`FLock.Fits.kstep` at `Step`): the
step's facts, given the rwlock's invariant before it (`Fits.sub`). -/
theorem Fits.wstep (hW : W.Fits P UM US okM okS) {t : ThreadId} {G G' : ThreadId → γ}
    {rX rX' : Res} {m m' : Mem} (hU : UM G rX m)
    (hs : W.Inv G rX m → W.Step t G rX m G' rX' m') : P.inv G' m' :=
  have hst := hs (hW.m.sub G rX m hU)
  (hW.m.inv G' m').mpr ⟨rX', hst.2.2.1, hW.m.kstep t G rX m G' rX' m' hst hU⟩

/-- The rwlock's place is set by the primitive's place, the semaphore's kept. -/
theorem prim_set (g : γ) (a : RwPh) : W.prim.pl.set g (a, S.place.ph g) = W.set g a := by
  show W.set (S.place.set g (S.place.ph g)) a = W.set g a
  rw [S.place.set_self]

/-- The rwlock's place is not the outer mutex's. -/
theorem Fits.mph (hW : W.Fits P UM US okM okS) (g : γ) (a : RwPh) : M.ph (W.set g a) = M.ph g := by
  rw [← prim_set, hW.m.lph]

/-- The rwlock's place is not the outer mutex's part (nor the semaphore's mutex's: `Pair.part`). -/
theorem Fits.mpart (hW : W.Fits P UM US okM okS) (g : γ) (a : RwPh) :
    M.part (W.set g a) = M.part g := by
  rw [← prim_set, hW.m.lpart]

/-- **The rwlock's field pointers** (`&rw.semaphore` at `+ 8`, `&rw.mutex` at `+ 32`, and any
offset up to the outer mutex): the outer mutex's block is live and holds them (`LockWord.BlkOk`),
and the state word's offset is a byte offset of that block. -/
theorem Fits.projW (hW : W.Fits P UM US okM okS) {G : ThreadId → γ} {m : Mem} (hi : P.inv G m)
    {k : Int} (h0 : 0 ≤ k) (hk : k ≤ 32) :
    (ptrProject W.st.ptr (·.add k)).run m = pure (W.st.ptr.add k, m) := by
  obtain ⟨rX, hM, -⟩ := (hW.m.inv G m).mp hi
  have := W.hasWord
  obtain ⟨blk, hblk, -, hsz, -⟩ := hM.w.blk
  have hb := congrArg Ptr.block W.ptr_m
  have ho := congrArg Ptr.off W.ptr_m
  rw [← W.ptr_st] at hb ho
  simp only [LockWord.ptr, Word.ptr, Ptr.add] at hb ho
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  exact ptrProject_block_run hblk (by simp only [Word.ptr]; exact hb.symm)
    (by simp only [Word.ptr]; omega) (by simp only [Word.ptr]; omega)

/-- **An atomic op at the state word moves `t` to `a`** (`Fits.wstep` with the facts of the word
rules at `M`, `FLock.wp_wordRmw`, `wp_wordWeakCas`, `wp_wordLoad`): the outer mutex's invariant
before (the stop's) and after the op, the op's rest step, and the rwlock's invariant after it with
`t` at `a`. The op may move the free resource between the rest (`rF` to `rF'`, the rest of the
rest `rO` kept) and `t`'s part (`g` to `g₁`, which keeps `t`'s client part and its places and held
resources in the locks' code: `M.setPart`); the outer mutex's invariant after it is at `g₁`
(`FLock.Inv.takeRest`, `giveRest`). The rwlock's invariant after it may be given at `g` (an op
lemma's `upd G₁ t (W.set (G₁ t) a)`): it does not read the part (`Inv.congr`). The other facts of
`Step` hold at once. -/
theorem Fits.atWord (hW : W.Fits P UM US okM okS) {t : ThreadId} {G₁ : ThreadId → γ} {g g₁ : γ}
    {a : RwPh} {rY rY' : Res} {m₁ m' : Mem} (hg₁ : G₁ t = g) (hc₁ : m₁.current = t)
    (hU : UM G₁ (rsum (W.st.cellsR m₁) rY) m₁) (hiL : M.Inv G₁ (rsum (W.st.cellsR m₁) rY) m₁)
    (hrest : RestStep W.st.In m₁ m')
    (hA : ∀ hF : Heap, (∀ x, W.st.o ≤ x → x < W.st.o + 8 → hF (W.st.b, x) = none) →
      FStepIn hF m₁ m')
    (hL : M.Inv (upd G₁ t g₁) (rsum (W.st.cellsR m') rY') m')
    (hg : W.x g₁ = W.x g ∧ M.ph g₁ = M.ph g ∧ M.held g₁ = M.held g ∧ L.ph g₁ = L.ph g ∧
      L.held g₁ = L.held g ∧ S.place.ph g₁ = S.place.ph g)
    (hsc : S.place.ph g = (.out, .out)) (hmo : M.ph g = .out ∨ M.ph g = .holds)
    (hrd : ∀ q H, a = .rd q H → W.ph g = .rd q H ∨ W.ph g = .out)
    (hI : W.Inv G₁ (rsum (W.st.cellsR m₁) rY) m₁ →
      W.Inv (upd G₁ t (W.set g a)) (rsum (W.st.cellsR m') rY') m' ∧
        W.Moves G₁ m₁ rY (upd G₁ t (W.set g a)) m' rY') :
    P.inv (upd G₁ t (W.set g₁ a)) m' := by
  obtain ⟨hx, hmp, hmh, hlp, hlh, hsp⟩ := hg
  have hM : M.Inv (upd G₁ t (W.set g₁ a)) (rsum (W.st.cellsR m') rY') m' := by
    have := hW.m.relabelK (G := G₁) (t := t) (g := g₁) (a, S.place.ph g₁) hL
    rwa [prim_set] at this
  have hu {β : Type} (f : γ → β) (hf : f (W.set g₁ a) = f (W.set g a)) (u : ThreadId) :
      f (upd G₁ t (W.set g₁ a) u) = f (upd G₁ t (W.set g a) u) := by
    by_cases e : u = t
    · subst e; rw [upd_self, upd_self, hf]
    · rw [upd_ne _ _ e, upd_ne _ _ e]
  have hph := hu W.ph (by rw [W.ph_set, W.ph_set])
  have hxu := hu W.x (by rw [W.x_set, W.x_set, hx])
  refine hW.wstep (t := t) (rX' := rsum (W.st.cellsR m') rY') hU fun hI₁ => ?_
  obtain ⟨hI₂, hMv⟩ := hI hI₁
  obtain ⟨hpost, rF, rF', rO, he, he', hs, hs'⟩ := hMv.congr hph hxu
  refine ⟨hiL, hI₁, hM, hI₂.congr hph (hu M.ph (by rw [hW.mph, hW.mph, hmp])) hxu, hc₁,
    ⟨hrest, fun hF h => hA hF fun x h1 h2 => h _ ⟨rfl, h1, h2⟩⟩,
    fun u hu => upd_ne _ _ hu, fun u => ?_, ?_, ?_, ?_, ?_, ?_, by rw [hg₁]; exact hsc,
    by rw [hg₁]; exact hmo,
    fun q H h => by rw [upd_self, W.ph_set] at h; rw [hg₁]; exact hrd q H h, hpost,
    rF, rF', rO, by rw [he], by rw [he'], hs, hs'⟩
  · by_cases e : u = t
    · subst e; rw [upd_self, W.x_set, hg₁, hx]
    · rw [upd_ne _ _ e]
  · rw [upd_self, hg₁, ← prim_set, hW.m.lph, hmp]
  · rw [upd_self, hg₁, ← prim_set, hW.m.lheld, hmh]
  · rw [upd_self, hg₁, W.lph, hlp]
  · rw [upd_self, hg₁, W.lheld, hlh]
  · rw [upd_self, hg₁, W.sp_ph, hsp]

/-- A move of a resource between `t`'s part and the rest (`M.setPart`) keeps what `Fits.atWord`
asks to stay. -/
theorem Fits.setPart_keeps (hW : W.Fits P UM US okM okS) (g : γ) (r : Res) :
    W.x (M.setPart g r) = W.x g ∧ M.ph (M.setPart g r) = M.ph g ∧
      M.held (M.setPart g r) = M.held g ∧ L.ph (M.setPart g r) = L.ph g ∧
      L.held (M.setPart g r) = L.held g ∧ S.place.ph (M.setPart g r) = S.place.ph g := by
  exact ⟨W.x_part g r, M.ph_setPart g r, M.held_setPart g r,
    by rw [W.pair.setPart, L.ph_setPart], by rw [W.pair.setPart, L.held_setPart],
    by rw [W.pair.setPart]; exact hW.s.ph_part g r⟩

/-- **An atomic op at the word that moves no resource** (`Fits.atWord` with `t`'s part and the
rest kept). -/
theorem Fits.atWord_keep (hW : W.Fits P UM US okM okS) {t : ThreadId} {G₁ : ThreadId → γ} {g : γ}
    {a : RwPh} {rY : Res} {m₁ m' : Mem} (hg₁ : G₁ t = g) (hc₁ : m₁.current = t)
    (hU : UM G₁ (rsum (W.st.cellsR m₁) rY) m₁) (hiL : M.Inv G₁ (rsum (W.st.cellsR m₁) rY) m₁)
    (hrest : RestStep W.st.In m₁ m')
    (hA : ∀ hF : Heap, (∀ x, W.st.o ≤ x → x < W.st.o + 8 → hF (W.st.b, x) = none) →
      FStepIn hF m₁ m')
    (hL : M.Inv G₁ (rsum (W.st.cellsR m') rY) m') (hsc : S.place.ph g = (.out, .out))
    (hmo : M.ph g = .out ∨ M.ph g = .holds)
    (hrd : ∀ q H, a = .rd q H → W.ph g = .rd q H ∨ W.ph g = .out)
    (hI : W.Inv G₁ (rsum (W.st.cellsR m₁) rY) m₁ →
      W.Inv (upd G₁ t (W.set g a)) (rsum (W.st.cellsR m') rY) m' ∧
        W.Moves G₁ m₁ rY (upd G₁ t (W.set g a)) m' rY) :
    P.inv (upd G₁ t (W.set g a)) m' :=
  hW.atWord hg₁ hc₁ hU hiL hrest hA (by rw [← hg₁, upd_same]; exact hL)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hsc hmo hrd hI

/-! ## The rules of the ops at the state word

Each rule is the generic word rule at the outer mutex (`FLock.wp_wordRmw`, `wp_wordLoad`, with
`Fits.inRest`), whose continuation moves `t` with `Fits.atWord` and the op's lemma of the
invariant (`Inv.giveW`, …). The code's literal operand is the rule's `v`, with its meaning a
default premise (`by decide`). Each rule takes `t`'s place at the outer mutex, out of its code or
holding it (`hmo`, or `hmh` where the op runs under it: `Step`). -/

variable {σ : Type} {s : σ} {G : ThreadId → γ} {m : Mem} {n : Nat} {t : ThreadId} {g : γ}

/-- Out of the outer mutex's code or holding it, a thread has not ended. -/
theorem not_gone {g : γ} (h : M.ph g = .out ∨ M.ph g = .holds) : M.ph g ≠ .gone := by
  rcases h with h | h <;> rw [h] <;> nofun

/-- The facts of an RMW by `t` at the word that every op lemma takes: its rest step and its new
accesses, before `t`'s new clock (`Word.atomicRmw_rest`, `Word.atomicRmw_fpNew`). -/
theorem rmwFacts {A : ThreadId → Prop} {m₁ m' : Mem} {c : Nat} {op : RmwOp} {signed : Bool}
    {ord : AtomicOrder} {v old : BitVec 64} (hw : W.st.Ok m₁ A) (hAt : A t)
    (hc₁ : m₁.current = t) (hct : t < m₁.clocks.size) (hcs : m₁.clocks.size = m₁.threads.size)
    (hr : ((atomicRmwAt c op signed ord 8 W.st.ptr v).run m₁).run = some (.ok (old, m'))) :
    RestStep W.st.In m₁ m' ∧
      ∀ e ∈ m'.footprint, e ∈ m₁.footprint ∨ VClock.le e.clock (m'.clocks[t]!) = true := by
  have hct' : m₁.current < m₁.clocks.size := by rw [hc₁]; exact hct
  exact ⟨Word.atomicRmw_rest hw ⟨hcs ▸ hct', hc₁ ▸ hAt⟩ hct' hr, fun e he =>
    (Word.atomicRmw_fpNew hw ⟨hcs ▸ hct', hc₁ ▸ hAt⟩ hct' hr he).imp_right
      fun h => by rw [hc₁] at h; exact h.2⟩

/-- `rmwFacts` for a weak CAS by `t` at the word (`Word.cmpxchgWeak_rest`,
`Word.cmpxchgWeak_fpNew`). -/
theorem casFacts {A : ThreadId → Prop} {m₁ m' : Mem} {c : Nat} {succ fail : AtomicOrder}
    {exp new : BitVec 64} {r : Option (BitVec 64)} (hw : W.st.Ok m₁ A) (hAt : A t)
    (hc₁ : m₁.current = t) (hct : t < m₁.clocks.size) (hcs : m₁.clocks.size = m₁.threads.size)
    (hr : ((cmpxchgWeakAt c succ fail 8 W.st.ptr exp new).run m₁).run = some (.ok (r, m'))) :
    RestStep W.st.In m₁ m' ∧
      ∀ e ∈ m'.footprint, e ∈ m₁.footprint ∨ VClock.le e.clock (m'.clocks[t]!) = true := by
  have hct' : m₁.current < m₁.clocks.size := by rw [hc₁]; exact hct
  exact ⟨Word.cmpxchgWeak_rest hw ⟨hcs ▸ hct', hc₁ ▸ hAt⟩ hct' hr, fun e he =>
    (Word.cmpxchgWeak_fpNew hw ⟨hcs ▸ hct', hc₁ ▸ hAt⟩ hct' hr he).imp_right
      fun h => by rw [hc₁] at h; exact h.2⟩

/-- **The writer's `and ~1`** (`unlock`, `wr → out`): the writing bit is cleared and the resource
`r` with `R` leaves `t`'s part (`r₀` stays) for the rest (`FLock.Inv.giveRest`; `Inv.giveW`). Its
ownership and place come from the outer mutex's invariant before the op (`FLock.Inv.partApart`). -/
theorem wp_giveW (hW : W.Fits P UM US okM okS) {r₀ r : Res} {ord : AtomicOrder} {v : BitVec 64}
    (hwr : W.ph g = .wr) (hmo : M.ph g = .out ∨ M.ph g = .holds) (hpart : M.part g = rsum r₀ r)
    (hd : FHeap.Disjoint r₀.heap r.heap) (hR : ∀ G, W.R (W.xs (upd G t g)) r)
    (hsc : S.place.ph g = (.out, .out))
    (hi : P.inv (upd G t g) m) {Q : BitVec 64 × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∀ G₁ m' old, m'.current = t →
      P.inv (upd G₁ t (W.set (M.setPart g r₀) .out)) m' → Q (old, s) G₁ m' k)
    (hv : v = RwState.clearWriting := by decide) (hrel : ord.isRel = true := by rfl)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((atomicRmwC .and false ord 8 W.st.ptr v : CM Tgt σ (BitVec 64)).run s) Q G m n := by
  subst hv
  have hmg := not_gone hmo
  refine FLock.wp_wordRmw hW.m hW.inRest hW.m.apart hi (hlv := hmg)
    fun k hk G₁ rY m₁ m' old hg₁ hc₁ hU hiL hY hv _ hh _ hw' hw₀ hct hrun hA _ _ hL => ?_
  obtain ⟨c, hr⟩ := hrun
  obtain ⟨hrest, hfp⟩ := rmwFacts hw₀ (hg₁ ▸ hmg) hc₁ hct hiL.w.csize hr
  have hgt : M.ph (G₁ t) ≠ .gone := by rw [hg₁]; exact hmg
  have ht := (hiL.ht hgt).1
  obtain ⟨hown, hdp⟩ := hiL.partApart hgt
  rw [hg₁, hpart] at hown hdp
  have hdr := (FHeap.disjoint_union_left.mp hdp).2
  have hoffr : ∀ l, W.st.In l → r.heap l = none := fun l hl =>
    (hdr l).resolve_right (by
      have := cellsAt_some hl (hw₀.cellIn hl) (m := m₁)
      simp only [FHeap.union_apply, Option.or_eq_none_iff, not_and]
      intro h; exact absurd h this)
  have hrc : FHeap.Disjoint r.heap (W.st.cellsR m').heap := fun l => by
    by_cases hl : W.st.In l
    · exact .inl (hoffr l hl)
    · exact .inr (cellsAt_none hl)
  have hL' := hL.giveRest hgt (by rw [hg₁]; exact hpart) hd
  rw [← rsum_assoc, rsum_comm hrc, rsum_assoc, hg₁] at hL'
  have hop := hA (fun _ => none) (fun _ _ _ => rfl)
  refine h k hk G₁ m' old (hop.current.trans hc₁) (hW.atWord hg₁ hc₁ hU hiL hrest hA hL'
    (hW.setPart_keeps g r₀) hsc hmo
        (fun _ _ h => nomatch h) fun hI => ?_)
  have hR₁ : W.R (W.xs G₁) r := by have := hR G₁; rwa [← hg₁, upd_same] at this
  have := hI.giveW hY (by rw [hg₁]; exact hwr) ht (hW.mph _) hR₁ (hown.sepR rfl rfl).1 hoffr
    (FHeap.disjoint_union_right.mp hdr).2 hrest hw' hv hh hrel hfp
  rwa [hg₁] at this

/-- **The writer's `+2`** (`lock`'s first RMW, `out → wi`): its intent is counted. The room is
`lock_wp`'s (`hroom`). -/
theorem wp_addW (hW : W.Fits P UM US okM okS) {ord : AtomicOrder} {v : BitVec 64}
    (hout : W.ph g = .out) (hmo : M.ph g = .out ∨ M.ph g = .holds)
    (hsc : S.place.ph g = (.out, .out))
    (hroom : ∀ G m, P.inv G m → W.ph (G t) = .out → W.nwi G m + 1 < RwState.countBound)
    (hi : P.inv (upd G t g) m) {Q : BitVec 64 × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∀ G₁ m' old, m'.current = t →
      P.inv (upd G₁ t (W.set g .wi)) m' → Q (old, s) G₁ m' k)
    (hv : v = 2 := by decide) (hrel : ord.isRel = true := by rfl)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((atomicRmwC .add false ord 8 W.st.ptr v : CM Tgt σ (BitVec 64)).run s) Q G m n := by
  subst hv
  have hmg := not_gone hmo
  refine FLock.wp_wordRmw hW.m hW.inRest hW.m.apart hi (hlv := hmg)
    fun k hk G₁ rY m₁ m' old hg₁ hc₁ hU hiL hY hv _ hh _ hw' hw₀ hct hrun hA _ _ hL => ?_
  obtain ⟨c, hr⟩ := hrun
  obtain ⟨hrest, hfp⟩ := rmwFacts hw₀ (hg₁ ▸ hmg) hc₁ hct hiL.w.csize hr
  have hgt : M.ph (G₁ t) ≠ .gone := by rw [hg₁]; exact hmg
  have hop := hA (fun _ => none) (fun _ _ _ => rfl)
  refine h k hk G₁ m' old (hop.current.trans hc₁)
    (hW.atWord_keep hg₁ hc₁ hU hiL hrest hA hL hsc hmo
        (fun _ _ h => nomatch h) fun hI => ?_)
  have := hI.addW hY (by rw [hg₁]; exact hout) (hiL.ht hgt).1 (hW.mph _)
    (hroom G₁ m₁ ((hW.m.inv _ _).mpr ⟨_, hiL, hU⟩) (by rw [hg₁]; exact hout)) hrest hw' hv hh hrel
    hfp
  rwa [hg₁] at this

/-- **The writer's `-1`** (`lock`, at `wi` holding the outer mutex): with readers it moves to `ww`
(`Inv.enterW`; it then waits at the semaphore); with none it takes the free resource `r` with `R`
from the rest into its part, at `wr` (`Inv.takeW`, `FLock.Inv.takeRest`). The case is the old
value's reader count, which the code's drain guard reads (`RwState.Family.drain_guard`). No other
thread holds the writing bit: its holder holds the outer mutex (`Inv.wm`), which `t` holds. -/
theorem wp_decW (hW : W.Fits P UM US okM okS) {ord : AtomicOrder} {v : BitVec 64}
    (hwi : W.ph g = .wi) (hmh : M.ph g = .holds) (hsc : S.place.ph g = (.out, .out))
    (hi : P.inv (upd G t g) m) {Q : BitVec 64 × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∀ G₁ m' old, m'.current = t →
      (RwState.readers old ≠ 0 ∧ P.inv (upd G₁ t (W.set g .ww)) m') ∨
      (RwState.readers old = 0 ∧ ∃ r, W.R (W.xs (upd G₁ t g)) r ∧
        FHeap.Disjoint (M.part g).heap r.heap ∧
        P.inv (upd G₁ t (W.set (M.setPart g (rsum (M.part g) r)) .wr)) m') →
      Q (old, s) G₁ m' k)
    (hv : v = -1 := by decide) (hrel : ord.isRel = true := by rfl)
    (hacq : ord.isAcq = true := by rfl) (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((atomicRmwC .add false ord 8 W.st.ptr v : CM Tgt σ (BitVec 64)).run s) Q G m n := by
  subst hv
  have hmo : M.ph g = .out ∨ M.ph g = .holds := .inr hmh
  have hmg := not_gone hmo
  refine FLock.wp_wordRmw hW.m hW.inRest hW.m.apart hi (hlv := hmg)
    fun k hk G₁ rY m₁ m' old hg₁ hc₁ hU hiL hY hv _ hh hac hw' hw₀ hct hrun hA _ _ hL => ?_
  obtain ⟨c, hr⟩ := hrun
  obtain ⟨hrest, hfp⟩ := rmwFacts hw₀ (hg₁ ▸ hmg) hc₁ hct hiL.w.csize hr
  have hgt : M.ph (G₁ t) ≠ .gone := by rw [hg₁]; exact hmg
  have ht := (hiL.ht hgt).1
  have hop := hA (fun _ => none) (fun _ _ _ => rfl)
  have hI₁ : W.Inv G₁ (rsum (W.st.cellsR m₁) rY) m₁ := hW.m.sub _ _ _ hU
  have hwi₁ : W.ph (G₁ t) = .wi := by rw [hg₁]; exact hwi
  have hMt : (M.ph (G₁ t)).held = true := by rw [hg₁, hmh]; rfl
  have hnoW : ∀ u, (W.ph (G₁ u)).isW = false := fun u => by
    cases hu : (W.ph (G₁ u)).isW
    · rfl
    · have := hiL.w.one u t (hI₁.wm u hu) hMt
      subst this; rw [hwi₁] at hu; cases hu
  have hro : RwState.readers old = W.nrd G₁ m₁ := by
    rw [hI₁.old hv]; exact RwState.Family.readers_encode hI₁.room.1 hI₁.room.2 _
  refine h k hk G₁ m' old (hop.current.trans hc₁) ?_
  by_cases hn : W.nrd G₁ m₁ = 0
  · obtain ⟨rF, rO, rfl, hR, hown, hd, hI', hMv⟩ := hI₁.takeW hY hwi₁ ht (hW.mph _) hMt hgt hnoW
      hn hrest hw' hv hh hrel (hac hacq) hfp
    rw [hg₁] at hI' hMv
    have hcF : FHeap.Disjoint (W.st.cellsR m').heap rF.heap := fun l => by
      by_cases hl : W.st.In l
      · have := hY l hl
        simp only [FHeap.union_apply, Option.or_eq_none_iff] at this
        exact .inr this.1
      · exact .inl (cellsAt_none hl)
    rw [← rsum_assoc, rsum_comm hcF, rsum_assoc] at hL
    have hL' := hL.takeRest hgt (FHeap.disjoint_union_right.mpr ⟨hcF.symm, hd⟩) hown
    rw [hg₁] at hL'
    have hdp := (hiL.partApart hgt).2
    rw [hg₁] at hdp
    refine .inr ⟨by rw [hro]; exact hn, rF, by rw [← hg₁, upd_same]; exact hR,
      (FHeap.disjoint_union_right.mp (FHeap.disjoint_union_right.mp hdp).2).1,
      hW.atWord hg₁ hc₁ hU hiL hrest hA hL' (hW.setPart_keeps g _) hsc hmo
        (fun _ _ h => nomatch h) fun _ => ⟨hI', hMv⟩⟩
  · refine .inl ⟨by rw [hro]; exact hn,
      hW.atWord_keep hg₁ hc₁ hU hiL hrest hA hL hsc hmo
        (fun _ _ h => nomatch h) fun hI => ?_⟩
    have := hI.enterW hY hwi₁ ht (hW.mph _) hMt hnoW hn hrest hw' hv hh hrel hfp
    rwa [hg₁] at this

/-- **A read of the state word** at any place of `t` (`lockSharedUncancelable`'s load): `t` stays
(`Inv.load`), and the value read encodes counts below the bound (`Inv.msgOk`). -/
theorem wp_loadW (hW : W.Fits P UM US okM okS) {ord : AtomicOrder}
    (hmo : M.ph g = .out ∨ M.ph g = .holds) (hsc : S.place.ph g = (.out, .out))
    (hi : P.inv (upd G t g) m) {Q : BitVec 64 × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∀ G₁ m' b, m'.current = t → MsgOk b →
      P.inv (upd G₁ t g) m' → Q (b, s) G₁ m' k)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((atomicLoadC (n := 64) ord 8 W.st.ptr : CM Tgt σ (BitVec 64)).run s) Q G m n := by
  have hmg := not_gone hmo
  refine FLock.wp_wordLoad hW.m hW.inRest hW.m.apart hi (hlv := hmg)
    fun k hk G₁ rY m₁ m' b j hg₁ hc₁ hU hiL hY hj hv _ _ hh hw' hw₀ hct hrun hA _ _ hL => ?_
  obtain ⟨c, hr⟩ := hrun
  have hct' : m₁.current < m₁.clocks.size := by rw [hc₁]; exact hct
  have hrest := Word.atomicLoad_rest hw₀ hct' hr
  have hop := hA (fun _ => none) (fun _ _ _ => rfl)
  refine h k hk G₁ m' b (hop.current.trans hc₁) ((hW.m.sub _ _ _ hU).msgOk hj hv) ?_
  have := hW.atWord_keep (a := W.ph g) hg₁ hc₁ hU hiL hrest hA hL hsc hmo
        (fun _ _ h => .inl h) fun hI => by
    rw [W.set_self, ← hg₁, upd_same]; exact hI.load hY hrest hw' hh
  rwa [W.set_self] at this

/-- **A reader's `+2^32` at the word moves `t` to `rd q H` with the share `q` in its part** (the
shared part of `wp_casR` and `wp_addR`, in the word rule's continuation; `Inv.addR` splits the
free resource). With readers the free resource is their heap's share `f`: `t` takes half of it,
which it may read after the acquire (`Owns.toReader`) and owns with its part since the rest keeps
the other half (`FLock.Inv.ownsShare`, `FLock.Inv.takeRestR`). With none it is the whole
resource, which `t` owns after the acquire (`Owns.toThread`) and takes; in its part it becomes the
whole share (`EUpd.shareRes_whole`, `FLock.Inv.eupdPart`), and `t` gives half back
(`FLock.Inv.giveRest`). -/
theorem Fits.enterR (hW : W.Fits P UM US okM okS) {G₁ : ThreadId → γ} {rY : Res} {m₁ m' : Mem}
    {ord : AtomicOrder} {old : BitVec 64} (hg₁ : G₁ t = g) (hc₁ : m₁.current = t)
    (hc' : m'.current = t) (hU : UM G₁ (rsum (W.st.cellsR m₁) rY) m₁)
    (hiL : M.Inv G₁ (rsum (W.st.cellsR m₁) rY) m₁) (hY : ∀ l, W.st.In l → rY.heap l = none)
    (hout : W.ph g = .out) (hmo : M.ph g = .out ∨ M.ph g = .holds)
    (hsc : S.place.ph g = (.out, .out))
    (hnoW : ∀ u, (W.ph (G₁ u)).isW = false)
    (hroom : ∀ G m, P.inv G m → W.ph (G t) = .out → W.nrd G m + 1 < RwState.countBound)
    (hrest : RestStep W.st.In m₁ m')
    (hA : ∀ hF : Heap, (∀ x, W.st.o ≤ x → x < W.st.o + 8 → hF (W.st.b, x) = none) →
      FStepIn hF m₁ m')
    (hok : W.st.Ok m' fun u => M.ph (G₁ u) ≠ .gone)
    (hv : (W.st.hist m₁)[(W.st.hist m₁).size - 1]!.Val old)
    (hh : W.st.hist m' = (W.st.hist m₁).push (Word.rmwEnt m' t ord
      (W.st.hist m₁)[(W.st.hist m₁).size - 1]! (old + BitVec.ofNat 64 RwState.readerUnit)))
    (hrel : ord.isRel = true)
    (hacq : VClock.le ((W.st.hist m₁).back!).relClock (m'.clocks[t]!) = true)
    (hfp : ∀ e ∈ m'.footprint, e ∈ m₁.footprint ∨ VClock.le e.clock (m'.clocks[t]!) = true)
    (hL : M.Inv G₁ (rsum (W.st.cellsR m') rY) m') :
    ∃ q H, 0 < q.val ∧ W.R (W.xs G₁) ⟨H, Know.none, Ghost.unit⟩ ∧
      P.inv (upd G₁ t (W.set (M.setPart g (rsum (M.part g) (shareRes H q))) (.rd q H))) m' := by
  have hmg := not_gone hmo
  have hgt : M.ph (G₁ t) ≠ .gone := by rw [hg₁]; exact hmg
  have ht := (hiL.ht hgt).1
  have hI₁ : W.Inv G₁ (rsum (W.st.cellsR m₁) rY) m₁ := hW.m.sub _ _ _ hU
  obtain ⟨rF, rO, H, f, rfl, hdFO, how, hR, hf, hz, hnz, hI'⟩ :=
    hI₁.addR hY (by rw [hg₁]; exact hout) ht (hW.mph _) hnoW
      (hroom G₁ m₁ ((hW.m.inv _ _).mpr ⟨_, hiL, hU⟩) (by rw [hg₁]; exact hout)) hrest hok hv hh
      hrel hfp
  have hbs : m₁.blocks.size ≤ m'.blocks.size := Nat.le_of_eq hrest.bsize.symm
  have he : ∀ {H' : FHeap} {a : Frac} {X : Res},
      rsum (shareRes H' a) (rsum (W.st.cellsR m') X) =
        rsum (W.st.cellsR m') (rsum (shareRes H' a) X) :=
    rsum_left_comm fun _ => .inl rfl
  -- the rest keeps one half of `f`, `t`'s part gets the other
  suffices hM : M.Inv (upd G₁ t (M.setPart g (rsum (M.part g) (shareRes H f.half))))
      (rsum (W.st.cellsR m') (rsum (shareRes H f.half) rO)) m' by
    refine ⟨f.half, H, Frac.half_pos hf, hR, hW.atWord hg₁ hc₁ hU hiL hrest hA hM
      (hW.setPart_keeps g _) hsc hmo
        (fun _ _ _ => .inr hout) fun _ => ?_⟩
    have := hI' f.half f.half (Frac.half_pos hf) (Frac.half_pos hf) (Frac.half_add_half f)
    rwa [hg₁] at this
  by_cases h0 : W.nrd G₁ m₁ = 0
  · -- no reader: `t` takes the whole resource, shares it in its part and gives half back
    obtain ⟨rfl, rfl⟩ := hz h0
    have hown := how.toThread (fun u hu => by rw [hI₁.noRd h0 u] at hu; cases hu) ht hgt hacq
      hfp (hrest.clocks t) hbs
    have hcF : FHeap.Disjoint (W.st.cellsR m').heap H := fun l => by
      by_cases hl : W.st.In l
      · have := hY l hl
        simp only [FHeap.union_apply, Option.or_eq_none_iff] at this
        exact .inr this.1
      · exact .inl (cellsAt_none hl)
    rw [rsum_left_comm (a := W.st.cellsR m') (b := ⟨H, Know.none, Ghost.unit⟩) hcF] at hL
    have hL₁ := hL.takeRest hgt (FHeap.disjoint_union_right.mpr ⟨hcF.symm, hdFO⟩) hown
    rw [hg₁] at hL₁
    have hpH : FHeap.Disjoint (M.part g).heap H := by
      have := (hiL.partApart hgt).2
      rw [hg₁] at this
      exact (FHeap.disjoint_union_right.mp (FHeap.disjoint_union_right.mp this).2).1
    obtain ⟨r, ⟨_, _, -, hr, rfl, rfl⟩, hL₂⟩ := hL₁.eupdPart P hc'
      (by rw [M.ph_setPart]; exact hmg) (Qa := (· = M.part g) ⋆ (· = shareRes H Frac.one))
      (by
        rw [M.part_setPart]
        exact (EUpd.of_imp fun _ hr =>
          ⟨M.part g, ⟨H, Know.none, Ghost.unit⟩, hpH, hr, rfl, rfl⟩).trans
            (EUpd.frameL (EUpd.shareRes_whole H)))
    replace hr : r = rsum (M.part g) (shareRes H Frac.one) := hr
    subst hr
    rw [M.setPart_setPart] at hL₂
    have hL₃ := hL₂.giveRest (rP := rsum (M.part g) (shareRes H Frac.one.half))
      (rA := shareRes H Frac.one.half) (by rw [upd_self, M.ph_setPart]; exact hmg)
      (by rw [upd_self, M.part_setPart, rsum_assoc, shareRes_add, Frac.half_add_half])
      (fun _ => .inr rfl)
    rwa [upd_self, M.setPart_setPart, upd_upd, he] at hL₃
  · -- readers: `t` takes half of their share
    obtain rfl := hnz h0
    rw [show shareRes H f = rsum (shareRes H f.half) (shareRes H f.half) by
      rw [shareRes_add, Frac.half_add_half], rsum_assoc, ← he] at hL
    have hR' : m'.OwnsR t (shareRes H f.half).owned :=
      how.toReader (fun l h => (shareRes_owned hf).mpr ((shareRes_owned (Frac.half_pos hf)).mp h))
        ht hgt hacq hfp (hrest.clocks t) hbs
    have hX : ∀ l, (shareRes H f.half).owned l ≠ none →
        ((rsum (W.st.cellsR m') (rsum (shareRes H f.half) rO)).gh.share l).Pos := fun l h => by
      have hp : ((shareRes H f.half).gh.share l).Pos :=
        (Res.owned_ne.mp h).resolve_left fun e => e rfl
      simp only [Ghost.add_share]
      exact SCell.pos_add_iff.mpr (.inr (SCell.pos_add_iff.mpr (.inl hp)))
    have hL₁ := hL.takeRestR hgt (fun _ => .inl rfl) (hL.ownsShare hgt (fun _ => rfl) hR' hX)
    rwa [hg₁] at hL₁

/-- **A reader's CAS at the word** (`state → state + 2^32` under the code's guard that the expected
value has no writer), in the word rule's continuation (`FLock.wp_wordWeakCas`, `wp_wordCas`: a
strong CAS's run is one of the weak one, `cmpxchgAt_weak`): on success `t` is at `rd q H` with the
share in its part (`Fits.enterR`: the old value is `exp`, so no thread holds the writing bit,
`RwState.Family.read_guard`); on failure `t` stays and the value read is `MsgOk` (`Inv.load`). -/
theorem Fits.casR (hW : W.Fits P UM US okM okS) {succ fail : AtomicOrder} {exp : BitVec 64}
    (hout : W.ph g = .out) (hmo : M.ph g = .out ∨ M.ph g = .holds)
    (hsc : S.place.ph g = (.out, .out))
    (hroom : ∀ G m, P.inv G m → W.ph (G t) = .out → W.nrd G m + 1 < RwState.countBound)
    (hguard : exp &&& RwState.lowMask = 0) (hrel : succ.isRel = true) (hacq : succ.isAcq = true)
    {G₁ : ThreadId → γ} {rY : Res} {m₁ m' : Mem} (hg₁ : G₁ t = g) (hc₁ : m₁.current = t)
    (hU : UM G₁ (rsum (W.st.cellsR m₁) rY) m₁) (hiL : M.Inv G₁ (rsum (W.st.cellsR m₁) rY) m₁)
    (hY : ∀ l, W.st.In l → rY.heap l = none) (hw' : W.st.Ok m' fun u => M.ph (G₁ u) ≠ .gone)
    (hw₀ : W.st.Ok m₁ fun u => M.ph (G₁ u) ≠ .gone) (hct : t < m₁.clocks.size)
    (hrun : ∃ c r, ((cmpxchgWeakAt c succ fail 8 W.st.ptr exp
      (exp + BitVec.ofNat 64 RwState.readerUnit)).run m₁).run = some (.ok (r, m')))
    (hA : ∀ hF : Heap, (∀ x, W.st.o ≤ x → x < W.st.o + 8 → hF (W.st.b, x) = none) →
      FStepIn hF m₁ m')
    (hL : M.Inv G₁ (rsum (W.st.cellsR m') rY) m') :
    ((W.st.hist m₁)[(W.st.hist m₁).size - 1]!.Val exp →
      W.st.hist m' = (W.st.hist m₁).push (Word.rmwEnt m' t succ
        (W.st.hist m₁)[(W.st.hist m₁).size - 1]! (exp + BitVec.ofNat 64 RwState.readerUnit)) →
      (succ.isAcq = true →
        VClock.le (W.st.hist m₁)[(W.st.hist m₁).size - 1]!.relClock (m'.clocks[t]!) = true) →
      m'.current = t ∧ ∃ q H, 0 < q.val ∧ W.R (W.xs G₁) ⟨H, Know.none, Ghost.unit⟩ ∧
        P.inv (upd G₁ t (W.set (M.setPart g (rsum (M.part g) (shareRes H q))) (.rd q H))) m') ∧
    (∀ j b, j < (W.st.hist m₁).size → (W.st.hist m₁)[j]!.Val b → W.st.hist m' = W.st.hist m₁ →
      m'.current = t ∧ MsgOk b ∧ P.inv (upd G₁ t g) m') := by
  have hmg := not_gone hmo
  obtain ⟨c, r, hr⟩ := hrun
  obtain ⟨hrest, hfp⟩ := casFacts hw₀ (hg₁ ▸ hmg) hc₁ hct hiL.w.csize hr
  have hop := hA (fun _ => none) (fun _ _ _ => rfl)
  have hc' : m'.current = t := hop.current.trans hc₁
  have hI₁ : W.Inv G₁ (rsum (W.st.cellsR m₁) rY) m₁ := hW.m.sub _ _ _ hU
  refine ⟨fun hv hh hac => ⟨hc', ?_⟩, fun j b hj hv hh => ⟨hc', hI₁.msgOk hj hv, ?_⟩⟩
  · have hg := hguard
    rw [hI₁.old hv] at hg
    have hwr := ((RwState.Family.read_guard hI₁.room.2 _).mp hg).2
    have hnoW : ∀ u, (W.ph (G₁ u)).isW = false := fun u => by
      cases hu : (W.ph (G₁ u)).isW
      · rfl
      · rw [writing_of (hI₁.ex u fun e => by rw [e] at hu; cases hu) hu] at hwr; cases hwr
    exact hW.enterR hg₁ hc₁ hc' hU hiL hY hout hmo hsc hnoW hroom hrest hA hw' hv hh hrel (hac hacq)
      hfp hL
  · have := hW.atWord_keep (a := W.ph g) hg₁ hc₁ hU hiL hrest hA hL hsc hmo
        (fun _ _ h => .inl h) fun hI => by
      rw [W.set_self, ← hg₁, upd_same]; exact hI.load hY hrest hw' hh
    rwa [W.set_self] at this

section

variable (hW : W.Fits P UM US okM okS) {succ fail : AtomicOrder} {exp new : BitVec 64}
  (hout : W.ph g = .out) (hmo : M.ph g = .out ∨ M.ph g = .holds) (hsc : S.place.ph g = (.out, .out))
  (hroom : ∀ G m, P.inv G m → W.ph (G t) = .out → W.nrd G m + 1 < RwState.countBound)
  (hguard : exp &&& RwState.lowMask = 0) (hnew : new = exp + BitVec.ofNat 64 RwState.readerUnit)
  (hi : P.inv (upd G t g) m) {Q : Option (BitVec 64) × σ → (ThreadId → γ) → Mem → Nat → Prop}
  (hs : ∀ k, n = k + 1 → ∀ G₁ m', m'.current = t → ∀ q H, 0 < q.val →
    W.R (W.xs G₁) ⟨H, Know.none, Ghost.unit⟩ →
    P.inv (upd G₁ t (W.set (M.setPart g (rsum (M.part g) (shareRes H q))) (.rd q H))) m' →
    Q (none, s) G₁ m' k)
  (hf : ∀ k, n = k + 1 → ∀ G₁ m' b, m'.current = t → MsgOk b → P.inv (upd G₁ t g) m' →
    Q (some b, s) G₁ m' k)

include hW hout hmo hsc hroom hguard hnew hi hs hf

/-- **A reader's fast weak CAS** (`lockSharedUncancelable`'s `cmpxchgWeak(state, state + 2^32)`,
`Fits.casR`). The room is `lockShared_wp`'s (`hroom`). -/
theorem wp_casR (hrel : succ.isRel = true := by rfl) (hacq : succ.isAcq = true := by rfl)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((cmpxchgWeakC (n := 64) succ fail 8 W.st.ptr exp new : CM Tgt σ _).run s) Q G m n := by
  subst hnew
  refine FLock.wp_wordWeakCas hW.m hW.inRest hW.m.apart hi (hlv := not_gone hmo)
    fun k hk G₁ rY m₁ m' hg₁ hc₁ hU hiL hY hw' hw₀ hct hrun hA _ hL => ?_
  have H := hW.casR hout hmo hsc hroom hguard hrel hacq hg₁ hc₁ hU hiL hY hw' hw₀ hct hrun hA hL
  refine ⟨fun hv _ hh hac _ => ?_, fun j b hj hv _ _ hh _ => ?_⟩
  · obtain ⟨hc', q, H, hq, hR, hP⟩ := H.1 hv hh hac
    exact hs k hk G₁ m' hc' q H hq hR hP
  · obtain ⟨hc', hb, hP⟩ := H.2 j b hj hv hh
    exact hf k hk G₁ m' b hc' hb hP

/-- **A reader's strong CAS** (`tryLockShared`'s `cmpxchgStrong(state, state + 2^32)`): as
`wp_casR`. -/
theorem wp_casStrongR (hrel : succ.isRel = true := by rfl) (hacq : succ.isAcq = true := by rfl)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((cmpxchgC (n := 64) succ fail 8 W.st.ptr exp new : CM Tgt σ _).run s) Q G m n := by
  subst hnew
  refine FLock.wp_wordCas hW.m hW.inRest hW.m.apart hi (hlv := not_gone hmo)
    fun k hk G₁ rY m₁ m' hg₁ hc₁ hU hiL hY hw' hw₀ hct hrun hA _ hL => ?_
  have H := hW.casR hout hmo hsc hroom hguard hrel hacq hg₁ hc₁ hU hiL hY hw' hw₀ hct
    (hrun.imp fun _ h => h.imp fun _ => cmpxchgAt_weak) hA hL
  refine ⟨fun hv _ hh hac _ => ?_, fun j b _ hj hv _ _ hh _ => ?_⟩
  · obtain ⟨hc', q, H, hq, hR, hP⟩ := H.1 hv hh hac
    exact hs k hk G₁ m' hc' q H hq hR hP
  · obtain ⟨hc', hb, hP⟩ := H.2 j b hj hv hh
    exact hf k hk G₁ m' b hc' hb hP

end

/-- **A slow reader's `+2^32`** (`lockSharedUncancelable` under the outer mutex, at `out`): `t` is
at `rd q H` with the share in its part (`Fits.enterR`). No other thread holds the writing bit: its
holder holds the outer mutex (`Inv.wm`), which `t` holds. The room is `lockShared_wp`'s. -/
theorem wp_addR (hW : W.Fits P UM US okM okS) {ord : AtomicOrder} {v : BitVec 64}
    (hout : W.ph g = .out) (hmh : M.ph g = .holds) (hsc : S.place.ph g = (.out, .out))
    (hroom : ∀ G m, P.inv G m → W.ph (G t) = .out → W.nrd G m + 1 < RwState.countBound)
    (hi : P.inv (upd G t g) m) {Q : BitVec 64 × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∀ G₁ m' old, m'.current = t → ∀ q H, 0 < q.val →
      W.R (W.xs G₁) ⟨H, Know.none, Ghost.unit⟩ →
      P.inv (upd G₁ t (W.set (M.setPart g (rsum (M.part g) (shareRes H q))) (.rd q H))) m' →
      Q (old, s) G₁ m' k)
    (hv : v = BitVec.ofNat 64 RwState.readerUnit := by decide) (hrel : ord.isRel = true := by rfl)
    (hacq : ord.isAcq = true := by rfl) (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((atomicRmwC .add false ord 8 W.st.ptr v : CM Tgt σ (BitVec 64)).run s) Q G m n := by
  subst hv
  have hmo : M.ph g = .out ∨ M.ph g = .holds := .inr hmh
  have hmg := not_gone hmo
  refine FLock.wp_wordRmw hW.m hW.inRest hW.m.apart hi (hlv := hmg)
    fun k hk G₁ rY m₁ m' old hg₁ hc₁ hU hiL hY hv _ hh hac hw' hw₀ hct hrun hA _ _ hL => ?_
  obtain ⟨c, hr⟩ := hrun
  obtain ⟨hrest, hfp⟩ := rmwFacts hw₀ (hg₁ ▸ hmg) hc₁ hct hiL.w.csize hr
  have hop := hA (fun _ => none) (fun _ _ _ => rfl)
  have hc' : m'.current = t := hop.current.trans hc₁
  have hI₁ : W.Inv G₁ (rsum (W.st.cellsR m₁) rY) m₁ := hW.m.sub _ _ _ hU
  have hMt : (M.ph (G₁ t)).held = true := by rw [hg₁, hmh]; rfl
  have hout₁ : W.ph (G₁ t) = .out := by rw [hg₁]; exact hout
  have hnoW : ∀ u, (W.ph (G₁ u)).isW = false := fun u => by
    cases hu : (W.ph (G₁ u)).isW
    · rfl
    · have := hiL.w.one u t (hI₁.wm u hu) hMt
      subst this; rw [hout₁] at hu; cases hu
  obtain ⟨q, H, hq, hR, hP⟩ := hW.enterR hg₁ hc₁ hc' hU hiL hY hout hmo hsc hnoW hroom hrest hA hw'
    hv hh hrel (hac hacq) hfp hL
  exact h k hk G₁ m' old hc' q H hq hR hP

/-- **A reader's `-2^32`** (`unlockShared`, from `rd q H` with the share in its part beside `r₀`),
by the old value (`RwState.Family.last_reader_guard`, `writing_guard`; `Inv.subR`): with other
readers left or no writer writing, `t` is `out` with `r₀`; with other readers left it gives the
share to the rest (`FLock.Inv.giveRest`). As the last reader it owns the rest's share after the
acquire and takes it (`FLock.Inv.takeRest`), and in its part the two shares are the whole share,
which becomes the resource (`EUpd.shareRes_unwhole`). With no writer it gives the resource back;
before a writer at `ww` it is at `rp` holding it, to post it to the writer. -/
theorem wp_subR (hW : W.Fits P UM US okM okS) {r₀ : Res} {q : Frac} {H : FHeap}
    {ord : AtomicOrder} {v : BitVec 64}
    (hrd : W.ph g = .rd q H) (hmo : M.ph g = .out ∨ M.ph g = .holds)
    (hpart : M.part g = rsum r₀ (shareRes H q)) (hsc : S.place.ph g = (.out, .out))
    (hi : P.inv (upd G t g) m) {Q : BitVec 64 × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∀ G₁ m' old, m'.current = t →
      ((RwState.readers old = 1 → RwState.writing old = false) ∧
        P.inv (upd G₁ t (W.set (M.setPart g r₀) .out)) m') ∨
      (RwState.readers old = 1 ∧ RwState.writing old = true ∧
        ∃ r, W.R (W.xs G₁) r ∧ FHeap.Disjoint r₀.heap r.heap ∧
          P.inv (upd G₁ t (W.set (M.setPart g (rsum r₀ r)) (.rp r))) m') →
      Q (old, s) G₁ m' k)
    (hv : v = BitVec.ofNat 64 RwState.readerUnit := by decide) (hrel : ord.isRel = true := by rfl)
    (hacq : ord.isAcq = true := by rfl) (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((atomicRmwC .sub false ord 8 W.st.ptr v : CM Tgt σ (BitVec 64)).run s) Q G m n := by
  subst hv
  have hmg := not_gone hmo
  refine FLock.wp_wordRmw hW.m hW.inRest hW.m.apart hi (hlv := hmg)
    fun k hk G₁ rY m₁ m' old hg₁ hc₁ hU hiL hY hv _ hh hac hw' hw₀ hct hrun hA _ _ hL => ?_
  obtain ⟨c, hr⟩ := hrun
  obtain ⟨hrest, hfp⟩ := rmwFacts hw₀ (hg₁ ▸ hmg) hc₁ hct hiL.w.csize hr
  have hop := hA (fun _ => none) (fun _ _ _ => rfl)
  have hc' : m'.current = t := hop.current.trans hc₁
  have hgt : M.ph (G₁ t) ≠ .gone := by rw [hg₁]; exact hmg
  have ht := (hiL.ht hgt).1
  have hI₁ : W.Inv G₁ (rsum (W.st.cellsR m₁) rY) m₁ := hW.m.sub _ _ _ hU
  have hro : RwState.readers old = W.nrd G₁ m₁ := by
    rw [hI₁.old hv]; exact RwState.Family.readers_encode hI₁.room.1 hI₁.room.2 _
  have hwo : RwState.writing old = W.writing G₁ m₁ := by
    rw [hI₁.old hv]; exact RwState.Family.writing_encode 31 1 _ _ _
  obtain ⟨rO, f, rfl, -, hR, hA', hone, hOwn, hB, hC⟩ :=
    hI₁.subR hY (by rw [hg₁]; exact hrd) ht (hW.mph _) hrest hw' hv hh hrel hfp
  refine h k hk G₁ m' old hc' ?_
  by_cases h1 : W.nrd G₁ m₁ = 1
  · -- the last reader: it takes the rest's share and joins the whole resource
    rw [rsum_left_comm (a := W.st.cellsR m') (b := shareRes H f) fun _ => .inr rfl] at hL
    have hL₁ := hL.takeRest hgt (fun _ => .inl rfl) (hOwn h1 hgt (hac hacq))
    rw [hg₁, hpart, rsum_assoc, shareRes_add, Frac.add_comm q f, hone h1] at hL₁
    obtain ⟨r, ⟨r₁, r₂, hd₀, hr, h₁, h₂⟩, hL₂⟩ := hL₁.eupdPart P hc'
      (by rw [M.ph_setPart]; exact hmg) (Qa := (· = r₀) ⋆ (· = ⟨H, Know.none, Ghost.unit⟩))
      (by
        rw [M.part_setPart]
        exact (EUpd.of_imp fun _ hr =>
          ⟨r₀, shareRes H Frac.one, fun _ => .inr rfl, hr, rfl, rfl⟩).trans
            (EUpd.frameL (EUpd.shareRes_unwhole H)))
    rw [h₁, h₂] at hd₀ hr
    replace hr : r = rsum r₀ ⟨H, Know.none, Ghost.unit⟩ := hr
    subst hr
    rw [M.setPart_setPart] at hL₂
    by_cases hwt : W.writing G₁ m₁ = true
    · -- before a writer: at `rp`, holding the resource
      refine .inr ⟨by rw [hro]; exact h1, by rw [hwo]; exact hwt, ⟨H, Know.none, Ghost.unit⟩, hR,
        hd₀, hW.atWord hg₁ hc₁ hU hiL hrest hA hL₂ (hW.setPart_keeps g _) hsc hmo
        (fun _ _ h => nomatch h) fun _ => ?_⟩
      have := hC h1 hwt
      rwa [hg₁] at this
    · -- no writer: the resource goes back to the rest
      have hpa := (hL₂.partApart (by rw [upd_self, M.ph_setPart]; exact hmg)).2
      rw [upd_self, M.part_setPart] at hpa
      obtain ⟨hHc, hHO⟩ := FHeap.disjoint_union_right.mp (FHeap.disjoint_union_left.mp hpa).2
      have hL₃ := hL₂.giveRest (rP := r₀) (rA := ⟨H, Know.none, Ghost.unit⟩)
        (by rw [upd_self, M.ph_setPart]; exact hmg) (by rw [upd_self, M.part_setPart]) hd₀
      rw [upd_self, M.setPart_setPart, upd_upd,
        rsum_left_comm (a := ⟨H, Know.none, Ghost.unit⟩) (b := W.st.cellsR m') hHc] at hL₃
      refine .inl ⟨fun _ => by rw [hwo]; exact Bool.eq_false_iff.mpr hwt,
        hW.atWord hg₁ hc₁ hU hiL hrest hA hL₃ (hW.setPart_keeps g r₀) hsc hmo
        (fun _ _ h => nomatch h) fun _ => ?_⟩
      have := hB h1 (Bool.eq_false_iff.mpr hwt) hHO
      rwa [hg₁] at this
  · -- other readers remain: the share goes back to the rest
    have hL₁ := hL.giveRest hgt (by rw [hg₁]; exact hpart) (fun _ => .inr rfl)
    rw [hg₁, rsum_left_comm (a := shareRes H q) (b := W.st.cellsR m') fun _ => .inl rfl,
      ← rsum_assoc (a := shareRes H q), shareRes_add, Frac.add_comm q f] at hL₁
    refine .inl ⟨fun h1' => absurd (by rw [← hro]; exact h1') h1,
      hW.atWord hg₁ hc₁ hU hiL hrest hA hL₁ (hW.setPart_keeps g r₀) hsc hmo
        (fun _ _ h => nomatch h) fun _ => ?_⟩
    have := hA' h1
    rwa [hg₁] at this

/-! ## The writer's wait at the semaphore -/

/-- The rwlock's and the semaphore's places through the outer mutex's `set`. -/
theorem Fits.ph_m (hW : W.Fits P UM US okM okS) (g : γ) (q : LPh) (h : Res) :
    W.ph (M.set g q h) = W.ph g ∧ C.ph (M.set g q h) = C.ph g ∧ S.ph (M.set g q h) = S.ph g :=
  have e := hW.m.ph_l g q h
  ⟨congrArg Prod.fst e, congrArg (fun x => x.2.1) e, congrArg (fun x => x.2.2) e⟩

/-- **Out of the semaphore's code** (the premise `hsc` of the rules at the word: `Step`). -/
theorem splace_out {g : γ} (hc : C.ph g = .out) (hs : S.ph g = .out) :
    S.place.ph g = (.out, .out) := by
  show (C.ph g, S.ph g) = _
  rw [hc, hs]

/-- The semaphore's places through the outer mutex's `set`. -/
theorem Fits.splace_m (hW : W.Fits P UM US okM okS) (g : γ) (q : LPh) (h : Res) :
    S.place.ph (M.set g q h) = S.place.ph g := congrArg Prod.snd (hW.m.ph_l g q h)

/-- The semaphore's places through its mutex's `set`. -/
theorem Fits.splace_l (hW : W.Fits P UM US okM okS) (g : γ) (q : LPh) (h : Res) :
    S.place.ph (L.set g q h) = S.place.ph g := hW.s.ph_l g q h

/-- The rwlock's and the semaphore's places through the outer mutex's `setPart`. -/
theorem Fits.ph_part (hW : W.Fits P UM US okM okS) (g : γ) (r : Res) :
    W.ph (M.setPart g r) = W.ph g ∧ C.ph (M.setPart g r) = C.ph g ∧
      S.ph (M.setPart g r) = S.ph g :=
  have e := hW.m.ph_part g r
  ⟨congrArg Prod.fst e, congrArg (fun x => x.2.1) e, congrArg (fun x => x.2.2) e⟩

/-- The rwlock's place through the semaphore's `set`. -/
theorem ph_s (g : γ) (s : SPh) : W.ph (S.set g s) = W.ph g := by rw [← S.place_s, W.ph_sp]

/-- The condition's place through the rwlock's `set`. -/
theorem cph_w (g : γ) (a : RwPh) : C.ph (W.set g a) = C.ph g := congrArg Prod.fst (W.sp_ph g a)
/-- The semaphore's place through the rwlock's `set`. -/
theorem sph_w (g : γ) (a : RwPh) : S.ph (W.set g a) = S.ph g := congrArg Prod.snd (W.sp_ph g a)

/-- The outer mutex's held resource through the rwlock's `set`. -/
theorem Fits.mheld (hW : W.Fits P UM US okM okS) (g : γ) (a : RwPh) :
    M.held (W.set g a) = M.held g := by
  rw [← prim_set, hW.m.lheld]

/-- The rwlock's `set` commutes with a change `f` that keeps the primitive's places and commutes
with its `set` (the outer mutex's `set` and `setPart`: `FLock.Fits.ph_l`/`set_l`,
`ph_part`/`set_part`). -/
theorem wset_comm {f : γ → γ} (hph : ∀ g, W.prim.pl.ph (f g) = W.prim.pl.ph g)
    (hset : ∀ g p, W.prim.pl.set (f g) p = f (W.prim.pl.set g p)) (g : γ) (a : RwPh) :
    W.set (f g) a = f (W.set g a) := by
  have hs : S.place.ph (f g) = S.place.ph g := congrArg Prod.snd (hph g)
  rw [← prim_set (f g) a, hs, hset, prim_set g a]

/-- The rwlock's `set` and the outer mutex's commute. -/
theorem Fits.wset_m (hW : W.Fits P UM US okM okS) (g : γ) (a : RwPh) (q : LPh) (h : Res) :
    W.set (M.set g q h) a = M.set (W.set g a) q h :=
  wset_comm (f := (M.set · q h)) (fun g => hW.m.ph_l g q h) (fun g p => hW.m.set_l g p q h) g a

/-- The rwlock's `set` and the outer mutex's `setPart` commute. -/
theorem Fits.wset_part (hW : W.Fits P UM US okM okS) (g : γ) (a : RwPh) (r : Res) :
    W.set (M.setPart g r) a = M.setPart (W.set g a) r :=
  wset_comm (f := (M.setPart · r)) (fun g => hW.m.ph_part g r) (fun g p => hW.m.set_part g p r)
    g a

/-! ## The outer mutex's `ok` -/

/-- **A calm place of the rwlock's primitive** (`prim.calm`, where the outer mutex's code runs:
`FRw.Fits.m`): `t` moved to `out`, `wi` or `rd`, out of the semaphore's code. -/
theorem calm_set {g : γ} {a : RwPh} (ha : a = .out ∨ a = .wi ∨ a.isRd = true)
    (hs : S.place.ph g = (.out, .out)) : W.prim.calm (W.place.ph (W.set g a)) := by
  rw [show W.place.ph (W.set g a) = (a, S.place.ph g) from Prod.ext (W.ph_set g a) (W.sp_ph g a)]
  exact ⟨ha, hs⟩

/-- The rwlock's and the semaphore's places through the semaphore's mutex's `set`. -/
theorem Fits.place_l (hW : W.Fits P UM US okM okS) (g : γ) (q : LPh) (h : Res) :
    W.place.ph (L.set g q h) = W.place.ph g :=
  Prod.ext (W.ph_l g q h) (hW.splace_l g q h)

/-- The outer mutex's `ok` after the relabel `away` from the semaphore's mutex (`Fits.lAway`), at a
calm place. -/
theorem Fits.okM_away (hW : W.Fits P UM US okM okS) {g : γ} (h : okM g)
    (hc : W.prim.calm (W.place.ph g)) :
    okM (L.set g .away rnil) ∧ L.ph (L.set g .away rnil) = .away ∧
      W.prim.calm (W.place.ph (L.set g .away rnil)) :=
  ⟨(hW.okM_l _ _ _).mpr h, L.ph_set _ _ _, by rw [hW.place_l]; exact hc⟩

/-- The outer mutex's `ok` for `t` moved to the calm place `a` and `away` from the semaphore's mutex
before a call of the outer mutex (`Fits.okM_away`, `calm_set`). -/
theorem Fits.okM_awaySet (hW : W.Fits P UM US okM okS) {g : γ} {a : RwPh} (h : okM g)
    (ha : a = .out ∨ a = .wi ∨ a.isRd = true) (hs : S.place.ph g = (.out, .out)) :
    okM (L.set (W.set g a) .away rnil) ∧ L.ph (L.set (W.set g a) .away rnil) = .away ∧
      W.prim.calm (W.place.ph (L.set (W.set g a) .away rnil)) :=
  hW.okM_away ((hW.okM_set _ _).mpr h) (calm_set ha hs)

/-- A change `f` of `t`'s ghost value that keeps the semaphore's places and commutes with the
relabels to `out` and `away` keeps the client's `okM` out of the semaphore's code when the outer
mutex's `ok` is kept by it (`FLock.Fits.ok_set`/`ok_setPart`, at the calm place `out`). Out of the
calm places the view says nothing of `okM`. -/
theorem Fits.okM_map (hW : W.Fits P UM US okM okS) {f : γ → γ}
    (hs' : ∀ g, S.place.ph (f g) = S.place.ph g)
    (he : ∀ g, L.set (W.set (f g) .out) .away rnil = f (L.set (W.set g .out) .away rnil))
    (hok : ∀ g, (okM (f g) ∧ L.ph (f g) = .away ∧ W.prim.calm (W.place.ph (f g))) ↔
      (okM g ∧ L.ph g = .away ∧ W.prim.calm (W.place.ph g)))
    {g : γ} (hs : S.place.ph g = (.out, .out)) : okM (f g) ↔ okM g := by
  have ho := hok (L.set (W.set g .out) .away rnil)
  rw [← he] at ho
  have back : okM (L.set (W.set g .out) .away rnil) → okM g := fun h' =>
    (hW.okM_set _ _).mp ((hW.okM_l _ _ _).mp h')
  have back' : okM (L.set (W.set (f g) .out) .away rnil) → okM (f g) := fun h' =>
    (hW.okM_set _ _).mp ((hW.okM_l _ _ _).mp h')
  exact ⟨fun h' => back (ho.mp (hW.okM_awaySet h' (.inl rfl) (by rw [hs']; exact hs))).1,
    fun h' => back' (ho.mpr (hW.okM_awaySet h' (.inl rfl) hs)).1⟩

/-- The outer mutex's `set` keeps the client's `okM` out of the semaphore's code (`Fits.okM_map`
with `FLock.Pair.set_comm`). -/
theorem Fits.okM_m (hW : W.Fits P UM US okM okS) (g : γ) (q : LPh) (h : Res)
    (hs : S.place.ph g = (.out, .out)) : okM (M.set g q h) ↔ okM g :=
  hW.okM_map (f := (M.set · q h)) (fun g => hW.splace_m g q h)
    (fun g => by rw [hW.wset_m]; exact (W.pair.set_comm (W.set g .out) q h .away rnil).symm)
    (fun g => hW.m.ok_set g q h) hs

/-- The semaphore's places through the outer mutex's `setPart`. -/
theorem Fits.splace_part (hW : W.Fits P UM US okM okS) (g : γ) (r : Res) :
    S.place.ph (M.setPart g r) = S.place.ph g := congrArg Prod.snd (hW.m.ph_part g r)

/-- The outer mutex's `setPart` keeps the client's `okM` out of the semaphore's code
(`Fits.okM_map`). -/
theorem Fits.okM_part (hW : W.Fits P UM US okM okS) (g : γ) (r : Res)
    (hs : S.place.ph g = (.out, .out)) : okM (M.setPart g r) ↔ okM g :=
  hW.okM_map (f := (M.setPart · r)) (fun g => hW.splace_part g r)
    (fun g => by rw [hW.wset_part, W.pair.setPart, W.pair.setPart, L.setPart_set])
    (fun g => hW.m.ok_setPart g r) hs

/-- The rwlock's invariant in a state of the protocol (the outer mutex's view, `Fits.sub`). -/
theorem Fits.winv (hW : W.Fits P UM US okM okS) {G : ThreadId → γ} {m : Mem}
    (hi : P.inv G m) : ∃ rX, W.Inv G rX m := by
  obtain ⟨rX, -, hU⟩ := (hW.m.inv _ _).mp hi
  exact ⟨rX, hW.m.sub _ _ _ hU⟩

/-- The semaphore's invariant in a state of the protocol (its view, `Fits.sub`). -/
theorem Fits.sinv (hW : W.Fits P UM US okM okS) {G : ThreadId → γ} {m : Mem}
    (hi : P.inv G m) : S.Inv G m := by
  obtain ⟨rX, -, hU⟩ := (hW.s.inv _ _).mp hi
  exact (hW.s.sub _ _ _ hU).2

/-- **The writer's wait at the semaphore** (`lockUncancelable`'s drain path: at `ww`, holding the
outer mutex, out of the semaphore's code), with a Plain part: the semaphore's wait admits it and
keeps it exactly (`SemImpl.wait_plain_pre`, `wait_plain_during`, `wait_plain_post`). The writer
naps the outer
mutex (`Fits.napW`), takes the posted resource at the semaphore (`SemImpl.wait_wp_resource` with
`gx := W.set · .wr` and the pool as `T`, with `R` at the take's client parts: `pool_posted`), and
unnaps at `wr` (`Fits.unnapW`). The take's premises are the component's: the count and the pool
(`cnt_posted`, `cnt_idle`, `pool_posted`, `pool_idle`, with `Inv.one`: no other writer), `US`'s
stability (`utake`), the condition's room (only the writer at `ww` waits there: `wtw`, `Inv.one`)
and its liveness (`wlive`). -/
theorem wp_waitW (hW : W.Fits P UM US okM okS) (hcost : P.cost = none)
    (I : SemImpl Tgt ι) (hLc : L.c = I.c) {p : Ptr} (hp : p = S.p)
    (hww : W.ph g = .ww) (hmh : M.ph g = .holds) (hlo : L.ph g = .out)
    (hlh : L.held g = rnil) (hco : C.ph g = .out) (hso : S.ph g = .out) (hok : okS g)
    (hu : (M.part g).Plain) (io : ι) (hgv : P.Gives (I.env io)) (hi : P.inv (upd G t g) m)
    (hc : m.current = t) :
    P.WP t (I.wait p io) (fun _ G' m' d' => d' < n ∧ m'.current = t ∧ ∃ r,
      (∃ G₀, W.R (W.xs (upd G₀ t g)) r) ∧ FHeap.Disjoint (M.part g).heap r.heap ∧
      P.inv (upd G' t (W.set (M.setPart g (rsum (M.part g) r)) .wr)) m') G m n := by
  obtain ⟨gN, hgN⟩ : ∃ gN, gN = M.set g .holdsAway (M.held g) := ⟨_, rfl⟩
  have hiN : P.inv (upd G t gN) m := by rw [hgN]; exact hW.napW hww hlo hmh hi
  have hwN : W.ph gN = .ww := by rw [hgN, (hW.ph_m _ _ _).1, hww]
  have hcN : C.ph gN = .out := by rw [hgN, (hW.ph_m _ _ _).2.1, hco]
  have hsN : S.ph gN = .out := by rw [hgN, (hW.ph_m _ _ _).2.2, hso]
  have hmN : M.ph gN = .holdsAway := by rw [hgN, M.ph_set]
  have hlN : L.ph gN = .out := by rw [hgN, W.pair.ph_ab, hlo]
  have hlhN : L.held gN = rnil := by rw [hgN, W.pair.held_ab, hlh]
  have hpN : L.part gN = M.part g := by rw [hgN, ← W.pair.part, M.part_set]
  have hokN : okS gN ∧ (M.ph gN = .away ∨ M.ph gN = .holdsAway) :=
    ⟨by rw [hgN]; exact (hW.okS_m _ _ _).mpr hok, .inr hmN⟩
  have hu' : (L.part gN).Plain := by rw [hpN]; exact hu
  have hgw : ∀ rL, W.ph (L.set (S.set gN .wt) .holds rL) = .ww := fun _ => by
    rw [W.ph_l, ph_s, hwN]
  -- at the take `t` is the only writer, so the state after it is not posted
  have hnp : ∀ {G₁ rL rX m₁}, W.Inv (upd G₁ t (L.set (S.set gN .wt) .holds rL)) rX m₁ →
      ¬ RwPosted W.ph (upd G₁ t (W.set gN .wr)) := by
    rintro G₁ rL rX m₁ hI ⟨⟨u, hu⟩, -, -⟩
    by_cases e : u = t
    · subst e; rw [upd_self, W.ph_set] at hu; cases hu
    · rw [upd_ne _ _ e] at hu
      exact e (hI.one u t (by rw [upd_ne _ _ e, hu]; rfl) (by rw [upd_self, hgw]; rfl))
  have hpo : ∀ {G₁ : ThreadId → γ}, S.cnt (upd G₁ t gN) ≠ 0 →
      RwPosted W.ph (upd G₁ t gN) :=
    fun h0 => Classical.byContradiction fun hn => h0 (W.cnt_idle _ hn)
  refine WP.mono ?_ (I.wait_wp_resource hW.s hcost hLc hp t gN (fun _ => W.set gN .wr)
    (fun Y r => S.Pool Y r ∧ ∃ G₀, W.R (W.xs (upd G₀ t g)) r) hlN hcN hsN
    ((W.wx_iff gN).mpr hwN) hokN (fun _ => by rw [W.lph, hlN]) (fun _ => by rw [W.lheld, hlhN])
    (fun _ => by rw [cph_w, hcN]) (fun _ => by rw [sph_w, hsN])
    (fun _ => ⟨(hW.okS_set _ _).mpr hokN.1, by rw [hW.mph]; exact hokN.2⟩)
    (fun rᵢ hr G₁ rL m₁ h₁ h0 => by
      obtain rfl := I.wait_plain_during t _ rᵢ hu' hr
      rw [L.setPart_self] at h₁
      obtain ⟨rX, hI⟩ := hW.winv h₁
      rw [W.cnt_posted _ (hpo h0), W.cnt_idle _ (hnp hI)]
      decide)
    (fun rᵢ hr G₁ rL m₁ h₁ h0 r hP => by
      obtain rfl := I.wait_plain_during t _ rᵢ hu' hr
      rw [L.setPart_self] at h₁
      obtain ⟨rX, hI⟩ := hW.winv h₁
      have hR := hP
      rw [W.pool_posted _ (hpo h0)] at hR
      have hx : W.xs (upd G₁ t gN) = W.xs (upd G₁ t g) := by
        rw [hgN]; exact upd_map W.x G₁ t (W.x_m g _ _)
      rw [W.pool_idle _ (hnp hI)]
      exact sep_comm (sep_emp.mpr ⟨hP, G₁, by rw [← hx]; exact hR⟩))
    (fun rᵢ hr G₁ rX m₁ h₁ h₂ r sh sc h0 hT hd hU hL hS hC => by
      obtain rfl := I.wait_plain_during t _ rᵢ hu' hr
      rw [L.setPart_self] at hU
      exact hW.utake G₁ rX m₁ t gN h₁ h₂ r sh sc hwN h0 hT.1 hd hU hL hS hC)
    (fun rᵢ hr G₁ rL m₁ h₁ _ n' _ => by
      obtain rfl := I.wait_plain_during t _ rᵢ hu' hr
      rw [L.setPart_self] at h₁
      obtain ⟨rX, hI⟩ := hW.winv h₁
      have hS₁ := hW.sinv h₁
      -- a thread registered at the condition is at `wt`, so the writer at `ww`: only `t`
      have h0 : C.nreg (upd G₁ t gN) n' = 0 := tsum_eq_zero fun u _ => by
        show (if (C.ph (upd G₁ t gN u)).isReg then 1 else 0) = 0
        by_cases e : u = t
        · subst e; rw [upd_self, hcN]; rfl
        · rw [upd_ne _ _ e]
          by_cases hr : (C.ph (G₁ u)).isReg = true
          · exfalso
            have hwt := hS₁.wt u (by rw [upd_ne _ _ e]; exact CPh.isReg_waits hr)
            have hw' := hW.wtw _ _ u h₁ hwt
            rw [upd_ne _ _ e] at hw'
            exact e (hI.one u t (by rw [upd_ne _ _ e, hw']; rfl) (by rw [upd_self, hgw]; rfl))
          · simp [hr]
      rw [h0]; decide)
    (fun G₁ m₁ hreg hla h₁ hs hsig hc0 => by
      obtain ⟨i, jr, e, he⟩ := hreg
      have hwt := (hW.sinv h₁).wt t (by rw [he]; rfl)
      exact hW.wlive t G₁ m₁ (hW.wtw _ _ t h₁ hwt) ⟨i, jr, e, he⟩ hla h₁ hs hsig hc0)
    io hgv G m n (I.wait_plain_pre t _ hu') hiN hc)
  rintro _ G' m' d' ⟨hd, hc', Y, r', r, hr', ⟨-, hR⟩, hdj, hi'⟩
  obtain rfl := I.wait_plain_post t _ r' hu' hr'
  rw [hpN] at hdj hi'
  rw [← W.pair.setPart] at hi'
  -- the unnap, at `wr`
  have hwr : W.ph (M.setPart (W.set gN .wr) (rsum (M.part g) r)) = .wr := by
    rw [(hW.ph_part _ _).1, W.ph_set]
  have hlx : L.ph (M.setPart (W.set gN .wr) (rsum (M.part g) r)) = .out := by
    rw [W.pair.setPart, L.ph_setPart, W.lph, hlN]
  have hmx : M.ph (M.setPart (W.set gN .wr) (rsum (M.part g) r)) = .holdsAway := by
    rw [M.ph_setPart, hW.mph, hmN]
  have hx : M.set (M.setPart (W.set gN .wr) (rsum (M.part g) r)) .holds
      (M.held (M.setPart (W.set gN .wr) (rsum (M.part g) r))) =
      M.setPart (W.set g .wr) (rsum (M.part g) r) := by
    rw [hgN, hW.wset_m, M.setPart_set, M.held_set, M.set_set]
    have := M.set_self (M.setPart (W.set g .wr) (rsum (M.part g) r))
    rwa [M.ph_setPart, hW.mph, hmh, M.held_setPart, hW.mheld] at this
  have := hW.unnapW hwr hlx hmx hi'
  rw [hx, ← hW.wset_part] at this
  exact ⟨hd, hc', r, hR, hdj, this⟩

end Proto

end FRw

/-- **A reader/writer lock implementation** in generated code with the contended value `c` of
its two mutexes (module doc): the four uncancelable entry points and their rules, for every
protocol with the component (`FRw.Fits`) that counts no turns. -/
structure RwLockImpl (Tgt : Type) (ι : Type := Io) where
  /-- `lockUncancelable(p, io)`. -/
  lock : Ptr → ι → ConcM Tgt Unit
  /-- `unlock(p, io)`. -/
  unlock : Ptr → ι → ConcM Tgt Unit
  /-- `lockSharedUncancelable(p, io)`. -/
  lockShared : Ptr → ι → ConcM Tgt Unit
  /-- `unlockShared(p, io)`. -/
  unlockShared : Ptr → ι → ConcM Tgt Unit
  /-- The contended value of the outer mutex and of the semaphore's mutex (`LockWord.c`). -/
  c : Nat
  /-- What the memory must hold for this code to run with an `Io` value: the mutex's and the
  semaphore's environments (`LockRules`, "The environment of an implementation"). -/
  env : ι → FAssn := fun _ => FAssn.emp
  env_persistent : ∀ io, Persistent (env io) := by intro _; exact Persistent.emp
  lockShared_wp : ∀ {γ X Y : Type} {M L : FLock γ} {C : FCond γ} {S : FSem γ Y L C}
    {W : FRw γ X Y M L C S} {P : Proto Tgt γ} {UM US : (ThreadId → γ) → Res → Mem → Prop}
    {okM okS : γ → Prop}, W.Fits P UM US okM okS → P.cost = none → M.c = c → L.c = c →
    ∀ {p : Ptr}, p = W.p → ∀ (t : ThreadId) (g : γ), W.Out g → okM g → okS g →
    (M.part g).Plain →
    -- room (`rwlock-reader-admission-room`): fewer than `2^31 - 1` other readers
    (∀ G m, P.inv G m → W.ph (G t) = .out → W.nrd G m + 1 < RwState.countBound) →
    ∀ (io : ι), P.Gives (env io) →
    ∀ (G : ThreadId → γ) (m : Mem) (d : Nat), P.inv (upd G t g) m → m.current = t →
    P.WP t (lockShared p io) (fun _ G' m' d' => d' < d ∧ m'.current = t ∧
      ∃ (q : Frac) (H : FHeap), 0 < q.val ∧ W.R (W.xs (upd G' t g)) ⟨H, Know.none, Ghost.unit⟩ ∧
        P.inv (upd G' t (W.set (M.setPart g (rsum (M.part g) (shareRes H q))) (.rd q H))) m')
      G m d
  unlockShared_wp : ∀ {γ X Y : Type} {M L : FLock γ} {C : FCond γ} {S : FSem γ Y L C}
    {W : FRw γ X Y M L C S} {P : Proto Tgt γ} {UM US : (ThreadId → γ) → Res → Mem → Prop}
    {okM okS : γ → Prop}, W.Fits P UM US okM okS → P.cost = none → M.c = c → L.c = c →
    ∀ {p : Ptr}, p = W.p → ∀ (t : ThreadId) (g : γ) (r₀ : Res) (q : Frac) (H : FHeap),
    W.ph g = .rd q H → M.ph g = .out → M.held g = rnil → L.ph g = .out → L.held g = rnil →
    C.ph g = .out → S.ph g = .out → M.part g = rsum r₀ (shareRes H q) → okM g → okS g →
    r₀.Plain →
    ∀ (io : ι), P.Gives (env io) →
    ∀ (G : ThreadId → γ) (m : Mem) (d : Nat), P.inv (upd G t g) m → m.current = t →
    P.WP t (unlockShared p io) (fun _ G' m' d' => d' ≤ d ∧ m'.current = t ∧
      P.inv (upd G' t (W.set (M.setPart g r₀) .out)) m') G m d
  lock_wp : ∀ {γ X Y : Type} {M L : FLock γ} {C : FCond γ} {S : FSem γ Y L C}
    {W : FRw γ X Y M L C S} {P : Proto Tgt γ} {UM US : (ThreadId → γ) → Res → Mem → Prop}
    {okM okS : γ → Prop}, W.Fits P UM US okM okS → P.cost = none → M.c = c → L.c = c →
    ∀ {p : Ptr}, p = W.p → ∀ (t : ThreadId) (g : γ), W.Out g → okM g → okS g →
    (M.part g).Plain →
    -- room (`rwlock-reader-admission-room`): fewer than `2^31 - 1` other pending writers
    (∀ G m, P.inv G m → W.ph (G t) = .out → W.nwi G m + 1 < RwState.countBound) →
    ∀ (io : ι), P.Gives (env io) →
    ∀ (G : ThreadId → γ) (m : Mem) (d : Nat), P.inv (upd G t g) m → m.current = t →
    P.WP t (lock p io) (fun _ G' m' d' => d' < d ∧ m'.current = t ∧
      ∃ r rM, (∃ G₀, W.R (W.xs (upd G₀ t g)) r) ∧ FHeap.Disjoint (M.part g).heap r.heap ∧
        P.inv (upd G' t (M.set (W.set (M.setPart g (rsum (M.part g) r)) .wr) .holds rM)) m')
      G m d
  unlock_wp : ∀ {γ X Y : Type} {M L : FLock γ} {C : FCond γ} {S : FSem γ Y L C}
    {W : FRw γ X Y M L C S} {P : Proto Tgt γ} {UM US : (ThreadId → γ) → Res → Mem → Prop}
    {okM okS : γ → Prop}, W.Fits P UM US okM okS → P.cost = none → M.c = c → L.c = c →
    ∀ {p : Ptr}, p = W.p → ∀ (t : ThreadId) (g : γ) (r₀ r : Res),
    W.ph g = .wr → M.ph g = .holds → L.ph g = .out → L.held g = rnil → C.ph g = .out →
    S.ph g = .out → M.part g = rsum r₀ r → FHeap.Disjoint r₀.heap r.heap → okM g → okS g →
    0 < r₀.gh.ac.frag .unmetered →
    (∀ G, W.R (W.xs (upd G t g)) r) →
    ∀ (io : ι), P.Gives (env io) →
    ∀ (G : ThreadId → γ) (m : Mem) (d : Nat), P.inv (upd G t g) m → m.current = t →
    P.WP t (unlock p io) (fun _ G' m' d' => d' ≤ d ∧ m'.current = t ∧
      P.inv (upd G' t (M.set (W.set (M.setPart g r₀) .out) .out rnil)) m') G m d

/-- **A reader/writer lock with its `tryLockShared`**, which never blocks: `true` and the thread is a
reader, as after `lockShared`; or `false` and it is where it was. No promise says that it succeeds on
a free lock (the outer mutex's `tryLock` may be a weak compare-exchange). -/
structure RwLockTryImpl (Tgt : Type) (ι : Type := Io) extends RwLockImpl Tgt ι where
  /-- `tryLockShared(p, io)`. -/
  tryLockShared : Ptr → ι → ConcM Tgt Bool
  tryLockShared_wp : ∀ {γ X Y : Type} {M L : FLock γ} {C : FCond γ} {S : FSem γ Y L C}
    {W : FRw γ X Y M L C S} {P : Proto Tgt γ} {UM US : (ThreadId → γ) → Res → Mem → Prop}
    {okM okS : γ → Prop}, W.Fits P UM US okM okS → P.cost = none → M.c = c → L.c = c →
    ∀ {p : Ptr}, p = W.p → ∀ (t : ThreadId) (g : γ), W.Out g → okM g → okS g →
    0 < (M.part g).gh.ac.frag .unmetered →
    -- room (`rwlock-reader-admission-room`), as for `lockShared`
    (∀ G m, P.inv G m → W.ph (G t) = .out → W.nrd G m + 1 < RwState.countBound) →
    ∀ (io : ι), P.Gives (env io) →
    ∀ (G : ThreadId → γ) (m : Mem) (d : Nat), P.inv (upd G t g) m →
    P.WP t (tryLockShared p io) (fun r G' m' d' => d' < d ∧ m'.current = t ∧
      ((r = true ∧ ∃ (q : Frac) (H : FHeap), 0 < q.val ∧
          W.R (W.xs (upd G' t g)) ⟨H, Know.none, Ghost.unit⟩ ∧
          P.inv (upd G' t (W.set (M.setPart g (rsum (M.part g) (shareRes H q))) (.rd q H))) m') ∨
       (r = false ∧ P.inv (upd G' t g) m')))
      G m d

end Zig
