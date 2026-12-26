import ZigLean.Conc.Base.Lock
import ZigLean.Conc.Base.WeakCas
import ZigLean.Sep.Core.Res
import ZigLean.Sep.Core.Triple

/-!
# The word of a lock

The part of a lock (`Io.Mutex` of Zig 0.16.0, `Thread.Mutex` of 0.15.2, translated from their std
code; the futex under it is the model) that reads no heap assertion: its mutex word, the places
of the threads in the lock's code, and the clocks of the accesses to the word. The lock over
full-state resources (`ZigLean/Sep/Sync/Lock.lean`) adds the resource that the lock owns and the
threads' parts (`FOwned`); its rules (`ZigLean/Sep/Sync/LockRules.lean`) are this file's rules
with the resource moved between a thread's part and the protocol's rest.

- **The word** (`LockWord`): 4 bytes at offset `o` of block `b`; its value while a thread can
  wait for the lock, `c` (`2` for `Io.Mutex`, `3` for `Thread.Mutex` on Linux, `1` for
  `Thread.Mutex` on macOS).
- **The places** (`P : ThreadId → LPh`): where each thread is in the lock's code.
- **The invariant** (`WInv P m`): the word is `0` if no thread holds the lock, else `1` or `c`; at
  most one thread holds it (`holds`, or `holdsAway`: at the futex wait of another object). The
  word's atomic location is an RMW chain, and no other location overlaps the word. An access to
  the word is atomic, or happened before every thread that has not ended. A thread in the futex
  queue waits at the word, at another futex (`away`), or holds the lock and sleeps at a futex of
  the lock's nest (`holdsAway`, `LockWord.nest`); if a thread waits at the word, a thread in the
  lock's code is not asleep, or is the holder at `holdsAway` (`wit`), so there is no deadlock at
  the word (for the holder asleep elsewhere, by the protocol's `FLock.Fits.holdLive`). The holder
  made the newest acquire of the word (`owner`).
- **A step of the lock's code** (`Step t m m'`): the threads, the groups and the other threads'
  clocks stay, only the word's bytes change, each new access is an atomic access to the word, the
  atomic layout changes at most by a new location at the word, the other threads' pending
  wakes stay, and only the stepping thread joins the futex queue (`newQ`).
- **The free resource's clocks** (`Owns P m h`): each access to `h` happened before every thread
  that has not ended, or before the release clock of the word's newest message. An acquire gives
  them to the acquiring thread's clock (`Acq`), a release takes them from the releasing thread's
  clock (`Rel`).
-/

namespace Zig

open Conc Proto

/-- The mutex word of a lock (module doc). -/
structure LockWord where
  /-- The block of the word. -/
  b : BlockId
  /-- The offset of the word in its block. -/
  o : Nat
  /-- The word's value while a thread can wait for the lock: `2` (`Io.Mutex`), `3` (`Thread.Mutex`,
  Linux) or `1` (`Thread.Mutex`, macOS: the word is only `0` or `1`). -/
  c : Nat := 2
  /-- `c = 0` is the **lock without a word**: a program whose threads share no mutex. Then `b` and `o`
  name no memory (`FLock.noWord`), and nobody is in the lock's code (`HasWord`, `WInv.noCode`). -/
  c_ok : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by decide
  /-- The futexes at which a holder of the lock may sleep: the inner objects of a lock order
  (`lock A; lock B`: `B`'s word is in `A`'s `nest`). None by default: a holder never sleeps. A
  protocol whose lock has a nest shows that a sleeping holder is not in a deadlock
  (`FLock.Fits.holdLive`). -/
  nest : Ptr → Prop := fun _ => False

namespace LockWord

variable (L : LockWord)

/-- The lock has a word (`c ≠ 0`). The facts about the word take it as an instance: a rule of the
lock's code has it from the word's in-use value (`MutexImpl.c`), a lock without a word never does. -/
class HasWord : Prop where
  ne : L.c ≠ 0

/-- The address of the word. -/
def ptr : Ptr := ⟨some L.b, (L.o : Int)⟩

/-- The futex key of the word in `m` (`Mem.wordKey`, private): the key of the lock's futex waits
and wakes (`Mem.keyAt_wordKey`). It reads only the block's address, so every memory with the same
block addresses has it (`LockWord.key_of_addrs`). A lock without a word has the key `2 ^ 64`, which
no pointer has: an address is a `usize` (`futexAddr`). -/
def key (m : Mem) : FutexKey := if L.c = 0 then ⟨false, 2 ^ 64⟩ else m.wordKey L.b L.o

/-- A futex key of the lock's `nest` in `m`: the private key of a pointer of the nest. A holder
sleeps at a nest futex only in the private domain (`WInv.waitNest`), the domain of every lock's
word (`key`), so a nest of inner locks' words has exactly their keys (`FLock.holdLive_inners`). -/
def NestKey (m : Mem) (k : FutexKey) : Prop := ∃ p, L.nest p ∧ m.keyAt p false = some k

/-- The key of a lock with a word is its word's. -/
theorem key_eq [h : L.HasWord] (m : Mem) : L.key m = m.wordKey L.b L.o := if_neg h.ne

/-- The key of a lock without a word reads no memory. -/
theorem key_noWord (h : ¬ L.HasWord) (m m' : Mem) : L.key m' = L.key m := by
  unfold key; simp only [Decidable.byContradiction fun hc => h ⟨hc⟩, if_true]

/-- No pointer has the key of a lock without a word. -/
theorem keyAt_ne_key (h : ¬ L.HasWord) (m : Mem) {m' : Mem} {p : Ptr} {s : Bool} {k : FutexKey}
    (hk : m'.keyAt p s = some k) : k ≠ L.key m := by
  have hc : L.c = 0 := Decidable.byContradiction fun hc => h ⟨hc⟩
  obtain ⟨a, -, rfl⟩ := Option.map_eq_some_iff.mp hk
  intro e
  have ha : futexAddr a = 2 ^ 64 := by simpa [key, hc] using congrArg FutexKey.addr e
  unfold futexAddr at ha; omega

/-- The word's key stays while its block does, at its address (`FStepIn.addrs`). -/
theorem key_of_addrs {m m' : Mem} (h : m.SameAddrs m') {blk : Block}
    (hb : m.blocks[L.b]? = some blk) : L.key m' = L.key m := by
  unfold key; rw [h.wordKey hb L.o false]

/-- The word's key stays while the blocks do (`Mem.wordKey_of_blocks`). -/
theorem key_of_blocks {m m' : Mem} (h : m'.blocks = m.blocks) : L.key m' = L.key m := by
  unfold key; rw [Mem.wordKey_of_blocks h L.b L.o false]

theorem NestKey.of_addrs {m m' : Mem} {k : FutexKey} (h : m.SameAddrs m') (hk : L.NestKey m k) :
    L.NestKey m' k := by
  obtain ⟨p, hn, hp⟩ := hk
  exact ⟨p, hn, Mem.keyAt_of_addrs h hp⟩

/-- The values of the word: `0`, `1`, `c`. -/
def Val (w : Nat) : Prop := w = 0 ∨ w = 1 ∨ w = L.c

theorem Val.lt {w : Nat} (h : L.Val w) : w < 4 := by
  rcases L.c_ok with hc | hc | hc | hc <;> rcases h with rfl | rfl | rfl <;> omega

theorem c_ne0 [h : L.HasWord] : L.c ≠ 0 := h.ne
theorem c_lt : L.c < 4 := by rcases L.c_ok with h | h | h | h <;> omega
theorem val0 : L.Val 0 := .inl rfl
theorem val1 : L.Val 1 := .inr (.inl rfl)
theorem valC : L.Val L.c := .inr (.inr rfl)

/-- The word holds `v`. -/
def U32 (m : Mem) (v : BitVec 32) : Prop :=
  (intOfBytes 32 (curBytes m L.b L.o 4)).run = some (.ok v)

/-- The four bytes `bs` hold the state `w` (`Val`): the integer `w`; but `os_unfair_lock`'s word
(`c = 1`, its one in-use state) holds the lock's handle bytes (`unfairHeld`) while the lock is in
use, since premise OSL-01 promises no encoding of a held lock: then the word has no integer value. -/
def Bytes (bs : Array Byte) (w : Nat) : Prop :=
  if L.c = 1 ∧ w ≠ 0 then bs = unfairHeld
  else (intOfBytes 32 bs).run = some (.ok (BitVec.ofNat 32 w))

/-- The word holds the state `w` (`Bytes`). -/
def Word (m : Mem) (w : Nat) : Prop := L.Bytes (curBytes m L.b L.o 4) w

/-- A word that is not `os_unfair_lock`'s holds its states as integers. -/
theorem bytes_int (hc : L.c ≠ 1) {bs : Array Byte} {w : Nat} :
    L.Bytes bs w ↔ (intOfBytes 32 bs).run = some (.ok (BitVec.ofNat 32 w)) := by
  unfold Bytes; simp [hc]

/-- The free state is the integer `0` (OSL-01: `OS_UNFAIR_LOCK_INIT`). -/
theorem bytes_zero {bs : Array Byte} :
    L.Bytes bs 0 ↔ (intOfBytes 32 bs).run = some (.ok (BitVec.ofNat 32 0)) := by
  unfold Bytes; simp

theorem word_u32 (hc : L.c ≠ 1) {m : Mem} {w : Nat} : L.Word m w ↔ L.U32 m (BitVec.ofNat 32 w) :=
  L.bytes_int hc

theorem word_zero {m : Mem} : L.Word m 0 ↔ L.U32 m (BitVec.ofNat 32 0) := L.bytes_zero

/-- `os_unfair_lock`'s in-use state is its handle bytes. -/
theorem bytes_held (hc : L.c = 1) {bs : Array Byte} {w : Nat} (hw : w ≠ 0) :
    L.Bytes bs w ↔ bs = unfairHeld := by
  unfold Bytes; simp [hc, hw]

/-- `h` has no byte of the word. -/
abbrev Off (h : Heap) : Prop := ∀ [L.HasWord] (x), L.o ≤ x → x < L.o + 4 → h (L.b, x) = none

/-- The byte `l` is a byte of the word. -/
def In (l : Loc) : Prop := l.1 = L.b ∧ L.o ≤ l.2 ∧ l.2 < L.o + 4 ∧ L.HasWord

/-- The bytes of the word of a lock that has one. -/
theorem in_iff [h : L.HasWord] {l : Loc} :
    L.In l ↔ l.1 = L.b ∧ L.o ≤ l.2 ∧ l.2 < L.o + 4 :=
  ⟨fun ⟨a, b, c, _⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, b, c, h⟩⟩

instance : Decidable L.HasWord := decidable_of_iff (L.c ≠ 0) ⟨fun h => ⟨h⟩, fun h => h.ne⟩

instance (l : Loc) : Decidable (L.In l) := by unfold In; infer_instance

/-- The word's location shape. -/
def shape : Shape := (L.b, L.o, 4)

/-- The word's atomic location is location `i`, `l`. -/
def Loc (m : Mem) (i : Nat) (l : ALoc) : Prop :=
  m.atomics.findIdx? (fun l => l.block == L.b && l.off == L.o) = some i ∧ m.atomics[i]? = some l

/-- The word's atomic location: no other location overlaps the word; the location is an RMW
chain of 4-byte messages that hold `0`, `1` or `c` (`Bytes`), its newest message has the word's
bytes, and every plain write to the word happened before that message. -/
structure LocOk (m : Mem) : Prop where
  only : ∀ l ∈ m.atomics, l.block = L.b → l.off < L.o + 4 → L.o < l.off + l.len → l.off = L.o
  ok : ∀ i l, L.Loc m i l → l.len = 4 ∧ 0 < l.msgs.size ∧ l.Chain ∧
    (∀ j (h : j < l.msgs.size), ∃ w, L.Val w ∧ L.Bytes l.msgs[j].bytes w) ∧
    ALoc.lastBytes l = curBytes m L.b L.o 4
  plain : ∀ i l, L.Loc m i l → PlainLe m L.b L.o 4 l.lastClock

/-- The clock `c` happened before every thread that has not ended (`gone`) at the places `P`: a
thread that ended does not access the word or the resource again (the lock word's live set,
`AllLeOn`). -/
abbrev LiveLe (P : ThreadId → LPh) (m : Mem) (c : VClock) : Prop :=
  AllLeOn (fun u => P u ≠ .gone) m c

/-- The clock `c` happened before the release clock of the newest message of the word. -/
def Before (m : Mem) (c : VClock) : Prop :=
  ∃ i l, L.Loc m i l ∧ VClock.le c (l.msgs.back!).relClock = true ∧ L.HasWord

/-- The free lock owns `h` at the places `P`: each access to it (or to a block that does not
exist yet) happened before every thread that has not ended, or before the release clock of the
newest message of the word. With `w` (**read ownership**, `Mem.OwnsR`) only each write: the free
lock's partial read shares, which other holders of the share may read meanwhile
(`docs/sep-full-state.md` §Read shares, option R). -/
def Owns (P : ThreadId → LPh) (m : Mem) (h : Heap) (w : Bool := false) : Prop :=
  ∀ e ∈ m.footprint, (w = true → e.kind.isWrite = true) → (e.Touches h ∨ m.blocks.size ≤ e.block) →
    LiveLe P m e.clock ∨ L.Before m e.clock

/-- The free lock's resource `r`: its exclusive bytes owned, its shared bytes read
(`docs/sep-full-state.md` §Read shares; `Mem.OwnsRes` for a thread). -/
def OwnsRes (P : ThreadId → LPh) (m : Mem) (r : Res) : Prop :=
  L.Owns P m r.excl ∧ L.Owns P m r.shared true

/-- The access `e` touches a byte of the word (`FootprintEntry.Touches`). -/
def Hits (e : FootprintEntry) : Prop :=
  e.block = L.b ∧ ∃ x, e.off ≤ x ∧ x < e.off + e.len ∧ L.o ≤ x ∧ x < L.o + 4 ∧ L.HasWord

/-- No thread holds the lock (awake or at another object's futex wait). -/
def Free (P : ThreadId → LPh) : Prop := ∀ u, (P u).held = true → False

theorem Free.held {P : ThreadId → LPh} (h : Free P) (u : ThreadId) : (P u).held = false :=
  Bool.eq_false_iff.mpr (h u)

theorem Free.of_held {P : ThreadId → LPh} (h : ∀ u, (P u).held = false) : Free P := fun u hu => by
  rw [h u] at hu; cases hu

theorem Free.not {P : ThreadId → LPh} (h : Free P) {u : ThreadId} (hu : (P u).held = true) :
    False :=
  h u hu

/-- A thread waits at the word's key in `m` (`LockWord.key`) in the futex queue `ws`. -/
def Waits (m : Mem) (ws : Array (ThreadId × FutexKey)) : Prop := ws.any (·.2 == L.key m) = true

/-- The futex queue `ws` with the word's key in `m`: a thread at the word's key is at `lock`'s
futex wait; a thread at another key is `away`, or `holdsAway` at a key of the lock's `nest`. -/
def Queue (P : ThreadId → LPh) (m : Mem) (ws : Array (ThreadId × FutexKey)) : Prop :=
  ∀ w ∈ ws, (w.2 = L.key m ∧ P w.1 = .wait) ∨ (w.2 ≠ L.key m ∧ P w.1 = .away) ∨
    (w.2 ≠ L.key m ∧ P w.1 = .holdsAway ∧ L.NestKey m w.2)

/-- The queue in a memory with the same block addresses and the same key of the word
(`key_of_addrs`, `Step.key`). -/
theorem Queue.of_key {P : ThreadId → LPh} {m m' : Mem} {ws : Array (ThreadId × FutexKey)}
    (hk : L.key m' = L.key m) (h : m.SameAddrs m') (hq : L.Queue P m ws) :
    L.Queue P m' ws := fun w hw => by
  rw [hk]
  rcases hq w hw with hq | hq | ⟨h1, h2, h3⟩
  · exact .inl hq
  · exact .inr (.inl hq)
  · exact .inr (.inr ⟨h1, h2, NestKey.of_addrs L h h3⟩)

theorem Waits.of_key {m m' : Mem} {ws : Array (ThreadId × FutexKey)} (hk : L.key m' = L.key m)
    (hw : L.Waits m' ws) : L.Waits m ws := by
  unfold LockWord.Waits at hw; rw [hk] at hw; exact hw

/-- The word's block: live, with the word inside, aligned, writable, mapped at the word. -/
def BlkOk (m : Mem) : Prop :=
  ∃ blk, m.blocks[L.b]? = some blk ∧ blk.live = true ∧ L.o + 4 ≤ blk.bytes.size ∧
    (blk.addr + L.o) % 4 = 0 ∧ blk.kind ≠ .constGlobal ∧ blk.kind.mappedLo ≤ L.o

/-- The lock word's typed block invariant gives its actual aligned numeric address. -/
theorem BlkOk.ptrAddr_aligned {L : LockWord} {m : Mem} (h : L.BlkOk m) :
    ∃ a, (Zig.ptrAddr L.ptr).run m = pure (a, m) ∧ a % 4 = 0 := by
  obtain ⟨blk, hb, -, -, ha, -, -⟩ := h
  exact Zig.ptrAddr_aligned hb ha

/-- The word's private futex key is `LockWord.key`. -/
theorem BlkOk.keyAt {L : LockWord} [L.HasWord] {m : Mem} (h : L.BlkOk m) :
    m.keyAt L.ptr false = some (L.key m) := by
  obtain ⟨blk, hb, -⟩ := h
  rw [L.key_eq]; exact Mem.keyAt_wordKey hb L.o false

/-- The word's key stays in a memory with the same block addresses (`key_of_addrs`;
`Word.Ok.key_of_addrs`). -/
theorem BlkOk.key_of_addrs {L : LockWord} {m m' : Mem} (h : L.BlkOk m) (ha : m.SameAddrs m') :
    L.key m' = L.key m := by
  obtain ⟨blk, hb, -⟩ := h
  exact L.key_of_addrs ha hb

/-- The invariant of the word at the places `P` (module doc). -/
structure WInv (P : ThreadId → LPh) (m : Mem) : Prop where
  csize : m.clocks.size = m.threads.size
  live : ∀ u, P u ≠ .gone → u < m.threads.size ∧ joinedB m u = false
  blk : [L.HasWord] → L.BlkOk m
  word : [L.HasWord] → ∃ w, L.Val w ∧ L.Word m w ∧ (w = 0 ↔ Free P)
  /-- Nobody is in the code of a lock without a word. -/
  noCode : ¬ L.HasWord → ∀ u, (P u).busy = false
  one : ∀ u v, (P u).held = true → (P v).held = true → u = v
  loc : [L.HasWord] → L.LocOk m
  /-- An access to the word is atomic, or happened before every thread that has not ended. -/
  wfp : ∀ e ∈ m.footprint, L.Hits e →
    (e.kind.isAtomic = true ∧ SomeLe m e.clock) ∨ LiveLe P m e.clock
  /-- The release clock of the newest message happened before a thread, and before the holder. -/
  rel : ∀ [L.HasWord] (i l), L.Loc m i l → SomeLe m (l.msgs.back!).relClock ∧
    ∀ u, (P u).held = true → VClock.le (l.msgs.back!).relClock (m.clocks[u]!) = true
  fq : L.Queue P m m.waiters
  /-- A thread at the word has a witness in the lock's code: a busy thread that is not asleep at
  the word. A thread at `spin`, `wake` or `holds` is never in the queue (`fq`); a holder at
  `holdsAway` may sleep at a futex of the `nest` (`FLock.Fits.holdLive`). -/
  wit : L.Waits m m.waiters → ∃ v, v < m.threads.size ∧
    (P v = .wait → m.waiters.any (·.1 == v) = false) ∧
    (P v).busy = true ∧ ((P v).held = true → L.Word m L.c)
  /-- The holder made the most recent successful acquire of the word (`ALoc.holder`), for the
  owner check of the unlock (`Thread.mutexOwnerCheck`). -/
  owner : ∀ u, (P u).held = true → ∃ i l, L.Loc m i l ∧ l.holder = some u

/-- The lock's key stays in a memory with the same block addresses, with or without a word. -/
theorem WInv.key_of_addrs {L : LockWord} {P : ThreadId → LPh} {m m' : Mem} (h : L.WInv P m)
    (ha : m.SameAddrs m') : L.key m' = L.key m := by
  by_cases hw : L.HasWord
  · exact h.blk.key_of_addrs ha
  · exact L.key_noWord hw m m'

/-- The atomic layout after a step at the word: the same, or one new location at the word, apart
from every other one. -/
def ShapesStep (m m' : Mem) : Prop :=
  shapes m' = shapes m ∨ (shapes m' = shapes m ++ [L.shape] ∧ ∀ s ∈ shapes m, Apart s L.shape)

/-- A step of thread `t` in the lock's code: the threads, the groups, the other threads' clocks
and pending wakes stay, `t`'s clock does not get smaller, only the word's bytes can change, and
only `t` can join the futex queue. -/
structure Step (t : ThreadId) (m m' : Mem) : Prop where
  threads : m'.threads = m.threads
  fp : ∀ e ∈ m'.footprint, e ∈ m.footprint ∨
    (e.block = L.b ∧ e.off = L.o ∧ e.len = 4 ∧ e.kind.isAtomic = true ∧ SomeLe m' e.clock)
  groups : m'.groups = m.groups
  csize : m'.clocks.size = m.clocks.size
  others : ∀ u, u ≠ t → m'.clocks[u]! = m.clocks[u]!
  mine : VClock.le (m.clocks[t]!) (m'.clocks[t]!) = true
  bsize : m'.blocks.size = m.blocks.size
  blocks : m'.blocks = m.blocks ∨ ∃ blk bs, m.blocks[L.b]? = some blk ∧ blk.live = true ∧
    bs.size = 4 ∧ L.o + 4 ≤ blk.bytes.size ∧ m'.blocks = (m.write L.b blk L.o bs).blocks
  /-- The queue entries at other futex keys stay exactly (in order and number): the lock's futex
  wait adds an entry at the word's key, its wake removes entries at the word's key. -/
  waiters : m'.waiters.filter (·.2 != L.key m) = m.waiters.filter (·.2 != L.key m)
  /-- Another thread's pending wake stays: the lock's futex wake only adds entries, and only
  `t`'s own futex wait consumes one (`t`'s). -/
  woken : ∀ u, u ≠ t → m.woken.contains u = true → m'.woken.contains u = true
  /-- A clock that happened before the newest message of the word still does. -/
  before : ∀ c, L.Before m c → L.Before m' c
  /-- The actual array effect at the word: no change, or replacement of the first
  record at its address (appending the first record when it has none). All other
  records stay at their original indices, including records that overlap it. -/
  locs : m'.atomics = m.atomics ∨ ∃ l : ALoc, ALoc.shape l = L.shape ∧
    m'.atomics = match m.atomics.findIdx? (fun l => l.block == L.b && l.off == L.o) with
      | some i => m.atomics.set! i l
      | none => m.atomics.push l
  /-- A new access is by thread `t`, and happened before its new clock. -/
  fpt : ∀ e ∈ m'.footprint, e ∈ m.footprint ∨ (e.tid = t ∧ VClock.le e.clock (m'.clocks[t]!) = true)
  /-- The atomic layout changes at most by a new location at the word. -/
  shapes : L.ShapesStep m m'
  /-- The stack states, the placement, the step count and the environment stay (`Mem.Aux`). -/
  aux : m.Aux m'
  /-- The messages stay covered (`Mem.MsgCov`). -/
  cov : m.MsgCov → m'.MsgCov
  /-- Message ids are never reused during a step. -/
  nextMsg : m.nextMsg ≤ m'.nextMsg
  /-- Every frame disjoint from the word keeps its locations and views, for the explicit actor
  `t`. The destination's raw `current` is not constrained by this summary. -/
  atomics : ∀ hF, L.Off hF → ∃ σ,
    AMap hF { m with current := t } { m' with current := t } σ
  /-- A new queue entry is `t`'s: the lock's futex wait queues only its caller. Without it a step
  could queue another thread at the word, and another lock's invariant (whose `Queue` places
  that thread) would not survive this lock's step (the two-lock product). -/
  newQ : ∀ w ∈ m'.waiters, w ∉ m.waiters → w.1 = t
  /-- A lock without a word: the step changes no block and no location, accesses nothing and queues
  nobody. -/
  noWord : ¬ L.HasWord → m'.blocks = m.blocks ∧ m'.atomics = m.atomics ∧
    (∀ e ∈ m'.footprint, e ∈ m.footprint) ∧ ∀ w ∈ m'.waiters, w ∈ m.waiters

section

variable {L}

/-- A lock step keeps every block's address, so every futex key (`Mem.keyAt_of_addrs`). -/
theorem Step.addrs {t : ThreadId} {m m' : Mem} (hs : L.Step t m m') : m.SameAddrs m' := by
  rcases hs.blocks with h | ⟨blk, bs, hb, -, -, -, h⟩
  · exact Mem.SameAddrs.of_blocks h
  · exact (Mem.sameAddrs_write (o := L.o) (bs := bs) hb).trans
      (Mem.SameAddrs.of_blocks (m := m.write L.b blk L.o bs) h)

/-- A lock step keeps the word's futex key. -/
theorem Step.key {t : ThreadId} {m m' : Mem} (hs : L.Step t m m') : L.key m' = L.key m := by
  rcases hs.blocks with h | ⟨blk, bs, hb, -, -, -, -⟩
  · exact L.key_of_blocks h
  · exact L.key_of_addrs hs.addrs hb

/-- A lock step keeps the queue's keys. -/
theorem Queue.of_step {P : ThreadId → LPh} {t : ThreadId} {m m' : Mem}
    {ws : Array (ThreadId × FutexKey)} (hs : L.Step t m m') (hq : L.Queue P m ws) :
    L.Queue P m' ws :=
  hq.of_key L hs.key hs.addrs

theorem Waits.of_step {t : ThreadId} {m m' : Mem} {ws : Array (ThreadId × FutexKey)}
    (hs : L.Step t m m') (hw : L.Waits m' ws) : L.Waits m ws :=
  Waits.of_key L hs.key hw

/-- A record introduced by a lock step is a record of the lock word. This follows
from the actual array effect, without a layout or well-formedness premise. -/
theorem Step.atomic_mem {t : ThreadId} {m m' : Mem} (hs : L.Step t m m')
    {l : ALoc} (hl : l ∈ m'.atomics) : l ∈ m.atomics ∨ ALoc.shape l = L.shape := by
  rcases hs.locs with ha | ⟨new, hnew, ha⟩
  · exact .inl (ha ▸ hl)
  · rw [ha] at hl
    cases hf : m.atomics.findIdx? (fun l => l.block == L.b && l.off == L.o) with
    | some i =>
      rw [hf] at hl
      rcases Array.mem_or_eq_of_mem_setIfInBounds
          (by simpa only [Array.set!_eq_setIfInBounds] using hl) with hl | rfl
      · exact .inl hl
      · exact .inr hnew
    | none =>
      rw [hf] at hl
      rcases Array.mem_push.mp hl with hl | rfl
      · exact .inl hl
      · exact .inr hnew

/-- The first record at another address stays at the same index, with its complete
contents. Overlap with the lock word and duplicate records need no extra premise. -/
theorem Step.first_iff {t : ThreadId} {m m' : Mem} (hs : L.Step t m m')
    (b o : Nat) (hne : b ≠ L.b ∨ o ≠ L.o) (i : Nat) (l : ALoc) :
    (m'.atomics.findIdx? (fun l => l.block == b && l.off == o) = some i ∧
      m'.atomics[i]? = some l) ↔
    (m.atomics.findIdx? (fun l => l.block == b && l.off == o) = some i ∧
      m.atomics[i]? = some l) := by
  rcases hs.locs with ha | ⟨new, hnew, ha⟩
  · rw [ha]
  · obtain ⟨hbn, hon, _⟩ : new.block = L.b ∧ new.off = L.o ∧ new.len = 4 := by
      simpa only [ALoc.shape, LockWord.shape, Prod.mk.injEq] using hnew
    cases hf : m.atomics.findIdx? (fun l => l.block == L.b && l.off == L.o) with
    | some j =>
      obtain ⟨hj, hp, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hf
      have ⟨hbo, hoo⟩ : (m.atomics[j]).block = L.b ∧ (m.atomics[j]).off = L.o := by
        simpa only [Bool.and_eq_true, beq_iff_eq] using hp
      have hne' : (m.atomics[j]).block ≠ b ∨ (m.atomics[j]).off ≠ o := by
        simpa only [hbo, hoo] using hne.imp Ne.symm Ne.symm
      have hslot := Array.getElem?_eq_getElem hj
      rw [ha, hf, findIdx?_set_address hslot (hbn.trans hbo.symm) (hon.trans hoo.symm) b o]
      constructor
      · rintro ⟨hfi, hli⟩
        have hit := (Array.findIdx?_eq_some_iff_getElem.mp hfi).1
        have hold := Array.getElem?_eq_getElem hit
        have kept := first_set_address_ne hslot (hbn.trans hbo.symm) (hon.trans hoo.symm)
          hne' hfi hold
        exact ⟨hfi, hold.trans (kept.2.symm.trans hli)⟩
      · rintro ⟨hfi, hli⟩
        exact ⟨hfi, (first_set_address_ne hslot (hbn.trans hbo.symm) (hon.trans hoo.symm)
          hne' hfi hli).2⟩
    | none =>
      have hn : (new.block == b && new.off == o) = false := by
        by_cases hb : L.b = b
        · have ho : L.o ≠ o := by
            rcases hne with hn | hn
            · exact (hn hb.symm).elim
            · exact Ne.symm hn
          simp [hbn, hon, hb, ho]
        · simp [hbn, hon, hb]
      rw [ha, hf, Array.findIdx?_push, hn]
      cases hq : m.atomics.findIdx? (fun l => l.block == b && l.off == o) with
      | none => simp [hq]
      | some j =>
        have hj := (Array.findIdx?_eq_some_iff_getElem.mp hq).1
        simp only [hq, Option.some_or]
        constructor
        · rintro ⟨he, hl⟩
          cases he
          exact ⟨rfl, by rw [Array.getElem?_push_lt hj, ← Array.getElem?_eq_getElem hj] at hl; exact hl⟩
        · rintro ⟨he, hl⟩
          cases he
          exact ⟨rfl, (first_push hq hl new).2⟩

end

/-- The clock `c` owns `h` in `m`, with `w` only its writes (`Mem.OwnsC`, `Mem.OwnsRC`:
`ownsW_false`, `ownsW_true`). -/
def OwnsW (w : Bool) (m : Mem) (c : VClock) (h : Heap) : Prop :=
  ∀ e ∈ m.footprint, (w = true → e.kind.isWrite = true) → (e.Touches h ∨ m.blocks.size ≤ e.block) →
    VClock.le e.clock c = true

theorem ownsW_false {m : Mem} {c : VClock} {h : Heap} : OwnsW false m c h ↔ m.OwnsC c h :=
  ⟨fun ho e he ht => ho e he nofun ht, fun ho e he _ ht => ho e he ht⟩

theorem ownsW_true {m : Mem} {c : VClock} {h : Heap} : OwnsW true m c h ↔ m.OwnsRC c h :=
  ⟨fun ho e he hw ht => ho e he (fun _ => hw) ht, fun ho e he hw ht => ho e he (hw rfl) ht⟩

/-- An acquire of thread `t` from `m` to `m'`: what happened before the free lock in `m` at the
places `P` (before every thread that has not ended, or before the release clock of the word's
newest message) happened before `t`'s clock in `m'`. So `t` owns (may read) what the free lock
owns (may read), `Acq.ownsW`. -/
def Acq (P : ThreadId → LPh) (t : ThreadId) (m m' : Mem) : Prop :=
  ∀ c, LiveLe P m c ∨ L.Before m c → VClock.le c (m'.clocks[t]!) = true

/-- A release of thread `t` from `m` to `m'`: each heap without the word's bytes that `t`'s clock
owns (may read: `w`) in `m`, the free lock owns (may read) in `m'` at the places `P'`. -/
def Rel (t : ThreadId) (P' : ThreadId → LPh) (m m' : Mem) : Prop :=
  ∀ h w, OwnsW w m (m.clocks[t]!) h → L.Off h → L.Owns P' m' h w

/-- Thread `t` recorded an access to the word at its clock (an RMW's recorded access before its
message, whose clock is the thread's: the message is covered, `Mem.MsgCov`). -/
def Rec (m : Mem) (t : ThreadId) : Prop :=
  ∃ e ∈ m.footprint, e.block = L.b ∧ e.off = L.o ∧ 0 < e.len ∧ e.clock = m.clocks[t]!

variable {L}

/-! ## Basic facts (`allLe_mono`, `someLe_mono`: `ZigLean/Conc/Base/Lock.lean`) -/

theorem LiveLe.mono {P : ThreadId → LPh} {m m' : Mem} {c : VClock} (ht : m'.threads = m.threads)
    (hcl : ∀ u < m.threads.size, VClock.le (m.clocks[u]!) (m'.clocks[u]!) = true)
    (h : LiveLe P m c) : LiveLe P m' c := allLeOn_mono ht hcl h

/-- Fewer threads that have not ended. -/
theorem LiveLe.weaken {P P' : ThreadId → LPh} {m : Mem} {c : VClock}
    (hg : ∀ u, P' u ≠ .gone → P u ≠ .gone) (h : LiveLe P m c) : LiveLe P' m c :=
  AllLeOn.anti h hg

theorem Owns.weaken {P P' : ThreadId → LPh} {m : Mem} {h : Heap} {w : Bool}
    (hg : ∀ u, P' u ≠ .gone → P u ≠ .gone) (ho : L.Owns P m h w) : L.Owns P' m h w :=
  fun e he hw ht => (ho e he hw ht).imp (LiveLe.weaken hg) id

theorem Owns.sub {P : ThreadId → LPh} {m : Mem} {h h₁ : Heap} {w : Bool} (ho : L.Owns P m h w)
    (hs : ∀ l, h₁ l ≠ none → h l ≠ none) : L.Owns P m h₁ w :=
  fun e he hw ht => ho e he hw (ht.imp (fun ⟨x, h1, h2, h3⟩ => ⟨x, h1, h2, hs _ h3⟩) id)

/-- What the free lock owns, it may read. -/
theorem Owns.toR {P : ThreadId → LPh} {m : Mem} {h : Heap} (ho : L.Owns P m h) :
    L.Owns P m h true :=
  fun e he _ ht => ho e he nofun ht

theorem Owns.union {P : ThreadId → LPh} {m : Mem} {h₁ h₂ : Heap} {w : Bool}
    (h1 : L.Owns P m h₁ w) (h2 : L.Owns P m h₂ w) : L.Owns P m (h₁ ∪ h₂) w := by
  intro e he hw ht
  rcases ht with ⟨x, hx1, hx2, hx3⟩ | hb
  · by_cases hn : h₁ (e.block, x) = none
    · exact h2 e he hw (.inl ⟨x, hx1, hx2, by simpa [hn] using hx3⟩)
    · exact h1 e he hw (.inl ⟨x, hx1, hx2, hn⟩)
  · exact h1 e he hw (.inr hb)

/-- `wfp` for other places with fewer threads that have not ended. -/
theorem WInv.wfpW {P P' : ThreadId → LPh} {m : Mem} (hi : L.WInv P m)
    (hg : ∀ u, P' u ≠ .gone → P u ≠ .gone) :
    ∀ e ∈ m.footprint, L.Hits e →
      (e.kind.isAtomic = true ∧ SomeLe m e.clock) ∨ LiveLe P' m e.clock :=
  fun e he hh => (hi.wfp e he hh).imp id (LiveLe.weaken hg)

theorem ShapesStep.refl (m : Mem) : L.ShapesStep m m := .inl rfl

theorem ShapesStep.of_atomics {m m' : Mem} (h : m'.atomics = m.atomics) : L.ShapesStep m m' :=
  .inl (by simp only [shapes, h])

theorem ShapesStep.trans {m₁ m₂ m₃ : Mem} (h₁ : L.ShapesStep m₁ m₂) (h₂ : L.ShapesStep m₂ m₃) :
    L.ShapesStep m₁ m₃ := by
  rcases h₁ with e₁ | ⟨e₁, ha₁⟩ <;> rcases h₂ with e₂ | ⟨e₂, ha₂⟩
  · exact .inl (e₂.trans e₁)
  · exact .inr ⟨by rw [e₂, e₁], by rw [← e₁]; exact ha₂⟩
  · exact .inr ⟨by rw [e₂, e₁], ha₁⟩
  · exfalso
    have := ha₂ L.shape (by rw [e₁]; simp)
    rcases this rfl with h | h <;> simp [LockWord.shape] at h <;> omega

/-- No new queue entry: the new queue `ws'` is within the old one `ws` (`Step.newQ`). Generic in
the queue's key. -/
theorem newQ_of_sub {α : Type} {t : ThreadId} {ws ws' : Array (ThreadId × α)}
    (h : ∀ w ∈ ws', w ∈ ws) : ∀ w ∈ ws', w ∉ ws → w.1 = t :=
  fun w hw hn => absurd (h w hw) hn

/-- The one new queue entry is `t`'s (`Step.newQ` of a futex wait by `t`). -/
theorem newQ_push {α : Type} {t : ThreadId} {p : α} {ws : Array (ThreadId × α)} :
    ∀ w ∈ ws.push (t, p), w ∉ ws → w.1 = t := fun w hw hn => by
  rcases Array.mem_push.mp hw with hw | rfl
  · exact absurd hw hn
  · rfl

/-- A step that keeps the threads, the groups, the blocks, the clocks, the footprint, the atomic
locations, the queue entries at other futexes exactly, and (`hk`, by default unchanged) the other
threads' pending wakes; no thread but `t` joins the queue (`hq`, by default an unchanged
queue), and nobody does at a lock without a word (`hqw`). -/
theorem Step.same {t : ThreadId} {m m' : Mem} (ht : m'.threads = m.threads)
    (hg : m'.groups = m.groups) (hb : m'.blocks = m.blocks) (hc : m'.clocks = m.clocks)
    (hf : m'.footprint = m.footprint) (ha : m'.atomics = m.atomics)
    (hw : m'.waiters.filter (·.2 != L.key m) = m.waiters.filter (·.2 != L.key m))
    (hx : m.Aux m' := by exact ⟨rfl, rfl, rfl, rfl⟩)
    (hs : m'.seen = m.seen := by first | rfl | assumption)
    (hn : m.nextMsg ≤ m'.nextMsg := by first | exact Nat.le_refl _ | assumption)
    (hk : ∀ u, u ≠ t → m.woken.contains u = true → m'.woken.contains u = true :=
      by first | exact fun _ _ h => h | assumption)
    (hq : ∀ w ∈ m'.waiters, w ∉ m.waiters → w.1 = t :=
      by first | exact fun _ hw hn => absurd hw hn | assumption)
    (hqw : ¬ L.HasWord → ∀ w ∈ m'.waiters, w ∈ m.waiters :=
      by first | exact fun _ _ h => h | exact absurd inferInstance) : L.Step t m m' :=
  ⟨ht, fun e he => .inl (hf ▸ he), hg, by rw [hc], fun _ _ => by rw [hc],
    by rw [hc]; exact VClock.le_refl _, by rw [hb], .inl hb, hw, hk,
    fun _ ⟨i, l, hl, hle⟩ => ⟨i, l, by unfold LockWord.Loc; rw [ha]; exact hl, hle⟩, .inl ha,
    fun e he => .inl (hf ▸ he), .of_atomics ha, hx,
    (fun h => h.keep (fun _ hl _ => ha ▸ hl) (fun _ _ _ hin => hin.of_blocks hb) fun _ he => hf ▸ he),
    hn, fun _ _ => ⟨some, AMap.of_eq ha hs⟩, hq,
    fun h => ⟨hb, ha, fun _ he => hf ▸ he, hqw h⟩⟩

/-- A queue entry at another futex is in the queue after a lock step iff it was before (from the
exact `waiters` equality, which also keeps their order and multiplicity). -/
theorem Step.waiters_mem {t : ThreadId} {m m' : Mem} (hs : L.Step t m m')
    (w : ThreadId × FutexKey) (hw : w.2 ≠ L.key m) : w ∈ m'.waiters ↔ w ∈ m.waiters := by
  simpa only [Array.mem_filter, bne_iff_ne.mpr hw, and_true, eq_iff_iff]
    using congrArg (w ∈ ·) hs.waiters

/-- Filtering by `p && q` is filtering by `p` when `p` implies `q` on the members. -/
theorem _root_.Array.filter_and_of_imp {α : Type _} {xs : Array α} {p q : α → Bool}
    (h : ∀ a ∈ xs, p a = true → q a = true) :
    xs.filter (fun a => p a && q a) = xs.filter p := by
  apply Array.toList_inj.mp
  simp only [Array.toList_filter]
  refine List.filter_congr fun a ha => ?_
  cases hp : p a
  · simp
  · simp [h a (Array.mem_toList_iff.mp ha) hp]

/-- **A lock step keeps the queue at another futex exactly** (from `Step.waiters`, its part off the
word's key). -/
theorem Step.waitersAt {t : ThreadId} {m m' : Mem} (hs : L.Step t m m') {k : FutexKey}
    (hk : k ≠ L.key m) : m'.waiters.filter (·.2 == k) = m.waiters.filter (·.2 == k) := by
  have key : ∀ M : Mem, M.waiters.filter (·.2 == k) =
      (M.waiters.filter (·.2 != L.key m)).filter (·.2 == k) := fun M => by
    rw [Array.filter_filter, Array.filter_and_of_imp]
    intro a _ hae
    have : a.2 = k := by simpa using hae
    simpa [this] using hk
  rw [key m', key m, hs.waiters]

/-- A lock with a thread in its code has a word. -/
theorem WInv.hasWord {P : ThreadId → LPh} {m : Mem} (hi : L.WInv P m) {u : ThreadId}
    (hu : (P u).busy = true) : L.HasWord :=
  Decidable.byContradiction fun h => by rw [hi.noCode h u] at hu; cases hu

/-- The same memory, but `current`, `seen`, `nextMsg` and `woken`. -/
theorem WInv.same {P : ThreadId → LPh} {m : Mem} (hi : L.WInv P m) (c : ThreadId)
    (s : Array (ThreadId × Nat × Nat)) (k : Nat) (w : Array ThreadId) :
    L.WInv P { m with current := c, seen := s, nextMsg := k, woken := w } :=
  ⟨hi.csize, hi.live, hi.blk, hi.word, hi.noCode, hi.one, ⟨hi.loc.only, hi.loc.ok, hi.loc.plain⟩, hi.wfp,
    hi.rel, hi.fq, hi.wit, hi.owner⟩

/-- The same memory, but the groups and who is on the SC order. -/
theorem WInv.groups {P : ThreadId → LPh} {m : Mem} (hi : L.WInv P m) (gs : Array (Ptr × GroupEntry))
    {so : Array ThreadId} : L.WInv P { m with scOff := so, groups := gs } :=
  ⟨hi.csize, hi.live, hi.blk, hi.word, hi.noCode, hi.one, ⟨hi.loc.only, hi.loc.ok, hi.loc.plain⟩, hi.wfp,
    hi.rel, hi.fq, hi.wit, hi.owner⟩

/-- The invariant does not read which threads are on the SC order, nor the compared futex words. -/
theorem WInv.sc {P : ThreadId → LPh} {m : Mem} (hi : L.WInv P m) (so : Array ThreadId)
    (cp : Array (ThreadId × BlockId × Nat)) : L.WInv P { m with scOff := so, compared := cp } :=
  ⟨hi.csize, hi.live, hi.blk, hi.word, hi.noCode, hi.one, ⟨hi.loc.only, hi.loc.ok, hi.loc.plain⟩, hi.wfp,
    hi.rel, hi.fq, hi.wit, hi.owner⟩

theorem WInv.current {P : ThreadId → LPh} {m : Mem} (hi : L.WInv P m) (t : ThreadId) :
    L.WInv P { m with current := t } :=
  hi.same t m.seen m.nextMsg m.woken

/-- The queue with fewer threads, whose places stay. -/
theorem Queue.mono {P P' : ThreadId → LPh} {m : Mem} {ws ws' : Array (ThreadId × FutexKey)}
    (hq : L.Queue P m ws) (hsub : ∀ w ∈ ws', w ∈ ws) (hph : ∀ w ∈ ws', P' w.1 = P w.1) :
    L.Queue P' m ws' := fun w hw => by
  rw [hph w hw]; exact hq w (hsub w hw)

theorem joinedB_congr {m m' : Mem} (h : m'.threads = m.threads) : joinedB m' = joinedB m := by
  funext u; unfold joinedB; rw [h]

/-- The place of `t` changed to `p`. -/
theorem upd_apply {P : ThreadId → LPh} {t u : ThreadId} {p : LPh} :
    upd P t p u = if u = t then p else P u := by
  unfold upd; split <;> rfl

/-- Nobody in the lock's code (`LPh.busy`), after `t` goes to a place out of it. -/
theorem noCode_upd {P : ThreadId → LPh} (h : ∀ u, (P u).busy = false) (t : ThreadId) {p : LPh}
    (hp : p.busy = false) (u : ThreadId) : (upd P t p u).busy = false := by
  rw [upd_apply]; split
  · exact hp
  · exact h u

/-- A change of place of `t` that keeps whether it holds the lock (between places that do not
hold it, or between `holds` and `holdsAway`) keeps who holds it. -/
theorem held_upd {P : ThreadId → LPh} {t : ThreadId} {p : LPh} {b : Bool} (h1 : (P t).held = b)
    (h2 : p.held = b) (u : ThreadId) : (upd P t p u).held = (P u).held := by
  rw [upd_apply]; split
  · rename_i h; subst h; rw [h1, h2]
  · rfl

/-- At most one thread holds the lock (`one`): with `u` a holder, any other thread `t` is not. -/
theorem WInv.held_false_of_ne {P : ThreadId → LPh} {m : Mem} {t u : ThreadId} (hi : L.WInv P m)
    (hu : (P u).held = true) (h : u ≠ t) : (P t).held = false :=
  Bool.eq_false_iff.mpr fun ht => h (hi.one u t hu ht)

theorem free_upd {P : ThreadId → LPh} {t : ThreadId} {p : LPh} (h1 : (P t).held = false)
    (h2 : p.held = false) : Free (upd P t p) ↔ Free P :=
  forall_congr' fun u => by rw [held_upd h1 h2]

/-! ## The word in the heap -/

theorem BlkOk.cell {m : Mem} (h : L.BlkOk m) {x : Nat} (h1 : L.o ≤ x) (h2 : x < L.o + 4) :
    m.heap (L.b, x) ≠ none := by
  obtain ⟨blk, hb, hl, hs, -, -, hk⟩ := h
  simp only [Mem.heap, hb]
  rw [dite_eq_left_of_eq_true (eq_true ⟨hl, by omega, by omega⟩)]
  simp

/-- Each byte of the word is in the heap. -/
theorem WInv.wordIn [L.HasWord] {P : ThreadId → LPh} {m : Mem} (hi : L.WInv P m) {x : Nat} (h1 : L.o ≤ x)
    (h2 : x < L.o + 4) : m.heap (L.b, x) ≠ none :=
  hi.blk.cell h1 h2

theorem BlkOk.access {m : Mem} (h : L.BlkOk m) :
    ∃ blk, m.blocks[L.b]? = some blk ∧ blk.live = true ∧ L.o + 4 ≤ blk.bytes.size ∧
      m.access L.ptr 4 4 = pure (L.b, blk, L.o) ∧ m.accessW L.ptr 4 4 = pure (L.b, blk, L.o) := by
  obtain ⟨blk, hb, hl, hs, ha, hk, hlo⟩ := h
  have hacc : m.access L.ptr 4 4 = pure (L.b, blk, L.o) := by
    have := access_of (p := L.ptr) (n := 4) (a := 4) (m := m) rfl hb hl (by simp [LockWord.ptr])
      (by simp only [LockWord.ptr]; omega) (by simpa [LockWord.ptr] using ha)
      (by simpa [LockWord.ptr] using hlo)
    simpa [LockWord.ptr] using this
  refine ⟨blk, hb, hl, hs, hacc, ?_⟩
  unfold Mem.accessW; rw [hacc]
  simp [hk, pure, bind, ExceptT.bind, ExceptT.mk, ExceptT.pure, ExceptT.bindCont]

/-- A heap disjoint from one with the word's bytes has none of them. -/
theorem off_of_disj {h hF : Heap} (hd : Heap.Disjoint h hF)
    (hw : ∀ [L.HasWord] (x), L.o ≤ x → x < L.o + 4 → hF (L.b, x) ≠ none) : L.Off h :=
  fun x h1 h2 => (hd (L.b, x)).resolve_right (hw x h1 h2)

theorem off_sub {h h₁ : Heap} (ho : L.Off h) (hs : ∀ l, h₁ l ≠ none → h l ≠ none) : L.Off h₁ :=
  fun x h1 h2 => by
    cases e : h₁ (L.b, x) with
    | none => rfl
    | some c => exact absurd (ho x h1 h2) (hs _ (by rw [e]; simp))

theorem off_union {h₁ h₂ : Heap} (h1 : L.Off h₁) (h2 : L.Off h₂) : L.Off (h₁ ∪ h₂) :=
  fun x a b => by simp [h1 x a b, h2 x a b]

theorem off_empty : L.Off Heap.empty := fun _ _ _ => rfl

/-- An access that overlaps the word hits it. -/
theorem hits_of [hw : L.HasWord] {e : FootprintEntry} (hb : e.block = L.b) (hel : 0 < e.len)
    (h1 : L.o < e.off + e.len) (h2 : e.off < L.o + 4) : L.Hits e := by
  by_cases ho : e.off ≤ L.o
  · exact ⟨hb, L.o, ho, h1, Nat.le_refl _, by omega, hw⟩
  · exact ⟨hb, e.off, Nat.le_refl _, by omega, by omega, h2, hw⟩

/-- A plain write to a byte of the word hits it. -/
theorem hits_of_plain [L.HasWord] {e : FootprintEntry} (h : plainHit L.b L.o 4 e = true) : L.Hits e :=
  have ⟨_, hel, h1, h2⟩ := plainHit_range h
  L.hits_of (plainHit_block h) hel h1 h2

/-- An access that does not hit the word is not a plain write to it. -/
theorem plainHit_false [L.HasWord] {e : FootprintEntry} (h : ¬ L.Hits e) :
    plainHit L.b L.o 4 e = false := by
  cases hp : plainHit L.b L.o 4 e
  · rfl
  · exact absurd (hits_of_plain hp) h

/-- An access that hits the word touches a heap with the word's bytes. -/
theorem touches_word {e : FootprintEntry} {h : Heap} (he : L.Hits e)
    (hw : ∀ [L.HasWord] (x), L.o ≤ x → x < L.o + 4 → h (L.b, x) ≠ none) : e.Touches h := by
  obtain ⟨hb, x, h1, h2, h3, h4, _⟩ := he
  exact ⟨x, h1, h2, by rw [hb]; exact hw x h3 h4⟩

/-- An access that touches no part of a heap with the word's bytes is not a plain write to it. -/
theorem plainHit_false_of [L.HasWord] {e : FootprintEntry} {h : Heap}
    (hw : ∀ x, L.o ≤ x → x < L.o + 4 → h (L.b, x) ≠ none) (hnt : ¬ e.Touches h) :
    plainHit L.b L.o 4 e = false :=
  plainHit_false fun hh => hnt (touches_word hh (hw ·))

/-- An access that touches a heap without the word's bytes, and whose bytes are the word's,
does not exist. -/
theorem not_touches_off [L.HasWord] {e : FootprintEntry} {h : Heap} (hoff : L.Off h) (hb : e.block = L.b)
    (ho : e.off = L.o) (hl : e.len = 4) : ¬ e.Touches h := by
  rintro ⟨x, h1, h2, h3⟩
  rw [hb] at h3; rw [ho] at h1 h2; rw [hl] at h2
  exact h3 (hoff x h1 (by omega))

/-- The cells at the word up to `Cell.norm` (the byte, the address and the kind's constructor):
the same facts of its block, and the same word. -/
theorem word_congrN {m m' : Mem}
    (hw : ∀ x, L.o ≤ x → x < L.o + 4 →
      (m'.heap (L.b, x)).map Cell.norm = (m.heap (L.b, x)).map Cell.norm)
    (hb : L.BlkOk m) : L.BlkOk m' ∧ curBytes m' L.b L.o 4 = curBytes m L.b L.o 4 := by
  obtain ⟨blk, hblk, hl, hs, ha, hk, hlo⟩ := hb
  have hcell : ∀ x (_ : L.o ≤ x) (_ : x < L.o + 4), ∃ blk', m'.blocks[L.b]? = some blk' ∧ blk'.live = true ∧
      ∃ h' : x < blk'.bytes.size, blk'.kind.mappedLo ≤ x ∧
        (Cell.mk blk'.bytes[x] blk'.addr blk'.bytes.size blk'.kind).norm =
          (Cell.mk (blk.bytes[x]'(by omega)) blk.addr blk.bytes.size blk.kind).norm := by
    intro x h1 h2
    have hc : m.heap (L.b, x) =
        some ⟨blk.bytes[x]'(by omega), blk.addr, blk.bytes.size, blk.kind⟩ := by
      simp only [Mem.heap, hblk]; rw [dite_eq_left_of_eq_true (eq_true ⟨hl, by omega, by omega⟩)]
    have hc' := hw x h1 h2
    rw [hc] at hc'
    cases e : m'.heap (L.b, x) with
    | none => rw [e] at hc'; cases hc'
    | some c =>
      rw [e] at hc'
      obtain ⟨blk', hblk', hl', ho', rfl⟩ := Mem.heap_some e
      obtain ⟨blk'', hblk'', hlo'⟩ := Mem.heap_some_lo e
      rw [hblk'] at hblk''; cases hblk''
      exact ⟨blk', hblk', hl', ho', hlo', Option.some.inj hc'⟩
  obtain ⟨blk', hblk', hl', h0, hlo', hn0⟩ := hcell L.o (Nat.le_refl _) (by omega)
  have hA : blk'.addr = blk.addr := by
    have := congrArg Cell.addr hn0; simpa [Cell.norm] using this
  have hK : blk'.kind.norm = blk.kind.norm := by
    have := congrArg Cell.kind hn0; simpa [Cell.norm] using this
  have hsz : L.o + 4 ≤ blk'.bytes.size := by
    obtain ⟨blk₃, h₃, -, h3, -⟩ := hcell (L.o + 3) (by omega) (by omega)
    rw [hblk'] at h₃; cases h₃; omega
  refine ⟨⟨blk', hblk', hl', hsz, by rw [hA]; exact ha, fun e => hk ?_, hlo'⟩, ?_⟩
  · rw [e] at hK; cases hk' : blk.kind <;> rw [hk'] at hK <;> simp_all [BlockKind.norm]
  · unfold curBytes; rw [hblk, hblk']
    simp only [Option.map_some, Option.getD_some]
    apply Array.ext (by simp; omega)
    intro i h1 h2
    simp only [Array.size_extract] at h1 h2
    rw [Array.getElem_extract, Array.getElem_extract]
    obtain ⟨blk₃, h₃, -, h3, -, hn⟩ := hcell (L.o + i) (by omega) (by omega)
    rw [hblk'] at h₃; cases h₃
    have := congrArg Cell.byte hn; simpa [Cell.norm] using this

/-- The same cells at the word. -/
theorem word_congr {m m' : Mem}
    (hw : ∀ x, L.o ≤ x → x < L.o + 4 → m'.heap (L.b, x) = m.heap (L.b, x))
    (hb : L.BlkOk m) : L.BlkOk m' ∧ curBytes m' L.b L.o 4 = curBytes m L.b L.o 4 :=
  word_congrN (fun x h1 h2 => by rw [hw x h1 h2]) hb

/-! ## A step of a thread on its own part -/

/-- A narrowing of an access that hits the word is one that hits it. -/
theorem hits_narrows {e e₀ : FootprintEntry} (hn : e.Narrows e₀) (h : L.Hits e) : L.Hits e₀ := by
  obtain ⟨-, hb, -, ho, hl, -⟩ := hn
  obtain ⟨hb', x, h1, h2, h3, h4⟩ := h
  exact ⟨hb ▸ hb', x, by omega, by omega, h3, h4⟩

theorem someLe_le {m : Mem} {c c' : VClock} (hc : VClock.le c c' = true) (h : SomeLe m c') :
    SomeLe m c :=
  let ⟨u, hu, hle⟩ := h; ⟨u, hu, VClock.le_trans hc hle⟩

theorem LiveLe.le {P : ThreadId → LPh} {m : Mem} {c c' : VClock} (hc : VClock.le c c' = true)
    (h : LiveLe P m c') : LiveLe P m c := fun u hu hg => VClock.le_trans hc (h u hu hg)

/-- **The word's location stays** over a step whose frame `hF` has the word (`FStepIn`): the
word's location (if any) has the word's 4 bytes (`hok`), so it is in the frame. -/
theorem loc_fstep {m m' : Mem} {hF hR : Heap} (hs : FStepIn hF m m' hR)
    (hwF : ∀ x, L.o ≤ x → x < L.o + 4 → hF (L.b, x) ≠ none) (hok : ∀ i l, L.Loc m i l → l.len = 4)
    (l : ALoc) : (∃ i, L.Loc m' i l) ↔ (∃ i, L.Loc m i l) := by
  obtain ⟨σ, ha⟩ := hs.atomics
  refine (ha.first_iff (p := fun l => l.block == L.b && l.off == L.o)
    (fun l l' hb ho _ => by simp [hb, ho]) (fun i l hfi hl x h1 h2 => ?_)
    (fun l hp hpos => ⟨l.off, Nat.le_refl _, by omega, ?_⟩) l).symm
  · have hlen := hok i l ⟨hfi, hl⟩
    have hp : (l.block == L.b && l.off == L.o) = true := by
      have := Array.of_findIdx?_eq_some hfi; rw [hl] at this; exact this
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    rw [hp.1]; exact hwF x (by omega) (by omega)
  · simp only [Bool.and_eq_true, beq_iff_eq] at hp
    rw [hp.1, hp.2]; exact hwF L.o (Nat.le_refl _) (by omega)

/-- **The word's releases stay** over a step whose frame `hF` has the word (`loc_fstep`). -/
theorem WInv.before_fstep {P : ThreadId → LPh} {m m' : Mem} {hF hR : Heap} (hi : L.WInv P m)
    (hs : FStepIn hF m m' hR)
    (hwF : ∀ [L.HasWord] (x), L.o ≤ x → x < L.o + 4 → hF (L.b, x) ≠ none) :
    ∀ c, L.Before m c → L.Before m' c := by
  rintro c ⟨i, l, hl, hle, hw⟩
  obtain ⟨i', hl'⟩ := (L.loc_fstep hs (hwF ·) (fun i l hl => (hi.loc.ok i l hl).1) l).mpr ⟨i, hl⟩
  exact ⟨i', l, hl', hle, hw⟩

/-- A new access that may read the frame's shares `hR` (`FootprintEntry.ReadsIn`) does not hit the
word, which is in the frame and not a share of it. -/
theorem not_hits_of_reads {e : FootprintEntry} {hF hR : Heap} (hh : L.Hits e)
    (hr : e.ReadsIn hF hR) (hwF : ∀ [L.HasWord] (x), L.o ≤ x → x < L.o + 4 → hF (L.b, x) ≠ none)
    (hwR : ∀ [L.HasWord] (x), L.o ≤ x → x < L.o + 4 → hR (L.b, x) = none) : False := by
  obtain ⟨hb, x, h1, h2, h3, h4, _⟩ := hh
  have := (hr x h1 h2 (by rw [hb]; exact hwF x h3 h4)).2
  rw [hb] at this; exact this (hwR x h3 h4)

/-- A step of a thread on its own part (`FStepIn hF`, with the word in its frame `hF` and not in
its read shares `hR`), after which the word's cells are the same up to `Cell.norm`, keeps the
invariant. -/
theorem WInv.stepIn {P : ThreadId → LPh} {m m' : Mem} {hF hR : Heap} (hi : L.WInv P m)
    (hs : FStepIn hF m m' hR)
    (hwF : ∀ [L.HasWord] (x), L.o ≤ x → x < L.o + 4 → hF (L.b, x) ≠ none)
    (hwR : ∀ [L.HasWord] (x), L.o ≤ x → x < L.o + 4 → hR (L.b, x) = none)
    (hcells : ∀ [L.HasWord] (x), L.o ≤ x → x < L.o + 4 →
      (m'.heap (L.b, x)).map Cell.norm = (m.heap (L.b, x)).map Cell.norm) :
    L.WInv P m' := by
  have hjb : joinedB m' = joinedB m := joinedB_congr hs.threads
  have hcur : [L.HasWord] → curBytes m' L.b L.o 4 = curBytes m L.b L.o 4 :=
    (word_congrN (hcells ·) hi.blk).2
  have hcl : ∀ u < m.threads.size, VClock.le (m.clocks[u]!) (m'.clocks[u]!) = true :=
    fun u _ => hs.clock u
  have hU32 : ∀ [L.HasWord] (w), L.Word m' w ↔ L.Word m w := fun w => by
    unfold LockWord.Word; rw [hcur]
  have hloc : ∀ [L.HasWord] (l), (∃ i, L.Loc m' i l) ↔ ∃ i, L.Loc m i l :=
    L.loc_fstep hs (hwF ·) fun i l hl => (hi.loc.ok i l hl).1
  obtain ⟨σ, ha⟩ := hs.atomics
  refine ⟨by rw [hs.size, hs.threads]; exact hi.csize, fun u hu => ?_,
    (word_congrN (hcells ·) hi.blk).1, ?_, hi.noCode, hi.one,
    ⟨fun l hl hb h1 h2 => ?_, fun i l hl => ?_, fun i l hl => ?_⟩,
    fun e he hh => ?_, fun i l hl => ?_, by rw [hs.waiters]; exact (hi.fq.of_key L
      (hi.key_of_addrs hs.addrs) hs.addrs),
    fun hp => ?_, fun u hu => ?_⟩
  · rw [hs.threads, hjb]; exact hi.live u hu
  · intro _
    obtain ⟨w, hw, hu, hz⟩ := hi.word
    exact ⟨w, hw, (hU32 _).mpr hu, hz⟩
  · rcases ha.mem hl with ⟨l₀, hl₀, eb, eo, el⟩ | ⟨hpos, hoff⟩
    · rw [eo]; exact hi.loc.only l₀ hl₀ (eb ▸ hb) (by omega) (by omega)
    · exfalso
      have hx : ∃ x, l.off ≤ x ∧ x < l.off + l.len ∧ L.o ≤ x ∧ x < L.o + 4 :=
        ⟨if L.o ≤ l.off then l.off else L.o, by split <;> omega, by split <;> omega,
          by split <;> omega, by split <;> omega⟩
      obtain ⟨x, hx1, hx2, hx3, hx4⟩ := hx
      exact hwF x hx3 hx4 (hb ▸ hoff x hx1 hx2)
  · obtain ⟨i₀, hl₀⟩ := (hloc l).mp ⟨i, hl⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := hi.loc.ok i₀ l hl₀
    exact ⟨h1, h2, h3, h4, by rw [h5, hcur]⟩
  · obtain ⟨i₀, hl₀⟩ := (hloc l).mp ⟨i, hl⟩
    exact (hi.loc.plain i₀ l hl₀).fstep hs (hwF ·)
  · rcases hs.fp e he with ⟨e₀, he₀, hn⟩ | ⟨-, hnt, -⟩
    · rcases hi.wfp e₀ he₀ (L.hits_narrows hn hh) with ⟨ha, hle⟩ | hle
      · exact .inl ⟨hn.2.2.1 ▸ ha, someLe_mono hs.threads hcl (someLe_le hn.clock hle)⟩
      · exact .inr (LiveLe.mono hs.threads hcl (hle.le hn.clock))
    · exact (not_hits_of_reads hh hnt hwF hwR).elim
  · obtain ⟨i₀, hl₀⟩ := (hloc l).mp ⟨i, hl⟩
    obtain ⟨h1, h2⟩ := hi.rel i₀ l hl₀
    refine ⟨someLe_mono hs.threads hcl h1, fun u hu => ?_⟩
    exact VClock.le_trans (h2 u hu) (hcl u (hi.live u (LPh.ne_gone_of_held hu)).1)
  · obtain ⟨v, hv, hq, h1, h2⟩ :=
      hi.wit (Waits.of_key L (hi.key_of_addrs hs.addrs) (hs.waiters ▸ hp))
    exact ⟨v, hs.threads ▸ hv, hs.waiters ▸ hq, h1, fun hh =>
      have := hi.hasWord h1; (hU32 _).mpr (h2 hh)⟩
  · have := hi.hasWord (LPh.busy_of_held hu)
    obtain ⟨i, l, hl, hw⟩ := hi.owner u hu
    obtain ⟨j, hl'⟩ := (hloc l).mpr ⟨i, hl⟩
    exact ⟨j, l, hl', hw⟩

/-- A step of a thread on its own part keeps what the free lock owns in its frame (which has the
word, whose location has its 4 bytes). The step may read the frame's shares `hR`: the free lock
keeps what it owns off them (`hd`), and everything it may read (`w`). -/
theorem Owns.stepIn {P : ThreadId → LPh} {m m' : Mem} {hF hR h : Heap} {w : Bool}
    (ho : L.Owns P m h w) (hs : FStepIn hF m m' hR) (hsub : ∀ l, h l ≠ none → hF l ≠ none)
    (hwF : ∀ [L.HasWord] (x), L.o ≤ x → x < L.o + 4 → hF (L.b, x) ≠ none)
    (hok : ∀ [L.HasWord] (i l), L.Loc m i l → l.len = 4)
    (hd : w = false → ∀ l, h l ≠ none → hR l = none := by intro _ _ _; rfl) :
    L.Owns P m' h w := by
  intro e he hw htc
  rcases hs.fp e he with ⟨e₀, he₀, hn⟩ | ⟨-, hnt, hb, -⟩
  · have htc₀ : e₀.Touches h ∨ m.blocks.size ≤ e₀.block :=
      htc.imp hn.touches fun h => hn.2.1 ▸ Nat.le_trans hs.blocks h
    rcases ho e₀ he₀ (fun h => by rw [← hn.2.2.1]; exact hw h) htc₀ with h | ⟨i, l, hl, hle, hw⟩
    · exact .inl (LiveLe.mono hs.threads (fun u _ => hs.clock u) (h.le hn.clock))
    · obtain ⟨j, hl'⟩ := (L.loc_fstep hs (hwF ·) (hok · ·) l).mpr ⟨i, hl⟩
      exact .inr ⟨j, l, hl', VClock.le_trans hn.clock hle, hw⟩
  · rcases htc with ⟨x, h1, h2, h3⟩ | hb'
    · obtain ⟨hk, hr⟩ := hnt x h1 h2 (hsub _ h3)
      cases w with
      | true => rw [hw rfl] at hk; cases hk
      | false => exact absurd (hd rfl _ h3) hr
    · exact absurd hb' (Nat.not_le.mpr hb)

/-- A change of the place of thread `t` outside the lock's code: `t` is `out` or `away` before
and not in the futex queue (at `away` it may sleep at another object's futex, so the caller shows
it awake), and `out`, `gone` or `away` after. -/
theorem WInv.ghostOff {P : ThreadId → LPh} {m : Mem} {t : ThreadId} {p : LPh} (hi : L.WInv P m)
    (hph : P t = .out ∨ P t = .away) (hq : ∀ w ∈ m.waiters, w.1 ≠ t)
    (hg : p = .out ∨ p = .gone ∨ p = .away)
    (hlive : p ≠ .gone → t < m.threads.size ∧ joinedB m t = false) : L.WInv (upd P t p) m := by
  have hnh : (P t).held = false := by rcases hph with h | h <;> rw [h] <;> rfl
  have hgh : p.held = false := by rcases hg with h | h | h <;> rw [h] <;> rfl
  have htb : (P t).busy = false := by rcases hph with h | h <;> rw [h] <;> rfl
  have hphu : ∀ u, upd P t p u = if u = t then p else P u := fun u => upd_apply
  have hholds : ∀ u, (upd P t p u).held = true ↔ (P u).held = true := fun u => by
    rw [held_upd hnh hgh]
  have hfree : Free (upd P t p) ↔ Free P := free_upd hnh hgh
  have hgw : ∀ u, upd P t p u ≠ .gone → P u ≠ .gone := fun u h => by
    rw [hphu] at h; split at h
    · rename_i e; subst e; rcases hph with h' | h' <;> rw [h'] <;> decide
    · exact h
  refine ⟨hi.csize, fun u hu => ?_, hi.blk, ?_, fun h => noCode_upd (hi.noCode h) t
      (by rcases hg with h | h | h <;> rw [h] <;> rfl),
    fun u v hu hv => hi.one u v ((hholds u).mp hu)
    ((hholds v).mp hv), hi.loc, hi.wfpW hgw, fun i l hl => ?_, fun w hw => ?_, fun hp => ?_,
    fun u hu => hi.owner u ((hholds u).mp hu)⟩
  · rw [hphu] at hu
    split at hu
    · rename_i h; subst h; exact hlive hu
    · exact hi.live u hu
  · intro _; obtain ⟨w, hw, hu, hz⟩ := hi.word; exact ⟨w, hw, hu, hz.trans hfree.symm⟩
  · obtain ⟨h1, h2⟩ := hi.rel i l hl
    exact ⟨h1, fun u hu => h2 u ((hholds u).mp hu)⟩
  · rw [upd_ne _ _ (hq w hw)]; exact hi.fq w hw
  · obtain ⟨v, hv, hq, h1, h2⟩ := hi.wit hp
    have hvt : v ≠ t := fun e => by rw [e, htb] at h1; cases h1
    exact ⟨v, hv, by rw [upd_ne _ _ hvt]; exact hq, by rw [upd_ne _ _ hvt]; exact h1,
      fun hh => h2 (by rw [upd_ne _ _ hvt] at hh; exact hh)⟩

/-- A thread not at `wait`, `away` or `holdsAway` has no entry in the futex queue (`Queue`). -/
theorem WInv.notQ_mem {P : ThreadId → LPh} {m : Mem} {t : ThreadId} (hi : L.WInv P m)
    (hw : P t ≠ .wait) (ha : P t ≠ .away) (hh : P t ≠ .holdsAway) :
    ∀ w ∈ m.waiters, w.1 ≠ t := fun w hw' e => by
  rcases hi.fq w hw' with ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨-, h2, -⟩ <;> rw [e] at h2
  · exact hw h2
  · exact ha h2
  · exact hh h2

/-- A change of the place of thread `t` outside the lock's code: `t` is `out` before, and `out`,
`gone` or `away` after (`ghostOff`). -/
theorem WInv.ghost {P : ThreadId → LPh} {m : Mem} {t : ThreadId} {p : LPh} (hi : L.WInv P m)
    (hph : P t = .out) (hg : p = .out ∨ p = .gone ∨ p = .away)
    (hlive : p ≠ .gone → t < m.threads.size ∧ joinedB m t = false) : L.WInv (upd P t p) m :=
  hi.ghostOff (.inl hph) (hi.notQ_mem (by rw [hph]; decide) (by rw [hph]; decide)
    (by rw [hph]; decide)) hg hlive

/-! ## Spawn, join, start (`fork_clocks`: `ZigLean/Conc/Base/Lock.lean`) -/

/-- A spawn by `t`, which is out of the lock's code: the new thread starts out of it. -/
theorem WInv.fork {P : ThreadId → LPh} {m m' : Mem} {t c : ThreadId} {gt : Bool}
    (hi : L.WInv P m) (hout : P t = .out)
    (hf : ((Thread.forkWith gt).run { m with current := t }).run = some (.ok (c, m'))) :
    c = m.threads.size ∧ L.WInv (upd P c .out) m' ∧
      ∀ h w, L.Owns P m h w → L.Owns (upd P c .out) m' h w := by
  have hcs := hi.csize
  obtain ⟨ht, hjt⟩ := hi.live t (by rw [hout]; decide)
  have hjb := joinedB_fork hf
  rw [Proto.forkWith_run] at hf
  simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at hf
  obtain ⟨rfl, rfl⟩ := hf
  refine ⟨rfl, ?_⟩
  have hct : m.threads.size ≠ t := fun h => by rw [h] at ht; exact Nat.lt_irrefl _ ht
  have hGc : P m.threads.size = .gone := by
    cases hx : P m.threads.size <;> first | rfl |
      exact absurd (hi.live _ (by rw [hx]; decide)).1 (Nat.lt_irrefl _)
  have hjc : joinedB m m.threads.size = false := by
    simp [joinedB, Array.getElem?_eq_none (Nat.le_refl _)]
  have hphu : ∀ u, u ≠ m.threads.size → upd P m.threads.size .out u = P u := fun u hu => upd_ne _ _ hu
  have hnc : ∀ u, P u ≠ .gone → u ≠ m.threads.size := fun u hu e => by
    rw [e, hGc] at hu; exact hu rfl
  obtain ⟨hcl, hcn, hco⟩ := fork_clocks (hcs ▸ ht : t < m.clocks.size)
  have hall : ∀ {c : VClock}, LiveLe P m c → LiveLe (upd P m.threads.size .out) { m with
      current := t,
      clocks := (m.clocks.set! t (VClock.bump (m.clocks[t]!) t)).push (VClock.bump (m.clocks[t]!) t),
      threads := m.threads.push { spawner := t, joined := false, gated := gt } } c := by
    intro c h u hu hg
    simp only [Array.size_push] at hu
    by_cases hu' : u < m.threads.size
    · have hu'' : u ≠ m.threads.size := Nat.ne_of_lt hu'
      exact VClock.le_trans (h u hu' (by show P u ≠ .gone; rw [← hphu u hu'']; exact hg))
        (hcl u (hcs ▸ hu'))
    · have : u = m.threads.size := by omega
      subst this; rw [← hcs]
      exact VClock.le_trans (h t ht (by show P t ≠ .gone; rw [hout]; decide)) hcn
  have hsome : ∀ {c : VClock}, SomeLe m c → SomeLe { m with
      current := t,
      clocks := (m.clocks.set! t (VClock.bump (m.clocks[t]!) t)).push (VClock.bump (m.clocks[t]!) t),
      threads := m.threads.push { spawner := t, joined := false, gated := gt } } c := by
    rintro c ⟨u, hu, hle⟩
    exact ⟨u, by simp only [Array.size_push]; exact Nat.lt_succ_of_lt hu,
      VClock.le_trans hle (hcl u (hcs ▸ hu))⟩
  have hGh : (P m.threads.size).held = false := by rw [hGc]; rfl
  have hholds : ∀ u, (upd P m.threads.size .out u).held = true ↔ (P u).held = true := fun u => by
    rw [held_upd hGh rfl]
  have hfree : Free (upd P m.threads.size .out) ↔ Free P := free_upd hGh rfl
  have hloc : ∀ i l, L.Loc { m with
      current := t,
      clocks := (m.clocks.set! t (VClock.bump (m.clocks[t]!) t)).push (VClock.bump (m.clocks[t]!) t),
      threads := m.threads.push { spawner := t, joined := false, gated := gt } } i l ↔ L.Loc m i l :=
    fun _ _ => Iff.rfl
  refine ⟨⟨by simp [hcs], fun u hu => ?_, hi.blk, ?_, fun h => noCode_upd (hi.noCode h) _ rfl,
    fun u v hu hv => ?_, ⟨hi.loc.only, hi.loc.ok,
    hi.loc.plain⟩, fun e he hh => ?_, fun i l hl => ?_, fun w hw => ?_, fun hp => ?_,
    fun u hu => hi.owner u ((hholds u).mp hu)⟩, fun h w ho e he hw htc => ?_⟩
  · by_cases hc : u = m.threads.size
    · subst hc
      exact ⟨by simp only [Array.size_push]; exact Nat.lt_succ_self _, by rw [hjb]; exact hjc⟩
    · rw [hphu u hc] at hu
      obtain ⟨h1, h2⟩ := hi.live u hu
      exact ⟨by simp only [Array.size_push]; exact Nat.lt_succ_of_lt h1, by rw [hjb]; exact h2⟩
  · intro _; obtain ⟨w, hw, hu, hz⟩ := hi.word; exact ⟨w, hw, hu, hz.trans hfree.symm⟩
  · exact hi.one u v ((hholds u).mp hu) ((hholds v).mp hv)
  · rcases hi.wfp e he hh with ⟨ha, hle⟩ | hle
    · exact .inl ⟨ha, hsome hle⟩
    · exact .inr (hall hle)
  · obtain ⟨h1, h2⟩ := hi.rel i l hl
    refine ⟨hsome h1, fun u hu => ?_⟩
    rw [hholds] at hu
    have hu' := (hi.live u (LPh.ne_gone_of_held hu)).1
    have hut : u ≠ t := fun e => by rw [e, hout] at hu; exact absurd hu (by decide)
    show VClock.le _ ((_ : Array VClock)[u]!) = true
    rw [hco u (hcs ▸ hu') hut]; exact h2 u hu
  · have hwc : w.1 ≠ m.threads.size :=
      hnc w.1 (by rcases hi.fq w hw with ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨-, h2, -⟩ <;> rw [h2] <;> decide)
    rw [hphu w.1 hwc]; exact hi.fq w hw
  · obtain ⟨v, hv, hq, h1, h2⟩ := hi.wit hp
    have hvc : v ≠ m.threads.size := hnc v (fun e => by rw [e] at h1; cases h1)
    exact ⟨v, by simp only [Array.size_push]; exact Nat.lt_succ_of_lt hv,
      fun hn => hq (by rwa [hphu v hvc] at hn),
      by rw [hphu v hvc]; exact h1, fun hh => h2 (by rw [← hphu v hvc]; exact hh)⟩
  · exact (ho e he hw htc).imp hall id

/-- A join of `u` (which has ended) by `t` (out of the lock's code). -/
theorem WInv.join {P : ThreadId → LPh} {m m' : Mem} {t u : ThreadId} (hi : L.WInv P m)
    (hut : u ≠ t) (hu0 : u ≠ 0) (hout : P t = .out) (huo : P u = .gone)
    (hj : ((Thread.join u).run { m with current := t }).run = some (.ok ((), m'))) :
    L.WInv P m' ∧ ∀ h w, L.Owns P m h w → L.Owns P m' h w := by
  have hcs := hi.csize
  obtain ⟨ht, hjt⟩ := hi.live t (by rw [hout]; decide)
  obtain ⟨rec, hr, -, rfl⟩ := Proto.join_eq hj
  have hrl : rec.released = false := Proto.join_released hj hr
  have hul : u < m.threads.size := (Array.getElem?_eq_some_iff.mp hr).1
  have hjb : ∀ so w, joinedB { m with
      current := t
      clocks := m.clocks.set! t (VClock.merge (VClock.bump (m.clocks[t]!) t) (m.clocks[u]!))
      threads := m.threads.set! u { rec with joined := true }
      scOff := so } w =
      if w = u then true else joinedB m w := by
    intro so w
    unfold joinedB
    simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
    by_cases hw : w = u
    · subst hw; simp [hu0, hul, hrl]
    · simp [hw, Ne.symm hw]
  have hcl : ∀ w : Nat, VClock.le (m.clocks[w]!) ((m.clocks.set! t (VClock.merge
      (VClock.bump (m.clocks[t]!) t) (m.clocks[u]!)))[w]!) = true := by
    intro w
    rw [getElem!_set!_ite]
    split
    · rename_i h; rw [h.1]
      exact VClock.le_trans (VClock.le_bump _ _) (VClock.le_merge_left _ _)
    · exact VClock.le_refl _
  have hco : ∀ w : Nat, w ≠ t → (m.clocks.set! t (VClock.merge (VClock.bump (m.clocks[t]!) t)
      (m.clocks[u]!)))[w]! = m.clocks[w]! := by
    intro w hw; rw [getElem!_set!_ite, if_neg (fun h => hw h.1)]
  have hsz : (m.threads.set! u { rec with joined := true }).size = m.threads.size := by simp
  have hall : ∀ {so} {c : VClock}, LiveLe P m c → LiveLe P { m with
      current := t
      clocks := m.clocks.set! t (VClock.merge (VClock.bump (m.clocks[t]!) t) (m.clocks[u]!))
      threads := m.threads.set! u { rec with joined := true }
      scOff := so } c := fun h w hw hg =>
    VClock.le_trans (h w (hsz ▸ hw) hg) (hcl w)
  have hsome : ∀ {so} {c : VClock}, SomeLe m c → SomeLe { m with
      current := t
      clocks := m.clocks.set! t (VClock.merge (VClock.bump (m.clocks[t]!) t) (m.clocks[u]!))
      threads := m.threads.set! u { rec with joined := true }
      scOff := so } c := by
    rintro so c ⟨w, hw, hle⟩; exact ⟨w, by rw [hsz]; exact hw, VClock.le_trans hle (hcl w)⟩
  have hnu : ∀ w, P w ≠ .gone → w ≠ u := fun w hw e => hw (by rw [e, huo])
  refine ⟨⟨by simp [hcs], fun w hw => ?_, hi.blk, hi.word, hi.noCode, hi.one,
    ⟨hi.loc.only, hi.loc.ok, hi.loc.plain⟩, fun e he hh => ?_,
    fun i l hl => ?_, hi.fq, fun hp => ?_, hi.owner⟩, fun h w ho e he hw htc => ?_⟩
  · obtain ⟨h1, h2⟩ := hi.live w hw
    exact ⟨by rw [hsz]; exact h1, by rw [hjb, if_neg (hnu w hw)]; exact h2⟩
  · rcases hi.wfp e he hh with ⟨ha, hle⟩ | hle
    · exact .inl ⟨ha, hsome hle⟩
    · exact .inr (hall hle)
  · obtain ⟨h1, h2⟩ := hi.rel i l hl
    refine ⟨hsome h1, fun w hw => ?_⟩
    show VClock.le _ ((_ : Array VClock)[w]!) = true
    rw [hco w (fun e => by rw [e, hout] at hw; cases hw)]; exact h2 w hw
  · obtain ⟨v, hv, hq, h1, h2⟩ := hi.wit hp
    exact ⟨v, by rw [hsz]; exact hv, hq, h1, h2⟩
  · exact (ho e he hw htc).imp hall id

/-- **A join call** (`Thread.claim`): the word's invariant reads of the thread table its size and who
is joined, which the consumed handle keeps. -/
theorem WInv.claim {P : ThreadId → LPh} {m : Mem} {u : ThreadId} {rec : ThreadRec} (hi : L.WInv P m)
    (hr : m.threads[u]? = some rec) : L.WInv P (m.claimed u rec) ∧
      ∀ h w, L.Owns P m h w → L.Owns P (m.claimed u rec) h w := by
  have hsz : (m.claimed u rec).threads.size = m.threads.size := by simp
  have hall : ∀ {c : VClock}, LiveLe P m c → LiveLe P (m.claimed u rec) c :=
    fun h w hw hg => h w (hsz ▸ hw) hg
  have hsome : ∀ {c : VClock}, SomeLe m c → SomeLe (m.claimed u rec) c := fun ⟨w, hw, hle⟩ =>
    ⟨w, hsz.symm ▸ hw, hle⟩
  refine ⟨⟨hi.csize.trans hsz.symm, fun w hw => ?_, hi.blk, hi.word, hi.noCode, hi.one,
    ⟨hi.loc.only, hi.loc.ok, hi.loc.plain⟩, fun e he hh => ?_,
    fun i l hl => (hi.rel i l hl).imp_left hsome, hi.fq, fun hp => ?_, hi.owner⟩,
    fun h w ho e he hw htc => (ho e he hw htc).imp_left hall⟩
  · obtain ⟨h1, h2⟩ := hi.live w hw
    exact ⟨hsz.symm ▸ h1, by rw [joinedB_claimed hr]; exact h2⟩
  · exact (hi.wfp e he hh).imp (fun h => ⟨h.1, hsome h.2⟩) hall
  · obtain ⟨v, hv, hq, h1, h2⟩ := hi.wit hp
    exact ⟨v, hsz.symm ▸ hv, hq, h1, h2⟩

/-- An empty futex queue meets every waiter premise (`WInv.make`'s `hq` at a program's start). -/
theorem waiters_empty {m : Mem} {Q : ThreadId × FutexKey → Prop} (h : m.waiters = #[]) :
    ∀ w ∈ m.waiters, Q w := fun w hw => by rw [h] at hw; simp at hw

/-- The start of the lock, at any point of a program: each thread is out of the lock's code or
`away` (and alive), or gone; the word holds `0`; no atomic location overlaps the word (`hat`: one
can be elsewhere in its block); no thread waits at the word's futex key, and a thread that waits
at another key is `away` (`hq`); and each access to the word happened before every thread that
has not ended. -/
theorem WInv.make {P : ThreadId → LPh} {m : Mem}
    (hc : m.clocks.size = m.threads.size)
    (hph : ∀ u, ((P u = .out ∨ P u = .away) ∧ u < m.threads.size ∧ joinedB m u = false) ∨
      P u = .gone)
    (hblk : [L.HasWord] → L.BlkOk m) (h0 : [L.HasWord] → L.U32 m 0)
    (hat : ∀ [L.HasWord], ∀ l ∈ m.atomics, l.block = L.b →
      L.o + 4 ≤ l.off ∨ (l.off < L.o ∧ l.off + l.len ≤ L.o))
    (hq : ∀ w ∈ m.waiters, w.2 ≠ L.key m ∧ P w.1 = .away)
    (hwle : ∀ e ∈ m.footprint, L.Hits e → LiveLe P m e.clock) : L.WInv P m := by
  have hfree : Free P := fun u => by
    rcases hph u with ⟨h | h, -⟩ | h <;> rw [h] <;> decide
  have hnoloc : ∀ [L.HasWord] (i l), ¬ L.Loc m i l := by
    rintro _ i l ⟨hf, -⟩
    obtain ⟨hi', hp, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hf
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    have := hat _ (Array.getElem_mem hi') hp.1
    omega
  exact ⟨hc, fun u hu => ((hph u).resolve_right hu).2, hblk,
    ⟨0, .inl rfl, L.word_zero.mpr h0, ⟨fun _ => hfree, fun _ => rfl⟩⟩, fun _ u => by
      rcases hph u with ⟨h | h, -⟩ | h <;> rw [h] <;> rfl,
    fun u _ hu => (hfree.not hu).elim,
    ⟨fun l hl hb h1 h2 => by have := hat l hl hb; omega, fun i l hl => absurd hl (hnoloc i l),
      fun i l hl => absurd hl (hnoloc i l)⟩, fun e he hh => .inr (hwle e he hh),
    fun i l hl => absurd hl (hnoloc i l),
    fun w hw => .inr (.inl (hq w hw)), fun hp => by
      unfold LockWord.Waits at hp
      obtain ⟨w, hw, he⟩ := Array.any_eq_true'.mp hp
      exact absurd (beq_iff_eq.mp he) (hq w hw).1,
    fun u hu => (hfree.not hu).elim⟩

/-! ## A step in the lock's code -/

/-- A clock below one that happened before the newest message of the word. -/
theorem before_le {m : Mem} {c c' : VClock} (h : L.Before m c') (hle : VClock.le c c' = true) :
    L.Before m c := by
  obtain ⟨i, l, hl, h', hw⟩ := h; exact ⟨i, l, hl, VClock.le_trans hle h', hw⟩

theorem Step.clocks {t : ThreadId} {m m' : Mem} (hs : L.Step t m m') (u : Nat) :
    VClock.le (m.clocks[u]!) (m'.clocks[u]!) = true := by
  by_cases hu : u = t
  · subst hu; exact hs.mine
  · rw [hs.others u hu]; exact VClock.le_refl _

theorem Step.allLe {t : ThreadId} {m m' : Mem} {c : VClock} (hs : L.Step t m m')
    (h : AllLe m c) : AllLe m' c :=
  allLe_mono hs.threads (fun u _ => hs.clocks u) h

theorem Step.allLeOn {A : ThreadId → Prop} {t : ThreadId} {m m' : Mem} {c : VClock}
    (hs : L.Step t m m') (h : AllLeOn A m c) : AllLeOn A m' c :=
  allLeOn_mono hs.threads (fun u _ => hs.clocks u) h

theorem Step.liveLe {P P' : ThreadId → LPh} {t : ThreadId} {m m' : Mem} {c : VClock}
    (hs : L.Step t m m') (hg : ∀ u, P' u ≠ .gone → P u ≠ .gone)
    (h : LiveLe P m c) : LiveLe P' m' c :=
  (hs.allLeOn h).anti hg

theorem Step.someLe {t : ThreadId} {m m' : Mem} {c : VClock} (hs : L.Step t m m')
    (h : SomeLe m c) : SomeLe m' c :=
  someLe_mono hs.threads (fun u _ => hs.clocks u) h

theorem Step.trans {t : ThreadId} {m₁ m₂ m₃ : Mem} (h₁ : L.Step t m₁ m₂) (h₂ : L.Step t m₂ m₃)
    (hb : m₂.blocks = m₁.blocks ∨ m₃.blocks = m₂.blocks) : L.Step t m₁ m₃ := by
  have hlocs : m₃.atomics = m₁.atomics ∨ ∃ l : ALoc, ALoc.shape l = L.shape ∧
      m₃.atomics = match m₁.atomics.findIdx? (fun l => l.block == L.b && l.off == L.o) with
        | some i => m₁.atomics.set! i l
        | none => m₁.atomics.push l := by
    rcases h₂.locs with ha₂ | ⟨l₂, hs₂, ha₂⟩
    · rw [ha₂]
      exact h₁.locs
    · rcases h₁.locs with ha₁ | ⟨l₁, hs₁, ha₁⟩
      · exact .inr ⟨l₂, hs₂, by simpa only [ha₁] using ha₂⟩
      · refine .inr ⟨l₂, hs₂, ?_⟩
        obtain ⟨hb₁, ho₁, _⟩ : l₁.block = L.b ∧ l₁.off = L.o ∧ l₁.len = 4 := by
          simpa only [ALoc.shape, LockWord.shape, Prod.mk.injEq] using hs₁
        cases hf : m₁.atomics.findIdx? (fun l => l.block == L.b && l.off == L.o) with
        | some i =>
          obtain ⟨hi, hp, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hf
          have ⟨hb₀, ho₀⟩ : (m₁.atomics[i]).block = L.b ∧ (m₁.atomics[i]).off = L.o := by
            simpa only [Bool.and_eq_true, beq_iff_eq] using hp
          have hf₂ : m₂.atomics.findIdx? (fun l => l.block == L.b && l.off == L.o) = some i := by
            rw [ha₁, hf]
            exact (findIdx?_set_address (Array.getElem?_eq_getElem hi)
              (hb₁.trans hb₀.symm) (ho₁.trans ho₀.symm) L.b L.o).trans hf
          rw [ha₂, hf₂, ha₁, hf]
          simp only [Array.set!_eq_setIfInBounds, Array.setIfInBounds_setIfInBounds]
        | none =>
          have hf₂ : m₂.atomics.findIdx? (fun l => l.block == L.b && l.off == L.o) =
              some m₁.atomics.size := by
            rw [ha₁, hf, Array.findIdx?_push, hf]
            simp only [hb₁, ho₁, beq_self_eq_true, Bool.and_self, ↓reduceIte, Option.none_or]
          rw [ha₂, hf₂, ha₁, hf]
          simp [Array.set!_eq_setIfInBounds, Array.setIfInBounds, Array.set_push]
  refine ⟨h₂.threads.trans h₁.threads, fun e he => ?_, h₂.groups.trans h₁.groups,
    h₂.csize.trans h₁.csize,
    fun u hu => (h₂.others u hu).trans (h₁.others u hu), VClock.le_trans h₁.mine h₂.mine,
    h₂.bsize.trans h₁.bsize, ?_, (h₁.key ▸ h₂.waiters).trans h₁.waiters,
    fun u hu h => h₂.woken u hu (h₁.woken u hu h), fun c h => h₂.before c (h₁.before c h), hlocs,
    fun e he => ?_,
    h₁.shapes.trans h₂.shapes, h₁.aux.trans h₂.aux, (fun h => h₂.cov (h₁.cov h)),
    Nat.le_trans h₁.nextMsg h₂.nextMsg, fun hF hoff => ?_,
    fun w hw h1 => if h2 : w ∈ m₂.waiters then h₁.newQ w h2 h1 else h₂.newQ w hw h2,
    fun h => let ⟨b₁, a₁, f₁, q₁⟩ := h₁.noWord h; let ⟨b₂, a₂, f₂, q₂⟩ := h₂.noWord h
      ⟨b₂.trans b₁, a₂.trans a₁, fun e he => f₁ e (f₂ e he), fun w hw => q₁ w (q₂ w hw)⟩⟩
  rotate_right
  · obtain ⟨σ, hσ⟩ := h₁.atomics hF hoff
    obtain ⟨τ, hτ⟩ := h₂.atomics hF hoff
    exact ⟨_, hσ.trans hτ rfl⟩
  rotate_right
  · rcases h₂.fpt e he with h | h
    · rcases h₁.fpt e h with h' | ⟨ht, hle⟩
      · exact .inl h'
      · exact .inr ⟨ht, VClock.le_trans hle h₂.mine⟩
    · exact .inr h
  · rcases h₂.fp e he with h | h
    · rcases h₁.fp e h with h' | ⟨a, b, c, d, f⟩
      · exact .inl h'
      · exact .inr ⟨a, b, c, d, h₂.someLe f⟩
    · exact .inr h
  rcases hb with hb | hb
  · rcases h₂.blocks with e | ⟨blk, bs, h1, h2, h3, h4, h5⟩
    · exact .inl (e.trans hb)
    · refine .inr ⟨blk, bs, by rw [← hb]; exact h1, h2, h3, h4, ?_⟩
      rw [h5]; simp only [Mem.write, hb]
  · rcases h₁.blocks with e | ⟨blk, bs, h1, h2, h3, h4, h5⟩
    · exact .inl (hb.trans e)
    · exact .inr ⟨blk, bs, h1, h2, h3, h4, hb.trans h5⟩

/-- The heap after a step in the lock's code: the same, but at the word. -/
theorem Step.heap {t : ThreadId} {m m' : Mem} (hs : L.Step t m m') {l : Zig.Loc}
    (hl : ¬ L.In l) : m'.heap l = m.heap l := by
  by_cases hw : L.HasWord
  · rcases hs.blocks with e | ⟨blk, bs, h1, h2, h3, h4, h5⟩
    · obtain ⟨b, x⟩ := l; simp only [Mem.heap, e]
    · have : m'.heap l = (m.write L.b blk L.o bs).heap l := by
        obtain ⟨b, x⟩ := l; simp only [Mem.heap, h5]
      rw [this, Mem.heap_write_out h1 (by omega) l
        (by rw [h3]; exact fun ⟨a, b, c⟩ => hl ⟨a, b, c, hw⟩)]
  · obtain ⟨b, x⟩ := l; simp only [Mem.heap, (hs.noWord hw).1]

/-- The heap of the word stays outside the word after a lock step. -/
theorem Step.sub {t : ThreadId} {m m' : Mem} {h : Heap} (hs : L.Step t m m') (hoff : L.Off h)
    (hsub : h.Sub m.heap) : h.Sub m'.heap := fun l c hc => by
  have hw : ¬ L.In l := by
    rintro ⟨h1, h2, h3, _⟩
    obtain ⟨b, x⟩ := l; simp only at h1 h2 h3; subst h1
    rw [hoff x h2 h3] at hc; cases hc
  rw [hs.heap hw]; exact hsub l c hc

/-- A lock step with a new access is one of a lock with a word. -/
theorem Step.hasWord {t : ThreadId} {m m' : Mem} (hs : L.Step t m m') {e : FootprintEntry}
    (he : e ∈ m'.footprint) (hn : e ∉ m.footprint) : L.HasWord :=
  Decidable.byContradiction fun hw => hn ((hs.noWord hw).2.2.1 e he)

/-- A lock step that queues a thread is one of a lock with a word. -/
theorem Step.hasWord_queued {t : ThreadId} {m m' : Mem} (hs : L.Step t m m')
    {w : ThreadId × FutexKey} (hw : w ∈ m'.waiters) (hn : w ∉ m.waiters) : L.HasWord :=
  Decidable.byContradiction fun h => hn ((hs.noWord h).2.2.2 w hw)

/-- A new access of a lock step touches no heap without the word's bytes. -/
theorem Step.fpOff {t : ThreadId} {m m' : Mem} {h : Heap} (hs : L.Step t m m') (hoff : L.Off h)
    {e : FootprintEntry} (he : e ∈ m'.footprint) (hn : e ∉ m.footprint) : ¬ e.Touches h := by
  rcases hs.fp e he with h' | ⟨hb, ho, hl, -⟩
  · exact absurd h' hn
  · have := hs.hasWord he hn
    exact not_touches_off hoff hb ho hl

/-- A lock step keeps what a clock of a thread owns without the word's bytes: `t`'s clock only
grows, and no new access touches it. -/
theorem OwnsW.step {t : ThreadId} {m m' : Mem} {h : Heap} {w : Bool} (hs : L.Step t m m')
    (hoff : L.Off h) (hbl : [L.HasWord] → L.b < m.blocks.size) (ho : OwnsW w m (m.clocks[t]!) h) :
    OwnsW w m' (m'.clocks[t]!) h := by
  intro e he hw htc
  by_cases hm : e ∈ m.footprint
  · exact VClock.le_trans (ho e hm hw (htc.imp id fun h => by rw [← hs.bsize]; exact h)) hs.mine
  · rcases htc with htc | hbe
    · exact absurd htc (hs.fpOff hoff he hm)
    · rcases hs.fp e he with h | ⟨heb, -⟩
      · exact absurd h hm
      · have := hs.hasWord he hm
        rw [heb, hs.bsize] at hbe; exact absurd hbl (Nat.not_lt.mpr hbe)

/-- A lock step keeps what the free lock owns without the word's bytes, for places with fewer
threads that have not ended. -/
theorem Owns.step {P P' : ThreadId → LPh} {t : ThreadId} {m m' : Mem} {h : Heap}
    (hs : L.Step t m m') (hoff : L.Off h) (hbl : [L.HasWord] → L.b < m.blocks.size)
    (hg : ∀ u, P' u ≠ .gone → P u ≠ .gone) {w : Bool} (ho : L.Owns P m h w) :
    L.Owns P' m' h w := by
  intro e he hw htc
  by_cases hm : e ∈ m.footprint
  · rcases ho e hm hw (htc.imp id fun h => by rw [← hs.bsize]; exact h) with h | h
    · exact .inl (hs.liveLe hg h)
    · exact .inr (hs.before _ h)
  · rcases htc with htc | hbe
    · exact absurd htc (hs.fpOff hoff he hm)
    · rcases hs.fp e he with h | ⟨heb, -⟩
      · exact absurd h hm
      · have := hs.hasWord he hm
        rw [heb, hs.bsize] at hbe; exact absurd hbl (Nat.not_lt.mpr hbe)

/-- An acquire after a lock step without a place change. -/
theorem Acq.pre {P : ThreadId → LPh} {t : ThreadId} {m m₁ M : Mem} (hs : L.Step t m m₁)
    (h : L.Acq P t m₁ M) : L.Acq P t m M :=
  fun c hc => h c (hc.imp (hs.liveLe fun _ h => h) (hs.before _))

/-- **An acquire over a lock step**: each heap without the word's bytes that the free lock owns
before it (or may read: `w`), the acquiring thread's clock owns (may read) after it. -/
theorem Acq.ownsW {P : ThreadId → LPh} {t : ThreadId} {m m' : Mem} {h : Heap} {w : Bool}
    (ha : L.Acq P t m m') (hs : L.Step t m m') (hbl : [L.HasWord] → L.b < m.blocks.size)
    (ho : L.Owns P m h w) (hoff : L.Off h) : OwnsW w m' (m'.clocks[t]!) h := by
  intro e he hw htc
  by_cases hm : e ∈ m.footprint
  · exact ha _ (ho e hm hw (htc.imp id fun h => by rw [← hs.bsize]; exact h))
  · rcases htc with htc | hbe
    · exact absurd htc (hs.fpOff hoff he hm)
    · rcases hs.fp e he with h | ⟨heb, -⟩
      · exact absurd h hm
      · have := hs.hasWord he hm
        rw [heb, hs.bsize] at hbe; exact absurd hbl (Nat.not_lt.mpr hbe)

/-- A release after a lock step. -/
theorem Rel.pre {P' : ThreadId → LPh} {t : ThreadId} {m m₁ M : Mem} (hs : L.Step t m m₁)
    (hbl : [L.HasWord] → L.b < m.blocks.size) (h : L.Rel t P' m₁ M) : L.Rel t P' m M :=
  fun h' w ho hoff => h h' w (OwnsW.step hs hoff hbl ho) hoff

/-- A release followed by a lock step, for places with fewer threads that have not ended. -/
theorem Rel.post {P' P'' : ThreadId → LPh} {t : ThreadId} {m M M' : Mem} (h : L.Rel t P' m M)
    (hs : L.Step t M M') (hbl : L.b < M.blocks.size) (hg : ∀ u, P'' u ≠ .gone → P' u ≠ .gone) :
    L.Rel t P'' m M' :=
  fun h' w ho hoff => (h h' w ho hoff).step hs hoff hbl hg

theorem Off.excl {r : Res} (h : L.Off r.owned) : L.Off r.excl := fun x h1 h2 =>
  Classical.byContradiction fun hn => Res.owned_of_excl hn (h x h1 h2)

theorem Off.shared {r : Res} (h : L.Off r.owned) : L.Off r.shared := fun x h1 h2 =>
  Classical.byContradiction fun hn => Res.owned_of_shared hn (h x h1 h2)

theorem OwnsRes.of_owns {P : ThreadId → LPh} {m : Mem} {r : Res} (ho : L.Owns P m r.owned) :
    L.OwnsRes P m r :=
  ⟨ho.sub fun _ => Res.owned_of_excl, (ho.sub fun _ => Res.owned_of_shared).toR⟩

theorem OwnsRes.weaken {P P' : ThreadId → LPh} {m : Mem} {r : Res}
    (hg : ∀ u, P' u ≠ .gone → P u ≠ .gone) (ho : L.OwnsRes P m r) : L.OwnsRes P' m r :=
  ⟨ho.1.weaken hg, ho.2.weaken hg⟩

/-- A lock step keeps the free lock's resource (`Owns.step`). -/
theorem OwnsRes.step {P P' : ThreadId → LPh} {t : ThreadId} {m m' : Mem} {r : Res}
    (hs : L.Step t m m') (hoff : L.Off r.owned) (hbl : [L.HasWord] → L.b < m.blocks.size)
    (hg : ∀ u, P' u ≠ .gone → P u ≠ .gone) (ho : L.OwnsRes P m r) : L.OwnsRes P' m' r :=
  ⟨ho.1.step hs hoff.excl hbl hg, ho.2.step hs hoff.shared hbl hg⟩

/-- A step of a thread on its own part keeps the free lock's resource (`Owns.stepIn`): the step
may read the frame's shares `hR`, which hold none of the resource's exclusive bytes (`hd`). -/
theorem OwnsRes.stepIn {P : ThreadId → LPh} {m m' : Mem} {hF hR : Heap} {r : Res}
    (ho : L.OwnsRes P m r) (hs : FStepIn hF m m' hR) (hsub : ∀ l, r.owned l ≠ none → hF l ≠ none)
    (hwF : ∀ [L.HasWord] (x), L.o ≤ x → x < L.o + 4 → hF (L.b, x) ≠ none)
    (hok : ∀ [L.HasWord] (i l), L.Loc m i l → l.len = 4)
    (hd : ∀ l, r.excl l ≠ none → hR l = none) : L.OwnsRes P m' r :=
  ⟨ho.1.stepIn hs (fun l hl => hsub l (Res.owned_of_excl hl)) hwF hok fun _ => hd,
    ho.2.stepIn hs (fun l hl => hsub l (Res.owned_of_shared hl)) hwF hok nofun⟩

/-- An acquire: the free lock's resource `r` is the acquiring thread's (`Mem.OwnsRes`). -/
theorem Acq.ownsRes {P : ThreadId → LPh} {t : ThreadId} {m m' : Mem} {r : Res}
    (h : L.Acq P t m m') (hs : L.Step t m m') (hbl : [L.HasWord] → L.b < m.blocks.size)
    (ho : L.OwnsRes P m r) (hoff : L.Off r.owned) :
    m'.Owns t r.excl ∧ m'.OwnsR t r.shared :=
  ⟨ownsW_false.mp (h.ownsW hs hbl ho.1 hoff.excl), ownsW_true.mp (h.ownsW hs hbl ho.2 hoff.shared)⟩

/-- A release: the releasing thread's resource `r` is the free lock's. -/
theorem Rel.ownsRes {P' : ThreadId → LPh} {t : ThreadId} {m m' : Mem} {r : Res}
    (h : L.Rel t P' m m') (ho : m.Owns t r.excl ∧ m.OwnsR t r.shared) (hoff : L.Off r.owned) :
    L.OwnsRes P' m' r :=
  ⟨h _ false (ownsW_false.mpr ho.1) (fun x h1 h2 => Classical.byContradiction fun hn =>
      Res.owned_of_excl hn (hoff x h1 h2)),
    h _ true (ownsW_true.mpr ho.2) (fun x h1 h2 => Classical.byContradiction fun hn =>
      Res.owned_of_shared hn (hoff x h1 h2))⟩

/-! ## Changes that keep the blocks and the locations -/

/-- A memory with the same blocks, threads, atomic locations and futex queue, clocks that are not
smaller, and new accesses that, if they hit the word, are atomic or happened before each thread
that has not ended. -/
theorem WInv.mono {P : ThreadId → LPh} {m m' : Mem} (hi : L.WInv P m) (ht : m'.threads = m.threads)
    (hb : m'.blocks = m.blocks) (ha : m'.atomics = m.atomics) (hw : m'.waiters = m.waiters)
    (hcs : m'.clocks.size = m.clocks.size)
    (hcl : ∀ u : Nat, VClock.le (m.clocks[u]!) (m'.clocks[u]!) = true)
    (hfp : ∀ e ∈ m'.footprint, e ∈ m.footprint ∨
      (L.Hits e → (e.kind.isAtomic = true ∧ SomeLe m' e.clock) ∨ LiveLe P m' e.clock))
    (hpl : ∀ [L.HasWord], ∀ e ∈ m'.footprint, e ∈ m.footprint ∨ plainHit L.b L.o 4 e = false) :
    L.WInv P m' := by
  have hjb : joinedB m' = joinedB m := joinedB_congr ht
  have hcur : curBytes m' L.b L.o 4 = curBytes m L.b L.o 4 := curBytes_congr hb _ _ _
  have hU32 : ∀ w, L.Word m' w ↔ L.Word m w := fun w => by unfold LockWord.Word; rw [hcur]
  have hloc : ∀ i l, L.Loc m' i l ↔ L.Loc m i l := fun i l => by unfold LockWord.Loc; rw [ha]
  have hsome : ∀ {c}, SomeLe m c → SomeLe m' c := fun h => someLe_mono ht (fun u _ => hcl u) h
  have hadd : m.SameAddrs m' := .of_blocks hb
  refine ⟨by rw [hcs, ht]; exact hi.csize, fun u hu => ?_, ?_, ?_, hi.noCode, hi.one,
    ⟨fun l hl => hi.loc.only l (ha ▸ hl), fun i l hl => ?_,
      fun i l hl => (hi.loc.plain i l ((hloc i l).mp hl)).of_fp hpl⟩,
    fun e he hh => ?_, fun i l hl => ?_, by rw [hw]; exact (hi.fq.of_key L
      (hi.key_of_addrs hadd) hadd),
    fun hp => ?_, fun u hu => let ⟨i, l, hl, hw⟩ := hi.owner u hu; ⟨i, l, (hloc i l).mpr hl, hw⟩⟩
  · rw [ht, hjb]; exact hi.live u hu
  · intro _; obtain ⟨blk, h1, h2⟩ := hi.blk; exact ⟨blk, by rw [hb]; exact h1, h2⟩
  · intro _; obtain ⟨w, hw', hu, hz⟩ := hi.word; exact ⟨w, hw', (hU32 _).mpr hu, hz⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hi.loc.ok i l ((hloc i l).mp hl)
    exact ⟨h1, h2, h3, h4, by rw [h5, hcur]⟩
  · rcases hfp e he with h' | hat
    · rcases hi.wfp e h' hh with ⟨hat', hle'⟩ | hle'
      · exact .inl ⟨hat', hsome hle'⟩
      · exact .inr (LiveLe.mono ht (fun u _ => hcl u) hle')
    · exact hat hh
  · obtain ⟨h1, h2⟩ := hi.rel i l ((hloc i l).mp hl)
    exact ⟨hsome h1, fun u hu => VClock.le_trans (h2 u hu) (hcl u)⟩
  · obtain ⟨v, hv, hq, h1, h2⟩ := hi.wit (Waits.of_key L (hi.key_of_addrs hadd) (hw ▸ hp))
    exact ⟨v, ht ▸ hv, hw ▸ hq, h1, fun hh => (hU32 _).mpr (h2 hh)⟩

/-- `Owns` over a memory with the same threads, blocks and atomic locations, clocks that are not
smaller, and new accesses that touch no byte of `h` or happened before each thread that has not
ended. -/
theorem Owns.mono {P : ThreadId → LPh} {m m' : Mem} {h : Heap} {w : Bool} (ho : L.Owns P m h w)
    (ht : m'.threads = m.threads) (hb : m'.blocks = m.blocks) (ha : m'.atomics = m.atomics)
    (hcl : ∀ u : Nat, VClock.le (m.clocks[u]!) (m'.clocks[u]!) = true)
    (hfp : ∀ e ∈ m'.footprint, e ∈ m.footprint ∨
      (¬ e.Touches h ∧ e.block < m.blocks.size) ∨ LiveLe P m' e.clock) : L.Owns P m' h w := by
  intro e he hw htc
  rcases hfp e he with h' | ⟨hnt, hbl⟩ | hle
  · rcases ho e h' hw (by rw [← hb]; exact htc) with h | ⟨i, l, hl, hle⟩
    · exact .inl (LiveLe.mono ht (fun u _ => hcl u) h)
    · exact .inr ⟨i, l, by unfold LockWord.Loc; rw [ha]; exact hl, hle⟩
  · rcases htc with htc | hb'
    · exact absurd htc hnt
    · rw [hb] at hb'; exact absurd hbl (Nat.not_lt.mpr hb')
  · exact .inl hle

/-- `OwnsRes` over such a memory (`Owns.mono` for both parts; a new access touches no byte of the
resource's owned set). -/
theorem OwnsRes.mono {P : ThreadId → LPh} {m m' : Mem} {r : Res} (ho : L.OwnsRes P m r)
    (ht : m'.threads = m.threads) (hb : m'.blocks = m.blocks) (ha : m'.atomics = m.atomics)
    (hcl : ∀ u : Nat, VClock.le (m.clocks[u]!) (m'.clocks[u]!) = true)
    (hfp : ∀ e ∈ m'.footprint, e ∈ m.footprint ∨
      (¬ e.Touches r.owned ∧ e.block < m.blocks.size) ∨ LiveLe P m' e.clock) :
    L.OwnsRes P m' r :=
  have sub : ∀ {h : Heap}, (∀ l, h l ≠ none → r.owned l ≠ none) → ∀ e ∈ m'.footprint,
      e ∈ m.footprint ∨ (¬ e.Touches h ∧ e.block < m.blocks.size) ∨ LiveLe P m' e.clock :=
    fun hs e he => (hfp e he).imp_right (Or.imp_left fun ⟨hnt, hbl⟩ =>
      ⟨fun ⟨x, h1, h2, h3⟩ => hnt ⟨x, h1, h2, hs _ h3⟩, hbl⟩)
  ⟨ho.1.mono ht hb ha hcl (sub fun _ => Res.owned_of_excl),
    ho.2.mono ht hb ha hcl (sub fun _ => Res.owned_of_shared)⟩

/-- The record of an atomic access to the word by the current thread. -/
theorem WInv.record {P : ThreadId → LPh} {m : Mem} (hi : L.WInv P m) {k : AccessKind}
    (hk : k.isAtomic = true) (ht : m.current < m.threads.size) :
    L.WInv P (m.recordAt L.b L.o 4 k) := by
  have hcs : m.current < m.clocks.size := by rw [hi.csize]; exact ht
  refine hi.mono rfl rfl rfl rfl (by simp [Mem.recordAt]) (recordAt_le m _ _ _ _) (fun e he => ?_)
    fun e he => by
      simp only [Mem.recordAt, Array.mem_push] at he
      rcases he with he | rfl
      · exact .inl he
      · exact .inr (plainHit_atomic hk)
  simp only [Mem.recordAt, Array.mem_push] at he
  rcases he with he | rfl
  · exact .inl he
  · refine .inr fun _ => .inl ⟨hk, m.current, ht, ?_⟩
    simp only [Mem.recordAt]; rw [getElem!_set!_ite]; simp [hcs, VClock.le_refl]

/-- A recorded access to the word by the current thread `t` is at `t`'s new clock. -/
theorem rec_recordAt {m : Mem} {t : ThreadId} {k : AccessKind} (hc : m.current = t)
    (hcs : t < m.clocks.size) : L.Rec (m.recordAt L.b L.o 4 k) t := by
  subst hc
  rw [Rec, recordAt_clock hcs]
  exact ⟨_, Array.mem_push_self, rfl, rfl, Nat.succ_pos 3, rfl⟩

/-- Recording an atomic access to the word is a lock step, without changing its messages. -/
theorem WInv.recordStep [hW : L.HasWord] {P : ThreadId → LPh} {m : Mem} {t : ThreadId} {k : AccessKind}
    (hi : L.WInv P m) (hc : m.current = t) (ht : t < m.threads.size)
    (hk : k.isAtomic = true) : L.Step t m (m.recordAt L.b L.o 4 k) := by
  have hcs : t < m.clocks.size := by rw [hi.csize]; exact ht
  refine ⟨rfl, fun e he => ?_, rfl, by simp [Mem.recordAt], ?_, ?_, rfl, .inl rfl,
    rfl, fun _ _ h => h, fun _ h => h, .inl rfl, fun e he => ?_, .of_atomics rfl,
    ⟨rfl, rfl, rfl, rfl⟩,
    Mem.MsgCov.recordAt, Nat.le_refl _, fun _ _ => ⟨some, AMap.of_eq rfl rfl⟩,
    newQ_of_sub fun _ h => h, fun h => absurd hW h⟩
  · simp only [Mem.recordAt, Array.mem_push] at he
    rcases he with he | rfl
    · exact .inl he
    · refine .inr ⟨rfl, rfl, rfl, hk, t, ht, ?_⟩
      simp only [Mem.recordAt, hc]
      rw [getElem!_set!_ite]; simp [hcs, VClock.le_refl]
  · intro u hu
    simp only [Mem.recordAt, hc]
    rw [getElem!_set!_ite, if_neg (fun h => hu h.1)]
  · simp only [Mem.recordAt, hc]
    rw [getElem!_set!_ite]; simp [hcs, VClock.le_bump]
  · simp only [Mem.recordAt, Array.mem_push] at he
    rcases he with he | rfl
    · exact .inl he
    · refine .inr ⟨hc, ?_⟩
      simp only [Mem.recordAt, hc]
      rw [getElem!_set!_ite]; simp [hcs, VClock.le_refl]

/-- A read (plain or atomic, `k`) by the current thread of `n` bytes at `o` of block `b`, which
are not the word's. -/
theorem WInv.readK {P : ThreadId → LPh} {m : Mem} {b o n : Nat} {k : AccessKind} (hk : k ≠ .write)
    (hi : L.WInv P m) (hnw : [L.HasWord] → b ≠ L.b ∨ o + n ≤ L.o ∨ L.o + 4 ≤ o) :
    L.WInv P (m.recordAt b o n k) := by
  refine hi.mono rfl rfl rfl rfl (by simp [Mem.recordAt]) (recordAt_le m _ _ _ _) (fun e he => ?_)
    fun e he => by
      simp only [Mem.recordAt, Array.mem_push] at he
      rcases he with he | rfl
      · exact .inl he
      · exact .inr (by simp [plainHit, hk])
  simp only [Mem.recordAt, Array.mem_push] at he
  rcases he with he | rfl
  · exact .inl he
  · refine .inr fun ⟨hb', x, h1, h2, h3, h4, _⟩ => ?_
    exfalso
    dsimp only at hb' h1 h2
    rcases hnw with h | h | h
    · exact h hb'
    · omega
    · omega

/-- A read by the current thread of bytes that are not the word's keeps what the free lock owns
of a heap that does not have them. -/
theorem Owns.readK {P : ThreadId → LPh} {m : Mem} {b o n : Nat} {k : AccessKind} {h : Heap}
    {w : Bool} (ho : L.Owns P m h w) (hb : b < m.blocks.size)
    (hnR : ∀ x, o ≤ x → x < o + n → h (b, x) = none) :
    L.Owns P (m.recordAt b o n k) h w := by
  refine ho.mono rfl rfl rfl (recordAt_le m _ _ _ _) fun e he => ?_
  simp only [Mem.recordAt, Array.mem_push] at he
  rcases he with he | rfl
  · exact .inl he
  · refine .inr (.inl ⟨fun ⟨x, h1, h2, h3⟩ => ?_, hb⟩)
    dsimp only at h1 h2 h3; exact h3 (hnR x h1 (by omega))

/-- A recorded read, by any thread, keeps what the free lock may read (`Mem.OwnsR.recordRead`). -/
theorem Owns.recordRead {P : ThreadId → LPh} {m : Mem} {b o n : Nat} {k : AccessKind} {h : Heap}
    (ho : L.Owns P m h true) (hk : k.isWrite = false) : L.Owns P (m.recordAt b o n k) h true := by
  intro e he hw htc
  simp only [Mem.recordAt, Array.mem_push] at he
  rcases he with he | rfl
  · rcases ho e he hw htc with h | ⟨i, l, hl, hle⟩
    · exact .inl (LiveLe.mono (m := m) (m' := m.recordAt b o n k) rfl
        (fun u _ => recordAt_le m b o n k u) h)
    · exact .inr ⟨i, l, hl, hle⟩
  · exact absurd (hw rfl) (by simp [hk])

/-- A plain read by the current thread, the only thread that has not ended: it can read the
word. The caller shows that the read does not race. -/
theorem WInv.readAll {P : ThreadId → LPh} {m : Mem} {b o n : Nat} (hi : L.WInv P m)
    (ht : m.current < m.threads.size) (hsole : ∀ u < m.threads.size, u ≠ m.current → P u = .gone) :
    L.WInv P (m.recordAt b o n .read) := by
  have hcs : m.current < m.clocks.size := by rw [hi.csize]; exact ht
  have hle : LiveLe P (m.recordAt b o n .read) (VClock.bump (m.clocks[m.current]!) m.current) := by
    intro u hu hg
    simp only [Mem.recordAt] at hu ⊢
    by_cases hu' : u = m.current
    · subst hu'; rw [getElem!_set!_ite]; simp [hcs, VClock.le_refl]
    · exact absurd (hsole u hu hu') hg
  refine hi.mono rfl rfl rfl rfl (by simp [Mem.recordAt]) (recordAt_le m _ _ _ _) (fun e he => ?_)
    fun e he => by
      simp only [Mem.recordAt, Array.mem_push] at he
      rcases he with he | rfl
      · exact .inl he
      · exact .inr (by simp [plainHit])
  simp only [Mem.recordAt, Array.mem_push] at he
  rcases he with he | rfl
  · exact .inl he
  · exact .inr fun _ => .inr hle

/-- `Owns` after a plain read by the only thread that has not ended. -/
theorem Owns.readAll {P : ThreadId → LPh} {m : Mem} {b o n : Nat} {h : Heap} {w : Bool}
    (ho : L.Owns P m h w) (hcs : m.current < m.clocks.size)
    (hsole : ∀ u < m.threads.size, u ≠ m.current → P u = .gone) :
    L.Owns P (m.recordAt b o n .read) h w := by
  have hle : LiveLe P (m.recordAt b o n .read) (VClock.bump (m.clocks[m.current]!) m.current) := by
    intro u hu hg
    simp only [Mem.recordAt] at hu ⊢
    by_cases hu' : u = m.current
    · subst hu'; rw [getElem!_set!_ite]; simp [hcs, VClock.le_refl]
    · exact absurd (hsole u hu hu') hg
  refine ho.mono rfl rfl rfl (recordAt_le m _ _ _ _) fun e he => ?_
  simp only [Mem.recordAt, Array.mem_push] at he
  rcases he with he | rfl
  · exact .inl he
  · exact .inr (.inr hle)

/-! ## The word's atomic location -/

theorem loc_get {m : Mem} {i : Nat} {l : ALoc} (hl : L.Loc m i l) :
    ∃ h : i < m.atomics.size, m.atomics[i] = l ∧ m.atomics[i]! = l := by
  obtain ⟨h, e⟩ := Array.getElem?_eq_some_iff.mp hl.2
  exact ⟨h, e, by rw [getElem!_pos m.atomics i h, e]⟩

theorem loc_unique {m : Mem} {i j : Nat} {l l' : ALoc} (hl : L.Loc m i l) (hl' : L.Loc m j l') :
    i = j ∧ l = l' := by
  have e : i = j := by have := hl.1; rw [hl'.1] at this; cases this; rfl
  subst e
  have := hl.2; rw [hl'.2] at this; cases this; exact ⟨rfl, rfl⟩

theorem loc_at {m : Mem} {i : Nat} {l : ALoc} (hl : L.Loc m i l) : l.block = L.b ∧ l.off = L.o := by
  obtain ⟨hi', hp, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hl.1
  obtain ⟨h, e, -⟩ := loc_get hl
  rw [e] at hp
  simpa using hp

/-- The location after a change of location `i` that keeps its block and offset. -/
theorem loc_set {m m' : Mem} {i : Nat} {l l' : ALoc} (hl : L.Loc m i l)
    (ha : m'.atomics = m.atomics.set! i l') (hb : l'.block = l.block) (ho : l'.off = l.off) :
    L.Loc m' i l' := by
  obtain ⟨hi', hp, hj⟩ := Array.findIdx?_eq_some_iff_getElem.mp hl.1
  obtain ⟨hlb, hlo⟩ := loc_at hl
  have hs : (m.atomics.set! i l').size = m.atomics.size := by simp
  refine ⟨Array.findIdx?_eq_some_iff_getElem.mpr ⟨by rw [ha, hs]; exact hi', ?_, fun j hji => ?_⟩, ?_⟩
  · simp only [ha, Array.set!_eq_setIfInBounds, Array.getElem_setIfInBounds, ↓reduceIte]
    simp [hb, ho, hlb, hlo]
  · simp only [ha, Array.set!_eq_setIfInBounds]
    rw [Array.getElem_setIfInBounds (by omega), if_neg (Nat.ne_of_gt hji)]
    exact hj j hji
  · rw [ha, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]; simp [hi']

/-- The layout after a change of a location that keeps its shape. -/
theorem shapes_set {m m' : Mem} {i : Nat} {l' : ALoc} (hi : i < m.atomics.size)
    (ha : m'.atomics = m.atomics.set! i l') (hs : ALoc.shape l' = ALoc.shape (m.atomics[i])) :
    shapes m' = shapes m := by
  unfold shapes; rw [ha]
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp only [List.getElem_map, Array.getElem_toList, Array.set!_eq_setIfInBounds]
  rw [Array.getElem_setIfInBounds (by simpa using h2)]
  split
  · rename_i e; subst e; exact hs
  · rfl

/-! From here on the lock has a word (`HasWord`): the rules of the lock's code. A lemma that also
holds without a word omits the instance. -/

section Code

variable [L.HasWord]

/-- The word's location after `locIdx`: the memory is the same, or it has a new location (the
first atomic op at the word). -/
theorem WInv.locIdx {P : ThreadId → LPh} {m m₁ : Mem} {li : Nat} (hi : L.WInv P m)
    (ht : m.current < m.threads.size)
    (h : ((locIdx L.b L.o 4).run m).run = some (.ok (li, m₁))) :
    ∃ l, L.Loc m₁ li l ∧ L.WInv P m₁ ∧ m₁.blocks = m.blocks ∧ m₁.clocks = m.clocks ∧
      m₁.threads = m.threads ∧ m₁.footprint = m.footprint ∧ m₁.waiters = m.waiters ∧
      m₁.current = m.current ∧ m₁.groups = m.groups ∧ (∀ i l, L.Loc m i l → L.Loc m₁ i l) ∧
      (m₁.atomics = m.atomics ∨ ∃ l : ALoc, ALoc.shape l = L.shape ∧
        m₁.atomics = match m.atomics.findIdx? (fun l => l.block == L.b && l.off == L.o) with
          | some i => m.atomics.set! i l
          | none => m.atomics.push l) ∧ L.ShapesStep m m₁ ∧ m.Aux m₁ := by
  cases hf : m.atomics.findIdx? (fun l => l.block == L.b && l.off == L.o) with
  | some i =>
    obtain ⟨hi', -, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hf
    have hl : L.Loc m i m.atomics[i] := ⟨hf, Array.getElem?_eq_getElem hi'⟩
    obtain ⟨hlen, -, -, -, hlast⟩ := hi.loc.ok i _ hl
    have hg : m.atomics[i]! = m.atomics[i] := getElem!_pos m.atomics i hi'
    obtain ⟨rfl, rfl⟩ := locIdx_found hf (by rw [hg]; exact hlen) (by rw [hg]; exact hlast)
      (by rw [hg]; exact hi.loc.plain i _ hl) h
    exact ⟨_, hl, hi, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ h => h, .inl rfl, .refl _,
      ⟨rfl, rfl, rfl, rfl⟩⟩
  | none =>
    have hno := noOverlap_of_only hf hi.loc.only
    obtain ⟨rfl, rfl⟩ := locIdx_new hf hno h
    have hno' : ∀ i l, ¬ L.Loc m i l := fun i l hl => by rw [hl.1] at hf; cases hf
    let nl : ALoc := firstLoc m L.b L.o 4
    have hnl : L.Loc { m with atomics := m.atomics.push nl, nextMsg := m.nextMsg + 1 }
        m.atomics.size nl := by
      refine ⟨?_, by simp⟩
      show (m.atomics.push nl).findIdx? _ = _
      rw [Array.findIdx?_push, hf]; simp [nl, firstLoc]
    have honly : ∀ i l, L.Loc { m with atomics := m.atomics.push nl, nextMsg := m.nextMsg + 1 }
        i l → i = m.atomics.size ∧ l = nl := fun i l hl => loc_unique hl hnl
    refine ⟨nl, hnl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun i l h => absurd h (hno' i l),
      .inr ⟨nl, rfl, rfl⟩, .inr ⟨?_, fun s hs => ?_⟩, ⟨rfl, rfl, rfl, rfl⟩⟩
    · obtain ⟨w, hw, hu, -⟩ := hi.word
      exact ⟨hi.csize, hi.live, hi.blk, hi.word, hi.noCode, hi.one,
        ⟨fun l hl hb h1 h2 => by
          rcases Array.mem_push.mp hl with hl | rfl
          · exact hi.loc.only l hl hb h1 h2
          · rfl,
         fun i l hl => by
          obtain ⟨rfl, rfl⟩ := honly i l hl
          refine ⟨rfl, by simp [nl, firstLoc], fun j hj => by simp [nl, firstLoc] at hj,
            fun j hj => ?_, ?_⟩
          · simp only [nl, firstLoc, List.size_toArray, List.length_cons, List.length_nil] at hj
            obtain rfl : j = 0 := by omega
            exact ⟨w, hw, hu⟩
          · simp [ALoc.lastBytes, nl, firstLoc, firstMsg, curBytes],
         fun i l hl => by
          obtain ⟨rfl, rfl⟩ := honly i l hl
          intro e he hh
          simpa [ALoc.lastClock, nl, firstLoc, firstMsg] using plainLe_plainClock m L.b L.o 4 e he hh⟩,
        hi.wfp,
        fun i l hl => by
          obtain ⟨rfl, rfl⟩ := honly i l hl
          exact ⟨⟨m.current, ht, VClock.le_default _⟩, fun u _ => VClock.le_default _⟩,
        hi.fq, hi.wit, fun u hu =>
          let ⟨i, l, hl, _⟩ := hi.owner u hu; absurd hl (hno' i l)⟩
    · simp [shapes, nl, firstLoc, ALoc.shape, LockWord.shape]
    · simp only [shapes, List.mem_map, Array.mem_toList_iff] at hs
      obtain ⟨l, hl, rfl⟩ := hs
      intro hb
      simp only [ALoc.shape, LockWord.shape] at hb ⊢
      refine Classical.byContradiction fun hc => ?_
      exact hno l hl hb (by omega) (by omega)

/-! ## The memory after an RMW at the word -/

omit [L.HasWord] in
/-- An RMW at the word that read its newest message `rd` and wrote the bytes `bs`. -/
theorem rmw_eff {m₁ m₂ M : Mem} {li : Nat} {l : ALoc} {ord : AtomicOrder} {rd : Msg}
    {bs : Array Byte} {blk : Block} (hl : L.Loc m₁ li l) (h0 : 0 < l.msgs.size)
    (hb : m₁.blocks[L.b]? = some blk)
    (hm₂ : m₂ = if ord.isAcq then acqM (m₁.leaveSc (m₁.weakRead ord rd)) rd.relClock
      else m₁.leaveSc (m₁.weakRead ord rd))
    (hM : M = rmwMB m₁ li (l.msgs.size - 1) ord rd bs) :
    M.threads = m₁.threads ∧ M.footprint = m₁.footprint ∧ M.waiters = m₁.waiters ∧
      M.groups = m₁.groups ∧ M.current = m₁.current ∧ M.clocks = m₂.clocks ∧
      M.blocks = (m₁.write L.b blk L.o bs).blocks ∧
      M.atomics = m₁.atomics.set! li { l with msgs := l.msgs.push (rmwMsgB m₂ ord rd bs) } ∧
      m₁.Aux M := by
  obtain ⟨h, -, hl0⟩ := loc_get hl
  obtain ⟨hlb, hlo⟩ := loc_at hl
  have h2 : m₂.atomics = m₁.atomics ∧ m₂.blocks = m₁.blocks ∧ m₂.threads = m₁.threads ∧
      m₂.footprint = m₁.footprint ∧ m₂.waiters = m₁.waiters ∧ m₂.current = m₁.current ∧
      m₂.groups = m₁.groups ∧ m₁.Aux m₂ := by
    subst hm₂; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨ha₂, hb₂, ht₂, hf₂, hw₂, hc₂, hg₂, hx₂⟩ := h2
  have hl₂ : m₂.atomics[li]! = l := by rw [ha₂]; exact hl0
  have hblk₂ : m₂.blocks[(m₂.atomics[li]!).block]? = some blk := by rw [hl₂, hlb, hb₂]; exact hb
  have hins := insertM_last (msg := rmwMsgB m₂ ord rd bs) hblk₂
  rw [hl₂] at hins
  have hp : l.msgs.size - 1 + 1 = l.msgs.size := by omega
  subst hM
  unfold rmwMB
  dsimp only
  rw [← hm₂, hp, hins]
  refine ⟨ht₂, hf₂, hw₂, hg₂, hc₂, rfl, ?_, ?_, hx₂.trans ⟨rfl, rfl, rfl, rfl⟩⟩
  · simp only [observeM, Mem.write, hlb, hlo, hb₂]; rfl
  · simp only [observeM, ha₂]

theorem merge_le {a b c : VClock} (ha : VClock.le a c = true) (hb : VClock.le b c = true) :
    VClock.le (VClock.merge a b) c = true :=
  VClock.le_iff.mpr fun i => by
    rw [VClock.get_merge]
    have h1 := VClock.le_iff.mp ha i
    have h2 := VClock.le_iff.mp hb i
    simp only [Nat.max_def]; split <;> omega

theorem bs4 (v : BitVec 32) : (padTo (intSize 32) (intBytes v)).size = 4 :=
  LawfulEnc.size_encode (α := BitVec 32) v

theorem back_push (xs : Array Msg) (x : Msg) : (xs.push x).back! = x := by
  rw [Array.back!, getElem!_pos _ _ (by simp)]
  simp

/-! ## The holder of the word (`ALoc.holder`) -/

/-- The items newest first: the newest, then the rest. -/
theorem rev_back {α : Type} [Inhabited α] {xs : Array α} (h : 0 < xs.size) :
    ∃ r, xs.toList.reverse = xs[xs.size - 1]! :: r := by
  have hne : xs.toList ≠ [] := by
    intro e; have := congrArg List.length e; rw [Array.length_toList, List.length_nil] at this; omega
  obtain ⟨ys, y, hy⟩ : ∃ ys y, xs.toList = ys ++ [y] :=
    ⟨_, _, (List.dropLast_concat_getLast hne).symm⟩
  have hs : xs.size = ys.length + 1 := by rw [← Array.length_toList, hy]; simp
  have hb : xs[xs.size - 1]! = y := by
    rw [getElem!_pos _ _ (by omega), ← Array.getElem_toList]
    simp [hy, hs]
  exact ⟨ys.reverse, by rw [hy, hb]; simp⟩

/-- A message that is not `0` over a `0` (a successful acquire): its writer holds the word. -/
theorem holder_acq {l : ALoc} {x : Msg} (h0 : 0 < l.msgs.size) (hx : word0 x.bytes = false)
    (hb : word0 l.msgs.back!.bytes = true) :
    ALoc.holder { l with msgs := l.msgs.push x } = x.writer := by
  obtain ⟨r, hr⟩ := rev_back h0
  unfold ALoc.holder
  simp only [Array.toList_push, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.singleton_append, List.map_cons, hr]
  have : l.msgs.back! = l.msgs[l.msgs.size - 1]! := rfl
  rw [this] at hb
  simp [holderRev, hx, hb]

/-- A message that is not `0` over a value that is not `0` (a waiter's write): the holder stays. -/
theorem holder_keep {l : ALoc} {x : Msg} (h0 : 0 < l.msgs.size) (hx : word0 x.bytes = false)
    (hb : word0 l.msgs.back!.bytes = false) :
    ALoc.holder { l with msgs := l.msgs.push x } = l.holder := by
  obtain ⟨r, hr⟩ := rev_back h0
  unfold ALoc.holder
  simp only [Array.toList_push, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.singleton_append, List.map_cons, hr]
  have : l.msgs.back! = l.msgs[l.msgs.size - 1]! := rfl
  rw [this] at hb
  rw [holderRev]
  simp [hx, hb]

/-- `word0` of the 4 bytes of a value below `4`. -/
theorem word0_val {bs : Array Byte} {w : Nat} (hw : w < 4)
    (h : (intOfBytes 32 bs).run = some (.ok (BitVec.ofNat 32 w))) : word0 bs = (w == 0) := by
  unfold word0; rw [h]
  rcases (by omega : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3) with rfl | rfl | rfl | rfl <;> decide

omit [L.HasWord] in
theorem u32_bytes {m : Mem} {blk : Block} {v : BitVec 32} (hb : m.blocks[L.b]? = some blk) :
    L.U32 m v ↔ (intOfBytes 32 (blk.bytes.extract L.o (L.o + 4))).run = some (.ok v) := by
  unfold LockWord.U32 curBytes; rw [hb]; rfl

omit [L.HasWord] in
theorem word_bytes {m : Mem} {blk : Block} {w : Nat} (hb : m.blocks[L.b]? = some blk) :
    L.Word m w ↔ L.Bytes (blk.bytes.extract L.o (L.o + 4)) w := by
  unfold LockWord.Word curBytes; rw [hb]; rfl

omit [L.HasWord] in
theorem u32_eq {m : Mem} {a b : BitVec 32} (ha : L.U32 m a) (hb : L.U32 m b) : a = b := by
  unfold LockWord.U32 at ha hb; rw [ha] at hb; cases hb; rfl

theorem ofNat_inj {a b : Nat} (ha : a < 4) (hb : b < 4)
    (h : BitVec.ofNat 32 a = BitVec.ofNat 32 b) : a = b := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this

theorem word0_unfairHeld : word0 unfairHeld = false := by
  unfold word0; rw [unfairHeld_int]

omit [L.HasWord] in
/-- `word0` of the bytes of a state: `true` exactly for the free state. -/
theorem word0_bytes {bs : Array Byte} {w : Nat} (hw : L.Val w) (h : L.Bytes bs w) :
    word0 bs = (w == 0) := by
  by_cases hc : L.c = 1 ∧ w ≠ 0
  · rw [(L.bytes_held hc.1 hc.2).mp h, word0_unfairHeld]
    simpa using hc.2
  · exact word0_val hw.lt (by unfold Bytes at h; rwa [if_neg hc] at h)

omit [L.HasWord] in
/-- The bytes of the word hold one state. -/
theorem bytes_inj {bs : Array Byte} {a b : Nat} (ha : L.Val a) (hb : L.Val b) (h₁ : L.Bytes bs a)
    (h₂ : L.Bytes bs b) : a = b := by
  have e₁ := L.word0_bytes ha h₁
  have e₂ := L.word0_bytes hb h₂
  by_cases hc : L.c = 1
  · have h01 : ∀ w, L.Val w → w = 0 ∨ w = 1 := fun w hw => by
      rcases hw with h | h | h <;> omega
    rcases h01 a ha with rfl | rfl <;> rcases h01 b hb with rfl | rfl <;>
      first | rfl | exact absurd (e₁.symm.trans e₂) (by decide)
  · rw [L.bytes_int hc] at h₁ h₂
    rw [h₁] at h₂
    exact ofNat_inj ha.lt hb.lt (Except.ok.inj (Option.some.inj h₂))

omit [L.HasWord] in
theorem word_inj {m : Mem} {a b : Nat} (ha : L.Val a) (hb : L.Val b) (h₁ : L.Word m a)
    (h₂ : L.Word m b) : a = b := L.bytes_inj ha hb h₁ h₂

/-- The word is `0` exactly when the lock is free. -/
theorem WInv.free_iff {P : ThreadId → LPh} {m : Mem} (hi : L.WInv P m) {w : Nat} (hw : L.Val w)
    (hu : L.Word m w) : w = 0 ↔ Free P := by
  obtain ⟨w', hw', hu', hz⟩ := hi.word
  have := L.word_inj hw hw' hu hu'
  subst this; exact hz

/-- The newest message of the word is `0` exactly when the lock is free. -/
theorem WInv.back0 {P : ThreadId → LPh} {m : Mem} {i : Nat} {l : ALoc} (hi : L.WInv P m)
    (hl : L.Loc m i l) : word0 l.msgs.back!.bytes = true ↔ Free P := by
  obtain ⟨-, h0, -, -, hlast⟩ := hi.loc.ok i l hl
  obtain ⟨w, hw, hU, hz⟩ := hi.word
  have hback : l.msgs.back? = some l.msgs.back! := by
    rw [Array.back?_eq_getElem?, Array.back!, getElem!_pos _ _ (by omega)]
    exact Array.getElem?_eq_getElem (by omega)
  have hbytes : l.msgs.back!.bytes = curBytes m L.b L.o 4 := by
    rw [← hlast]; unfold ALoc.lastBytes; rw [hback]; rfl
  rw [L.word0_bytes hw (by rw [hbytes]; exact hU), ← hz]
  simp

/-- The memory `M` after an RMW at the word by thread `t` that read the newest message of `l`
and wrote the message `msg` with the value `w'`: the invariant with the places `P'`, from the
facts that depend on them. -/
theorem WInv.rmw {P P' : ThreadId → LPh} {m₁ M : Mem} {t : ThreadId} {li : Nat} {l : ALoc}
    {msg : Msg} {blk : Block} {w' : Nat} (hi : L.WInv P m₁) (hl : L.Loc m₁ li l)
    (hb : m₁.blocks[L.b]? = some blk) (hst : L.Step t m₁ M)
    (hblocks : M.blocks = (m₁.write L.b blk L.o msg.bytes).blocks)
    (hat : M.atomics = m₁.atomics.set! li { l with msgs := l.msgs.push msg })
    (hmr : msg.rmwOf = some (l.msgs[l.msgs.size - 1]!).id) (hms : msg.bytes.size = 4)
    (hw' : L.Val w') (hmv : L.Bytes msg.bytes w')
    (hlive : ∀ u, P' u ≠ .gone → P u ≠ .gone)
    (hz : w' = 0 ↔ Free P')
    (hone : ∀ u v, (P' u).held = true → (P' v).held = true → u = v)
    (hrel : SomeLe M msg.relClock ∧
      ∀ u, (P' u).held = true → VClock.le msg.relClock (M.clocks[u]!) = true)
    (hfq : L.Queue P' M M.waiters)
    (hwit : L.Word M w' → L.Waits M M.waiters → ∃ v, v < M.threads.size ∧
      (P' v = .wait → M.waiters.any (·.1 == v) = false) ∧ (P' v).busy = true ∧
      ((P' v).held = true → L.Word M L.c))
    (hpt : P t ≠ .gone) (hmc : msg.clock = M.clocks[t]!)
    (howner : ∀ u, (P' u).held = true →
      (Free P ∧ msg.writer = some u) ∨ (¬ Free P ∧ (P u).held = true)) :
    L.WInv P' M := by
  obtain ⟨blk₀, hb₀, hlv, hsz, ha4, hk, hlo⟩ := hi.blk
  rw [hb] at hb₀; cases hb₀
  obtain ⟨hlen, h0, hch, hval, -⟩ := hi.loc.ok li l hl
  obtain ⟨hlb, hlo'⟩ := loc_at hl
  have hli : li < m₁.atomics.size := (loc_get hl).1
  let l' : ALoc := { l with msgs := l.msgs.push msg }
  have hl' : L.Loc M li l' := loc_set hl hat rfl rfl
  have hMb : M.blocks[L.b]? = some { blk with bytes := writeBytes blk.bytes L.o msg.bytes } := by
    rw [hblocks]; simp only [Mem.write]
    rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self_of_lt
      (Array.getElem?_eq_some_iff.mp hb).1]
  have hcur : curBytes M L.b L.o 4 = msg.bytes := by
    unfold curBytes; rw [hMb]
    simp only [Option.map_some, Option.getD_some]
    have := extract_writeBytes blk.bytes L.o msg.bytes (by omega)
    rwa [hms] at this
  have hU : L.Word M w' := by unfold LockWord.Word; rw [hcur]; exact hmv
  have hjb : joinedB M = joinedB m₁ := joinedB_congr hst.threads
  have honly : ∀ i l₀, L.Loc M i l₀ → i = li ∧ l₀ = l' := fun i l₀ h => loc_unique h hl'
  refine ⟨by rw [hst.csize, hst.threads]; exact hi.csize, fun u hu => ?_, ?_, ⟨w', hw', hU, hz⟩,
    fun h => absurd ‹L.HasWord› h, hone,
    ⟨fun l₀ hl₀ hb' h1 h2 => ?_, fun i l₀ hl₀ => ?_, fun i l₀ hl₀ => ?_⟩, fun e he hh => ?_,
    fun i l₀ hl₀ => ?_, hfq, hwit hU, fun u hu => ⟨li, l', hl', ?_⟩⟩
  · rw [hst.threads, hjb]; exact hi.live u (hlive u hu)
  · intro _; refine ⟨_, hMb, hlv, ?_, ha4, hk, hlo⟩
    show L.o + 4 ≤ (writeBytes blk.bytes L.o msg.bytes).size
    rw [writeBytes_size _ _ _ (by omega)]; exact hsz
  · rw [hat, Array.set!_eq_setIfInBounds] at hl₀
    rcases Array.mem_or_eq_of_mem_set (w := hli) (by simpa [Array.setIfInBounds, hli] using hl₀)
      with h | rfl
    · exact hi.loc.only l₀ h hb' h1 h2
    · exact hlo'
  · obtain ⟨rfl, rfl⟩ := honly i l₀ hl₀
    refine ⟨hlen, by simp [l'], hch.push h0 hmr, fun j hj => ?_, ?_⟩
    · simp only [l', Array.size_push] at hj
      simp only [l', Array.getElem_push]
      split
      · exact hval j (by assumption)
      · exact ⟨w', hw', hmv⟩
    · unfold ALoc.lastBytes; simp [l', hcur]
  · obtain ⟨rfl, rfl⟩ := honly i l₀ hl₀
    intro e he hh
    have hlc : l'.lastClock = msg.clock := by simp [l', ALoc.lastClock]
    rw [hlc, hmc]
    rcases hst.fp e he with h | ⟨-, -, -, hat', -⟩
    · rcases hi.wfp e h (hits_of_plain hh) with ⟨ha', -⟩ | hle
      · rw [plainHit_atomic ha'] at hh; cases hh
      · exact VClock.le_trans (hle t (hi.live t hpt).1 hpt) (hst.clocks t)
    · rw [plainHit_atomic hat'] at hh; cases hh
  · rcases hst.fp e he with h | ⟨-, -, -, hat', hle⟩
    · rcases hi.wfp e h hh with ⟨ha', hle⟩ | hle
      · exact .inl ⟨ha', hst.someLe hle⟩
      · exact .inr (hst.liveLe hlive hle)
    · exact .inl ⟨hat', hle⟩
  · obtain ⟨rfl, rfl⟩ := honly i l₀ hl₀
    simp only [l', back_push]
    exact hrel
  · -- the holder: the writer of an acquire over `0`, or the holder before a write over a holder
    have hx : word0 msg.bytes = false := by
      rw [L.word0_bytes hw' hmv]
      simp only [beq_eq_false_iff_ne, ne_eq]
      exact fun e => (hz.mp e).not hu
    rcases howner u hu with ⟨hF, hwr⟩ | ⟨hnF, hh⟩
    · rw [holder_acq h0 hx ((hi.back0 hl).mpr hF)]; exact hwr
    · rw [holder_keep h0 hx (by simpa using mt (hi.back0 hl).mp hnF)]
      obtain ⟨i, l₀, hl₀, hw⟩ := hi.owner u hh
      obtain ⟨rfl, rfl⟩ := loc_unique hl₀ hl
      exact hw

/-- The clock of an RMW's message is its thread's clock. -/
theorem rmwMsg_clock {m₂ : Mem} {t : ThreadId} {ord : AtomicOrder} {rd : Msg} {bs : Array Byte}
    (hc : m₂.current = t) : (rmwMsgB m₂ ord rd bs).clock = m₂.clocks[t]! := by
  simp [rmwMsgB, hc]

/-- The facts of an RMW at the word by thread `t` that read the newest message `rd` and wrote the
four bytes `bs`. -/
theorem WInv.rmwStep {P : ThreadId → LPh} {m₁ M : Mem} {t li : Nat} {l : ALoc} {ord : AtomicOrder}
    {bs : Array Byte} (hi : L.WInv P m₁) (hl : L.Loc m₁ li l) (hc : m₁.current = t)
    (ht : t < m₁.threads.size) (hrec : L.Rec m₁ t) (hbs : bs.size = 4)
    (hM : M = rmwMB m₁ li (l.msgs.size - 1) ord (l.msgs[l.msgs.size - 1]!) bs) :
    ∃ blk m₂, m₁.blocks[L.b]? = some blk ∧
      m₂ = (if ord.isAcq then
          acqM (m₁.leaveSc (m₁.weakRead ord (l.msgs[l.msgs.size - 1]!))) (l.msgs[l.msgs.size - 1]!).relClock
        else m₁.leaveSc (m₁.weakRead ord (l.msgs[l.msgs.size - 1]!))) ∧
      L.Step t m₁ M ∧ M.current = t ∧ M.waiters = m₁.waiters ∧ M.clocks = m₂.clocks ∧
      M.blocks = (m₁.write L.b blk L.o (rmwMsgB m₂ ord (l.msgs[l.msgs.size - 1]!) bs).bytes).blocks ∧
      M.atomics = m₁.atomics.set! li
        { l with msgs := l.msgs.push (rmwMsgB m₂ ord (l.msgs[l.msgs.size - 1]!) bs) } := by
  obtain ⟨blk, hb, hlv, hsz, -, -⟩ := hi.blk
  obtain ⟨-, h0, -⟩ := hi.loc.ok li l hl
  obtain ⟨hth, hfp, hwq, hg, hcur, hcl, hbl, hat, hax⟩ := rmw_eff (bs := bs) hl h0 hb rfl hM
  have hcs : m₁.current < m₁.clocks.size := by rw [hi.csize, hc]; exact ht
  have hm₂ : ∀ m₂ : Mem, m₂ = (if ord.isAcq then
        acqM (m₁.leaveSc (m₁.weakRead ord (l.msgs[l.msgs.size - 1]!))) (l.msgs[l.msgs.size - 1]!).relClock
      else m₁.leaveSc (m₁.weakRead ord (l.msgs[l.msgs.size - 1]!))) →
      m₂.clocks.size = m₁.clocks.size ∧ (∀ u, u ≠ t → m₂.clocks[u]! = m₁.clocks[u]!) ∧
      VClock.le (m₁.clocks[t]!) (m₂.clocks[t]!) = true := by
    intro m₂ e; subst e
    split
    · refine ⟨by simp [acqM], fun u hu => ?_, ?_⟩
      · simp only [acqM]; rw [getElem!_set!_ite, if_neg (fun h => hu (h.1.trans hc))]; rfl
      · rw [← hc]
        exact (acqM_clock (m₁.leaveSc _) _ hcs).symm ▸ VClock.le_merge_left _ _
    · exact ⟨rfl, fun _ _ => rfl, VClock.le_refl _⟩
  obtain ⟨hs1, hs2, hs3⟩ := hm₂ _ rfl
  obtain ⟨hli, hl0, -⟩ := loc_get hl
  have htransport (hF : Heap) (hoff : L.Off hF) : FStepIn hF m₁ M := by
    obtain ⟨e, he, heb, heo, hel, hec⟩ := hrec
    obtain ⟨-, hm0, -⟩ := hi.loc.ok li l hl
    have hl1 : (m₁.atomics[li]!) = l := by rw [getElem!_pos m₁.atomics li hli, hl0]
    obtain ⟨hlb, hlo⟩ := loc_at hl
    rw [hM]
    refine FStepIn.rmwMB (hF := hF) (blk := blk) (e := e) ord _ bs hcs
      (by rw [hl1]; omega) (by rw [hl1, hlb]; exact hb) (fun hin => ?_) he (by rw [hl1, hlb]; exact heb)
      (by rw [hl1, hlo]; exact heo) hel (by rw [hc]; exact hec)
      (by rw [hl1, getElem!_pos l.msgs _ (by omega)]; exact Array.getElem_mem _)
    rw [hl1] at hin
    have hx := hin L.o (by rw [hlo]; exact Nat.le_refl _) (by rw [hlo, (hi.loc.ok li l hl).1]; omega)
    rw [hlb] at hx
    exact hx (hoff L.o (Nat.le_refl _) (by omega))
  have hcov : m₁.MsgCov → M.MsgCov := (htransport (fun _ => none) (fun _ _ _ => rfl)).msgCov
  let next : ALoc := { l with msgs := l.msgs.push (rmwMsgB
    (if ord.isAcq then
        acqM (m₁.leaveSc (m₁.weakRead ord l.msgs[l.msgs.size - 1]!)) l.msgs[l.msgs.size - 1]!.relClock
      else m₁.leaveSc (m₁.weakRead ord l.msgs[l.msgs.size - 1]!))
    ord l.msgs[l.msgs.size - 1]! bs) }
  refine ⟨blk, _, hb, rfl, ⟨hth, fun e he => .inl (hfp ▸ he), hg, by rw [hcl, hs1],
    fun u hu => by rw [hcl, hs2 u hu], by rw [hcl]; exact hs3, by rw [hbl]; simp [Mem.write],
    .inr ⟨blk, _, hb, hlv, hbs, hsz, hbl⟩, by rw [hwq],
    fun _ _ h => (htransport (fun _ => none) (fun _ _ _ => rfl)).woken ▸ h,
    fun c ⟨i, l₀, hl₀, hle, _⟩ => ?_, .inr ⟨next, by
      obtain ⟨hlb, hlo⟩ := loc_at hl
      simp only [next, ALoc.shape, LockWord.shape, hlb, hlo, (hi.loc.ok li l hl).1],
      by rw [hl.1]; exact hat⟩,
    fun e he => .inl (hfp ▸ he), .inl (shapes_set hli hat (by rw [hl0]; rfl)), hax, hcov,
    (htransport (fun _ => none) (fun _ _ _ => rfl)).nextMsg, fun hF hoff => by
      obtain ⟨σ, ha⟩ := (htransport hF hoff).atomics
      exact ⟨σ, ha.withCurrent hc⟩,
    newQ_of_sub fun _ h => hwq ▸ h, fun h => absurd ‹L.HasWord› h⟩,
    hcur.trans hc, hwq, hcl, hbl, hat⟩
  obtain ⟨rfl, rfl⟩ := loc_unique hl hl₀
  refine ⟨_, _, loc_set hl hat rfl rfl, ?_, ‹_›⟩
  have hbk : l.msgs.back! = l.msgs[l.msgs.size - 1]! := rfl
  simp only [back_push, rmwMsgB]
  rw [hbk] at hle
  split
  · exact VClock.le_trans hle (VClock.le_merge_left _ _)
  · exact hle

theorem not_free_iff {P : ThreadId → LPh} : ¬ Free P ↔ ∃ u, (P u).held = true := by
  unfold LockWord.Free
  constructor
  · intro h; exact Classical.byContradiction fun hn => h fun u hu => hn ⟨u, hu⟩
  · rintro ⟨u, hu⟩ h; exact h u hu

/-- A thread that is not in the futex queue is not the thread of a waiter. -/
theorem ne_of_notQ {α : Type} {ws : Array (ThreadId × α)} {t : ThreadId}
    (hq : ws.any (·.1 == t) = false) {w : ThreadId × α} (hw : w ∈ ws) : w.1 ≠ t := fun e => by
  have : ws.any (·.1 == t) = true := Array.any_eq_true.mpr (by
    obtain ⟨i, hi', rfl⟩ := Array.mem_iff_getElem.mp hw
    exact ⟨i, hi', by simp [e]⟩)
  rw [hq] at this; cases this

omit [L.HasWord] in
/-- A queue entry of a holder (at `holdsAway`) is at a futex key of the lock's `nest`. -/
theorem WInv.nestQ {P : ThreadId → LPh} {m : Mem} {t : ThreadId} (hi : L.WInv P m)
    (hh : P t = .holdsAway) (hq : m.waiters.any (·.1 == t) = true) :
    ∃ k, (t, k) ∈ m.waiters ∧ k ≠ L.key m ∧ L.NestKey m k := by
  obtain ⟨i, hi', he⟩ := Array.any_eq_true.mp hq
  have ht : (m.waiters[i]).1 = t := by simpa using he
  have hm := Array.getElem_mem hi'
  rcases hi.fq _ hm with ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨h1, -, h3⟩
  · rw [ht, hh] at h2; cases h2
  · rw [ht, hh] at h2; cases h2
  · exact ⟨_, by rw [← ht]; exact hm, h1, h3⟩

omit [L.HasWord] in
/-- **The lock order at the word**: a holder is never in the futex queue at an address outside
the lock's nest (other than the word). So with an empty nest of `B`, the second thread of an AB/BA
deadlock cannot sleep at `A`'s futex while it holds `B`: no rule moves it there. -/
theorem WInv.held_notQ_off {P : ThreadId → LPh} {m : Mem} {t : ThreadId} {k : FutexKey}
    (hi : L.WInv P m) (hh : (P t).held = true) (hp : k ≠ L.key m) (hn : ¬ L.NestKey m k)
    (hq : (t, k) ∈ m.waiters) : False := by
  rcases hi.fq _ hq with ⟨h, -⟩ | ⟨-, h⟩ | ⟨-, -, h⟩
  · exact hp h
  · rw [h] at hh; cases hh
  · exact hn h

omit [L.HasWord] in
/-- `t` is not in the futex queue if its place is not `wait`, `away` or `holdsAway`. -/
theorem WInv.notQ {P : ThreadId → LPh} {m : Mem} {t : ThreadId} (hi : L.WInv P m)
    (hw : P t ≠ .wait) (ha : P t ≠ .away) (hh : P t ≠ .holdsAway) :
    m.waiters.any (·.1 == t) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨i, hi', he⟩ := Array.any_eq_true.mp h
  have ht : (m.waiters[i]).1 = t := by simpa using he
  rcases hi.fq _ (Array.getElem_mem hi') with ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨-, h2, -⟩ <;> rw [ht] at h2
  · exact hw h2
  · exact ha h2
  · exact hh h2

omit [L.HasWord] in
/-- The futex queue without `t`, which is not at a futex wait: the waiters stay. -/
theorem fq_keep {P : ThreadId → LPh} {m : Mem} {t : ThreadId} {p : LPh} (hi : L.WInv P m)
    (hw : P t ≠ .wait) (ha : P t ≠ .away) (hh : P t ≠ .holdsAway) :
    L.Queue (upd P t p) m m.waiters :=
  hi.fq.mono (fun w hw => hw) fun w hwm => by
    have hwt : w.1 ≠ t := ne_of_notQ (hi.notQ hw ha hh) hwm
    rw [upd_ne _ _ hwt]

/-- Thread `t` takes the free lock with an acquire RMW that writes the bytes `bs` of the state `w'`
(`1` from `out`, `c` from `spin`): it holds the lock, and its clock owns what the free lock owned. -/
theorem WInv.acquire {P : ThreadId → LPh} {m₁ M : Mem} {t li : Nat} {l : ALoc} {w' : Nat}
    {bs : Array Byte}
    (hi : L.WInv P m₁) (hl : L.Loc m₁ li l) (hc : m₁.current = t) (hrec : L.Rec m₁ t)
    (hph : (P t = .out ∧ w' = 1) ∨ (P t = .spin ∧ w' = L.c)) (hF : Free P)
    (hbs : bs.size = 4) (hmv : L.Bytes bs w')
    (hM : M = rmwMB m₁ li (l.msgs.size - 1) .acquire (l.msgs[l.msgs.size - 1]!) bs) :
    L.Step t m₁ M ∧ M.current = t ∧ L.WInv (upd P t .holds) M ∧ L.Acq P t m₁ M := by
  have hpt : P t ≠ .gone := by rcases hph with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> decide
  have hnw : P t ≠ .wait := by rcases hph with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> decide
  have hna : P t ≠ .away := by rcases hph with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> decide
  have hnA : P t ≠ .holdsAway := by rcases hph with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> decide
  have hw3 : L.Val w' := by rcases hph with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> first | exact L.val1 | exact L.valC
  have hw0 : w' ≠ 0 := by rcases hph with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> first | decide | exact L.c_ne0
  obtain ⟨ht, -⟩ := hi.live t hpt
  obtain ⟨blk, m₂, hb, hm₂, hst, hcM, hwM, hclM, hbM, haM⟩ := hi.rmwStep hl hc ht hrec hbs hM
  have hacq : AtomicOrder.acquire.isAcq = true := rfl
  rw [hacq, if_pos rfl] at hm₂
  subst hm₂
  have hcs : m₁.current < m₁.clocks.size := by rw [hi.csize, hc]; exact ht
  have hct : M.clocks[t]! = VClock.merge (m₁.clocks[t]!) (l.msgs[l.msgs.size - 1]!).relClock := by
    rw [hclM, ← hc]; exact acqM_clock (m₁.leaveSc _) _ hcs
  have hbl : L.b < m₁.blocks.size := (Array.getElem?_eq_some_iff.mp hb).1
  have hphu : ∀ u, upd P t .holds u = if u = t then .holds else P u := fun u => upd_apply
  refine ⟨hst, hcM, hi.rmw hl hb hst hbM haM rfl hbs hw3 hmv
    (fun u hu => ?_) ?_ (fun u v hu hv => ?_) ?_
    (by rw [hwM]; exact (fq_keep hi hnw hna hnA).of_step hst) (fun hU hp => ?_)
    hpt (by rw [hclM]; exact rmwMsg_clock (by simp [acqM, hc])) (fun u hu => ?_),
    fun c hbf => ?_⟩
  · rw [hphu] at hu
    split at hu
    · rename_i h; subst h; exact hpt
    · exact hu
  · refine ⟨fun h => absurd h hw0, fun h => (h t (by rw [upd_self]; rfl)).elim⟩
  · rw [hphu] at hu hv
    split at hu
    · split at hv
      · rename_i h1 h2; rw [h1, h2]
      · exact (hF.not hv).elim
    · exact (hF.not hu).elim
  · have hrel : (rmwMsgB (acqM (m₁.leaveSc (m₁.weakRead .acquire (l.msgs[l.msgs.size - 1]!)))
        (l.msgs[l.msgs.size - 1]!).relClock) .acquire
        (l.msgs[l.msgs.size - 1]!) bs).relClock =
        (l.msgs[l.msgs.size - 1]!).relClock := rfl
    rw [hrel]
    refine ⟨hst.someLe (hi.rel li l hl).1, fun u hu => ?_⟩
    rw [hphu] at hu
    split at hu
    · rename_i h; subst h; rw [hct]; exact VClock.le_merge_right _ _
    · exact (hF.not hu).elim
  · obtain ⟨v, hv, hq, h1, h2⟩ := hi.wit (Waits.of_step hst (hwM ▸ hp))
    refine ⟨v, by rw [hst.threads]; exact hv, fun hw => ?_, ?_, fun hh => ?_⟩
    · rw [hwM]; apply hq; rw [hphu] at hw; split at hw
      · cases hw
      · exact hw
    · rw [hphu]; split
      · rfl
      · exact h1
    · rw [hphu] at hh
      split at hh
      · rename_i h; subst h
        rcases hph with ⟨h, -⟩ | ⟨-, rfl⟩
        · rw [h] at h1; cases h1
        · exact hU
      · exact (hF.not hh).elim
  · -- the new holder `t` made the acquire
    rw [hphu] at hu
    split at hu
    · rename_i h; subst h; exact .inl ⟨hF, by simp [rmwMsgB, acqM, hc]⟩
    · exact (hF.not hu).elim
  · -- the acquire adopts the release clock of the newest message
    rcases hbf with h | ⟨i, l₀, hl₀, hle, -⟩
    · exact VClock.le_trans (h t ht hpt) (hst.clocks t)
    · obtain ⟨rfl, rfl⟩ := loc_unique hl₀ hl
      rw [hct]
      exact VClock.le_trans hle (VClock.le_merge_right _ _)

/-- Thread `t` in `lock`'s loop writes `c` to the held lock (an acquire RMW): the holder stays,
and `t` goes to the futex wait (`p = wait`: the wait is the next step) or stays at `spin`
(`p = spin`: the code steps on its own part before the OS wait, which takes `t` to `wait` only
when it sleeps, `FLock.wp_osWait`). An integer word (`L.c ≠ 1`). -/
theorem WInv.contend {P : ThreadId → LPh} {m₁ M : Mem} {t li : Nat} {l : ALoc} {p : LPh}
    (hc1 : L.c ≠ 1)
    (hi : L.WInv P m₁) (hl : L.Loc m₁ li l) (hc : m₁.current = t) (hrec : L.Rec m₁ t)
    (hph : P t = .spin) (hp : p = .spin ∨ p = .wait)
    (hnF : ¬ Free P)
    (hM : M = rmwM m₁ li (l.msgs.size - 1) .acquire (l.msgs[l.msgs.size - 1]!)
      (BitVec.ofNat 32 L.c)) :
    L.Step t m₁ M ∧ M.current = t ∧ L.WInv (upd P t p) M := by
  obtain ⟨ht, -⟩ := hi.live t (by rw [hph]; decide)
  obtain ⟨u0, hu0⟩ := not_free_iff.mp hnF
  have hu0t : u0 ≠ t := fun e => by rw [e, hph] at hu0; cases hu0
  obtain ⟨blk, m₂, hb, hm₂, hst, hcM, hwM, hclM, hbM, haM⟩ :=
    hi.rmwStep hl hc ht hrec (bs4 _) (hM.trans (rmwM_eq_B ..))
  have hacq : AtomicOrder.acquire.isAcq = true := rfl
  rw [hacq, if_pos rfl] at hm₂
  subst hm₂
  have hphu : ∀ u, upd P t p u = if u = t then p else P u := fun u => upd_apply
  have hholds : ∀ u, (upd P t p u).held = true ↔ (P u).held = true := fun u => by
    have hp' : p.held = false := by rcases hp with rfl | rfl <;> rfl
    rw [held_upd (by rw [hph]; rfl) hp']
  have hfq : L.Queue (upd P t p) m₁ m₁.waiters :=
    fq_keep hi (by rw [hph]; decide) (by rw [hph]; decide) (by rw [hph]; decide)
  refine ⟨hst, hcM, hi.rmw hl hb hst hbM haM rfl (bs4 _) L.valC
    ((L.bytes_int hc1).mpr (intOfBytes_rmw _))
    (fun u hu => ?_) ?_ (fun u v hu hv => ?_) ?_
    (by rw [hwM]; exact hfq.of_step hst) (fun hU _ => ?_)
    (by rw [hph]; decide) (by rw [hclM]; exact rmwMsg_clock (by simp [acqM, hc]))
    (fun u hu => .inr ⟨hnF, (hholds u).mp hu⟩)⟩
  · rw [hphu] at hu
    split at hu
    · rename_i h; subst h; rcases hp with rfl | rfl <;> rw [hph] <;> decide
    · exact hu
  · exact ⟨fun h => absurd h L.c_ne0, fun h => (h.not ((hholds u0).mpr hu0)).elim⟩
  · exact hi.one u v ((hholds u).mp hu) ((hholds v).mp hv)
  · refine ⟨hst.someLe (hi.rel li l hl).1, fun u hu => ?_⟩
    exact VClock.le_trans ((hi.rel li l hl).2 u ((hholds u).mp hu)) (hst.clocks u)
  · obtain ⟨hu0s, -⟩ := hi.live u0 (LPh.ne_gone_of_held hu0)
    refine ⟨u0, by rw [hst.threads]; exact hu0s, fun hw => ?_,
      by rw [upd_ne _ _ hu0t]; exact LPh.busy_of_held hu0, fun _ => hU⟩
    rw [upd_ne _ _ hu0t] at hw; rw [hw] at hu0; cases hu0

/-- Thread `t` (at `out` or `spin`) writes again the value `w ≠ 0` of the held lock (an acquire
RMW, as `Thread.Mutex`'s `or 1` on a held lock): the holder stays, and `t` goes to `spin` or to the
futex wait, or stays `out` (a try that gives up). An integer word (`L.c ≠ 1`). -/
theorem WInv.rmwKeep {P : ThreadId → LPh} {m₁ M : Mem} {t li : Nat} {l : ALoc} {w : Nat} {p : LPh}
    (hc1 : L.c ≠ 1)
    (hi : L.WInv P m₁) (hl : L.Loc m₁ li l) (hc : m₁.current = t) (hrec : L.Rec m₁ t)
    (hph : P t = .out ∨ P t = .spin) (hp : p = .spin ∨ p = .wait ∨ p = .out ∧ P t = .out)
    (hw : L.Val w) (hU0 : L.U32 m₁ (BitVec.ofNat 32 w)) (hw0 : w ≠ 0)
    (hM : M = rmwM m₁ li (l.msgs.size - 1) .acquire (l.msgs[l.msgs.size - 1]!)
      (BitVec.ofNat 32 w)) :
    L.Step t m₁ M ∧ M.current = t ∧ L.WInv (upd P t p) M := by
  have hng : P t ≠ .gone := by rcases hph with h | h <;> rw [h] <;> decide
  have hnh : (P t).held = false := by rcases hph with h | h <;> rw [h] <;> rfl
  have hnw : P t ≠ .wait := by rcases hph with h | h <;> rw [h] <;> decide
  have hna : P t ≠ .away := by rcases hph with h | h <;> rw [h] <;> decide
  have hnA : P t ≠ .holdsAway := by rcases hph with h | h <;> rw [h] <;> decide
  have hph' : p ≠ .holds := by rcases hp with rfl | rfl | ⟨rfl, -⟩ <;> decide
  have hpb : p.busy = true ∨ (P t).busy = false := by
    rcases hp with rfl | rfl | ⟨-, h⟩
    · exact .inl rfl
    · exact .inl rfl
    · exact .inr (by rw [h]; rfl)
  have hnF : ¬ Free P := fun hF => hw0 ((hi.free_iff hw ((L.word_u32 hc1).mpr hU0)).mpr hF)
  obtain ⟨ht, -⟩ := hi.live t hng
  obtain ⟨u0, hu0⟩ := not_free_iff.mp hnF
  obtain ⟨blk, m₂, hb, hm₂, hst, hcM, hwM, hclM, hbM, haM⟩ :=
    hi.rmwStep hl hc ht hrec (bs4 _) (hM.trans (rmwM_eq_B ..))
  have hacq : AtomicOrder.acquire.isAcq = true := rfl
  rw [hacq, if_pos rfl] at hm₂
  subst hm₂
  have hphu : ∀ u, upd P t p u = if u = t then p else P u := fun u => upd_apply
  have hholds : ∀ u, (upd P t p u).held = true ↔ (P u).held = true := fun u => by
    rw [held_upd hnh (by rcases hp with rfl | rfl | ⟨rfl, -⟩ <;> rfl)]
  refine ⟨hst, hcM, hi.rmw hl hb hst hbM haM rfl (bs4 _) hw
    ((L.bytes_int hc1).mpr (intOfBytes_rmw _))
    (fun u hu => ?_) ?_ (fun u v hu hv => ?_) ?_
    (by rw [hwM]; exact (fq_keep hi hnw hna hnA).of_step hst) (fun hU hq => ?_) hng
    (by rw [hclM]; exact rmwMsg_clock (by simp [acqM, hc]))
    (fun u hu => .inr ⟨hnF, (hholds u).mp hu⟩)⟩
  · rw [hphu] at hu
    split at hu
    · rename_i h; subst h; exact hng
    · exact hu
  · exact ⟨fun h => absurd h hw0, fun h => (h.not ((hholds u0).mpr hu0)).elim⟩
  · exact hi.one u v ((hholds u).mp hu) ((hholds v).mp hv)
  · refine ⟨hst.someLe (hi.rel li l hl).1, fun u hu => ?_⟩
    exact VClock.le_trans ((hi.rel li l hl).2 u ((hholds u).mp hu)) (hst.clocks u)
  · obtain ⟨v, hv, hvq, h1, h2⟩ := hi.wit (Waits.of_step hst (hwM ▸ hq))
    refine ⟨v, by rw [hst.threads]; exact hv, fun hvw => ?_, ?_, fun hh => ?_⟩
    · rw [hwM]
      by_cases hvt : v = t
      · subst hvt; exact hi.notQ hnw hna hnA
      · rw [upd_ne _ _ hvt] at hvw; exact hvq hvw
    · rw [hphu]; split
      · rename_i hvt
        exact hpb.resolve_right fun h => by rw [hvt, h] at h1; cases h1
      · exact h1
    · have hvh := (hholds v).mp hh
      have e := ofNat_inj hw.lt L.c_lt (u32_eq hU0 ((L.word_u32 hc1).mp (h2 hvh)))
      rw [← e]; exact hU

/-- The holder `t` writes `0` (`unlock`, a release RMW) where the word was `w`: no thread holds the
lock, and the free lock owns what `t`'s clock owned. `t` goes to `out` (`w = 1`) or to the futex
wake (`w = c`). `w = 1` with `p = .out` needs `L.c ≠ 1`. -/
theorem WInv.release {P : ThreadId → LPh} {m₁ M : Mem} {t li : Nat} {l : ALoc} {w : Nat}
    {p : LPh} (hi : L.WInv P m₁) (hl : L.Loc m₁ li l) (hc : m₁.current = t) (hrec : L.Rec m₁ t)
    (hph : P t = .holds) (hw : L.Word m₁ w)
    (hp : (w = 1 ∧ p = .out ∧ L.c ≠ 1) ∨ (w = L.c ∧ p = .wake))
    (hM : M = rmwM m₁ li (l.msgs.size - 1) .release (l.msgs[l.msgs.size - 1]!)
      (BitVec.ofNat 32 0)) :
    L.Step t m₁ M ∧ M.current = t ∧ L.Before M (m₁.clocks[t]!) ∧
      L.WInv (upd P t p) M ∧ L.Rel t (upd P t p) m₁ M := by
  obtain ⟨ht, -⟩ := hi.live t (by rw [hph]; decide)
  have hpg : p ≠ .gone := by rcases hp with ⟨-, rfl, -⟩ | ⟨-, rfl⟩ <;> decide
  have hph' : p ≠ .holds := by rcases hp with ⟨-, rfl, -⟩ | ⟨-, rfl⟩ <;> decide
  have hph₁ : (P t).held = true := LPh.held_of_holds hph
  have honly : ∀ u, (P u).held = true → u = t := fun u hu => hi.one u t hu hph₁
  obtain ⟨blk, m₂, hb, hm₂, hst, hcM, hwM, hclM, hbM, haM⟩ :=
    hi.rmwStep hl hc ht hrec (bs4 _) (hM.trans (rmwM_eq_B ..))
  have hacq : AtomicOrder.release.isAcq = false := rfl
  rw [hacq] at hm₂
  simp only [Bool.false_eq_true, ↓reduceIte] at hm₂
  subst m₂
  have hbl : L.b < m₁.blocks.size := (Array.getElem?_eq_some_iff.mp hb).1
  have hphu : ∀ u, upd P t p u = if u = t then p else P u := fun u => upd_apply
  have hnh : ∀ u, (upd P t p u).held = false := by
    intro u; rw [hphu]; split
    · rcases hp with ⟨-, rfl, -⟩ | ⟨-, rfl⟩ <;> rfl
    · rename_i h; cases hu : (P u).held
      · rfl
      · exact absurd (honly u hu) h
  have hnh' : ∀ u, (upd P t p u).held = true → False := fun u hu => by rw [hnh u] at hu; cases hu
  have hfq : L.Queue (upd P t p) m₁ m₁.waiters :=
    fq_keep hi (by rw [hph]; decide) (by rw [hph]; decide) (by rw [hph]; decide)
  have hg : ∀ u, upd P t p u ≠ .gone → P u ≠ .gone := by
    intro u hu; rw [hphu] at hu
    split at hu
    · rename_i h; subst h; rw [hph]; decide
    · exact hu
  have hcl : M.clocks = m₁.clocks := hclM
  have hrelM : (rmwMsgB (m₁.leaveSc (m₁.weakRead .release (l.msgs[l.msgs.size - 1]!))) .release (l.msgs[l.msgs.size - 1]!)
      (padTo (intSize 32) (intBytes (BitVec.ofNat 32 0)))).relClock =
      VClock.merge (l.msgs[l.msgs.size - 1]!).relClock (m₁.clocks[t]!) := by
    simp [rmwMsgB, AtomicOrder.isRel, hc]
  have hrt : VClock.le (l.msgs[l.msgs.size - 1]!).relClock (m₁.clocks[t]!) = true :=
    (hi.rel li l hl).2 t hph₁
  have hl' := loc_set hl haM rfl rfl
  have hbf : L.Before M (m₁.clocks[t]!) := ⟨li, _, hl', by
      rw [back_push, hrelM]; exact VClock.le_merge_right _ _, ‹_›⟩
  refine ⟨hst, hcM, hbf,
    hi.rmw hl hb hst hbM haM rfl (bs4 _) L.val0 (L.bytes_zero.mpr (intOfBytes_rmw _))
    hg ⟨fun _ => hnh', fun _ => rfl⟩ (fun u v hu _ => (hnh' u hu).elim) ?_
    (by rw [hwM]; exact hfq.of_step hst)
    (fun hU hp' => ?_) (by rw [hph]; decide) (by rw [hclM]; exact rmwMsg_clock (by simp [acqM, hc]))
    (fun u hu => (hnh' u hu).elim), fun h w ho hoff => ?_⟩
  · rw [hrelM]
    refine ⟨⟨t, by rw [hst.threads]; exact ht, ?_⟩, fun u hu => (hnh' u hu).elim⟩
    rw [hcl]; exact merge_le hrt (VClock.le_refl _)
  · rcases hp with ⟨rfl, rfl, hc1⟩ | ⟨rfl, rfl⟩
    · -- `w = 1`: the old witness is not `t`
      obtain ⟨v, hv, hq, h1, h2⟩ := hi.wit (Waits.of_step hst (hwM ▸ hp'))
      have hvt : v ≠ t := fun e => by
        subst e
        exact hc1 (L.word_inj L.val1 L.valC hw (h2 hph₁)).symm
      refine ⟨v, by rw [hst.threads]; exact hv,
        fun hvw => by rw [hwM]; exact hq (by rwa [upd_ne _ _ hvt] at hvw),
        by rw [upd_ne _ _ hvt]; exact h1, fun hh => (hnh' v hh).elim⟩
    · -- `w = c`: `t` is at the wake
      exact ⟨t, by rw [hst.threads]; exact ht, fun hw => (by rw [upd_self] at hw; cases hw),
        by rw [upd_self]; rfl, fun hh => (hnh' t hh).elim⟩
  · -- the free lock owns what `t`'s clock owned: the release clock of the new message
    intro e he hw htc
    by_cases hm : e ∈ m₁.footprint
    · refine .inr ⟨li, _, hl', ?_, ‹_›⟩
      rw [back_push, hrelM]
      exact VClock.le_trans (ho e hm hw (htc.imp id fun h => by rw [← hst.bsize]; exact h))
        (VClock.le_merge_right _ _)
    · rcases htc with htc | hbe
      · exact absurd htc (hst.fpOff hoff he hm)
      · rcases hst.fp e he with h | ⟨heb, -⟩
        · exact absurd h hm
        · rw [heb, hst.bsize] at hbe; exact absurd hbl (Nat.not_lt.mpr hbe)

/-! ## The futex queue -/

omit [L.HasWord] in
/-- A change of the futex queue and of the place of thread `t` (`t` does not hold the lock and
goes to `p`, not `holds`): the memory is the same but `current`, `waiters` and `woken`. -/
theorem WInv.queue {P : ThreadId → LPh} {m : Mem} {t c : ThreadId} {p : LPh}
    {ws : Array (ThreadId × FutexKey)} {wk : Array ThreadId} (hi : L.WInv P m)
    (hnh : (P t).held = false) (hng : P t ≠ .gone) (hp : p.held = false) (hpg : p ≠ .gone)
    (hpb : ¬ L.HasWord → p.busy = false) (hfq : L.Queue (upd P t p) m ws)
    (hwit : L.Waits m ws → ∃ v, v < m.threads.size ∧
      (upd P t p v = .wait → ws.any (·.1 == v) = false) ∧
      (upd P t p v).busy = true ∧ ((upd P t p v).held = true → L.Word m L.c)) :
    L.WInv (upd P t p) { m with current := c, waiters := ws, woken := wk } := by
  have hphu : ∀ u, upd P t p u = if u = t then p else P u := fun u => upd_apply
  have hholds : ∀ u, (upd P t p u).held = true ↔ (P u).held = true := fun u => by
    rw [held_upd hnh hp]
  have hfree : Free (upd P t p) ↔ Free P := free_upd hnh hp
  have hgw : ∀ u, upd P t p u ≠ .gone → P u ≠ .gone := fun u h => by
    rw [hphu] at h; split at h
    · rename_i e; subst e; exact hng
    · exact h
  refine ⟨hi.csize, fun u hu => ?_, hi.blk, ?_, fun h => noCode_upd (hi.noCode h) t (hpb h),
    fun u v hu hv => hi.one u v ((hholds u).mp hu)
    ((hholds v).mp hv), ⟨hi.loc.only, hi.loc.ok, hi.loc.plain⟩, hi.wfpW hgw, fun i l hl => ?_,
    hfq, hwit, fun u hu => hi.owner u ((hholds u).mp hu)⟩
  · rw [hphu] at hu
    split at hu
    · rename_i h; subst h; exact hi.live _ hng
    · exact hi.live u hu
  · intro _; obtain ⟨w, hw, hu, hz⟩ := hi.word; exact ⟨w, hw, hu, hz.trans hfree.symm⟩
  · obtain ⟨h1, h2⟩ := hi.rel i l hl
    exact ⟨h1, fun u hu => h2 u ((hholds u).mp hu)⟩

omit [L.HasWord] in
/-- The old witness of the queue, if `t` keeps a busy place or was not busy. -/
theorem wit_keep {P : ThreadId → LPh} {m : Mem} {t : ThreadId} {p : LPh} (hi : L.WInv P m)
    (hnh : (P t).held = false) (hp : p.held = false)
    (hpw : p = .wait → m.waiters.any (·.1 == t) = false)
    (hb : (P t).busy = true → p.busy = true) :
    L.Waits m m.waiters → ∃ v, v < m.threads.size ∧
      (upd P t p v = .wait → m.waiters.any (·.1 == v) = false) ∧
      (upd P t p v).busy = true ∧ ((upd P t p v).held = true → L.Word m L.c) := by
  intro hpos
  obtain ⟨v, hv, hq, h1, h2⟩ := hi.wit hpos
  refine ⟨v, hv, fun hw => ?_, ?_, fun hh => ?_⟩
  · rw [upd_apply] at hw; split at hw
    · rename_i h; subst h; exact hpw hw
    · exact hq hw
  · rw [upd_apply]; split
    · rename_i h; subst h; exact hb h1
    · exact h1
  · rw [held_upd hnh hp] at hh; exact h2 hh

/-- A sleep at the word by thread `t` (at `wait`, not in the queue): a woken thread goes on; else
the kernel reads the word with a recorded atomic read, and the thread sleeps only if the word holds
`c` (`Bytes`). If it sleeps, the invariant holds with `t` in the queue: the word is `c`, so a thread
holds the lock. Else `t` goes to `spin`. The futex wait for `c` (`WInv.wait`) and the sleep of
`os_unfair_lock` (`WInv.unfairSleep`). -/
theorem WInv.sleep {P : ThreadId → LPh} {m m' : Mem} {t : ThreadId} {b : Bool} (hi : L.WInv P m)
    (hph : P t = .wait) (hq : m.waiters.any (·.1 == t) = false)
    (h : (b = false ∧ m' = { m with current := t, woken := m.woken.erase t }) ∨
      ∃ bid blk o, ({ m with current := t } : Mem).access L.ptr 4 4 = pure (bid, blk, o) ∧
        ((L.Bytes (blk.bytes.extract o (o + 4)) L.c ∧ b = true ∧
            m' = { ({ m with current := t } : Mem).futexCompare bid o
              with waiters := m.waiters.push (t, blk.key o false) }) ∨
         (b = false ∧
            m' = ({ m with current := t } : Mem).futexCompare bid o))) :
    L.Step t m m' ∧ if b then L.WInv P m' else
      (m'.current = t ∧ L.WInv (upd P t .spin) m') := by
  have hnh : (P t).held = false := by rw [hph]; rfl
  have hng : P t ≠ .gone := by rw [hph]; decide
  have ht : t < m.threads.size := (hi.live t hng).1
  let M := ({ m with current := t } : Mem).futexCompare L.b L.o
  have hi₀ : L.WInv P { m with current := t } := hi.current t
  have hiM : L.WInv P M := (hi₀.record (by rfl) ht).sc _ _
  have hsM : L.Step t m M :=
    ((Step.same (t := t) (m := m) (m' := { m with current := t }) rfl rfl rfl rfl rfl rfl
      rfl).trans (hi₀.recordStep (k := .atomicRead) rfl ht rfl) (.inl rfl)).trans
      (Step.same rfl rfl rfl rfl rfl rfl rfl) (.inr rfl)
  have hspin : ∀ (mm : Mem) (wk : Array ThreadId), L.WInv P mm → mm.waiters = m.waiters →
      L.WInv (upd P t .spin) { mm with current := t, waiters := mm.waiters, woken := wk } :=
    fun mm wk hii hw =>
    hii.queue hnh hng (by decide) (by decide) (absurd ‹_›)
      (hii.fq.mono (fun w hw => hw) fun w hw' => by
        rw [hw] at hw'; rw [upd_ne _ _ (ne_of_notQ hq hw')])
      (wit_keep hii hnh (by decide) nofun fun _ => rfl)
  rcases h with ⟨rfl, rfl⟩ | ⟨bid, blk, o, ha, ⟨hv, rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact ⟨Step.same rfl rfl rfl rfl rfl rfl rfl (hk := fun _ hu h =>
      Array.contains_iff_mem.mpr ((Array.mem_erase_of_ne hu).mpr (Array.contains_iff_mem.mp h))),
      rfl, hspin m _ hi rfl⟩
  · -- it sleeps: the word is `c`
    obtain ⟨blk₀, hb₀, -, -, ha₀, -⟩ := hi₀.blk.access
    rw [ha₀] at ha
    have hkey : blk₀.key L.o false = L.key M :=
      ((L.key_eq M).trans (Mem.wordKey_of (m := M) hb₀ L.o false)).symm
    cases ha
    refine ⟨hsM.trans (Step.same rfl rfl rfl rfl rfl rfl
      (by rw [hkey]; simp only [Array.size_push, bne_self_eq_false, Bool.false_eq_true,
            not_false_eq_true, Nat.add_left_cancel_iff, Array.filter_push_of_neg]; rfl)
      (hq := newQ_push)) (.inr rfl), ?_⟩
    simp only [↓reduceIte]
    rw [hkey]
    have h2 : L.Word M L.c := (L.word_bytes (m := M) hb₀).mpr hv
    obtain ⟨u0, hu0⟩ := not_free_iff.mp fun hF =>
      absurd ((hiM.free_iff L.valC h2).mpr hF) L.c_ne0
    have hu0t : u0 ≠ t := fun e => by rw [e, hph] at hu0; cases hu0
    have hG : upd P t .wait = P := by rw [← hph]; exact upd_same P t
    have := hiM.queue (c := t) (ws := M.waiters.push (t, L.key M)) (wk := M.woken) (p := .wait) hnh hng
      (by decide) (by decide) (absurd ‹_›) (fun w hw => ?_) (fun _ => ?_)
    · rw [hG] at this; exact this
    · rw [hG]
      rcases Array.mem_push.mp hw with hw | rfl
      · exact hiM.fq w hw
      · exact .inl ⟨rfl, hph⟩
    · rw [hG]
      obtain ⟨hu0s, -⟩ := hiM.live u0 (LPh.ne_gone_of_held hu0)
      exact ⟨u0, hu0s, fun hw => (by rw [hw] at hu0; cases hu0), LPh.busy_of_held hu0,
        fun _ => h2⟩
  · obtain ⟨blk₀, hb₀, -, -, ha₀, -⟩ := hi₀.blk.access
    cases access_unique rfl ha₀ ha
    exact ⟨hsM, rfl, hspin M M.woken hiM rfl⟩

/-- `lock`'s futex wait for `c` by thread `t` (at `wait`, not in the queue), at an integer word
(`L.c ≠ 1`): `WInv.sleep`. -/
theorem WInv.wait {P : ThreadId → LPh} {m m' : Mem} {t : ThreadId} {b : Bool} (hc1 : L.c ≠ 1)
    (hi : L.WInv P m)
    (hph : P t = .wait) (hq : m.waiters.any (·.1 == t) = false)
    (h : ((Thread.futexWait L.ptr (BitVec.ofNat 32 L.c) false).run { m with current := t }).run =
      some (.ok (b, m'))) :
    L.Step t m m' ∧ if b then L.WInv P m' else
      (m'.current = t ∧ L.WInv (upd P t .spin) m') := by
  refine hi.sleep hph hq ?_
  rcases futexWait_eq h with ⟨-, rfl, rfl⟩ | ⟨-, bid, blk, o, v, ha, -, hv, ⟨rfl, rfl, rfl⟩ | ⟨-, rfl, rfl⟩⟩
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨bid, blk, o, ha, .inl ⟨(L.bytes_int hc1).mpr hv, rfl, rfl⟩⟩
  · exact .inr ⟨bid, blk, o, ha, .inr ⟨rfl, rfl⟩⟩

/-- A futex wait for `c` that falls asleep read `c` in the word, so a thread holds the lock. -/
theorem WInv.held_of_sleep {P : ThreadId → LPh} {m m' : Mem} {t : ThreadId} (hc1 : L.c ≠ 1)
    (hi : L.WInv P m)
    (h : ((Thread.futexWait L.ptr (BitVec.ofNat 32 L.c) false).run { m with current := t }).run =
      some (.ok (true, m'))) : ∃ u, (P u).held = true := by
  rcases futexWait_eq h with
    ⟨-, hb, -⟩ | ⟨-, bid, blk, o, v, ha, -, hv, ⟨rfl, -, -⟩ | ⟨-, hb, -⟩⟩
  · cases hb
  · obtain ⟨blk₀, hb₀, -, -, ha₀, -⟩ := hi.blk.access
    cases access_unique (m := m) (m' := { m with current := t }) rfl ha₀ ha
    have h2 : L.Word m L.c := (L.word_bytes hb₀).mpr ((L.bytes_int hc1).mpr hv)
    exact not_free_iff.mp fun hF => absurd ((hi.free_iff L.valC h2).mpr hF) L.c_ne0
  · cases hb

/-- The sleep of `os_unfair_lock_lock` (`Thread.unfairWait`) by thread `t` (at `wait`, not in the
queue), at the word of `os_unfair_lock` (`L.c = 1`): `WInv.sleep`; it sleeps while the word holds
the lock's handle bytes. -/
theorem WInv.unfairSleep {P : ThreadId → LPh} {m m' : Mem} {t : ThreadId} {b : Bool}
    (hc1 : L.c = 1) (hi : L.WInv P m)
    (hph : P t = .wait) (hq : m.waiters.any (·.1 == t) = false)
    (h : ((Thread.unfairWait L.ptr).run { m with current := t }).run = some (.ok (b, m'))) :
    L.Step t m m' ∧ if b then L.WInv P m' else
      (m'.current = t ∧ L.WInv (upd P t .spin) m') := by
  refine hi.sleep hph hq ?_
  rcases unfairWait_eq h with ⟨-, rfl, rfl⟩ | ⟨-, bid, blk, o, ha, -, ⟨hv, rfl, rfl⟩ | ⟨-, rfl, rfl⟩⟩
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨bid, blk, o, ha, .inl ⟨(L.bytes_held hc1 L.c_ne0).mpr hv, rfl, rfl⟩⟩
  · exact .inr ⟨bid, blk, o, ha, .inr ⟨rfl, rfl⟩⟩

omit [L.HasWord] in
/-- A spurious return of `lock`'s futex wait by thread `t` (at `wait`, not in the queue): `t` goes
to `spin` with the memory before the wait. -/
theorem WInv.spurious {P : ThreadId → LPh} {m : Mem} {t : ThreadId} (hi : L.WInv P m)
    (hph : P t = .wait) (hq : m.waiters.any (·.1 == t) = false) :
    L.Step t m { m with current := t } ∧ { m with current := t }.current = t ∧
      L.WInv (upd P t .spin) { m with current := t } := by
  have hnh : (P t).held = false := by rw [hph]; rfl
  have hng : P t ≠ .gone := by rw [hph]; decide
  exact ⟨Step.same rfl rfl rfl rfl rfl rfl rfl, rfl,
    hi.queue (wk := m.woken) hnh hng (by decide) (by decide)
      (absurd (hi.hasWord (u := t) (by rw [hph]; rfl)))
      (hi.fq.mono (fun w hw => hw) fun w hw => by rw [upd_ne _ _ (ne_of_notQ hq hw)])
      (wit_keep hi hnh (by decide) nofun fun _ => rfl)⟩

omit [L.HasWord] in
/-- `unlock`'s futex wake of `n ≥ 1` waiters by thread `t` (at `wake`): `t` goes to `out`; a woken
thread is the new witness of the queue. -/
theorem WInv.wake {P : ThreadId → LPh} {m m' : Mem} {t : ThreadId} {n : Nat} {cs : List Nat}
    (hi : L.WInv P m) (hph : P t = .wake) (hn : 1 ≤ n)
    (h : ((Thread.futexWake (L.key m) n cs).run { m with current := t }).run =
      some (.ok ((), m'))) :
    L.Step t m m' ∧ m'.current = t ∧ L.WInv (upd P t .out) m' := by
  have hnh : (P t).held = false := by rw [hph]; rfl
  have hng : P t ≠ .gone := by rw [hph]; decide
  have hm' := Proto.modify_ok h
  generalize hwk : Thread.wakeSet m.waiters (L.key m) n cs = woke at hm'
  have hwoke : ∀ u ∈ woke, P u = .wait := by
    intro u hu
    rw [← hwk] at hu
    obtain ⟨w, hw, hp, rfl⟩ := Thread.mem_wakeSet hu
    rcases hi.fq w hw with ⟨-, h⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
    · exact h
    · exact absurd hp h1
    · exact absurd hp h1
  subst hm'
  refine ⟨Step.same rfl rfl rfl rfl rfl rfl (by
        -- an entry at another futex is a thread `away` or `holdsAway`, not a woken one (at `wait`)
        dsimp only
        rw [Array.filter_filter]
        refine Array.filter_and_of_imp fun w hwm hw => ?_
        rw [Bool.not_eq_true']
        apply Bool.eq_false_iff.mpr
        intro hc
        rcases hi.fq w hwm with ⟨h1, -⟩ | ⟨-, h2⟩ | ⟨-, h2, -⟩
        · exact (bne_iff_ne.mp hw) h1
        · rw [hwoke w.1 (Array.contains_iff_mem.mp hc)] at h2; cases h2
        · rw [hwoke w.1 (Array.contains_iff_mem.mp hc)] at h2; cases h2)
      (hk := fun _ _ h => by simp only [Array.contains_append, h, Bool.true_or])
      (hq := newQ_of_sub fun _ hw => (Array.mem_filter.mp hw).1)
      (hqw := fun _ _ hw => (Array.mem_filter.mp hw).1), rfl,
    (hi.queue (c := t) (wk := m.woken ++ woke) hnh hng (by decide) (by decide) (fun _ => rfl)
    ((fq_keep hi (by rw [hph]; decide) (by rw [hph]; decide) (by rw [hph]; decide)).mono
      (fun w hw => (Array.mem_filter.mp hw).1) fun _ _ => rfl) (fun hpos => ?_)).sc _ m.compared⟩
  obtain ⟨u0, hw0⟩ : ∃ u0, u0 ∈ woke := by
    rw [← hwk]
    refine Thread.wakeSet_nonempty (by omega) ?_
    obtain ⟨i, hi', he⟩ := Array.any_eq_true.mp hpos
    exact ⟨_, (Array.mem_filter.mp (Array.getElem_mem hi')).1, by simpa using he⟩
  have hw0p : P u0 = .wait := hwoke _ hw0
  have hw0t : u0 ≠ t := fun e => by rw [e, hph] at hw0p; cases hw0p
  obtain ⟨hw0s, -⟩ := hi.live u0 (by rw [hw0p]; decide)
  refine ⟨u0, hw0s, fun _ => ?_, by rw [upd_ne _ _ hw0t, hw0p]; rfl, fun hh => ?_⟩
  · apply Array.any_eq_false.mpr
    intro i hi' he
    have hm := Array.getElem_mem hi'
    rw [Array.mem_filter] at hm
    have : woke.contains (m.waiters.filter fun w => !woke.contains w.1)[i].1 = false := by
      simpa using hm.2
    simp only [beq_iff_eq] at he
    rw [he, Array.contains_iff_mem.mpr hw0] at this
    cases this
  · rw [upd_ne _ _ hw0t, hw0p] at hh; cases hh

/-- `WInv.wake` at the word's pointer (`Thread.futexWakePtr`, `futexWakeC`): its private key is
the word's key. -/
theorem WInv.wakePtr {P : ThreadId → LPh} {m m' : Mem} {t : ThreadId} {n : Nat} {cs : List Nat}
    (hi : L.WInv P m) (hph : P t = .wake) (hn : 1 ≤ n)
    (h : ((Thread.futexWakePtr L.ptr n cs).run { m with current := t }).run =
      some (.ok ((), m'))) :
    L.Step t m m' ∧ m'.current = t ∧ L.WInv (upd P t .out) m' := by
  have hk : ({ m with current := t } : Mem).keyAt L.ptr false = some (L.key m) := hi.blk.keyAt
  rw [Thread.futexWakePtr_eq hk] at h
  exact hi.wake hph hn h

end Code

/-! A thread outside the lock's code at another futex: these hold without a word, too. -/

/-- A change of the futex queue and the woken threads, with the same places. -/
theorem WInv.requeue {P : ThreadId → LPh} {m : Mem} {c : ThreadId}
    {ws : Array (ThreadId × FutexKey)} {wk : Array ThreadId} (hi : L.WInv P m) (hfq : L.Queue P m ws)
    (hwit : L.Waits m ws → ∃ v, v < m.threads.size ∧ (P v = .wait → ws.any (·.1 == v) = false) ∧
      (P v).busy = true ∧ ((P v).held = true → L.Word m L.c)) :
    L.WInv P { m with current := c, waiters := ws, woken := wk } :=
  ⟨hi.csize, hi.live, hi.blk, hi.word, hi.noCode, hi.one, ⟨hi.loc.only, hi.loc.ok, hi.loc.plain⟩, hi.wfp,
    hi.rel, hfq, hwit, hi.owner⟩

/-- **A thread joins the futex queue at another key** (the sleep of another word's futex wait,
`FCond.MStep.sleep`; `WInv.waitOff`/`waitNest` for the whole wait): the invariant holds with
`(t, k)` in the queue, when `t` is `away` from the lock or holds it at `holdsAway` with `k` in its
nest (`Queue`), unless `t` was queued at `k` already. -/
theorem WInv.push {P : ThreadId → LPh} {t : ThreadId} {k : FutexKey} (hi : L.WInv P m)
    (hk : k ≠ L.key m)
    (hph : (t, k) ∉ m.waiters → P t = .away ∨ (P t = .holdsAway ∧ L.NestKey m k)) :
    L.WInv P { m with waiters := m.waiters.push (t, k) } := by
  refine hi.requeue (c := m.current) (wk := m.woken) (fun w hw => ?_) fun hw => ?_
  · rcases Array.mem_push.mp hw with hw | rfl
    · exact hi.fq w hw
    · by_cases hm : (t, k) ∈ m.waiters
      · exact hi.fq _ hm
      · rcases hph hm with h | ⟨h1, h2⟩
        · exact .inr (.inl ⟨hk, h⟩)
        · exact .inr (.inr ⟨hk, h1, h2⟩)
  · have hw' : L.Waits m m.waiters := by
      unfold LockWord.Waits at hw ⊢
      rw [Array.any_push] at hw
      simpa [hk] using hw
    obtain ⟨v, hv, hvq, h1, h2⟩ := hi.wit hw'
    refine ⟨v, hv, fun hvw => ?_, h1, h2⟩
    have hvq' : m.waiters.any (·.1 == v) = false := hvq hvw
    have hvt : v ≠ t := by
      rintro rfl
      by_cases hm : (v, k) ∈ m.waiters
      · exact ne_of_notQ hvq' hm rfl
      · rcases hph hm with h | ⟨h, -⟩ <;> rw [h] at hvw <;> cases hvw
    show (m.waiters.push (t, k)).any (·.1 == v) = false
    rw [Array.any_push, hvq']; simp [Ne.symm hvt]

/-- **Threads leave the futex queue** (a wake at another key, a waiter that stops waiting by itself):
a queue with fewer threads keeps the invariant, for any pending wakes. -/
theorem WInv.dequeue {P : ThreadId → LPh} {m : Mem} {c : ThreadId}
    {ws : Array (ThreadId × FutexKey)} {wk : Array ThreadId} (hi : L.WInv P m)
    (hsub : ∀ w ∈ ws, w ∈ m.waiters) :
    L.WInv P { m with current := c, waiters := ws, woken := wk } := by
  refine hi.requeue (hi.fq.mono hsub fun _ _ => rfl) fun hw => ?_
  have hw' : L.Waits m m.waiters := by
    obtain ⟨i, hi', he⟩ := Array.any_eq_true.mp hw
    exact Array.any_eq_true.mpr (by
      obtain ⟨j, hj, hje⟩ := Array.mem_iff_getElem.mp (hsub _ (Array.getElem_mem hi'))
      exact ⟨j, hj, by rw [hje]; exact he⟩)
  obtain ⟨v, hv, hvq, h1, h2⟩ := hi.wit hw'
  refine ⟨v, hv, fun hvw => Bool.eq_false_iff.mpr fun hc => ?_, h1, h2⟩
  obtain ⟨i, hi', he⟩ := Array.any_eq_true.mp hc
  have := ne_of_notQ (hvq hvw) (hsub _ (Array.getElem_mem hi'))
  exact this (by simpa using he)

/-- A futex wait of thread `t` (`away`, not in the queue) at another futex key, at `p` whose bytes
are not the word's. If it sleeps, the invariant holds with `t` in the queue; else `t` goes to
`out`. -/
theorem WInv.waitOff {P : ThreadId → LPh} {m m' : Mem} {t : ThreadId} {p : Ptr} {e : BitVec 32}
    {sh b : Bool} (hi : L.WInv P m) (hph : P t = .away) (hp : m.keyAt p sh ≠ some (L.key m))
    (hoff : ∀ [L.HasWord] (bid blk o),
        ({ m with current := t } : Mem).access p 4 4 = pure (bid, blk, o) →
      bid ≠ L.b ∨ o + 4 ≤ L.o ∨ L.o + 4 ≤ o)
    (hq : m.waiters.any (·.1 == t) = false)
    (h : ((Thread.futexWait p e sh).run { m with current := t }).run = some (.ok (b, m'))) :
    if b then L.WInv P m' else (m'.current = t ∧ L.WInv (upd P t .out) m') := by
  have hnh : (P t).held = false := by rw [hph]; rfl
  have hng : P t ≠ .gone := by rw [hph]; decide
  have hout : ∀ (mm : Mem) (wk : Array ThreadId), L.WInv P mm → mm.waiters = m.waiters →
      L.WInv (upd P t .out) { mm with current := t, waiters := mm.waiters, woken := wk } :=
    fun mm wk hii hw =>
    hii.queue hnh hng (by decide) (by decide) (fun _ => rfl)
      (hii.fq.mono (fun w hw => hw) fun w hw' => by
        rw [hw] at hw'; rw [upd_ne _ _ (ne_of_notQ hq hw')])
      (wit_keep hii hnh (by decide) nofun fun h => by rw [hph] at h; cases h)
  rcases futexWait_eq h with ⟨-, rfl, rfl⟩ | ⟨-, bid, blk, o, v, ha, -, -, hc⟩
  · exact ⟨rfl, hout m _ hi rfl⟩
  have ha' : ({ m with current := t } : Mem).access p 4 4 = pure (bid, blk, o) := ha
  have hk : blk.key o sh ≠ L.key m := fun e =>
    hp ((Mem.keyAt_of_access ha' sh).trans (congrArg some e))
  have hiM : L.WInv P
      (({ m with current := t } : Mem).futexCompare bid o) :=
    ((hi.current t).readK (by decide) (hoff bid blk o ha')).sc _ _
  rcases hc with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
  · refine hiM.requeue (fun w hw => ?_) fun hw => ?_
    · rcases Array.mem_push.mp hw with hw | rfl
      · exact hiM.fq w hw
      · exact .inr (.inl ⟨hk, hph⟩)
    · have hw' : L.Waits m m.waiters := by
        unfold LockWord.Waits at hw ⊢
        rw [Array.any_push] at hw
        have hkm : L.key
            (({ m with current := t } : Mem).futexCompare bid o) =
            L.key m := rfl
        simpa [hk, hkm] using hw
      obtain ⟨v, hv, hvq, h1, h2⟩ := hiM.wit hw'
      have hvt : v ≠ t := fun e => by rw [e, hph] at h1; cases h1
      refine ⟨v, hv, fun hvw => ?_, h1, h2⟩
      have hvq' : m.waiters.any (·.1 == v) = false := hvq hvw
      show (m.waiters.push (t, blk.key o sh)).any (·.1 == v) = false
      rw [Array.any_push, hvq']; simp [Ne.symm hvt]
  · exact ⟨rfl, hout _ _ hiM rfl⟩

/-- A futex wait of a holder `t` at `holdsAway` at a futex `p` of the lock's `nest` (an inner
lock's word, a semaphore's condition), in the private domain, whose key and bytes are not the
word's: the invariant holds with the same places, with `t` in the queue if it sleeps. A shared
wait at a nest futex has no rule: its key is no lock word's (`NestKey`), fail closed. -/
theorem WInv.waitNest {P : ThreadId → LPh} {m m' : Mem} {t : ThreadId} {p : Ptr} {e : BitVec 32}
    {b : Bool} (hi : L.WInv P m) (hph : P t = .holdsAway) (hp : m.keyAt p false ≠ some (L.key m))
    (hn : L.nest p)
    (hoff : ∀ [L.HasWord] (bid blk o),
        ({ m with current := t } : Mem).access p 4 4 = pure (bid, blk, o) →
      bid ≠ L.b ∨ o + 4 ≤ L.o ∨ L.o + 4 ≤ o)
    (h : ((Thread.futexWait p e false).run { m with current := t }).run = some (.ok (b, m'))) :
    L.WInv P m' := by
  rcases futexWait_eq h with ⟨-, rfl, rfl⟩ | ⟨-, bid, blk, o, v, ha, -, -, hc⟩
  · exact hi.requeue hi.fq hi.wit
  have ha' : ({ m with current := t } : Mem).access p 4 4 = pure (bid, blk, o) := ha
  have hk : blk.key o false ≠ L.key m := fun e =>
    hp ((Mem.keyAt_of_access ha' false).trans (congrArg some e))
  have hiM : L.WInv P
      (({ m with current := t } : Mem).futexCompare bid o) :=
    ((hi.current t).readK (by decide) (hoff bid blk o ha')).sc _ _
  rcases hc with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
  · refine hiM.requeue (fun w hw => ?_) fun hw => ?_
    · rcases Array.mem_push.mp hw with hw | rfl
      · exact hiM.fq w hw
      · exact .inr (.inr ⟨hk, hph, p, hn, Mem.keyAt_of_access ha' false⟩)
    · have hw' : L.Waits m m.waiters := by
        unfold LockWord.Waits at hw ⊢
        rw [Array.any_push] at hw
        have hkm : L.key
            (({ m with current := t } : Mem).futexCompare bid o) =
            L.key m := rfl
        simpa [hk, hkm] using hw
      obtain ⟨v, hv, hvq, h1, h2⟩ := hiM.wit hw'
      refine ⟨v, hv, fun hvw => ?_, h1, h2⟩
      have hvt : v ≠ t := fun e => by rw [e, hph] at hvw; cases hvw
      have hvq' : m.waiters.any (·.1 == v) = false := hvq hvw
      show (m.waiters.push (t, blk.key o false)).any (·.1 == v) = false
      rw [Array.any_push, hvq']; simp [Ne.symm hvt]
  · exact hiM.requeue hiM.fq hiM.wit

/-- A holder `t` that is not in the futex queue changes between the holding places (`holds`,
`holdsAway`). No memory step. -/
theorem WInv.reheld {P : ThreadId → LPh} {m : Mem} {t : ThreadId} {p : LPh} (hi : L.WInv P m)
    (hph : (P t).held = true) (hp : p.held = true) (hq : m.waiters.any (·.1 == t) = false) :
    L.WInv (upd P t p) m := by
  have hh : ∀ u, (upd P t p u).held = (P u).held := held_upd hph hp
  have hph' : ∀ u, upd P t p u ≠ .gone ↔ P u ≠ .gone := fun u => by
    rw [upd_apply]; split
    · rename_i e; subst e
      exact ⟨fun _ => LPh.ne_gone_of_held hph, fun _ => LPh.ne_gone_of_held hp⟩
    · exact Iff.rfl
  refine ⟨hi.csize, fun u hu => hi.live u ((hph' u).mp hu), hi.blk, ?_,
    fun h => absurd (hi.hasWord (LPh.busy_of_held hph)) h,
    fun u v hu hv => hi.one u v (by rw [← hh]; exact hu) (by rw [← hh]; exact hv), hi.loc,
    hi.wfpW fun u => (hph' u).mp, fun i l hl => ⟨(hi.rel i l hl).1, fun u hu =>
      (hi.rel i l hl).2 u (by rw [← hh]; exact hu)⟩, fun w hw => ?_, fun hw => ?_,
    fun u hu => hi.owner u (by rw [← hh]; exact hu)⟩
  · intro _
    obtain ⟨w, hw, hu, hz⟩ := hi.word
    exact ⟨w, hw, hu, hz.trans (forall_congr' fun u => by rw [hh])⟩
  · rw [upd_ne _ _ (ne_of_notQ hq hw)]; exact hi.fq w hw
  · obtain ⟨v, hv, hq', h1, h2⟩ := hi.wit hw
    refine ⟨v, hv, fun hvw => hq' ?_, ?_, fun hvh => h2 (by rw [← hh]; exact hvh)⟩
    · rw [upd_apply] at hvw; split at hvw
      · subst hvw; cases hp
      · exact hvw
    · rw [upd_apply]; split
      · exact LPh.busy_of_held hp
      · exact h1

/-- A holder that may sleep elsewhere: `t` goes from `holds` to `holdsAway` (before the futex
wait of an inner object of the lock's `nest`). No memory step. -/
theorem WInv.nap {P : ThreadId → LPh} {m : Mem} {t : ThreadId} (hi : L.WInv P m)
    (hph : P t = .holds) : L.WInv (upd P t .holdsAway) m :=
  hi.reheld (LPh.held_of_holds hph) rfl
    (hi.notQ (by rw [hph]; decide) (by rw [hph]; decide) (by rw [hph]; decide))

/-- A holder at `holdsAway` that is not in the futex queue goes back to `holds` (after the inner
object's code returned; the caller shows that it is awake, e.g. from the inner object's
invariant). No memory step. -/
theorem WInv.unnap {P : ThreadId → LPh} {m : Mem} {t : ThreadId} (hi : L.WInv P m)
    (hph : P t = .holdsAway) (hq : m.waiters.any (·.1 == t) = false) :
    L.WInv (upd P t .holds) m :=
  hi.reheld (by rw [hph]; rfl) rfl hq

/-- A spurious return of a futex wait of thread `t` (`away`, not in the queue) at another
futex: `t` goes to `out` with the memory before the wait. -/
theorem WInv.spuriousOff {P : ThreadId → LPh} {m : Mem} {t : ThreadId} (hi : L.WInv P m)
    (hph : P t = .away) (hq : m.waiters.any (·.1 == t) = false) :
    ({ m with current := t } : Mem).current = t ∧
      L.WInv (upd P t .out) { m with current := t } := by
  have hnh : (P t).held = false := by rw [hph]; rfl
  have hng : P t ≠ .gone := by rw [hph]; decide
  exact ⟨rfl, hi.queue (wk := m.woken) hnh hng (by decide) (by decide) (fun _ => rfl)
    (hi.fq.mono (fun w hw => hw) fun w hw => by rw [upd_ne _ _ (ne_of_notQ hq hw)])
    (wit_keep hi hnh (by decide) nofun fun h => by rw [hph] at h; cases h)⟩

/-- A futex wake by thread `t` at another futex key `k`: the threads at the word stay. -/
theorem WInv.wakeOff {P : ThreadId → LPh} {m m' : Mem} {t : ThreadId} {k : FutexKey} {n : Nat}
    {cs : List Nat} (hi : L.WInv P m) (hp : k ≠ L.key m)
    (h : ((Thread.futexWake k n cs).run { m with current := t }).run = some (.ok ((), m'))) :
    L.WInv P m' := by
  have hm' := Proto.modify_ok h
  generalize hwk : Thread.wakeSet m.waiters k n cs = woke at hm'
  subst hm'
  exact (hi.dequeue (c := t) (wk := m.woken ++ woke)
    fun w hw => (Array.mem_filter.mp hw).1).sc _ m.compared

/-! ## The ops of `Io.Mutex` -/

section Code

variable [L.HasWord]

/-- The states of `Io.Mutex` in the generated code: an enum with the bits `0`, `1`, `c`. -/
structure States (α : Type) [Packed α 32] where
  unl : α
  one : α
  two : α
  /-- The bits of `two`: `2` (`Io.Mutex`) or `3` (`Thread.Mutex`). -/
  c : Nat
  bits0 : Packed.toBits unl = 0
  bits1 : Packed.toBits one = 1
  bits2 : Packed.toBits two = BitVec.ofNat 32 c
  dec0 : (Packed.ofBits? (α := α) (BitVec.ofNat 32 0)).run = some (.ok unl)
  dec1 : (Packed.ofBits? (α := α) (BitVec.ofNat 32 1)).run = some (.ok one)
  dec2 : (Packed.ofBits? (α := α) (BitVec.ofNat 32 c)).run = some (.ok two)
  ne01 : unl ≠ one
  ne02 : unl ≠ two
  ne12 : one ≠ two

omit [L.HasWord] in
/-- A word with three decoded states is a word: `0` and `c` decode to different states. -/
theorem States.hasWord {α : Type} [Packed α 32] (S : States α) (hS : S.c = L.c) : L.HasWord :=
  ⟨fun h => S.ne02 (Except.ok.inj (Option.some.inj
    (S.dec0.symm.trans (by have := S.dec2; rwa [hS, h] at this))))⟩

theorem intSize32 : intSize 32 = 4 := rfl

/-- The record of an atomic access and the location: a lock step without a change of place. -/
theorem WInv.prepK {P : ThreadId → LPh} {m m₁ : Mem} {t li : Nat} {k : AccessKind}
    (hk : k.isAtomic = true) (hi : L.WInv P m) (hc : m.current = t) (ht : t < m.threads.size)
    (hl : ((Zig.locIdx L.b L.o 4).run (m.recordAt L.b L.o 4 k)).run = some (.ok (li, m₁))) :
    ∃ l, L.Loc m₁ li l ∧ L.WInv P m₁ ∧ L.Step t m m₁ ∧ m₁.current = t ∧
      m₁.waiters = m.waiters ∧ m₁.blocks = m.blocks ∧ m₁.atomics[li]! = l ∧ L.Rec m₁ t := by
  have hcs : m.current < m.clocks.size := by rw [hi.csize, hc]; exact ht
  have hir := hi.record hk (hc ▸ ht)
  have htransport (hF : Heap) (hoff : L.Off hF) :
      FStepIn hF (m.recordAt L.b L.o 4 k) m₁ := by
    obtain ⟨blk, hb, _, hsz, _⟩ := hi.blk
    exact FStepIn.locIdx (by decide) hoff ⟨blk, hb, hsz⟩ hl
  have hcov : m.MsgCov → m₁.MsgCov := fun h =>
    (htransport (fun _ => none) (fun _ _ _ => rfl)).msgCov h.recordAt
  obtain ⟨l, hl', hi₁, hb₁, hc₁, ht₁, hf₁, hw₁, hcu₁, hg₁, hlk, hks, hsh, hax⟩ :=
    hir.locIdx (hc ▸ ht) hl
  have hrec : L.Rec m₁ t := by
    have := rec_recordAt (L := L) (k := k) hc (hc ▸ hcs)
    unfold Rec at this ⊢; rw [hf₁, hc₁]; exact this
  refine ⟨l, hl', hi₁, ⟨by rw [ht₁]; rfl, fun e he => ?_, by rw [hg₁]; rfl,
    by rw [hc₁]; simp [Mem.recordAt], fun u hu => ?_, ?_, by rw [hb₁]; rfl, .inl (by rw [hb₁]; rfl),
    by rw [hw₁]; rfl,
    fun _ _ h => (htransport (fun _ => none) (fun _ _ _ => rfl)).woken ▸ h,
    fun _ ⟨i, l₀, h₀, hle⟩ => ⟨i, l₀, hlk i l₀ h₀, hle⟩,
    (by simpa only [Mem.recordAt] using hks), fun e he => ?_,
    (ShapesStep.of_atomics (m := m) (m' := m.recordAt L.b L.o 4 k) rfl).trans hsh,
    (Mem.Aux.refl m).trans hax, hcov,
    (htransport (fun _ => none) (fun _ _ _ => rfl)).nextMsg, fun hF hoff => by
      obtain ⟨σ, ha⟩ := (htransport hF hoff).atomics
      have hr : AMap hF m (m.recordAt L.b L.o 4 k) some := AMap.of_eq rfl rfl
      exact ⟨_, (hr.trans ha rfl).withCurrent hc⟩,
    newQ_of_sub fun _ h => hw₁ ▸ h, fun h => absurd ‹L.HasWord› h⟩,
    by rw [hcu₁, ← hc]; rfl, by rw [hw₁]; rfl, by rw [hb₁]; rfl, (loc_get hl').2.2, hrec⟩
  · rw [hf₁] at he
    simp only [Mem.recordAt, Array.mem_push] at he
    rcases he with he | rfl
    · exact .inl he
    · refine .inr ⟨rfl, rfl, rfl, hk, m.current, by rw [ht₁]; exact hc ▸ ht, ?_⟩
      rw [hc₁]; simp only [Mem.recordAt]; rw [getElem!_set!_ite]; simp [hcs, VClock.le_refl]
  · rw [hc₁]; simp only [Mem.recordAt]; rw [getElem!_set!_ite, if_neg (fun h => hu (h.1.trans hc))]
  · rw [hc₁, ← hc]; simp only [Mem.recordAt]; rw [getElem!_set!_ite]; simp [hcs, VClock.le_bump]
  · rw [hf₁] at he
    simp only [Mem.recordAt, Array.mem_push] at he
    rcases he with he | rfl
    · exact .inl he
    · refine .inr ⟨hc, ?_⟩
      rw [hc₁, ← hc]; simp only [Mem.recordAt]; rw [getElem!_set!_ite]; simp [hcs, VClock.le_refl]

/-- The preparation of an atomic write op at the word by thread `t`. -/
theorem WInv.prep {P : ThreadId → LPh} {m m₁ : Mem} {t li b o : Nat} {blk : Block}
    (hi : L.WInv P m) (hc : m.current = t) (ht : t < m.threads.size)
    (hacc : m.accessW L.ptr (intSize 32) 4 = pure (b, blk, o))
    (hl : ((Zig.locIdx b o (intSize 32)).run (m.recordAt b o (intSize 32) .atomicWrite)).run =
      some (.ok (li, m₁))) :
    b = L.b ∧ o = L.o ∧ ∃ l, L.Loc m₁ li l ∧ L.WInv P m₁ ∧ L.Step t m m₁ ∧ m₁.current = t ∧
      m₁.waiters = m.waiters ∧ m₁.blocks = m.blocks ∧ m₁.atomics[li]! = l ∧ L.Rec m₁ t := by
  obtain ⟨blk₀, -, -, -, -, ha₀⟩ := hi.blk.access
  rw [intSize32] at hacc hl
  rw [ha₀] at hacc
  cases hacc
  exact ⟨rfl, rfl, hi.prepK rfl hc ht hl⟩

/-- The preparation of an atomic read at the word by thread `t`. -/
theorem WInv.prepR {P : ThreadId → LPh} {m m₁ : Mem} {t li b o : Nat} {blk : Block}
    (hi : L.WInv P m) (hc : m.current = t) (ht : t < m.threads.size)
    (hacc : m.access L.ptr (intSize 32) 4 = pure (b, blk, o))
    (hl : ((Zig.locIdx b o (intSize 32)).run (m.recordAt b o (intSize 32) .atomicRead)).run =
      some (.ok (li, m₁))) :
    b = L.b ∧ o = L.o ∧ ∃ l, L.Loc m₁ li l ∧ L.WInv P m₁ ∧ L.Step t m m₁ ∧ m₁.current = t ∧
      m₁.waiters = m.waiters ∧ m₁.blocks = m.blocks ∧ m₁.atomics[li]! = l ∧ L.Rec m₁ t := by
  obtain ⟨blk₀, -, -, -, ha₀, -⟩ := hi.blk.access
  rw [intSize32] at hacc hl
  rw [ha₀] at hacc
  cases hacc
  exact ⟨rfl, rfl, hi.prepK rfl hc ht hl⟩

/-- CAS preparation checks a writable pointer but first records a read. -/
theorem WInv.prepC {P : ThreadId → LPh} {m m₁ : Mem} {t li b o : Nat} {blk : Block}
    (hi : L.WInv P m) (hc : m.current = t) (ht : t < m.threads.size)
    (hacc : m.accessW L.ptr (intSize 32) 4 = pure (b, blk, o))
    (hl : ((Zig.locIdx b o (intSize 32)).run (m.recordAt b o (intSize 32) .atomicRead)).run =
      some (.ok (li, m₁))) :
    b = L.b ∧ o = L.o ∧ ∃ l, L.Loc m₁ li l ∧ L.WInv P m₁ ∧ L.Step t m m₁ ∧ m₁.current = t ∧
      m₁.waiters = m.waiters ∧ m₁.blocks = m.blocks ∧ m₁.atomics[li]! = l ∧ L.Rec m₁ t :=
  hi.prepR hc ht (accessW_pure (by rw [hacc]; rfl)).1 hl

/-- Each message of the word holds `0`, `1` or `c`; the newest one holds the word. -/
theorem WInv.msgVal {P : ThreadId → LPh} {m : Mem} {li j : Nat} {l : ALoc} {v : BitVec 32}
    (hi : L.WInv P m) (hl : L.Loc m li l) (hj : j < l.msgs.size)
    (h : (intOfBytes 32 (l.msgs[j]!).bytes).run = some (.ok v)) :
    ∃ w, L.Val w ∧ v = BitVec.ofNat 32 w ∧ (j = l.msgs.size - 1 → L.U32 m v) := by
  obtain ⟨-, -, -, hval, hlast⟩ := hi.loc.ok li l hl
  obtain ⟨w, hw, hb⟩ := hval j hj
  rw [getElem!_pos l.msgs _ hj] at h
  -- bytes with an integer value are no handle bytes (`unfairHeld`)
  have hv : (intOfBytes 32 l.msgs[j].bytes).run = some (.ok (BitVec.ofNat 32 w)) := by
    unfold LockWord.Bytes at hb
    split at hb
    · rw [hb, unfairHeld_int] at h; cases h
    · exact hb
  rw [hv] at h
  cases h
  refine ⟨w, hw, rfl, fun e => ?_⟩
  subst e
  unfold LockWord.U32; rw [← hlast]
  unfold ALoc.lastBytes
  rw [Array.back?_eq_getElem?, Array.getElem?_eq_getElem hj]
  simpa using hv

omit [L.HasWord] in
theorem States.dec {α : Type} [Packed α 32] (S : States α) (hS : S.c = L.c) {w : Nat}
    (hw : L.Val w) :
    ∃ v, (Packed.ofBits? (α := α) (BitVec.ofNat 32 w)).run = some (.ok v) ∧
      ((w = 0 ∧ v = S.unl) ∨ (w = 1 ∧ v = S.one) ∨ (w = L.c ∧ v = S.two)) := by
  rcases hw with rfl | rfl | rfl
  · exact ⟨_, S.dec0, .inl ⟨rfl, rfl⟩⟩
  · exact ⟨_, S.dec1, .inr (.inl ⟨rfl, rfl⟩)⟩
  · rw [← hS]; exact ⟨_, S.dec2, .inr (.inr ⟨rfl, rfl⟩)⟩

theorem decode_eq {α : Type} [Packed α 32] {b : BitVec 32} {v v' : α}
    (h : (Packed.ofBits? (α := α) b).run = some (.ok v))
    (h' : (Packed.ofBits? (α := α) b).run = some (.ok v')) : v = v' := by
  rw [h] at h'; cases h'; rfl

omit [L.HasWord] in
/-- A word with three decoded states holds integers: it is not `os_unfair_lock`'s. -/
theorem States.c_ne1 {α : Type} [Packed α 32] (S : States α) (hS : S.c = L.c) : L.c ≠ 1 :=
  fun h => S.ne12 (decode_eq S.dec1 (by have := S.dec2; rwa [hS, h] at this))

theorem WInv.bl {P : ThreadId → LPh} {m : Mem} (hi : L.WInv P m) : L.b < m.blocks.size := by
  obtain ⟨blk, hb, -⟩ := hi.blk; exact (Array.getElem?_eq_some_iff.mp hb).1

omit [L.HasWord] in
/-- A read at the word that is not an acquire: the same places. -/
theorem WInv.observe {P : ThreadId → LPh} {m₁ : Mem} {li id : Nat} (hi : L.WInv P m₁) (b : Bool) :
    L.WInv P ((observeM m₁ li id).leaveSc b) :=
  hi.mono rfl rfl rfl rfl rfl (fun _ => VClock.le_refl _) (fun e he => .inl he) fun e he => .inl he

theorem Step.observe {t : ThreadId} {m₁ : Mem} {li id : Nat} {l : ALoc}
    (hc : m₁.current = t) (hl : L.Loc m₁ li l) (hlen : l.len = 4) (b : Bool) :
    L.Step t m₁ ((observeM m₁ li id).leaveSc b) := by
  refine ⟨rfl, fun _ he => .inl he, rfl, rfl, fun _ _ => rfl, VClock.le_refl _, rfl,
    .inl rfl, rfl, fun _ _ h => h, fun _ h => h, .inl rfl, fun _ he => .inl he,
    .of_atomics rfl, .refl _, (fun h => h), Nat.le_refl _, fun hF hoff => ?_,
    newQ_of_sub fun _ h => h, fun _ => ⟨rfl, rfl, fun _ he => he, fun _ h => h⟩⟩
  have hnot : ¬ (m₁.atomics[li]!).In hF := by
    rw [(loc_get hl).2.2]
    intro hin
    obtain ⟨hb, ho⟩ := loc_at hl
    have hx := hin L.o (by omega) (by omega)
    rw [hb] at hx
    exact hx (hoff L.o (Nat.le_refl _) (by omega))
  obtain ⟨σ, ha⟩ := ((FStepIn.observe (hR := Heap.empty) id hnot).trans (.leaveSc b)).atomics
  exact ⟨σ, ha.withCurrent hc⟩

/-- The core of a CAS `0 → 1` with an acquire at an integer word (`L.c ≠ 1`), by thread `t` at
`out`: on success `t` holds the lock and its clock owns what the free lock owned; else it read
`w ≠ 0`. -/
theorem WInv.casCore {P : ThreadId → LPh} {m m' : Mem} {t c : Nat} {o : Option (BitVec 32)}
    (hc1 : L.c ≠ 1) (hi : L.WInv P m) (hph : P t = .out) (hc : m.current = t)
    (h : ((cmpxchgAt c .acquire .relaxed 4 L.ptr (0 : BitVec 32) 1).run m).run =
      some (.ok (o, m'))) :
    L.Step t m m' ∧ m'.current = t ∧
      ((o = none ∧ Free P ∧ L.WInv (upd P t .holds) m' ∧ L.Acq P t m m') ∨
       ∃ w, L.Val w ∧ w ≠ 0 ∧ o = some (BitVec.ofNat 32 w) ∧ L.WInv P m') := by
  have hng : P t ≠ .gone := by rw [hph]; decide
  obtain ⟨ht, -⟩ := hi.live t hng
  obtain ⟨b, blk, off, li, m₁, pos, old, hacc, -, hl, hpos, hold, hcase⟩ := cmpxchgAt_ok h
  obtain ⟨rfl, rfl, l, hl', hi₁, hst₁, hcu₁, -, hb₁, hl0, -⟩ := hi.prepC hc ht hacc hl
  obtain ⟨-, h0, hch, -, -⟩ := hi₁.loc.ok li l hl'
  rw [hl0] at hold
  rcases hcase with ⟨rfl, rfl, -, hm'⟩ | ⟨hne, rfl, hm'⟩
  · have hpl := cas_chain_pos (m := m₁) (li := li) (by rw [hl0]; exact hch) hpos
      (by rw [hl0]; exact hold)
    rw [hl0] at hpl hm'
    rw [hpl] at hold hm'
    obtain ⟨w, -, -, hU⟩ := hi₁.msgVal hl' (by omega) hold
    have hU0 : L.U32 m₁ (BitVec.ofNat 32 0) := hU rfl
    have hF : Free P := (hi₁.free_iff L.val0 (L.word_zero.mpr hU0)).mp rfl
    have ht₁ : t < m₁.threads.size := by rw [hst₁.threads]; exact ht
    have hi₂ := hi₁.record (k := .atomicWrite) rfl (hcu₁ ▸ ht₁)
    have hstR := hi₁.recordStep hcu₁ ht₁ (k := .atomicWrite) rfl
    obtain ⟨hst₂, hcM, hi', hacq⟩ := hi₂.acquire (w' := 1) hl' hcu₁
      (rec_recordAt hcu₁ (by rw [hi₁.csize]; exact ht₁)) (.inl ⟨hph, rfl⟩) hF (bs4 _)
      ((L.bytes_int hc1).mpr (intOfBytes_rmw _)) hm'
    exact ⟨hst₁.trans (hstR.trans hst₂ (.inl rfl)) (.inl hb₁), hcM,
      .inl ⟨rfl, hF, hi', (hacq.pre hstR).pre hst₁⟩⟩
  · obtain ⟨hlt, -⟩ := casOpts_pos hpos
    rw [hl0] at hlt
    obtain ⟨w, hw, rfl, -⟩ := hi₁.msgVal hl' hlt hold
    have hw0 : w ≠ 0 := fun e => hne (by rw [e]; rfl)
    have hmM : m' = (observeM m₁ li ((m₁.atomics[li]!).msgs[pos]!).id).leaveSc
        (m₁.weakRead .relaxed ((m₁.atomics[li]!).msgs[pos]!)) := by
      rw [hm']; unfold loadM; rfl
    rw [hmM]
    exact ⟨hst₁.trans (Step.observe hcu₁ hl' (hi₁.loc.ok li l hl').1 _) (.inl hb₁),
      by rw [← hcu₁]; rfl, .inr ⟨w, hw, hw0, rfl, hi₁.observe _⟩⟩

/-- `lock`'s first try, `cmpxchg(unlocked → locked_once)` with an acquire, by thread `t` at `out`:
on success `t` holds the lock; else it read `1` (`spin`) or `c` (it goes to `p`: the futex wait
`wait`, or `spin` before a wait that has steps of its own, `WInv.xchgLock`). -/
theorem WInv.cas {P : ThreadId → LPh} {m m' : Mem} {t c : Nat} {α : Type} [Packed α 32]
    {p : LPh} (S : States α) (hS : S.c = L.c) {r : Option α} (hi : L.WInv P m) (hph : P t = .out)
    (hp : p = .spin ∨ p = .wait) (hc : m.current = t)
    (h : ((cmpxchgAs c .acquire .relaxed 4 L.ptr S.unl S.one).run m).run = some (.ok (r, m'))) :
    L.Step t m m' ∧ m'.current = t ∧
      ((r = none ∧ Free P ∧ L.WInv (upd P t .holds) m' ∧ L.Acq P t m m') ∨
       (r = some S.one ∧ L.WInv (upd P t .spin) m') ∨
       (r = some S.two ∧ L.WInv (upd P t p) m')) := by
  have core : ∀ o, ((cmpxchgAt c .acquire .relaxed 4 L.ptr (Packed.toBits S.unl)
      (Packed.toBits S.one)).run m).run = some (.ok (o, m')) → _ := fun o ho => by
    rw [S.bits0, S.bits1] at ho; exact hi.casCore (S.c_ne1 hS) hph hc ho
  have hnh : (P t).held = false := by rw [hph]; rfl
  have hng : P t ≠ .gone := by rw [hph]; decide
  rcases cmpxchgAs_ok h with ⟨rfl, ho⟩ | ⟨b, v, rfl, ho, hd⟩
  · obtain ⟨hst, hcu, h1 | ⟨w, -, -, he, -⟩⟩ := core none ho
    · exact ⟨hst, hcu, .inl ⟨rfl, h1.2⟩⟩
    · cases he
  · obtain ⟨hst, hcu, ⟨he, -⟩ | ⟨w, hw, hw0, he, hi'⟩⟩ := core (some b) ho
    · cases he
    · cases he
      have hret : ∀ p : LPh, p.held = false → p ≠ .gone → L.WInv (upd P t p) m' :=
        fun p hp hpg => by
        have hnq := hi'.notQ (by rw [hph]; decide) (by rw [hph]; decide) (by rw [hph]; decide)
        have := hi'.queue (c := m'.current) (ws := m'.waiters) (wk := m'.woken) hnh hng hp hpg
          (absurd ‹_›) (fq_keep hi' (by rw [hph]; decide) (by rw [hph]; decide) (by rw [hph]; decide))
          (wit_keep hi' hnh hp (fun _ => hnq) fun h => by rw [hph] at h; cases h)
        cases m'; exact this
      obtain ⟨v', hv', hcase⟩ := S.dec hS hw
      have := decode_eq hd hv'
      subst this
      refine ⟨hst, hcu, .inr ?_⟩
      rcases hcase with ⟨rfl, -⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd rfl hw0
      · exact .inl ⟨rfl, hret _ (by decide) (by decide)⟩
      · exact .inr ⟨rfl, hret p (by rcases hp with rfl | rfl <;> decide)
          (by rcases hp with rfl | rfl <;> decide)⟩

/-- An RMW `op` at the word by thread `t`: it reads the newest message (a chain), whose value `w`
is the word, and writes `op.apply w v`. -/
theorem WInv.rmwAt {P : ThreadId → LPh} {m m' : Mem} {t c : Nat} {op : RmwOp} {ord : AtomicOrder}
    {v b : BitVec 32} (hi : L.WInv P m) (hc : m.current = t) (ht : t < m.threads.size)
    (h : ((atomicRmwAt c op false ord 4 L.ptr v).run m).run = some (.ok (b, m'))) :
    ∃ m₁ li l w, L.Loc m₁ li l ∧ L.WInv P m₁ ∧ L.Step t m m₁ ∧ m₁.current = t ∧
      m₁.blocks = m.blocks ∧ L.Val w ∧ b = BitVec.ofNat 32 w ∧ L.U32 m₁ (BitVec.ofNat 32 w) ∧
      L.Rec m₁ t ∧
      m' = rmwM m₁ li (l.msgs.size - 1) ord (l.msgs[l.msgs.size - 1]!) (op.apply false b v) := by
  obtain ⟨b0, blk, off, li, m₁, pos, hacc, -, hl, hpos, hold, hm'⟩ := atomicRmwAt_ok h
  obtain ⟨rfl, rfl, l, hl', hi₁, hst₁, hcu₁, -, hb₁, hl0, hrec⟩ := hi.prep hc ht hacc hl
  obtain ⟨-, h0, hch, -, -⟩ := hi₁.loc.ok li l hl'
  have hpl := rmw_chain_pos (m := m₁) (li := li) (by rw [hl0]; exact h0) (by rw [hl0]; exact hch) hpos
  rw [hl0] at hpl hold hm'
  rw [hpl] at hold hm'
  obtain ⟨w, hw, rfl, hU⟩ := hi₁.msgVal hl' (by omega) hold
  exact ⟨m₁, li, l, w, hl', hi₁, hst₁, hcu₁, hb₁, hw, rfl, hU rfl, hrec, hm'⟩

/-- An `xchg` at the word by thread `t`. -/
theorem WInv.xchgAt {P : ThreadId → LPh} {m m' : Mem} {t c : Nat} {ord : AtomicOrder}
    {v b : BitVec 32} (hi : L.WInv P m) (hc : m.current = t) (ht : t < m.threads.size)
    (h : ((atomicRmwAt c .xchg false ord 4 L.ptr v).run m).run = some (.ok (b, m'))) :
    ∃ m₁ li l w, L.Loc m₁ li l ∧ L.WInv P m₁ ∧ L.Step t m m₁ ∧ m₁.current = t ∧
      m₁.blocks = m.blocks ∧ L.Val w ∧ b = BitVec.ofNat 32 w ∧ L.U32 m₁ (BitVec.ofNat 32 w) ∧
      L.Rec m₁ t ∧ m' = rmwM m₁ li (l.msgs.size - 1) ord (l.msgs[l.msgs.size - 1]!) v := by
  obtain ⟨m₁, li, l, w, h1, h2, h3, h4, h5, h6, h7, h8, h9, hm'⟩ := hi.rmwAt hc ht h
  exact ⟨m₁, li, l, w, h1, h2, h3, h4, h5, h6, h7, h8, h9, by simpa only [RmwOp.apply] using hm'⟩

/-- `lock`'s loop, `xchg(contended)` with an acquire, by thread `t` at `spin`: if the word was `0`,
`t` holds the lock; else the lock was not free and `t` goes to `p`, the futex wait or `spin`
(`WInv.contend`). -/
theorem WInv.xchgLock {P : ThreadId → LPh} {m m' : Mem} {t c : Nat} {α : Type} [Packed α 32]
    {p : LPh} (S : States α) (hS : S.c = L.c) {r : α} (hi : L.WInv P m) (hph : P t = .spin)
    (hp : p = .spin ∨ p = .wait) (hc : m.current = t)
    (h : ((atomicRmwAs c .xchg .acquire 4 L.ptr S.two).run m).run = some (.ok (r, m'))) :
    L.Step t m m' ∧ m'.current = t ∧
      ((r = S.unl ∧ Free P ∧ L.WInv (upd P t .holds) m' ∧ L.Acq P t m m') ∨
       (r ≠ S.unl ∧ ¬ Free P ∧ L.WInv (upd P t p) m')) := by
  obtain ⟨ht, -⟩ := hi.live t (by rw [hph]; decide)
  obtain ⟨b, hb, hd⟩ := atomicRmwAs_ok h
  obtain ⟨m₁, li, l, w, hl', hi₁, hst₁, hcu₁, hb₁, hw, rfl, hU, hrec₁, hm'⟩ := hi.xchgAt hc ht hb
  rw [S.bits2, hS] at hm'
  obtain ⟨v', hv', hcase⟩ := S.dec hS hw
  have := decode_eq hd hv'
  subst this
  have hc1 := S.c_ne1 hS
  by_cases hw0 : w = 0
  · subst hw0
    have hF : Free P := (hi₁.free_iff L.val0 (L.word_zero.mpr hU)).mp rfl
    obtain ⟨hst₂, hcM, hi', hacq⟩ := hi₁.acquire (w' := L.c) hl' hcu₁ hrec₁ (.inr ⟨hph, rfl⟩) hF
      (bs4 _) ((L.bytes_int hc1).mpr (intOfBytes_rmw _)) hm'
    rcases hcase with ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact ⟨hst₁.trans hst₂ (.inl hb₁), hcM, .inl ⟨rfl, hF, hi', hacq.pre hst₁⟩⟩
    · cases h
    · exact absurd h.symm L.c_ne0
  · have hnF : ¬ Free P := fun hF => hw0 ((hi₁.free_iff hw ((L.word_u32 hc1).mpr hU)).mpr hF)
    obtain ⟨hst₂, hcM, hi'⟩ := hi₁.contend hc1 hl' hcu₁ hrec₁ hph hp hnF hm'
    refine ⟨hst₁.trans hst₂ (.inl hb₁), hcM, .inr ⟨?_, hnF, hi'⟩⟩
    rcases hcase with ⟨h, -⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact absurd h hw0
    · exact S.ne01.symm
    · exact S.ne02.symm

/-- `unlock`'s `xchg(unlocked)` with a release, by the holder `t`: the word was `1` (`t` goes to
`out`) or `c` (`t` goes to the futex wake); the free lock owns what `t`'s clock owned. -/
theorem WInv.xchgUnlock {P : ThreadId → LPh} {m m' : Mem} {t c : Nat} {α : Type} [Packed α 32]
    (S : States α) (hS : S.c = L.c) {r : α} (hi : L.WInv P m) (hph : P t = .holds)
    (hc : m.current = t)
    (h : ((atomicRmwAs c .xchg .release 4 L.ptr S.unl).run m).run = some (.ok (r, m'))) :
    L.Step t m m' ∧ m'.current = t ∧ L.Before m' (m.clocks[t]!) ∧
      ((r = S.one ∧ L.WInv (upd P t .out) m' ∧ L.Rel t (upd P t .out) m m') ∨
       (r = S.two ∧ L.WInv (upd P t .wake) m' ∧ L.Rel t (upd P t .wake) m m')) := by
  obtain ⟨ht, -⟩ := hi.live t (by rw [hph]; decide)
  obtain ⟨b, hb, hd⟩ := atomicRmwAs_ok h
  obtain ⟨m₁, li, l, w, hl', hi₁, hst₁, hcu₁, hb₁, hw, rfl, hU, hrec₁, hm'⟩ := hi.xchgAt hc ht hb
  rw [S.bits0] at hm'
  have hc1 := S.c_ne1 hS
  replace hU := (L.word_u32 hc1).mpr hU
  have hw0 : w ≠ 0 := fun e => ((hi₁.free_iff hw hU).mp e).not (LPh.held_of_holds hph)
  obtain ⟨v', hv', hcase⟩ := S.dec hS hw
  have := decode_eq hd hv'
  subst this
  rcases hcase with ⟨h, -⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact absurd h hw0
  · obtain ⟨hst₂, hcM, hbf, hi', hrel⟩ :=
      hi₁.release (p := .out) hl' hcu₁ hrec₁ hph hU (.inl ⟨rfl, rfl, hc1⟩) hm'
    exact ⟨hst₁.trans hst₂ (.inl hb₁), hcM, before_le hbf (hst₁.clocks t),
      .inl ⟨rfl, hi', hrel.pre hst₁ hi.bl⟩⟩
  · obtain ⟨hst₂, hcM, hbf, hi', hrel⟩ :=
      hi₁.release (p := .wake) hl' hcu₁ hrec₁ hph hU (.inr ⟨rfl, rfl⟩) hm'
    exact ⟨hst₁.trans hst₂ (.inl hb₁), hcM, before_le hbf (hst₁.clocks t),
      .inr ⟨rfl, hi', hrel.pre hst₁ hi.bl⟩⟩

/-- `Thread.Mutex`'s `tryLock`, `or(1)` with an acquire, by thread `t` at `out` (the word's values
are `0`, `1`, `3`): if the word was `0`, `t` holds the lock; else it goes to `p`: `spin`, or `out`
when it gives up. -/
theorem WInv.orLock {P : ThreadId → LPh} {m m' : Mem} {t c : Nat} {b : BitVec 32} {p : LPh}
    (hp : p = .spin ∨ p = .out) (hc3 : L.c = 3)
    (hi : L.WInv P m) (hph : P t = .out) (hc : m.current = t)
    (h : ((atomicRmwAt c .or false .acquire 4 L.ptr (1 : BitVec 32)).run m).run =
      some (.ok (b, m'))) :
    L.Step t m m' ∧ m'.current = t ∧
      ((b = 0 ∧ Free P ∧ L.WInv (upd P t .holds) m' ∧ L.Acq P t m m') ∨
       ((b = 1 ∨ b = 3) ∧ L.WInv (upd P t p) m')) := by
  obtain ⟨ht, -⟩ := hi.live t (by rw [hph]; decide)
  obtain ⟨m₁, li, l, w, hl', hi₁, hst₁, hcu₁, hb₁, hw, rfl, hU, hrec₁, hm'⟩ := hi.rmwAt hc ht h
  have hc1 : L.c ≠ 1 := by omega
  have hp' : p = .spin ∨ p = .wait ∨ p = .out ∧ P t = .out := hp.imp_right fun h => .inr ⟨h, hph⟩
  rcases hw with rfl | rfl | hwc
  · have hF : Free P := (hi₁.free_iff L.val0 (L.word_zero.mpr hU)).mp rfl
    have he : RmwOp.or.apply false (BitVec.ofNat 32 0) (1 : BitVec 32) = BitVec.ofNat 32 1 := by
      decide
    rw [he] at hm'
    obtain ⟨hst₂, hcM, hi', hacq⟩ := hi₁.acquire (w' := 1) hl' hcu₁ hrec₁ (.inl ⟨hph, rfl⟩) hF
      (bs4 _) ((L.bytes_int hc1).mpr (intOfBytes_rmw _)) hm'
    exact ⟨hst₁.trans hst₂ (.inl hb₁), hcM, .inl ⟨rfl, hF, hi', hacq.pre hst₁⟩⟩
  · have he : RmwOp.or.apply false (BitVec.ofNat 32 1) (1 : BitVec 32) = BitVec.ofNat 32 1 := by
      decide
    rw [he] at hm'
    obtain ⟨hst₂, hcM, hi'⟩ :=
      hi₁.rmwKeep hc1 hl' hcu₁ hrec₁ (.inl hph) hp' L.val1 hU (by decide) hm'
    exact ⟨hst₁.trans hst₂ (.inl hb₁), hcM, .inr ⟨.inl rfl, hi'⟩⟩
  · subst hwc
    have he : RmwOp.or.apply false (BitVec.ofNat 32 L.c) (1 : BitVec 32) = BitVec.ofNat 32 L.c := by
      rw [hc3]; decide
    rw [he] at hm'
    obtain ⟨hst₂, hcM, hi'⟩ :=
      hi₁.rmwKeep hc1 hl' hcu₁ hrec₁ (.inl hph) hp' L.valC hU L.c_ne0 hm'
    exact ⟨hst₁.trans hst₂ (.inl hb₁), hcM, .inr ⟨.inr (by rw [hc3]; rfl), hi'⟩⟩

/-- An atomic read of the word that is not an acquire, by thread `t`: no place changes. -/
theorem WInv.load {P : ThreadId → LPh} {m m' : Mem} {t c : Nat} {ord : AtomicOrder} {v : BitVec 32}
    (hi : L.WInv P m) (hc : m.current = t) (ht : t < m.threads.size) (hord : ord.isAcq = false)
    (h : ((atomicLoadAt (n := 32) c ord 4 L.ptr).run m).run = some (.ok (v, m'))) :
    L.Step t m m' ∧ m'.current = t ∧ L.WInv P m' := by
  obtain ⟨b, blk, off, li, m₁, pos, hacc, -, hl, -, -, hm'⟩ := atomicLoadAt_ok h
  obtain ⟨rfl, rfl, l, hl', hi₁, hst₁, hcu₁, -, hb₁, -⟩ := hi.prepR hc ht hacc hl
  have hmM : m' = (observeM m₁ li ((m₁.atomics[li]!).msgs[pos]!).id).leaveSc
      (m₁.weakRead ord ((m₁.atomics[li]!).msgs[pos]!)) := by
    rw [hm']; unfold loadM; rw [hord]; rfl
  rw [hmM]
  exact ⟨hst₁.trans (Step.observe hcu₁ hl' (hi₁.loc.ok li l hl').1 _) (.inl hb₁),
    by rw [← hcu₁]; rfl, hi₁.observe _⟩

/-! ## No error at the word -/

/-- The access to the word, its race check and its location do not fail. -/
theorem WInv.noRace {P : ThreadId → LPh} {m : Mem} (hi : L.WInv P m) {k : AccessKind}
    (hk : k.isAtomic = true) (ht : m.current < m.threads.size)
    (hg : P m.current ≠ .gone) : NoRace m L.b L.o 4 k := by
  refine noRace_of_pos fun e he hb hel h1 h2 => ?_
  rcases hi.wfp e he (hits_of hb hel h1 h2) with ⟨ha, -⟩ | h
  · refine .inr ?_; unfold racePair; simp [ha, hk]
  · exact .inl (h _ ht hg)

theorem WInv.prepK_ok {P : ThreadId → LPh} {m : Mem} {k : AccessKind} (hk : k.isAtomic = true)
    (hi : L.WInv P m) (ht : m.current < m.threads.size) :
    ∀ e, ((Zig.locIdx L.b L.o (intSize 32)).run (m.recordAt L.b L.o (intSize 32) k)).run ≠
      some (.error e) := by
  have hir := hi.record hk ht
  intro e
  refine locIdx_noErr_of (fun i hf => ?_) (fun hn l hl hb h1 h2 => ?_) e
  · obtain ⟨hi', -, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hf
    rw [getElem!_pos _ i hi', intSize32]
    exact (hir.loc.ok i _ ⟨hf, Array.getElem?_eq_getElem hi'⟩).1
  · have ho := hir.loc.only l hl hb (by rw [intSize32] at h2; exact h2) h1
    have := Array.findIdx?_eq_none_iff.mp hn l hl
    simp [hb, ho] at this

/-- The access of an atomic write op at the word, its race check and its location do not fail. -/
theorem WInv.prep_ok {P : ThreadId → LPh} {m : Mem} (hi : L.WInv P m)
    (ht : m.current < m.threads.size) (hg : P m.current ≠ .gone) :
    ∃ blk, m.accessW L.ptr (intSize 32) 4 = pure (L.b, blk, L.o) ∧
      NoRace m L.b L.o (intSize 32) .atomicWrite ∧
      ∀ e, ((Zig.locIdx L.b L.o (intSize 32)).run
        (m.recordAt L.b L.o (intSize 32) .atomicWrite)).run ≠ some (.error e) := by
  obtain ⟨blk, -, -, -, -, ha⟩ := hi.blk.access
  exact ⟨blk, ha, hi.noRace rfl ht hg, hi.prepK_ok rfl ht⟩

/-- The access of an atomic read of the word, its race check and its location do not fail. -/
theorem WInv.prepR_ok {P : ThreadId → LPh} {m : Mem} (hi : L.WInv P m)
    (ht : m.current < m.threads.size) (hg : P m.current ≠ .gone) :
    ∃ blk, m.access L.ptr (intSize 32) 4 = pure (L.b, blk, L.o) ∧
      NoRace m L.b L.o (intSize 32) .atomicRead ∧
      ∀ e, ((Zig.locIdx L.b L.o (intSize 32)).run
        (m.recordAt L.b L.o (intSize 32) .atomicRead)).run ≠ some (.error e) := by
  obtain ⟨blk, -, -, -, ha, -⟩ := hi.blk.access
  exact ⟨blk, ha, hi.noRace rfl ht hg, hi.prepK_ok rfl ht⟩

/-- CAS's initial read record and writable pointer check do not fail. -/
theorem WInv.prepC_ok {P : ThreadId → LPh} {m : Mem} (hi : L.WInv P m)
    (ht : m.current < m.threads.size) (hg : P m.current ≠ .gone) :
    ∃ blk, m.accessW L.ptr (intSize 32) 4 = pure (L.b, blk, L.o) ∧
      NoRace m L.b L.o (intSize 32) .atomicRead ∧
      ∀ e, ((Zig.locIdx L.b L.o (intSize 32)).run
        (m.recordAt L.b L.o (intSize 32) .atomicRead)).run ≠ some (.error e) := by
  obtain ⟨blk, -, -, -, -, ha⟩ := hi.blk.access
  exact ⟨blk, ha, hi.noRace rfl ht hg, hi.prepK_ok rfl ht⟩

/-- A successful CAS may add its write access after preparing the read. -/
theorem WInv.casWrite_noErr {succ fail : AtomicOrder} {P : ThreadId → LPh} {m m₁ : Mem} {li : Nat} {opts : Array Nat}
    {expected : BitVec 32} (hi : L.WInv P m) (ht : m.current < m.threads.size)
    (hg : P m.current ≠ .gone)
    (hp : ((casPrep 32 succ fail 4 L.ptr expected).run m).run = some (.ok ((li, opts), m₁))) (e : Error) :
    ((casMarkWrite 32 4 L.ptr).run m₁).run ≠ some (.error e) := by
  obtain ⟨b, blk, o, ha, -, hl, -⟩ := casPrep_ok hp
  obtain ⟨rfl, rfl, _, _, hi₁, hs, hc, -⟩ := hi.prepC rfl ht ha hl
  obtain ⟨blk₁, ha₁, hnr, -⟩ := hi₁.prep_ok
    (by rw [hc, hs.threads]; exact ht) (by rw [hc]; exact hg)
  rw [casMarkWrite_run ha₁ hnr]
  simp [pure, ExceptT.pure, ExceptT.mk, ExceptT.run]

/-- A relaxed load of an integer word (`L.c ≠ 1`) does not throw. -/
theorem WInv.load_noErr {P : ThreadId → LPh} {m : Mem} {c : Nat} {ord : AtomicOrder}
    (hc1 : L.c ≠ 1)
    (hi : L.WInv P m) (ht : m.current < m.threads.size) (hg : P m.current ≠ .gone)
    (hcr : c < loadCount 32 ord 4 L.ptr m ∨ loadCount 32 ord 4 L.ptr m = 0 ∧ c = 0) (e : Error) :
    ((atomicLoadAt (n := 32) c ord 4 L.ptr).run m).run ≠ some (.error e) := by
  obtain ⟨blk, hacc, hnr, hloc⟩ := hi.prepR_ok ht hg
  refine atomicLoadAt_noErr (loadPrep_noErr (by simpa using hacc) (by simpa using hnr)
    (by simpa using hloc)) (fun li opts m₁ hp => ?_) e
  obtain ⟨b, blk', o, ha, -, hl, rfl⟩ := loadPrep_ok hp
  simp only [Bool.false_eq_true, ↓reduceIte] at ha hl
  obtain ⟨rfl, rfl, l, hl', hi₁, -, -, -, -, hl0, -⟩ := hi.prepR rfl ht ha hl
  obtain ⟨-, h0, -, hval, -⟩ := hi₁.loc.ok li l hl'
  have hne := loadOpts_ne (m := m₁) (li := li) (ord := ord) (rmw := false) (by rw [hl0]; exact h0)
  have hcnt : loadCount 32 ord 4 L.ptr m = (loadOpts m₁ li ord false).size := by
    unfold loadCount; rw [optCount_eq hp]
  have hc : c < (loadOpts m₁ li ord false).size := by rw [hcnt] at hcr; omega
  have hlt := loadOpts_lt (Array.getElem?_eq_getElem hc)
  rw [hl0] at hlt ⊢
  obtain ⟨w, -, hw⟩ := hval _ hlt
  exact ⟨_, Array.getElem?_eq_getElem hc, _,
    by rw [getElem!_pos l.msgs _ hlt]; exact (L.bytes_int hc1).mp hw⟩

omit [L.HasWord] in
/-- The same memory, but the OS state and who is on the SC order (an interrupt's delivery, `Os.takeInterrupt`). -/
theorem WInv.osState {P : ThreadId → LPh} {m : Mem} (hi : L.WInv P m) (b : Bool) (o : OsState) :
    L.WInv P { m.leaveSc b with os := o } :=
  ⟨hi.csize, hi.live, hi.blk, hi.word, hi.noCode, hi.one, ⟨hi.loc.only, hi.loc.ok, hi.loc.plain⟩, hi.wfp,
    hi.rel, hi.fq, hi.wit, hi.owner⟩

/-- A `cmpxchg` with any expected value at an integer word (`L.c ≠ 1`) does not throw: each
option is a message, which holds a value. -/
theorem WInv.cmpxchgAt_noErr {P : ThreadId → LPh} {m : Mem} {c : Nat} {exp new : BitVec 32}
    (hc1 : L.c ≠ 1)
    (hi : L.WInv P m) (ht : m.current < m.threads.size) (hg : P m.current ≠ .gone)
    (hcr : c < casCount 32 .acquire .relaxed 4 L.ptr exp m ∨ casCount 32 .acquire .relaxed 4 L.ptr exp m = 0 ∧ c = 0)
    (e : Error) :
    ((cmpxchgAt c .acquire .relaxed 4 L.ptr exp new).run m).run ≠ some (.error e) := by
  obtain ⟨blk, hacc, hnr, hloc⟩ := hi.prepC_ok ht hg
  have hprep : ∀ e, ((casPrep 32 .acquire .relaxed 4 L.ptr exp).run m).run ≠ some (.error e) :=
    casPrep_noErr hacc hnr hloc
  refine Proto.cmpxchgAt_noErr hprep ?_ (fun _ _ _ hp => hi.casWrite_noErr ht hg hp) e
  intro li opts m₁ hp
  obtain ⟨b, blk', o, ha, -, hl, rfl⟩ := casPrep_ok hp
  obtain ⟨rfl, rfl, l, hl', hi₁, -, -, -, -, hl0, -⟩ := hi.prepC rfl ht ha hl
  obtain ⟨-, hsz, -, hval, -⟩ := hi₁.loc.ok li l hl'
  have hne := casOpts_ne (succ := .acquire) (fail := .relaxed) (e := exp) (m := m₁) (li := li) (by rw [hl0]; exact hsz)
  have hcnt : casCount 32 .acquire .relaxed 4 L.ptr exp m = (casOpts m₁ li .acquire .relaxed exp).size := by
    unfold casCount; rw [optCount_eq hp]
  have hc : c < (casOpts m₁ li .acquire .relaxed exp).size := by rw [hcnt] at hcr; omega
  refine ⟨_, Array.getElem?_eq_getElem hc, ?_⟩
  have hpl := (casOpts_pos (Array.getElem?_eq_getElem hc)).1
  rw [hl0] at hpl
  obtain ⟨w, -, hw⟩ := hval _ hpl
  exact ⟨_, by rw [hl0, getElem!_pos l.msgs _ hpl]; exact (L.bytes_int hc1).mp hw⟩

/-- `lock`'s `cmpxchg` does not throw: each option is a message, which holds a state. -/
theorem WInv.cas_noErr {P : ThreadId → LPh} {m : Mem} {c : Nat} {α : Type} [Packed α 32]
    (S : States α) (hS : S.c = L.c) (hi : L.WInv P m) (ht : m.current < m.threads.size)
    (hg : P m.current ≠ .gone)
    (hcr : c < casCount 32 .acquire .relaxed 4 L.ptr (Packed.toBits S.unl) m ∨
      casCount 32 .acquire .relaxed 4 L.ptr (Packed.toBits S.unl) m = 0 ∧ c = 0) (e : Error) :
    ((cmpxchgAs c .acquire .relaxed 4 L.ptr S.unl S.one).run m).run ≠ some (.error e) := by
  refine cmpxchgAs_noErr (hi.cmpxchgAt_noErr (S.c_ne1 hS) ht hg hcr) ?_ e
  intro b m' hb
  obtain ⟨b0, blk', o, li, m₁, pos, old, hacc', -, hl, hpos, hold, hcase⟩ := cmpxchgAt_ok hb
  obtain ⟨rfl, rfl, l, hl', hi₁, -, -, -, -, hl0, -⟩ := hi.prepC rfl ht hacc' hl
  rcases hcase with ⟨-, h, -⟩ | ⟨-, h, -⟩
  · cases h
  · cases h
    rw [hl0] at hold
    have hpl := (casOpts_pos hpos).1
    rw [hl0] at hpl
    obtain ⟨w, hw, rfl, -⟩ := hi₁.msgVal hl' hpl hold
    obtain ⟨v, hv, -⟩ := S.dec hS hw
    exact ⟨v, hv⟩

/-- An RMW at an integer word (`L.c ≠ 1`) does not throw: it reads the newest message, which
holds a value. -/
theorem WInv.rmw_noErr {P : ThreadId → LPh} {m : Mem} {c : Nat} {op : RmwOp} {ord : AtomicOrder}
    {v : BitVec 32} (hc1 : L.c ≠ 1) (hi : L.WInv P m) (ht : m.current < m.threads.size)
    (hg : P m.current ≠ .gone)
    (hcr : c < rmwCount 32 ord 4 L.ptr m ∨ rmwCount 32 ord 4 L.ptr m = 0 ∧ c = 0) (e : Error) :
    ((atomicRmwAt c op false ord 4 L.ptr v).run m).run ≠ some (.error e) := by
  obtain ⟨blk, hacc, hnr, hloc⟩ := hi.prep_ok ht hg
  have hprep : ∀ e, ((loadPrep 32 ord 4 L.ptr true).run m).run ≠ some (.error e) :=
    loadPrep_noErr (by simpa using hacc) (by simpa using hnr) (by simpa using hloc)
  refine atomicRmwAt_noErr hprep (fun li opts m₁ hp => ?_) e
  obtain ⟨b, blk', o, ha, -, hl, rfl⟩ := loadPrep_ok hp
  simp only [↓reduceIte] at ha hl
  obtain ⟨rfl, rfl, l, hl', hi₁, -, -, -, -, hl0, -⟩ := hi.prep rfl ht ha hl
  obtain ⟨-, hsz, hch, hval, -⟩ := hi₁.loc.ok li l hl'
  have hro : loadOpts m₁ li ord true = #[l.msgs.size - 1] := by
    rw [loadOpts_chain (by rw [hl0]; exact hsz) (by rw [hl0]; exact hch), hl0]
  have hcnt : rmwCount 32 ord 4 L.ptr m = 1 := by
    unfold rmwCount; rw [optCount_eq hp, hro]; rfl
  have hc0 : c = 0 := by rw [hcnt] at hcr; omega
  subst hc0
  refine ⟨l.msgs.size - 1, by rw [hro]; rfl, ?_⟩
  obtain ⟨w, -, hw⟩ := hval (l.msgs.size - 1) (by omega)
  exact ⟨_, by rw [hl0, getElem!_pos l.msgs _ (by omega)]; exact (L.bytes_int hc1).mp hw⟩

/-- An `xchg` at the word does not throw: it reads the newest message, which holds a state. -/
theorem WInv.xchg_noErr {P : ThreadId → LPh} {m : Mem} {c : Nat} {ord : AtomicOrder} {α : Type}
    [Packed α 32] (S : States α) (hS : S.c = L.c) {v : α} (hi : L.WInv P m)
    (ht : m.current < m.threads.size) (hg : P m.current ≠ .gone)
    (hcr : c < rmwCount 32 ord 4 L.ptr m ∨ rmwCount 32 ord 4 L.ptr m = 0 ∧ c = 0) (e : Error) :
    ((atomicRmwAs c .xchg ord 4 L.ptr v).run m).run ≠ some (.error e) := by
  refine atomicRmwAs_noErr (hi.rmw_noErr (S.c_ne1 hS) ht hg hcr) ?_ e
  intro b m' hb
  obtain ⟨m₁, li, l, w, -, -, -, -, -, hw, rfl, -, -⟩ := hi.xchgAt rfl ht hb
  obtain ⟨v, hv, -⟩ := S.dec hS hw
  exact ⟨v, hv⟩

/-- The futex wait at an integer word (`L.c ≠ 1`) does not throw. -/
theorem WInv.wait_ok {P : ThreadId → LPh} {m : Mem} {t : ThreadId} {e : BitVec 32} {sh : Bool}
    (hc1 : L.c ≠ 1) (hi : L.WInv P m) (ht : t < m.threads.size) (hg : P t ≠ .gone) :
    ∃ b m', ((Thread.futexWait L.ptr e sh).run { m with current := t }).run =
      some (.ok (b, m')) := by
  by_cases hw : ({ m with current := t } : Mem).woken.contains ({ m with current := t } : Mem).current = true
  · exact ⟨_, _, futexWait_run_woken hw⟩
  · obtain ⟨blk, hb, -, -, ha, -⟩ := (hi.current t).blk.access
    obtain ⟨w, -, hu, -⟩ := hi.word
    replace hb : m.blocks[L.b]? = some blk := hb
    rw [L.word_u32 hc1, u32_bytes hb] at hu
    exact ⟨_, _, futexWait_run_go (by simpa using hw) ha
      ((hi.current t).noRace (k := .atomicRead) rfl ht hg) hu⟩

/-! ### `os_unfair_lock` (macOS; premise OSL-01): the word `0` or the lock's handle bytes (`L.c = 1`)

The word of the C lock (`Thread.Mutex.DarwinImpl`; `ZigLean/Conc/Call.lean`): its in-use state is
the lock's handle bytes (`unfairHeld`, `Bytes`), so no literal held value is promised. -/

/-- Bytes whose value is `0` (`word0`) hold the integer `0`. -/
theorem int_of_word0 {bs : Array Byte} (h : word0 bs = true) :
    (intOfBytes 32 bs).run = some (.ok 0) := by
  unfold word0 at h
  split at h
  · rename_i v hv; rw [hv, beq_iff_eq.mp h]
  · cases h

/-- The word's bytes are the bytes of its newest message. -/
theorem WInv.cur_last {P : ThreadId → LPh} {m : Mem} {i : Nat} {l : ALoc} (hi : L.WInv P m)
    (hl : L.Loc m i l) : curBytes m L.b L.o 4 = (l.msgs[l.msgs.size - 1]!).bytes := by
  obtain ⟨-, h0, -, -, hlast⟩ := hi.loc.ok i l hl
  have hback : l.msgs.back? = some l.msgs.back! := by
    rw [Array.back?_eq_getElem?, Array.back!, getElem!_pos _ _ (by omega)]
    exact Array.getElem?_eq_getElem (by omega)
  rw [← hlast]; unfold ALoc.lastBytes; rw [hback]; rfl

/-- One try of `os_unfair_lock_lock`/`trylock` (`Thread.unfairTryAt`) by thread `t` at `out` or
`spin`: on a free word it takes the lock (an acquire RMW that writes the handle bytes), and its
clock owns what the free lock owned; else it read the handle bytes of the lock in use (perhaps of
an older message) and goes to `wait`. -/
theorem WInv.unfairTry {P : ThreadId → LPh} {m m' : Mem} {t c : Nat} {r : Bool}
    (hc1 : L.c = 1) (hi : L.WInv P m) (hph : P t = .out ∨ P t = .spin) (hc : m.current = t)
    (h : ((Thread.unfairTryAt c L.ptr).run m).run = some (.ok (r, m'))) :
    L.Step t m m' ∧ m'.current = t ∧
      ((r = true ∧ Free P ∧ L.WInv (upd P t .holds) m' ∧ L.Acq P t m m') ∨
       (r = false ∧ L.WInv (upd P t .wait) m')) := by
  have hng : P t ≠ .gone := by rcases hph with h | h <;> rw [h] <;> decide
  have hnh : (P t).held = false := by rcases hph with h | h <;> rw [h] <;> rfl
  have hnw : P t ≠ .wait := by rcases hph with h | h <;> rw [h] <;> decide
  have hna : P t ≠ .away := by rcases hph with h | h <;> rw [h] <;> decide
  have hnA : P t ≠ .holdsAway := by rcases hph with h | h <;> rw [h] <;> decide
  obtain ⟨ht, -⟩ := hi.live t hng
  obtain ⟨b, blk, off, li, m₁, pos, hacc, -, hl, hpos, hcase⟩ := unfairTryAt_ok h
  obtain ⟨rfl, rfl, l, hl', hi₁, hst₁, hcu₁, -, hb₁, hl0, -⟩ := hi.prepC hc ht hacc hl
  obtain ⟨-, h0, hch, -, -⟩ := hi₁.loc.ok li l hl'
  rcases hcase with ⟨hz, rfl, -, hm'⟩ | ⟨-, rfl, hm'⟩
  · -- a free word: the newest message, `0`
    have hold := int_of_word0 hz
    have hpl := cas_chain_pos (m := m₁) (li := li) (by rw [hl0]; exact hch) hpos hold
    rw [hl0] at hpl hm' hold
    rw [hpl] at hold hm'
    obtain ⟨w, -, -, hU⟩ := hi₁.msgVal hl' (by omega) hold
    have hF : Free P := (hi₁.free_iff L.val0 (L.word_zero.mpr (hU rfl))).mp rfl
    have ht₁ : t < m₁.threads.size := by rw [hst₁.threads]; exact ht
    have hi₂ := hi₁.record (k := .atomicWrite) rfl (hcu₁ ▸ ht₁)
    have hstR := hi₁.recordStep hcu₁ ht₁ (k := .atomicWrite) rfl
    obtain ⟨hst₂, hcM, hi', hacq⟩ := hi₂.acquire (w' := 1) hl' hcu₁
      (rec_recordAt hcu₁ (by rw [hi₁.csize]; exact ht₁))
      (hph.elim (fun h => .inl ⟨h, rfl⟩) fun h => .inr ⟨h, hc1.symm⟩) hF
      (handleBytes_size _ (by decide)) ((L.bytes_held hc1 Nat.one_ne_zero).mpr rfl) hm'
    exact ⟨hst₁.trans (hstR.trans hst₂ (.inl rfl)) (.inl hb₁), hcM,
      .inl ⟨rfl, hF, hi', (hacq.pre hstR).pre hst₁⟩⟩
  · -- a lock in use: a relaxed read
    have hm' : m' = (observeM m₁ li ((m₁.atomics[li]!).msgs[pos]!).id).leaveSc
        (m₁.weakRead .relaxed ((m₁.atomics[li]!).msgs[pos]!)) := hm'
    have hi' : L.WInv P m' := by rw [hm']; exact hi₁.observe _
    have hq := hi'.queue (c := m'.current) (ws := m'.waiters) (wk := m'.woken) (p := .wait) hnh hng
      (by decide) (by decide) (absurd ‹_›) (fq_keep hi' hnw hna hnA)
      (wit_keep hi' hnh (by decide) (fun _ => hi'.notQ hnw hna hnA) fun _ => rfl)
    refine ⟨hst₁.trans (by rw [hm']; exact Step.observe hcu₁ hl' (hi₁.loc.ok li l hl').1 _)
      (.inl hb₁), by rw [hm', ← hcu₁]; rfl, .inr ⟨rfl, ?_⟩⟩
    cases m'; exact hq

/-- The release of `os_unfair_lock_unlock` (`Thread.unfairReleaseAt`) by the holder `t`: the word
held the handle bytes, and the release RMW writes `0`; `t` goes to the futex wake, and the free
lock owns what `t`'s clock owned. -/
theorem WInv.unfairRelease {P : ThreadId → LPh} {m m' : Mem} {t c : Nat} {x : Unit}
    (hc1 : L.c = 1) (hi : L.WInv P m) (hph : P t = .holds) (hc : m.current = t)
    (h : ((Thread.unfairReleaseAt c L.ptr).run m).run = some (.ok (x, m'))) :
    L.Step t m m' ∧ m'.current = t ∧ L.Before m' (m.clocks[t]!) ∧
      L.WInv (upd P t .wake) m' ∧ L.Rel t (upd P t .wake) m m' := by
  obtain ⟨ht, -⟩ := hi.live t (by rw [hph]; decide)
  obtain ⟨b, blk, off, li, m₁, pos, hacc, -, hl, hpos, hu, hm'⟩ := unfairReleaseAt_ok h
  obtain ⟨rfl, rfl, l, hl', hi₁, hst₁, hcu₁, -, hb₁, hl0, hrec₁⟩ := hi.prep hc ht hacc hl
  obtain ⟨-, h0, hch, -, -⟩ := hi₁.loc.ok li l hl'
  have hpl := rmw_chain_pos (m := m₁) (li := li) (by rw [hl0]; exact h0) (by rw [hl0]; exact hch)
    hpos
  rw [hl0] at hpl hm' hu
  rw [hpl] at hm' hu
  have hU : L.Word m₁ L.c := by
    unfold LockWord.Word; rw [hi₁.cur_last hl', hu]; exact (L.bytes_held hc1 L.c_ne0).mpr rfl
  obtain ⟨hst₂, hcM, hbf, hi', hrel⟩ :=
    hi₁.release (p := .wake) hl' hcu₁ hrec₁ hph hU (.inr ⟨rfl, rfl⟩) hm'
  exact ⟨hst₁.trans hst₂ (.inl hb₁), hcM, before_le hbf (hst₁.clocks t), hi', hrel.pre hst₁ hi.bl⟩

/-- One try of `os_unfair_lock` at its word does not throw: each message holds `0` or the handle
bytes. -/
theorem WInv.unfairTry_noErr {P : ThreadId → LPh} {m : Mem} {c : Nat} (hc1 : L.c = 1)
    (hi : L.WInv P m) (ht : m.current < m.threads.size) (hg : P m.current ≠ .gone)
    (hcr : c < casCount 32 .acquire .relaxed 4 L.ptr (0 : BitVec 32) m ∨
      casCount 32 .acquire .relaxed 4 L.ptr (0 : BitVec 32) m = 0 ∧ c = 0) (e : Error) :
    ((Thread.unfairTryAt c L.ptr).run m).run ≠ some (.error e) := by
  obtain ⟨blk, hacc, hnr, hloc⟩ := hi.prepC_ok ht hg
  refine unfairTryAt_noErr (casPrep_noErr hacc hnr hloc) (fun li opts m₁ hp => ?_)
    (fun _ _ _ hp => hi.casWrite_noErr ht hg hp) e
  obtain ⟨b, blk', o, ha, -, hl, rfl⟩ := casPrep_ok hp
  obtain ⟨rfl, rfl, l, hl', hi₁, -, -, -, -, hl0, -⟩ := hi.prepC rfl ht ha hl
  obtain ⟨-, hsz, -, hval, -⟩ := hi₁.loc.ok li l hl'
  have hne := casOpts_ne (succ := .acquire) (fail := .relaxed) (e := (0 : BitVec 32)) (m := m₁) (li := li) (by rw [hl0]; exact hsz)
  have hcnt : casCount 32 .acquire .relaxed 4 L.ptr (0 : BitVec 32) m =
      (casOpts m₁ li .acquire .relaxed (0 : BitVec 32)).size := by
    unfold casCount; rw [optCount_eq hp]
  have hc : c < (casOpts m₁ li .acquire .relaxed (0 : BitVec 32)).size := by rw [hcnt] at hcr; omega
  refine ⟨_, Array.getElem?_eq_getElem hc, ?_⟩
  have hpl := (casOpts_pos (Array.getElem?_eq_getElem hc)).1
  rw [hl0] at hpl
  obtain ⟨w, hw, hb⟩ := hval _ hpl
  rw [hl0, getElem!_pos l.msgs _ hpl]
  by_cases hw0 : w = 0
  · subst hw0; exact .inl (by rw [L.word0_bytes L.val0 hb]; rfl)
  · exact .inr ((L.bytes_held hc1 hw0).mp hb)

/-- The release of `os_unfair_lock` by a holder does not throw: the newest message holds the
handle bytes. -/
theorem WInv.unfairRelease_noErr {P : ThreadId → LPh} {m : Mem} {c : Nat} (hc1 : L.c = 1)
    (hi : L.WInv P m) (ht : m.current < m.threads.size) (hg : P m.current ≠ .gone)
    (hh : (P m.current).held = true)
    (hcr : c < rmwCount 32 .release 4 L.ptr m ∨ rmwCount 32 .release 4 L.ptr m = 0 ∧ c = 0)
    (e : Error) : ((Thread.unfairReleaseAt c L.ptr).run m).run ≠ some (.error e) := by
  obtain ⟨blk, hacc, hnr, hloc⟩ := hi.prep_ok ht hg
  refine unfairReleaseAt_noErr
    (loadPrep_noErr (by simpa using hacc) (by simpa using hnr) (by simpa using hloc))
    (fun li opts m₁ hp => ?_) e
  obtain ⟨b, blk', o, ha, -, hl, rfl⟩ := loadPrep_ok hp
  simp only [↓reduceIte] at ha hl
  obtain ⟨rfl, rfl, l, hl', hi₁, -, -, -, -, hl0, -⟩ := hi.prep rfl ht ha hl
  obtain ⟨-, hsz, hch, -, -⟩ := hi₁.loc.ok li l hl'
  have hro : loadOpts m₁ li .release true = #[l.msgs.size - 1] := by
    rw [loadOpts_chain (by rw [hl0]; exact hsz) (by rw [hl0]; exact hch), hl0]
  have hcnt : rmwCount 32 .release 4 L.ptr m = 1 := by
    unfold rmwCount; rw [optCount_eq hp, hro]; rfl
  have hc0 : c = 0 := by rw [hcnt] at hcr; omega
  subst hc0
  refine ⟨l.msgs.size - 1, by rw [hro]; rfl, ?_⟩
  obtain ⟨w, -, hU, hz⟩ := hi₁.word
  have hw0 : w ≠ 0 := fun e => hz.mp e _ hh
  rw [hl0, ← hi₁.cur_last hl']
  exact (L.bytes_held hc1 hw0).mp hU

/-- The sleep of `os_unfair_lock` at the word does not throw. -/
theorem WInv.unfairWait_ok {P : ThreadId → LPh} {m : Mem} {t : ThreadId} (hi : L.WInv P m)
    (ht : t < m.threads.size) (hg : P t ≠ .gone) :
    ∃ b m', ((Thread.unfairWait L.ptr).run { m with current := t }).run = some (.ok (b, m')) := by
  by_cases hw : ({ m with current := t } : Mem).woken.contains ({ m with current := t } : Mem).current = true
  · exact ⟨_, _, unfairWait_run_woken hw⟩
  · obtain ⟨blk, hb, -, -, ha, -⟩ := (hi.current t).blk.access
    exact ⟨_, _, unfairWait_run_go (by simpa using hw) ha
      ((hi.current t).noRace (k := .atomicRead) rfl ht hg)⟩

/-! ### `Thread.Mutex` (0.15.2) off x86: `tryLock` is a weak `cmpxchg` -/

/-- `Thread.Mutex`'s `tryLock` off x86 (0.15.2 `FutexImpl` on aarch64): a weak acquire `cmpxchg`
`0 → 1` with a relaxed failure, by thread `t` at `out`. On success `t` holds the lock; any failure
(another value, or a spurious one at `0`) is a relaxed read, and `t` goes to `p`: `spin`, or `out`
when it gives up. -/
theorem WInv.casWeakLock {P : ThreadId → LPh} {m m' : Mem} {t c : Nat} {r : Option (BitVec 32)}
    {p : LPh} (hp : p = .spin ∨ p = .out) (hc1 : L.c ≠ 1) (hi : L.WInv P m) (hph : P t = .out)
      (hc : m.current = t)
    (h : ((cmpxchgWeakAt c .acquire .relaxed 4 L.ptr (0 : BitVec 32) 1).run m).run =
      some (.ok (r, m'))) :
    L.Step t m m' ∧ m'.current = t ∧
      ((r = none ∧ Free P ∧ L.WInv (upd P t .holds) m' ∧ L.Acq P t m m') ∨
       ((∃ v, r = some v) ∧ L.WInv (upd P t p) m')) := by
  have hng : P t ≠ .gone := by rw [hph]; decide
  have hnh : (P t).held = false := by rw [hph]; rfl
  have hnw : P t ≠ .wait := by rw [hph]; decide
  have hna : P t ≠ .away := by rw [hph]; decide
  have hnA : P t ≠ .holdsAway := by rw [hph]; decide
  obtain ⟨ht, -⟩ := hi.live t hng
  obtain ⟨b, blk, off, li, m₁, pos, spurious, old, hacc, -, hl, hpos, hold, hcase⟩ :=
    cmpxchgWeakAt_ok h
  obtain ⟨rfl, rfl, l, hl', hi₁, hst₁, hcu₁, -, hb₁, hl0, -⟩ := hi.prepC hc ht hacc hl
  obtain ⟨-, h0, hch, -, -⟩ := hi₁.loc.ok li l hl'
  rw [hl0] at hold
  rcases hcase with ⟨rfl, rfl, rfl, -, hm'⟩ | ⟨-, rfl, hm'⟩
  · -- success: a strong choice whose message holds `0`, the newest one
    obtain ⟨j, hj⟩ := weakCasOpts_strong hpos
    have hpl := cas_chain_pos (m := m₁) (li := li) (by rw [hl0]; exact hch) hj
      (by rw [hl0]; exact hold)
    rw [hl0] at hpl hm'
    rw [hpl] at hold hm'
    obtain ⟨w, -, -, hU⟩ := hi₁.msgVal hl' (by omega) hold
    have hU0 : L.U32 m₁ (BitVec.ofNat 32 0) := hU rfl
    have hF : Free P := (hi₁.free_iff L.val0 (L.word_zero.mpr hU0)).mp rfl
    have ht₁ : t < m₁.threads.size := by rw [hst₁.threads]; exact ht
    have hi₂ := hi₁.record (k := .atomicWrite) rfl (hcu₁ ▸ ht₁)
    have hstR := hi₁.recordStep hcu₁ ht₁ (k := .atomicWrite) rfl
    obtain ⟨hst₂, hcM, hi', hacq⟩ := hi₂.acquire (w' := 1) hl' hcu₁
      (rec_recordAt hcu₁ (by rw [hi₁.csize]; exact ht₁)) (.inl ⟨hph, rfl⟩) hF (bs4 _)
      ((L.bytes_int hc1).mpr (intOfBytes_rmw _)) hm'
    exact ⟨hst₁.trans (hstR.trans hst₂ (.inl rfl)) (.inl hb₁), hcM,
      .inl ⟨rfl, hF, hi', (hacq.pre hstR).pre hst₁⟩⟩
  · -- failure: a relaxed read
    have hmM : m' = (observeM m₁ li ((m₁.atomics[li]!).msgs[pos]!).id).leaveSc
        (m₁.weakRead .relaxed ((m₁.atomics[li]!).msgs[pos]!)) := by
      rw [hm']; unfold loadM; rfl
    have hi' : L.WInv P m' := by rw [hmM]; exact hi₁.observe _
    have hq := hi'.queue (c := m'.current) (ws := m'.waiters) (wk := m'.woken) (p := .spin) hnh hng
      (by decide) (by decide) (absurd ‹_›) (fq_keep hi' hnw hna hnA)
      (wit_keep hi' hnh (by decide) (fun _ => hi'.notQ hnw hna hnA) fun _ => rfl)
    refine ⟨hst₁.trans (by rw [hmM]; exact Step.observe hcu₁ hl' (hi₁.loc.ok li l hl').1 _) (.inl hb₁),
      by rw [hmM, ← hcu₁]; rfl,
      .inr ⟨⟨_, rfl⟩, ?_⟩⟩
    rcases hp with rfl | rfl
    · cases m'; exact hq
    · rw [← hph, upd_same]; exact hi'

/-- `tryLock`'s weak `cmpxchg` does not throw. -/
theorem WInv.casWeakLock_noErr {P : ThreadId → LPh} {m : Mem} {c : Nat} (hc1 : L.c ≠ 1)
    (hi : L.WInv P m)
    (ht : m.current < m.threads.size) (hg : P m.current ≠ .gone)
    (hcr : c < weakCasCount 32 .acquire .relaxed 4 L.ptr (0 : BitVec 32) m ∨
      weakCasCount 32 .acquire .relaxed 4 L.ptr (0 : BitVec 32) m = 0 ∧ c = 0) (e : Error) :
    ((cmpxchgWeakAt c .acquire .relaxed 4 L.ptr (0 : BitVec 32) 1).run m).run ≠
      some (.error e) := by
  obtain ⟨blk, hacc, hnr, hloc⟩ := hi.prepC_ok ht hg
  refine cmpxchgWeakAt_noErr (weakCasPrep_noErr (casPrep_noErr hacc hnr hloc))
    (fun li opts m₁ hp => ?_) (fun li opts m₁ hp e he => ?_) e
  · obtain ⟨b, blk', o, ha, -, hl, rfl⟩ := weakCasPrep_ok hp
    obtain ⟨rfl, rfl, l, hl', hi₁, -, -, -, -, hl0, -⟩ := hi.prepC rfl ht ha hl
    obtain ⟨-, hsz, -, hval, -⟩ := hi₁.loc.ok li l hl'
    have hne := casOpts_ne (succ := .acquire) (fail := .relaxed) (e := (0 : BitVec 32)) (m := m₁) (li := li) (by rw [hl0]; exact hsz)
    have hcnt := weakOptCount_eq (succ := .acquire) hp
    have hsz' : 0 < (weakCasOpts m₁ li .relaxed (0 : BitVec 32) (casOpts m₁ li .acquire .relaxed (0 : BitVec 32))).size := by
      simp only [weakCasOpts_eq, Array.size_append, Array.size_map]
      omega
    have hc : c < (weakCasOpts m₁ li .relaxed (0 : BitVec 32) (casOpts m₁ li .acquire .relaxed (0 : BitVec 32))).size := by
      rw [hcnt] at hcr; omega
    have hchoice := Array.getElem?_eq_getElem hc
    obtain ⟨j, hread⟩ := weakCasOpts_read hchoice
    have hpl := readOpts_lt hread
    rw [hl0] at hpl
    obtain ⟨w, -, hw⟩ := hval _ hpl
    exact ⟨_, _, hchoice, _, by rw [hl0, getElem!_pos l.msgs _ hpl]; exact (L.bytes_int hc1).mp hw⟩
  · obtain ⟨b, blk', o, ha, -, hl, -⟩ := weakCasPrep_ok hp
    obtain ⟨rfl, rfl, _, _, hi₁, hs, hc, -⟩ := hi.prepC rfl ht ha hl
    obtain ⟨blk₁, ha₁, hnr₁, -⟩ := hi₁.prep_ok
      (by rw [hc, hs.threads]; exact ht) (by rw [hc]; exact hg)
    rw [casMarkWrite_run ha₁ hnr₁] at he
    simp [pure, ExceptT.pure, ExceptT.mk, ExceptT.run] at he

/-- The owner check of an unlock (`Thread.mutexOwnerCheck`) at the word `p`: it passes and changes
nothing if the current thread holds the word (`ALoc.holder`). -/
theorem mutexOwnerCheck_ok {m : Mem} {p : Ptr} {b o i : Nat} {blk : Block} {l : ALoc}
    (ha : m.access p 4 4 = pure (b, blk, o))
    (hl : m.atomics.findIdx? (fun l => l.block == b && l.off == o) = some i ∧ m.atomics[i]? = some l)
    (hh : l.holder = some m.current) :
    ((Thread.mutexOwnerCheck p).run m).run = some (.ok ((), m)) := by
  have hheld : m.mutexHeld b o = true := by
    unfold Mem.mutexHeld; rw [hl.1]; simp [hl.2, hh]
  unfold Thread.mutexOwnerCheck
  simp [ha, hheld, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    pure, StateT.pure, ExceptT.bind, ExceptT.mk, ExceptT.pure, ExceptT.bindCont, ExceptT.run,
    liftM, monadLift, MonadLift.monadLift, StateT.lift]

/-- The owner check of an unlock by the holder `t`, the current thread. -/
theorem WInv.ownerCheck {P : ThreadId → LPh} {m : Mem} {t : ThreadId}
    (hi : L.WInv P m) (hph : P t = .holds) (hc : m.current = t) :
    ((Thread.mutexOwnerCheck L.ptr).run m).run = some (.ok ((), m)) := by
  obtain ⟨blk, -, -, -, ha, -⟩ := hi.blk.access
  obtain ⟨i, l, hl, hwr⟩ := hi.owner t (LPh.held_of_holds hph)
  exact mutexOwnerCheck_ok ha hl (by rw [hwr, hc])

/-- A thread that does not hold the lock is not the holder of the word (`ALoc.holder`): a free
word has no holder, a held one the thread that holds it. -/
theorem WInv.notHolder {P : ThreadId → LPh} {m : Mem} {t : ThreadId} (hi : L.WInv P m)
    (hnh : (P t).held = false) {i : Nat} {l : ALoc} (hl : L.Loc m i l) : l.holder ≠ some t := by
  intro hh
  by_cases hF : Free P
  · have hb := (hi.back0 hl).mpr hF
    obtain ⟨-, h0, -⟩ := hi.loc.ok i l hl
    obtain ⟨r, hr⟩ := rev_back h0
    have : l.msgs.back! = l.msgs[l.msgs.size - 1]! := rfl
    rw [this] at hb
    unfold ALoc.holder at hh
    simp [hr, holderRev, hb] at hh
  · obtain ⟨u, hu⟩ := not_free_iff.mp hF
    obtain ⟨i', l', hl', hw⟩ := hi.owner u hu
    obtain ⟨rfl, rfl⟩ := loc_unique hl' hl
    rw [hw] at hh
    cases hh
    rw [hnh] at hu; cases hu

/-- The recursion check of `os_unfair_lock_lock` (`Thread.unfairRecursionCheck`) by a thread `t`
that does not hold the lock: it passes and changes nothing. -/
theorem WInv.recursionCheck {P : ThreadId → LPh} {m : Mem} {t : ThreadId}
    (hi : L.WInv P m) (hnh : (P t).held = false) (hc : m.current = t) :
    ((Thread.unfairRecursionCheck L.ptr).run m).run = some (.ok ((), m)) := by
  obtain ⟨blk, -, -, -, ha, -⟩ := hi.blk.access
  have hheld : m.mutexHeld L.b L.o = false := by
    unfold Mem.mutexHeld
    split
    · rfl
    · rename_i i hf
      cases hli : m.atomics[i]? with
      | none => simp
      | some l =>
        have := hi.notHolder hnh ⟨hf, hli⟩
        rw [← hc] at this
        simpa using this
  unfold Thread.unfairRecursionCheck
  simp [ha, hheld, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    pure, StateT.pure, ExceptT.bind, ExceptT.mk, ExceptT.pure, ExceptT.bindCont, ExceptT.run,
    liftM, monadLift, MonadLift.monadLift, StateT.lift]

end Code

end LockWord

end Zig
