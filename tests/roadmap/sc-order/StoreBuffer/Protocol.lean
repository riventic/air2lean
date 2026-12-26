import ZigLean.Sep.Sync.ScWords
import ZigLean.Sep.Sync.StructRest

/-!
# The protocol of `storeBuffer`

`storeBuffer` (store_buffer.zig): `main` spawns `left`, runs `right`, joins and adds the two results.
`left` stores 1 to `x`, then loads `y` into `r1`; `right` stores 1 to `y`, then loads `x` into `r2`.
The `Shared` (block 0, 16 bytes): `x` at 0, `y` at 4, `r1` at 8, `r2` at 12.

The proof uses the library's rules for shared `seq_cst` words (`ScWords`) and states only what is
this program's: where a thread is (`Ph`, with the value it loaded), which parts of the struct are
whose (`Slot`), and the relation `R` between the places and the words' current values. Its last
clause is the litmus test's argument: a thread's word is 1 once the thread stored, so the thread that
loads second reads 1.
-/

namespace Zig
namespace StoreBufferClient

open Conc Conc.Proto Zig Zig.FAssn

/-- The `Shared` is in block 0: the program has no globals, and no sync object that asks for an
environment. -/
instance : StructSite := ⟨0, emp⟩

/-- Where a thread is in the program. -/
inductive Ph where
  | none
  /-- `main` before its spawn. -/
  | pre
  /-- Before the store. -/
  | go
  /-- Between the store and the load. -/
  | stored
  /-- After the load of `v`. -/
  | got (v : BitVec 32)
  /-- `main` in its join, which consumed the child's handle. -/
  | waits (v : BitVec 32)
  /-- The child has ended. -/
  | fin (v : BitVec 32)
  /-- `main` after its join. -/
  | joined (v : BitVec 32)

/-- The value of a thread's own word. -/
def Ph.word : Ph → BitVec 32
  | .none | .pre | .go => 0
  | _ => 1

/-- What a thread loaded. -/
def Ph.read : Ph → Option (BitVec 32)
  | .got v | .waits v | .fin v | .joined v => some v
  | _ => Option.none

/-- A thread in `left` or `right`. -/
def Run (p : Ph) : Prop := p = .go ∨ p = .stored ∨ ∃ v, p = .got v

/-- The threads: `main` alone before its spawn; then `main` and the child; after `main`'s join
the child has ended. -/
def Thr (Y : ThreadId → Ph) (T : Array ThreadRec) : Prop :=
  T[0]? = some { spawner := 0, joined := true } ∧
  ((T.size = 1 ∧ Y 0 = .pre ∧ ∀ u, 1 ≤ u → Y u = .none) ∨
   (T.size = 2 ∧ (∀ u, 2 ≤ u → Y u = .none) ∧
     (((T[1]? = some { spawner := 0, joined := false } ∧ Run (Y 0) ∨
          T[1]? = some { spawner := 0, joined := false, joiner := some 0 } ∧ ∃ v, Y 0 = .waits v) ∧
        (Run (Y 1) ∨ ∃ v, Y 1 = .fin v)) ∨
      (T[1]? = some { spawner := 0, joined := true, joiner := some 0 } ∧ (∃ v, Y 0 = .joined v) ∧
        ∃ v, Y 1 = .fin v))))

/-- **The words and the places**, for `main` at `p` and the child at `q`: `y` is `main`'s word and
`x` the child's; a loaded value is 0 or 1, and not both threads loaded 0. -/
def Vals (p q : Ph) (x y : BitVec 32) : Prop :=
  x = q.word ∧ y = p.word ∧ (∀ v, p.read = some v → v = 0 ∨ v = 1) ∧
    (∀ v, q.read = some v → v = 0 ∨ v = 1) ∧ ¬ (p.read = some 0 ∧ q.read = some 0)

/-- **The shared words**: `x` (`false`) and `y` (`true`); the rest is the block's extent. -/
def S : ScWords Bool Ph where
  bits _ := 32
  bytes _ := 4
  W i := { b := 0, o := if i then 4 else 0 }
  apart i j h := by cases i <;> cases j <;> simp_all
  R Y V T := Thr Y T ∧ Vals (Y 0) (Y 1) (V false) (V true)
  live p := ¬ (p = .none ∨ ∃ v, p = .fin v)
  live_ok := by
    rintro Y V T u ⟨⟨-, ⟨hs, h0, hn⟩ | ⟨hs, hn, h⟩⟩, -⟩ hl
    · rcases u with _ | u
      · exact ⟨by rw [hs]; decide, fun h => absurd rfl h⟩
      · exact absurd (.inl (hn _ (Nat.le_add_left 1 u))) hl
    · rcases u with _ | _ | u
      · exact ⟨by rw [hs]; decide, fun h => absurd rfl h⟩
      · refine ⟨by rw [hs]; decide, fun _ => ?_⟩
        rcases h with ⟨⟨h1, -⟩ | ⟨h1, -⟩, -⟩ | ⟨-, -, h1⟩
        · rw [h1]; rfl
        · rw [h1]; rfl
        · exact absurd (.inr h1) hl
      · exact absurd (.inl (hn _ (Nat.le_add_left 2 u))) hl
  Y := bext 0 16 .stack

/-- The result at offset `o` holds `v`, with the plain mode: a running thread's part. (A structure:
the walks pass it on as it is.) -/
structure Slot (o : Nat) (v : BitVec 32) (r : Res) : Prop where
  bytes : ∃ Al bs, Al % 4 = 0 ∧ bs.size = 4 ∧ Enc.decode bs = pure v ∧
    (up (bytesAt (sPtr.add o) Al 16 .stack bs) ⋆ plain) r

abbrev Gh := Res × Ph

variable {Tgt : Type} {wOf : Tgt → Option Ptr}

/-- The protocol, in strict mode; `wOf` reads the child's argument from a spawn target. -/
def proto (wOf : Tgt → Option Ptr) : Proto Tgt Gh where
  inv := S.Inv
  init tgt g := wOf tgt = some sPtr ∧ Slot 8 0 g.1 ∧ g.2 = .go
  fin g := ∃ v, g.2 = .fin v ∧ Slot 8 v g.1
  strict := true
  joins g := ∃ v, g.2 = .waits v

/-- The protocol is the library's program with shared `seq_cst` words. -/
theorem isP : S.Of (proto wOf) := ⟨fun _ _ => Iff.rfl, rfl⟩

instance : (proto wOf).ErrnoStable := isP.errnoStable

/-! ## The relation's steps -/

section
variable {Y : ThreadId → Ph} {V : (i : Bool) → BitVec (S.bits i)} {T : Array ThreadRec} {v : BitVec 32}

private theorem ne2 {u : ThreadId} (h : 2 ≤ u) : u ≠ 0 ∧ u ≠ 1 := by unfold ThreadId at *; omega

/-- `main` before its join, with the child. -/
theorem Thr.of_run (h : Thr Y T) (h0 : Run (Y 0)) : T[0]? = some { spawner := 0, joined := true } ∧
    T.size = 2 ∧ (∀ u, 2 ≤ u → Y u = .none) ∧ T[1]? = some { spawner := 0, joined := false } ∧
      (Run (Y 1) ∨ ∃ v, Y 1 = .fin v) := by
  obtain ⟨ht, ⟨-, a, -⟩ | ⟨hs, hn, ⟨⟨h1, -⟩ | ⟨-, v, a⟩, b⟩ | ⟨-, ⟨v, a⟩, -⟩⟩⟩ := h
  · rcases h0 with e | e | ⟨_, e⟩ <;> rw [a] at e <;> cases e
  · exact ⟨ht, hs, hn, h1, b⟩
  · rcases h0 with e | e | ⟨_, e⟩ <;> rw [a] at e <;> cases e
  · rcases h0 with e | e | ⟨_, e⟩ <;> rw [a] at e <;> cases e

/-- `main` in its join, with the child. -/
theorem Thr.of_waits (h : Thr Y T) (h0 : Y 0 = .waits v) :
    T[0]? = some { spawner := 0, joined := true } ∧ T.size = 2 ∧ (∀ u, 2 ≤ u → Y u = .none) ∧
      T[1]? = some { spawner := 0, joined := false, joiner := some 0 } := by
  obtain ⟨ht, ⟨-, a, -⟩ | ⟨hs, hn, ⟨⟨-, a⟩ | ⟨h1, -⟩, -⟩ | ⟨-, ⟨_, a⟩, -⟩⟩⟩ := h
  · rw [a] at h0; cases h0
  · rcases a with e | e | ⟨_, e⟩ <;> rw [h0] at e <;> cases e
  · exact ⟨ht, hs, hn, h1⟩
  · rw [a] at h0; cases h0

/-- A spawned thread that starts is the child. -/
theorem Thr.kid_id (h : Thr Y T) {u : ThreadId} (hu : 0 < u) (hg : Y u = .go) : u = 1 := by
  refine Classical.byContradiction fun hne => ?_
  have h2 : 2 ≤ u := by unfold ThreadId at *; omega
  obtain ⟨-, ⟨-, -, hn⟩ | ⟨-, hn, -⟩⟩ := h
  · rw [hn u hu] at hg; cases hg
  · rw [hn u h2] at hg; cases hg

/-- `main` moves on in `right`. -/
theorem Thr.main (h : Thr Y T) (h0 : Run (Y 0)) {p : Ph} (hp : Run p) : Thr (upd Y 0 p) T := by
  obtain ⟨ht, hs, hn, h1, b⟩ := h.of_run h0
  exact ⟨ht, .inr ⟨hs, fun u hu => by rw [upd_ne _ _ (ne2 hu).1]; exact hn u hu,
    .inl ⟨.inl ⟨h1, by rw [upd_self]; exact hp⟩,
      by rwa [upd_ne _ _ (by decide : (1 : ThreadId) ≠ 0)]⟩⟩⟩

/-- The child moves on in `left`, or ends. -/
theorem Thr.kid (h : Thr Y T) (h1 : Run (Y 1)) {p : Ph} (hp : Run p ∨ ∃ v, p = .fin v) :
    Thr (upd Y 1 p) T := by
  obtain ⟨ht, ⟨-, -, hn⟩ | ⟨hs, hn, ⟨a, -⟩ | ⟨-, -, v, b⟩⟩⟩ := h
  · have := hn 1 (Nat.le_refl _)
    rcases h1 with e | e | ⟨_, e⟩ <;> rw [this] at e <;> cases e
  · exact ⟨ht, .inr ⟨hs, fun u hu => by rw [upd_ne _ _ (ne2 hu).2]; exact hn u hu,
      .inl ⟨by rwa [upd_ne _ _ (by decide : (0 : ThreadId) ≠ 1)], by rwa [upd_self]⟩⟩⟩
  · rcases h1 with e | e | ⟨_, e⟩ <;> rw [b] at e <;> cases e

theorem word_or (p : Ph) : p.word = 0 ∨ p.word = 1 := by cases p <;> simp [Ph.word]

theorem word_read {p : Ph} (h : p.read = some v) : p.word = 1 := by
  cases p <;> simp_all [Ph.word, Ph.read]

/-- `main`'s store of 1 to `y`. -/
theorem R_store0 (h0 : Y 0 = .go) (h : S.R Y V T) :
    S.R (upd Y 0 .stored) (ScWords.setV V true 1) T := by
  obtain ⟨ht, a, -, -, d, -⟩ := h
  refine ⟨ht.main (.inl h0) (.inr (.inl rfl)), a, ?_, nofun, d, nofun⟩
  simp [ScWords.setV, upd, Ph.word]; rfl

/-- The child's store of 1 to `x`. -/
theorem R_store1 (h1 : Y 1 = .go) (h : S.R Y V T) :
    S.R (upd Y 1 .stored) (ScWords.setV V false 1) T := by
  obtain ⟨ht, -, b, c, -, -⟩ := h
  refine ⟨ht.kid (.inl h1) (.inl (.inr (.inl rfl))), ?_, b, c, nofun, nofun⟩
  simp [ScWords.setV, upd, Ph.word]; rfl

/-- `main`'s load of `x`: 0 only if the child did not store, so did not load. -/
theorem R_load0 (h0 : Y 0 = .stored) (h : S.R Y V T) : S.R (upd Y 0 (.got (V false))) V T := by
  obtain ⟨ht, a, b, -, d, -⟩ := h
  rw [h0] at b
  refine ⟨ht.main (.inr (.inl h0)) (.inr (.inr ⟨_, rfl⟩)), a, b, ?_, d, ?_⟩
  · rintro v ⟨⟩; rw [a]; exact word_or _
  · rintro ⟨e, h1⟩
    have e : V false = (0 : BitVec 32) := Option.some.inj e
    have := word_read (p := Y 1) h1
    rw [← a, e] at this; cases this

/-- The child's load of `y`. -/
theorem R_load1 (h1 : Y 1 = .stored) (h : S.R Y V T) : S.R (upd Y 1 (.got (V true))) V T := by
  obtain ⟨ht, a, b, c, -, -⟩ := h
  rw [h1] at a
  refine ⟨ht.kid (.inr (.inl h1)) (.inl (.inr (.inr ⟨_, rfl⟩))), a, b, c, ?_, ?_⟩
  · rintro v ⟨⟩; rw [b]; exact word_or _
  · rintro ⟨h0, e⟩
    have e : V true = (0 : BitVec 32) := Option.some.inj e
    have := word_read (p := Y 0) h0
    rw [← b, e] at this; cases this

/-- The child's end. -/
theorem R_fin (h1 : Y 1 = .got v) (h : S.R Y V T) : S.R (upd Y 1 (.fin v)) V T := by
  obtain ⟨ht, a, b, c, d, e⟩ := h
  rw [h1] at a d e
  exact ⟨ht.kid (.inr (.inr ⟨_, h1⟩)) (.inr ⟨_, rfl⟩), a, b, c, d, e⟩

/-- **`main`'s spawn**: both threads start. -/
theorem R_spawn (h0 : Y 0 = .pre) (h : S.R Y V T) :
    T.size = 1 ∧ S.R (upd (upd Y T.size .go) 0 .go) V (T.push { spawner := 0, joined := false }) := by
  obtain ⟨⟨ht, ⟨hs, -, hn⟩ | ⟨-, -, ⟨⟨-, h⟩ | ⟨-, _, h⟩, -⟩ | ⟨-, ⟨_, h⟩, -⟩⟩⟩, a, b, -⟩ := h
  · rw [h0] at b
    rw [hn 1 (Nat.le_refl _)] at a
    refine ⟨hs, ⟨?_, .inr ⟨by simp [hs], fun u hu => ?_, .inl ⟨.inl ⟨?_, ?_⟩, ?_⟩⟩⟩, ?_⟩
    · rw [Array.getElem?_push, hs]; exact ht
    · rw [hs, upd_ne _ _ (ne2 hu).1, upd_ne _ _ (ne2 hu).2]
      exact hn u (Nat.le_of_succ_le hu)
    · rw [Array.getElem?_push, hs]; rfl
    · exact .inl (upd_self _ _ _)
    · rw [hs, upd_ne _ _ (by decide : (1 : ThreadId) ≠ 0), upd_self]; exact .inl (.inl rfl)
    · rw [hs, upd_self, upd_ne _ _ (by decide : (1 : ThreadId) ≠ 0), upd_self]
      exact ⟨a, b, nofun, nofun, nofun⟩
  · rcases h with e | e | ⟨_, e⟩ <;> rw [h0] at e <;> cases e
  · rw [h0] at h; cases h
  · rw [h0] at h; cases h

/-- **`main`'s join call**: it consumes the child's handle. -/
theorem R_call (h0 : Y 0 = .got v) (h : S.R Y V T) :
    S.R (upd Y 0 (.waits v)) V (T.set! 1 { spawner := 0, joined := false, joiner := some 0 }) := by
  obtain ⟨ht, a, b, c, d, e⟩ := h
  obtain ⟨ht, hs, hn, -, h1⟩ := ht.of_run (.inr (.inr ⟨_, h0⟩))
  rw [h0] at b c e
  refine ⟨⟨by simp [Array.set!_eq_setIfInBounds, ht], .inr ⟨by simp [hs], fun u hu => ?_,
    .inl ⟨.inr ⟨by simp [Array.set!_eq_setIfInBounds, hs], _, upd_self _ _ _⟩, ?_⟩⟩⟩, a, b, c, d, e⟩
  · rw [upd_ne _ _ (ne2 hu).1]; exact hn u hu
  · rwa [upd_ne _ _ (by decide : (1 : ThreadId) ≠ 0)]

/-- **`main`'s join** of the ended child. -/
theorem R_join {w : BitVec 32} (h0 : Y 0 = .waits v) (h1 : Y 1 = .fin w) (h : S.R Y V T) :
    S.R (upd Y 0 (.joined v)) V (T.set! 1 { spawner := 0, joined := true, joiner := some 0 }) := by
  obtain ⟨ht, a, b, c, d, e⟩ := h
  obtain ⟨ht, hs, hn, -⟩ := ht.of_waits h0
  rw [h0] at b c e
  refine ⟨⟨by simp [Array.set!_eq_setIfInBounds, ht], .inr ⟨by simp [hs], fun u hu => ?_,
    .inr ⟨by simp [Array.set!_eq_setIfInBounds, hs], ⟨_, upd_self _ _ _⟩, w, ?_⟩⟩⟩, a, b, c, d, e⟩
  · rw [upd_ne _ _ (ne2 hu).1]; exact hn u hu
  · rw [upd_ne _ _ (by decide : (1 : ThreadId) ≠ 0)]; exact h1

/-- After the join `main` joined every other thread. -/
theorem Thr.joined (h : Thr Y T) (h0 : Y 0 = .joined v) :
    ∀ u < T.size, u ≠ 0 → ∃ r, T[u]? = some r ∧ r.joined = true ∧ r.released = false ∧
      r.joiner = some 0 := by
  obtain ⟨-, ⟨hs, -, -⟩ | ⟨hs, -, ⟨⟨-, a⟩ | ⟨-, _, a⟩, -⟩ | ⟨h1, -, -⟩⟩⟩ := h
  · intro u hu h; unfold ThreadId at *; omega
  · rcases a with e | e | ⟨_, e⟩ <;> rw [h0] at e <;> cases e
  · rw [h0] at a; cases a
  · intro u hu h
    obtain rfl : u = 1 := by unfold ThreadId at *; omega
    exact ⟨_, h1, rfl, rfl, rfl⟩

theorem Thr.allConsumed {m : Mem} (h : Thr Y m.threads) (h0 : Y 0 = .joined v) :
    allConsumed m := by
  intro r hr
  obtain ⟨u, hu, rfl⟩ := Array.mem_iff_getElem.mp hr
  by_cases e : u = 0
  · subst e; have := h.1; rw [Array.getElem?_eq_getElem hu] at this; rw [Option.some.inj this] <;> rfl
  · obtain ⟨r, h1, h2, h3, -⟩ := h.joined h0 u hu e
    rw [Array.getElem?_eq_getElem hu] at h1; rw [Option.some.inj h1, h2, h3] <;> rfl

end

end StoreBufferClient
end Zig
