import ZigLean.Sep.Sync.ViewWords
import ZigLean.Sep.Sync.ForkJoin
import ZigLean.Sep.Iface.Dispatch

/-!
# The protocol of `publishRead`, for every allocator

`publishRead` (publish.zig): `main` spawns `producer`, which allocates a `u32`, writes 42 and stores
the pointer in the slot with `release`. `main` loads the slot with `acquire` and reads the `u32` if it
got the pointer; then it joins, loads the slot again and frees the allocation.

The proof uses the library's rules for words that pass resources (`ViewWords`) and the library's thread
table (`FJ.Rel`). It states only what is this program's: where a thread is (`Ph`), what the slot holds
(`Grant`: the allocation and its 42) and what the places say of the slot's writes (`Vals`). The
allocator is any with `CAllocSpec`: its state goes to the producer at the spawn and comes back at the
join, so nothing is assumed of its use from two threads.
-/

namespace Zig
namespace PublishClient

open Conc Conc.Proto Zig Zig.FAssn

/-- Where a thread is in the program. -/
inductive Ph where
  | none
  /-- `main` before its spawn. -/
  | pre
  /-- `main` before its first load. -/
  | run
  /-- `main` read the pointer `p` and did not take the allocation yet. -/
  | rd (p : Ptr)
  /-- `main` before its join; it took the allocation `t`, if it read one. -/
  | got (t : Option Ptr)
  /-- `main` waits at its join: it consumed the producer's handle. -/
  | wt (t : Option Ptr)
  /-- `main` after its join of a producer that stored `o`. -/
  | jn (t o : Option Ptr)
  /-- As `rd`, after the join. -/
  | rd2 (p : Ptr) (o : Option Ptr)
  /-- `main` read `a` after its join, and has the allocation. -/
  | done (a o : Option Ptr)
  /-- The producer before its store. -/
  | go
  /-- The producer after its store of `p`. -/
  | sent (p : Ptr)
  /-- The producer has ended; `o` is what it stored. -/
  | fin (o : Option Ptr)

namespace Ph

/-- What the producer stored. -/
def out : Ph → Option Ptr
  | sent p => some p
  | fin o => o
  | _ => Option.none

/-- The pointer that `main` read. -/
def read : Ph → Option Ptr
  | rd p | rd2 p _ => some p
  | got t | wt t | jn t _ | done t _ => t
  | _ => Option.none

/-- The allocation that `main` took. -/
def taken : Ph → Option Ptr
  | got t | wt t | jn t _ | done t _ => t
  | _ => Option.none

/-- What the producer stored, as `main` knows it from its join on. -/
def sum : Ph → Option (Option Ptr)
  | jn _ o | rd2 _ o | done _ o => some o
  | _ => Option.none

/-- `main` knows every write of the slot: before the spawn, after its join, and once it read the
pointer. -/
def knows (p : Ph) : Prop := p = .pre ∨ p.sum ≠ Option.none ∨ p.read ≠ Option.none

/-- The state of the thread table: `main` has the child 1's handle from its spawn to its join, where it
waits for it. -/
def fj : Ph → FJ
  | none => .none
  | run | rd _ | got _ => .run emp [(1, emp)]
  | wt _ => .run emp [] (some (1, emp))
  | fin _ => .fin emp
  | _ => .run emp []

/-- `main` consumed the producer's handle. -/
def joiner : Ph → Option ThreadId
  | wt _ | jn _ _ | rd2 _ _ | done _ _ => some 0
  | _ => Option.none

/-- The producer's record, at `main`'s place. -/
def kid (p : Ph) : ThreadRec := { spawner := 0, joined := p.sum.isSome, joiner := p.joiner }

end Ph

/-- The thread table fits the threads' states; no join right is given away. -/
abbrev Tab (Y : ThreadId → Ph) (T : Array ThreadRec) : Prop :=
  FJ.Rel (fun _ => (emp, {})) GMap.empty (fun u => (Y u).fj) T

/-- The slot's views. -/
abbrev Z := Views Unit fun _ => Option Ptr

/-- **The slot's writes**: `null`, and the producer's pointer with the view that its release store
released, which has both writes. Its allocation is pending until `main` took it. -/
def Hist (o t : Option Ptr) (z : Z) : Prop :=
  match o with
  | none => z.H () = [(none, fun _ => 0)] ∧ z.P = []
  | some c => ∃ v : Unit → Nat, v () = 2 ∧ z.H () = [(none, fun _ => 0), (some c, v)] ∧
      z.P = if t.isNone then [((), 1)] else []

/-- **The places and the slot's writes**, for `main` at `p` and the producer at `q`. -/
structure Vals (p q : Ph) (z : Z) : Prop where
  hist : Hist q.out p.taken z
  lo : 1 ≤ z.vw 0 ()
  hi : z.vw 0 () ≤ (z.H ()).length
  kid : q ≠ .none → z.vw 1 () = (z.H ()).length
  all : p.knows → z.vw 0 () = (z.H ()).length
  read : ∀ c, p.read = some c → q.out = some c
  last : ∀ a o, p = .done a o → a = o
  pre : p = .pre → q = .none
  sum : ∀ o, p.sum = some o → q = .fin o

/-- The threads: `main`, and the producer with its record from the spawn on. -/
def Two (Y : ThreadId → Ph) (T : Array ThreadRec) : Prop :=
  (T.size = 1 ∧ Y 0 = .pre) ∨ (T.size = 2 ∧ Y 0 ≠ .pre ∧ T[1]? = some (Y 0).kid)

section
variable (I : FAllocInv) (φ : Frac) (vtp : Ptr) (fns : VTableFns)

/-- **The published allocation**: a grant of 4 bytes that hold 42. -/
def Grant (p : Ptr) : FAssn :=
  FAssn.ex fun bs => ⟪bs.size = 4 ∧ Enc.decode bs = pure (42 : BitVec 32)⟫ ⋆ I.granted p 2 φ bs

/-- What a write of the slot passes on. -/
def Q (_ : Unit) : Option Ptr → FAssn
  | none => emp
  | some p => Grant I φ p

/-- **The shared word**: the slot, in block `b`. The extent pins the block. -/
def S (b : BlockId) : ViewWords Unit Ph where
  bits _ := 64
  bytes _ := 8
  W _ := { b := b, o := 0 }
  apart i j h := (h rfl).elim
  α _ := Option Ptr
  enc _ := inferInstance
  R Y z T := Tab Y T ∧ Two Y T ∧ Vals (Y 0) (Y 1) z
  live p := ∃ ks w, p.fj = .run emp ks w
  live_ok := fun {_ _ _ u} h ⟨_, _, hu⟩ => ⟨h.1.lt u (by simp only [hu]; nofun), fun h0 => by
    obtain ⟨r, hr, hc⟩ := h.1.live u _ _ _ _ _ hu h0
    rw [hr]
    cases hj : r.joined with
    | false => simp [hj]
    | true => simp [hj, hc hj]⟩
  Q := Q I φ
  Y := bext b 8 .stack

/-- The allocator, as its user holds it: its state, the fee of the allocation unless it is paid
(the producer stored a pointer), the vtable and the plain mode. -/
def Alloc : Option Ptr → FAssn
  | none => I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList) ⋆ plain
  | some _ => I.own ⋆ vtR vtp fns.toList ⋆ plain

abbrev Gh := Res × Ph

variable {Tgt : Type} (wOf : Tgt → Option (Ptr × Ptr × Ptr)) (ctx : Ptr) (b : BlockId)

/-- The protocol, in strict mode; `wOf` reads the producer's arguments from a spawn target: the
allocator's context and vtable, and the slot. -/
def proto : Proto Tgt Gh where
  inv := (S I φ b).Inv
  init tgt g := wOf tgt = some (ctx, vtp, ⟨some b, 0⟩) ∧ Alloc I φ vtp fns none g.1 ∧ g.2 = .go
  fin g := ∃ o, g.2 = .fin o ∧ Alloc I φ vtp fns o g.1
  strict := true
  joins g := ∃ t, g.2 = .wt t

instance : (proto I φ vtp fns wOf ctx b).ErrnoStable := (S I φ b).errnoStable rfl

end

/-! ## The relation's steps -/

section
variable {p q : Ph} {z : Z} {c : Ptr} {t a : Option Ptr} {v : Unit → Nat} {j : Nat} {b : BlockId}
  {Y : ThreadId → Ph} {T : Array ThreadRec} {I : FAllocInv} {φ : Frac}

/-- A read of the slot: `null`, or the producer's pointer with the view that has both writes. -/
theorem Hist.get {o : Option Ptr} (h : Hist o t z) (hj : (z.H ())[j]? = some (a, v)) :
    (j = 0 ∧ a = none ∧ v = fun _ => 0) ∨ (j = 1 ∧ ∃ c, o = some c ∧ a = some c ∧ v () = 2) := by
  cases o with
  | none =>
    obtain ⟨hH, -⟩ := h
    rw [hH] at hj
    match j with
    | 0 => cases hj; exact .inl ⟨rfl, rfl, rfl⟩
  | some c =>
    obtain ⟨w, hw, hH, -⟩ := h
    rw [hH] at hj
    match j with
    | 0 => cases hj; exact .inl ⟨rfl, rfl, rfl⟩
    | 1 => cases hj; exact .inr ⟨rfl, c, rfl, rfl, hw⟩

theorem Hist.len {o : Option Ptr} (h : Hist o t z) :
    (z.H ()).length = if o.isNone then 1 else 2 := by
  cases o with
  | none => rw [h.1]; rfl
  | some c => obtain ⟨_, -, h, -⟩ := h; rw [h]; rfl

/-- The slot's writes and the pending resource, once the producer stored `c`. -/
theorem Hist.pending (h : Hist (some c) none z) :
    ((), 1) ∈ z.P ∧ ∃ v, (z.H ())[1]? = some (some c, v) := by
  obtain ⟨v, -, h1, h2⟩ := h
  exact ⟨by rw [h2]; exact List.mem_cons_self .., v, by rw [h1]; rfl⟩

theorem Hist.took (h : Hist (some c) none z) : Hist (some c) (some c) (z.took ((), 1)) := by
  obtain ⟨v, h0, h1, h2⟩ := h
  exact ⟨v, h0, h1, by simp [Views.took, h2]⟩

/-- What `main` read and did not take yet is pending, and `main` knows its write. -/
theorem Vals.pending (h : Vals p q z) (hr : p.read = some c) (ht : p.taken = none) :
    ((), 1) ∈ z.P ∧ 1 < z.vw 0 () ∧ ∃ v, (z.H ())[1]? = some (some c, v) := by
  have hh := h.hist
  rw [h.read c hr, ht] at hh
  refine ⟨hh.pending.1, ?_, hh.pending.2⟩
  rw [h.all (.inr (.inr (by rw [hr]; nofun))), hh.len]
  exact Nat.lt_succ_self 1

/-- `main`'s state after its first load. -/
def rdOf : Option Ptr → Ph
  | none => .got none
  | some c => .rd c

/-- `main`'s state after its load of `a` behind the join, if it took `t` before. -/
def lastOf (o : Option Ptr) : Option Ptr → Option Ptr → Ph
  | none, some c => .rd2 c o
  | _, a => .done a o

/-- **`main`'s acquire load**: what it reads it knows, with the producer's write if it is the
pointer. -/
theorem Vals.load1 (h : Vals .run q z) (hj : (z.H ())[j]? = some (a, v)) :
    Vals (rdOf a) q (z.learn 0 v) := by
  have hl := h.hist.len
  have hk : q ≠ .none → (z.learn 0 v).vw 1 () = (z.H ()).length := fun hq => by
    simp only [Views.learn]; rw [upd_ne _ _ (by decide : (1 : ThreadId) ≠ 0)]; exact h.kid hq
  have hlo := h.lo
  have hhi := h.hi
  have hv : (z.learn 0 v).vw 0 () = if z.vw 0 () ≤ v () then v () else z.vw 0 () := by
    simp only [Views.learn, upd_self]; exact Nat.max_def
  rcases h.hist.get hj with ⟨-, rfl, rfl⟩ | ⟨-, c, ho, rfl, h2⟩
  · replace hv : (z.learn 0 fun _ => 0).vw 0 () = z.vw 0 () :=
      hv.trans (by show (if _ ≤ 0 then 0 else _) = _; split <;> omega)
    refine ⟨h.hist, by rw [hv]; exact hlo, by rw [hv]; exact hhi, hk, ?_, nofun, nofun, nofun, nofun⟩
    rintro (e | e | e)
    · cases e
    · exact absurd rfl e
    · exact absurd rfl e
  · rw [ho] at hl
    replace hl : (z.H ()).length = 2 := hl
    replace hv : (z.learn 0 v).vw 0 () = (z.H ()).length := hv.trans (by rw [h2, hl]; split <;> omega)
    refine ⟨h.hist, by rw [hv]; omega, by rw [hv]; exact Nat.le_refl _, hk, fun _ => hv, ?_, nofun, nofun, nofun⟩
    rintro _ ⟨⟩; exact ho

/-- **`main` takes the allocation** that it read. -/
theorem Vals.take1 (h : Vals (.rd c) q z) : Vals (.got (some c)) q (z.took ((), 1)) := by
  have ho := h.read c rfl
  exact ⟨by have := h.hist; rw [ho] at this ⊢; exact this.took, h.lo, h.hi, h.kid,
    fun _ => h.all (.inr (.inr nofun)), h.read, nofun, nofun, nofun⟩

/-- **The producer's release store.** -/
theorem Vals.store (h : Vals p .go z) :
    Vals p (.sent c) (z.store 1 () (some c) true) := by
  obtain ⟨hH, hP⟩ : z.H () = [(none, fun _ => 0)] ∧ z.P = [] := h.hist
  have hr : p.read = none := by
    cases e : p.read with
    | none => rfl
    | some c => cases h.read c e
  have ht : p.taken = none := by cases p <;> first | rfl | exact hr
  have hH' : (z.store 1 () (some c) true).H () = [(none, fun _ => 0), (some c, z.after 1 ())] := by
    simp only [Views.store, Views.pushH_self, hH]; rfl
  have hv0 : (z.store 1 () (some c) true).vw 0 () = z.vw 0 () := by
    simp only [Views.store]; rw [upd_ne _ _ (by decide : (0 : ThreadId) ≠ 1)]
  have hhi := h.hi
  rw [hH] at hhi
  refine ⟨?_, by rw [hv0]; exact h.lo, by rw [hv0, hH']; exact Nat.le_succ_of_le hhi,
    fun _ => ?_, ?_, fun c' hc => (by rw [hr] at hc; cases hc), ?_, fun e => ?_, fun _ e => ?_⟩
  · refine ⟨z.after 1 (), by simp [Views.after, hH], hH', ?_⟩
    rw [ht]; simp only [Views.store, hP, hH]; rfl
  · rw [hH']; simp only [Views.store, upd_self]; simp [Views.after, hH]
  · rintro (e | e | e)
    · cases h.pre e
    · cases e' : p.sum with
      | none => exact absurd e' e
      | some o => cases h.sum o e'
    · exact absurd hr e
  · rintro a o rfl; cases h.sum o rfl
  · cases h.pre e
  · cases h.sum _ e

/-- **The producer ends.** -/
theorem Vals.fin (h : Vals p q z) (hq : q = .go ∨ ∃ c, q = .sent c) : Vals p (.fin q.out) z := by
  have hne : q ≠ .none := by rcases hq with rfl | ⟨_, rfl⟩ <;> nofun
  exact ⟨h.hist, h.lo, h.hi, fun _ => h.kid hne, h.all, h.read, h.last,
    fun e => absurd (h.pre e) hne, fun o e => by rw [h.sum o e]; rfl⟩

/-- **The spawn**: the producer knows what `main` knows. -/
theorem Vals.spawn (h : Vals .pre .none z) : Vals .run .go (z.fork 0 1) := by
  have h0 : (z.fork 0 1).vw 0 () = z.vw 0 () := by
    simp only [Views.fork]; rw [upd_ne _ _ (by decide : (0 : ThreadId) ≠ 1)]
  refine ⟨h.hist, by rw [h0]; exact h.lo, by rw [h0]; exact h.hi, fun _ => ?_, ?_, nofun, nofun, nofun,
    nofun⟩
  · simp only [Views.fork, upd_self]; exact h.all (.inl rfl)
  · rintro (e | e | e)
    · cases e
    · exact absurd rfl e
    · exact absurd rfl e

/-- **The join call** reads and writes no word. -/
theorem Vals.call (h : Vals (.got t) q z) : Vals (.wt t) q z :=
  ⟨h.hist, h.lo, h.hi, h.kid, fun k => h.all (.inr (k.resolve_left nofun)), h.read, nofun, nofun, nofun⟩

/-- **The join**: `main` knows what the producer knew, so every write. -/
theorem Vals.join {o : Option Ptr} (h : Vals (.wt t) (.fin o) z) :
    Vals (.jn t o) (.fin o) (z.learn 0 (z.vw 1)) := by
  have hv : (z.learn 0 (z.vw 1)).vw 0 () = (z.H ()).length := by
    simp only [Views.learn, upd_self]
    rw [h.kid nofun]; exact Nat.max_eq_right h.hi
  have hlo := h.lo
  have hhi := h.hi
  refine ⟨h.hist, by rw [hv]; omega, by rw [hv]; exact Nat.le_refl _, fun _ => ?_, fun _ => hv, h.read,
    nofun, nofun, fun _ e => by cases e; rfl⟩
  simp only [Views.learn]; rw [upd_ne _ _ (by decide : (1 : ThreadId) ≠ 0)]; exact h.kid nofun

/-- **`main`'s load behind the join** reads the newest write. -/
theorem Vals.load2 {o : Option Ptr} (h : Vals (.jn t o) q z)
    (hj : (z.H ())[j]? = some (a, v)) (hvw : z.vw 0 () ≤ j + 1) :
    Vals (lastOf o t a) q z := by
  have hall : z.vw 0 () = (z.H ()).length := h.all (.inr (.inl nofun))
  have hjn := h.sum o rfl
  subst hjn
  have hl := h.hist.len
  have hh := h.hist
  have ha : a = o := by
    rcases h.hist.get hj with ⟨rfl, rfl, -⟩ | ⟨-, c, ho, rfl, -⟩
    · cases o with
      | none => rfl
      | some c =>
        replace hl : (z.H ()).length = 2 := hl
        omega
    · exact ho.symm
  subst ha
  cases t with
  | none =>
    cases a with
    | none => exact ⟨hh, h.lo, h.hi, h.kid, fun _ => hall, nofun, fun _ _ h => by cases h; rfl, nofun,
        fun _ h => by cases h; rfl⟩
    | some c => exact ⟨hh, h.lo, h.hi, h.kid, fun _ => hall, fun _ h => h, nofun, nofun,
        fun _ h => by cases h; rfl⟩
  | some c =>
    obtain rfl : a = some c := h.read c rfl
    exact ⟨hh, h.lo, h.hi, h.kid, fun _ => hall, fun _ h => h, fun _ _ h => by cases h; rfl, nofun,
      fun _ h => by cases h; rfl⟩

/-- As `take1`, behind the join. -/
theorem Vals.take2 {o : Option Ptr} (h : Vals (.rd2 c o) q z) :
    Vals (.done (some c) o) q (z.took ((), 1)) := by
  have ho := h.read c rfl
  have hq := h.sum o rfl
  exact ⟨by have := h.hist; rw [ho] at this ⊢; exact this.took, h.lo, h.hi, h.kid,
    fun _ => h.all (.inr (.inl nofun)), h.read,
    fun _ _ h => by cases h; rw [hq] at ho; exact ho.symm, nofun, fun _ h => by cases h; exact hq⟩

/-- Nothing is pending at the end. -/
theorem Vals.none_pending {o : Option Ptr} (h : Vals (.done a o) q z) : z.P = [] := by
  have hh := h.hist
  rw [h.sum o rfl, ← h.last a o rfl] at hh
  cases a with
  | none => exact hh.2
  | some c => obtain ⟨_, -, -, h⟩ := hh; exact h

/-! ### The thread table -/

theorem fj_upd (u : ThreadId) (x : Ph) :
    (fun v => (upd Y u x v).fj) = upd (fun v => (Y v).fj) u x.fj := by
  funext v; by_cases e : v = u <;> simp [upd, e]

/-- A move that the thread table does not see. -/
theorem rel_same {u : ThreadId} {x : Ph} (h : Tab Y T) (e : x.fj = (Y u).fj) :
    Tab (upd Y u x) T := by
  unfold Tab
  rw [fj_upd, e]
  have : upd (fun v => (Y v).fj) u (Y u).fj = fun v => (Y v).fj := by
    funext v; by_cases e : v = u <;> simp [upd, e]
  rw [this]; exact h

theorem two_upd0 {x : Ph} (h : Two Y T) (h0 : Y 0 ≠ .pre) (hx : x ≠ .pre) (hk : x.kid = (Y 0).kid) :
    Two (upd Y 0 x) T := by
  rcases h with ⟨-, e⟩ | ⟨hs, -, hr⟩
  · exact absurd e h0
  · exact .inr ⟨hs, by rwa [upd_self], by rw [upd_self, hk]; exact hr⟩

theorem two_upd1 {x : Ph} (h : Two Y T) : Two (upd Y 1 x) T := by
  unfold Two at *; rwa [upd_ne _ _ (by decide : (0 : ThreadId) ≠ 1)]

/-- `main` moves on, and the thread table does not see it. -/
theorem R_main {x : Ph} {z' : Z} (h : (S I φ b).R Y z T) (h0 : Y 0 ≠ .pre) (hx : x ≠ .pre)
    (hf : x.fj = (Y 0).fj ∧ x.kid = (Y 0).kid) (hv : Vals (Y 0) (Y 1) z → Vals x (Y 1) z') :
    (S I φ b).R (upd Y 0 x) z' T :=
  ⟨rel_same h.1 hf.1, two_upd0 h.2.1 h0 hx hf.2, by
    rw [upd_self, upd_ne _ _ (by decide : (1 : ThreadId) ≠ 0)]; exact hv h.2.2⟩

/-- The producer moves on. -/
theorem R_kid {x : Ph} {z' : Z} (h : (S I φ b).R Y z T) (hf : x.fj = (Y 1).fj)
    (hv : Vals (Y 0) (Y 1) z → Vals (Y 0) x z') : (S I φ b).R (upd Y 1 x) z' T :=
  ⟨rel_same h.1 hf, two_upd1 h.2.1, by
    rw [upd_self, upd_ne _ _ (by decide : (0 : ThreadId) ≠ 1)]; exact hv h.2.2⟩

/-- The producer's end. -/
theorem R_fin (h : (S I φ b).R Y z T) (hq : Y 1 = .go ∨ ∃ c, Y 1 = .sent c) :
    (S I φ b).R (upd Y 1 (.fin (Y 1).out)) z T := by
  refine ⟨?_, two_upd1 h.2.1, by
    rw [upd_self, upd_ne _ _ (by decide : (0 : ThreadId) ≠ 1)]; exact h.2.2.fin hq⟩
  unfold Tab
  rw [fj_upd]
  exact h.1.fin (gv := []) (hg := nofun) (hR := .inr rfl) (hy := by rcases hq with e | ⟨_, e⟩ <;> simp only [e] <;> rfl)

/-- The spawn. -/
theorem R_spawn (h : (S I φ b).R Y z T) (h0 : Y 0 = .pre) :
    T.size = 1 ∧ (S I φ b).R (upd (upd Y T.size .go) 0 .run) (z.fork 0 T.size)
      (T.push { spawner := 0, joined := false }) := by
  obtain ⟨hr, ⟨hs, -⟩ | ⟨-, e, -⟩, hv⟩ := h
  · refine ⟨hs, ?_, .inr ⟨by simp [hs], by rw [upd_self]; nofun, ?_⟩, ?_⟩
    · have := hr.spawn (t := 0) (K := emp) (ks := []) (R := emp) (a := {}) (gv := [])
        (by simp only [h0]; rfl)
      unfold Tab; rw [fj_upd, fj_upd]; rw [hs] at this ⊢; exact this
    · rw [upd_self, Array.getElem?_push, hs]; rfl
    · have h1 := hv.pre h0; rw [h0, h1] at hv
      rw [hs, upd_self, upd_ne _ _ (by decide : (1 : ThreadId) ≠ 0), upd_self]; exact hv.spawn
  · exact absurd h0 e

/-- The producer's record, once `main` spawned it. -/
theorem R_rec (h : (S I φ b).R Y z T) (h0 : Y 0 ≠ .pre) : T.size = 2 ∧ T[1]? = some (Y 0).kid := by
  rcases h.2.1 with ⟨-, e⟩ | ⟨hs, -, hr⟩
  · exact absurd e h0
  · exact ⟨hs, hr⟩

/-- **The join call**: `main` consumes the producer's handle. -/
theorem R_call (h : (S I φ b).R Y z T) (h0 : Y 0 = .got t) :
    (S I φ b).R (upd Y 0 (.wt t)) z (T.set! 1 { spawner := 0, joined := false, joiner := some 0 }) := by
  obtain ⟨hs, -⟩ := R_rec h (by rw [h0]; nofun)
  obtain ⟨hr, -, hv⟩ := h
  refine ⟨?_, .inr ⟨by simp [hs], by rw [upd_self]; nofun, ?_⟩, ?_⟩
  · unfold Tab; rw [fj_upd]
    exact hr.claim (t := 0) (u := 1) (K := emp) (ks := [(1, emp)]) (R := emp)
      (by simp only [h0]; rfl) (.refl _)
  · rw [upd_self, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self_of_lt (by omega)]; rfl
  · rw [h0] at hv
    rw [upd_self, upd_ne _ _ (by decide : (1 : ThreadId) ≠ 0)]; exact hv.call

/-- The join of the ended producer. -/
theorem R_join {o : Option Ptr} (h : (S I φ b).R Y z T) (h0 : Y 0 = .wt t) (h1 : Y 1 = .fin o) :
    (S I φ b).R (upd Y 0 (.jn t o)) (z.learn 0 (z.vw 1))
      (T.set! 1 { spawner := 0, joined := true, joiner := some 0 }) := by
  obtain ⟨hs, hk⟩ := R_rec h (by rw [h0]; nofun)
  rw [h0] at hk
  obtain ⟨hr, -, hv⟩ := h
  refine ⟨?_, .inr ⟨by simp [hs], by rw [upd_self]; nofun, ?_⟩, ?_⟩
  · unfold Tab; rw [fj_upd]
    exact hr.join (t := 0) (u := 1) (K := emp) (R := emp) (by simp only [h0]; rfl)
      ⟨emp, _, by simp only [h1]; rfl⟩ (fun _ => .inl rfl) hk
  · rw [upd_self, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self_of_lt (by omega)]; rfl
  · rw [h0, h1] at hv
    rw [upd_self, upd_ne _ _ (by decide : (1 : ThreadId) ≠ 0), h1]; exact hv.join

/-- A spawned thread that starts is the producer. -/
theorem R_kid_id (h : (S I φ b).R Y z T) {u : ThreadId} (hu : 0 < u) (hg : Y u = .go) : u = 1 := by
  have := h.1.lt u (by simp only [hg]; nofun)
  unfold ThreadId at *
  rcases h.2.1 with ⟨hs, -⟩ | ⟨hs, -⟩ <;> omega

/-- `main` before its join: nobody consumed the producer's handle. -/
theorem R_child (h : (S I φ b).R Y z T) (h0 : Y 0 = .got t) :
    T[1]? = some { spawner := 0, joined := false } :=
  (R_rec h (by rw [h0]; nofun)).2.trans (by rw [h0]; rfl)

/-- `main` at its join: it consumed the producer's handle. -/
theorem R_wait (h : (S I φ b).R Y z T) (h0 : Y 0 = .wt t) :
    T[1]? = some { spawner := 0, joined := false, joiner := some 0 } :=
  (R_rec h (by rw [h0]; nofun)).2.trans (by rw [h0]; rfl)

/-- At the end `main` joined every thread, and nothing is pending. -/
theorem R_end {o : Option Ptr} (h : (S I φ b).R Y z T) (h0 : Y 0 = .done a o) : z.P = [] ∧ ∀ u < T.size, u ≠ 0 →
    ∃ r, T[u]? = some r ∧ r.joined = true ∧ r.released = false ∧ r.joiner = some 0 := by
  obtain ⟨hs, hk⟩ := R_rec h (by rw [h0]; nofun)
  have hv := h.2.2
  rw [h0] at hv hk
  refine ⟨hv.none_pending, fun u hu hu0 => ?_⟩
  obtain rfl : u = 1 := by unfold ThreadId at *; omega
  exact ⟨_, hk, rfl, rfl, rfl⟩

theorem R_allConsumed {o : Option Ptr} {m : Mem} (h : (S I φ b).R Y z m.threads)
    (h0 : Y 0 = .done a o) : allConsumed m :=
  allConsumed_of_recs fun u hu => by
    by_cases hu0 : u = 0
    · subst hu0; exact ⟨_, h.1.root, rfl⟩
    · obtain ⟨r, hr, hj, hl, -⟩ := (R_end h h0).2 u hu hu0
      exact ⟨r, hr, by rw [hj, hl]; rfl⟩

end

end PublishClient
end Zig
