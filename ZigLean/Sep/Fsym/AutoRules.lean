import ZigLean.Sep.Fsym.AutoAttr
import ZigLean.Sep.Fsym.AutoArith
import ZigLean.Sep.Mem.Ops
import ZigLean.Sep.Alloc.AllocSpec
import ZigLean.Sep.Alloc.Reclaim
import ZigLean.Sep.Base.Ops
import ZigLean.Sep.Base.Norm
import ZigLean.Mem.TupleLaws
import ZigLean.Range
import ZigLean.Bit
import ZigLean.Sep.Fsym.AutoReport

/-!
# The rule library of the full-state symbolic executor (`fsym`, `docs/proof-automation.md`)

General lemmas that `fsym` (`ZigLean/Sep/Fsym/Auto.lean`) applies; nothing here is about one std
module.

* **Structural steps** over any `FLogic` (`FLogic.total`: `FTotalTriple`, `FLogic.partial`:
  `FTriple`): a step by a total rule on a framed part (`step`) or on the whole precondition
  (`stepAll`), a return through a frame-preserving update (`ret`), existentials and facts of the
  precondition (`ex_sep`, `lift_sep`).
* **Step rules** (`@[fsym]`): pointer operations from the providers of `Ops.lean`, loads and
  stores of `pts`, the overflow-checked arithmetic of generated code.
* **Fields** of typed values (`EncField`, with `EncField.comp` for a field of a field): what the
  field rules of `Typed.lean` read and write; `fsym` derives them for generated structs.
* **Providers** (`AddrOf`, `Reaches`, `Live`, `Active`): from one of the precondition's atoms
  (`known`, an untagged `bshare`, an owned `pts` or region, an allocator's own state), or from the
  whole precondition (a share whose tag is active, a ledger at its epoch), lifted by `K.of_within`.
  Pointer `==` across two live blocks (`ptrEqAddr_live`).
* **`Junk`** (the library's, `Alloc/AllocSpec.lean`): bytes an allocator gave up (padding, leaked
  frees); an `up` part is absorbed.
* **`fsym_norm`** and **`fsym_arith`**: the simp sets for programs and side goals.
-/

namespace Zig.Auto

open FAssn

/-! ## Structural steps over any `FLogic` -/

section Steps

variable (L : FLogic) {α β γ : Type} {P P' P₀ R : FAssn} {Q : β → FAssn} {c : MemM β}

theorem pre (h : ∀ r, P r → P' r) (t : L.T P' c Q) : L.T P c Q := L.pre t h

theorem pre_eq (h : P = P') (t : L.T P' c Q) : L.T P c Q := h ▸ t

theorem bind_pure (t : L.T P (c >>= pure) Q) : L.T P c Q := by
  simpa only [_root_.bind_pure] using t

/-- A command proved by a total rule on the part `P₀`, framed by `R`. -/
theorem step {c : MemM α} {f : α → MemM β} {Q₀ : α → FAssn} (r : FTotalTriple P₀ c Q₀)
    (k : ∀ v, L.T (Q₀ v ⋆ R) (f v) Q) : L.T (P₀ ⋆ R) (c >>= f) Q :=
  L.bind (L.frame (L.ofTotal r)) k

/-- A command proved by a total rule on the whole precondition. -/
theorem stepAll {c : MemM α} {f : α → MemM β} {Q₀ : α → FAssn} (r : FTotalTriple P c Q₀)
    (k : ∀ v, L.T (Q₀ v) (f v) Q) : L.T P (c >>= f) Q :=
  L.bind (L.ofTotal r) k

/-- **A return**, after a frame-preserving update into the postcondition. -/
theorem ret {v : β} (h : EUpd P (Q v)) : L.T P (pure v) Q :=
  L.ofTotal (FTotalTriple.eupd h (FTotalTriple.ret v))

theorem ex_sep {F : γ → FAssn} (t : ∀ x, L.T (F x ⋆ R) c Q) : L.T (FAssn.ex F ⋆ R) c Q :=
  L.pre (L.ex (P := fun x => F x ⋆ R) t) fun _ h => sep_ex.mp h

theorem lift_sep {φ : Prop} (t : φ → L.T R c Q) : L.T (⟪φ⟫ ⋆ R) c Q := L.lift t

theorem of_false (h : False) : L.T P c Q := h.elim

/-- The join of two branches' posts (a walk whose post it infers, `joinPosts`): the left one. -/
theorem join_l {Q₁ Q₂ : β → FAssn} (t : L.T P c Q₁) :
    L.T P c (fun v => FAssn.ex fun b : Bool => if b = true then Q₁ v else Q₂ v) :=
  L.post t fun _ _ h => ⟨true, h⟩

/-- The join of two branches' posts: the right one. -/
theorem join_r {Q₁ Q₂ : β → FAssn} (t : L.T P c Q₂) :
    L.T P c (fun v => FAssn.ex fun b : Bool => if b = true then Q₁ v else Q₂ v) :=
  L.post t fun _ _ h => ⟨false, h⟩

/-- An update into the left post of a join (the joined returns into one unknown post,
`finishExits`). -/
theorem upd_join_l {A B : FAssn} (h : EUpd P A) :
    EUpd P (FAssn.ex fun b : Bool => if b = true then A else B) :=
  EUpd.trans h (EUpd.of_imp fun _ h => ⟨true, h⟩)

/-- An update into the right post of a join. -/
theorem upd_join_r {A B : FAssn} (h : EUpd P B) :
    EUpd P (FAssn.ex fun b : Bool => if b = true then A else B) :=
  EUpd.trans h (EUpd.of_imp fun _ h => ⟨false, h⟩)

end Steps

/-! ## Joins of paths (`Auto.joinWalk`)

What the walk of the paths of `x` in `x >>= f` carries, so that `f` is walked once from one state.
None of these is a premise: each is the identity on what it holds, kept opaque to the search. The mark of
the paths' ends is `atJoin` (`AutoReport.lean`, whose reports drop it). -/

/-- What the rest of the program proves for every path of a join (a hypothesis of each path; it is
stated once the paths have ended). -/
structure JoinRest (φ : Prop) : Prop where
  out : φ

/-- What the paths of a join know: `φ` is a disjunction with one case per path (its locals, its facts
and the values of the joined state's variables). Opaque to the arithmetic: a goal that needs it is
proved case by case. -/
structure Paths (φ : Prop) : Prop where
  out : φ

/-! ## Facts of atoms -/

/-- The assertion `X` implies the fact `φ` (a facts lemma, `@[fsym_facts]`). -/
def AtomFacts (X : FAssn) (φ : Prop) : Prop := ∀ r, X r → φ

theorem AtomFacts.sepL {X R : FAssn} {φ : Prop} (h : AtomFacts X φ) {r : Res} (hr : (X ⋆ R) r) : φ := by
  obtain ⟨r₁, -, -, -, h1, -⟩ := hr; exact h r₁ h1

/-- A fact of a part `X` of the precondition, in the context. -/
theorem pre_fact (L : FLogic) {β : Type} {R : FAssn} {Q : β → FAssn} {c : MemM β} {X : FAssn} {φ : Prop}
    (hX : AtomFacts X φ) (t : φ → L.T (X ⋆ R) c Q) : L.T (X ⋆ R) c Q :=
  L.pre (L.lift t) fun _ h => sep_lift.mpr ⟨hX.sepL h, h⟩

/-- The assertion `X`, held in a memory, implies the fact `φ` (a facts lemma, `@[fsym_facts]`):
facts that need the memory or the whole ghost state, such as a token's grant in its authority's
map (`gauthP γ e M t ⋆ gfrag γ e i g`, `gfrag_mem`) or two owned regions apart. `X` is one atom
or a pair `X₁ ⋆ X₂` of atoms. Library lemmas: `facts_gfrag` (AutoConc), `MemFacts.regions_apart`
(Alloc/Region). -/
def _root_.Zig.MemFacts (X : FAssn) (φ : Prop) : Prop :=
  ∀ m r rF, Holds m r rF → X r → m.FSeq → φ

theorem _root_.Zig.MemFacts.sepL {X R : FAssn} {φ : Prop} (h : MemFacts X φ) :
    MemFacts (X ⋆ R) φ := fun m _ _ hh hp hs => by
  obtain ⟨r₁, r₂, hd, rfl, h1, -⟩ := hp
  exact h m r₁ _ (Holds.split hd hh) h1 hs

/-- A fact of a part, of the whole state (`stateFacts`). -/
theorem AtomFacts.mem {X R : FAssn} {φ : Prop} (h : AtomFacts X φ) : MemFacts (X ⋆ R) φ :=
  fun _ _ _ _ hp _ => h.sepL hp

theorem MemFacts.of_eq {P P' : FAssn} {φ : Prop} (e : P = P') (h : MemFacts P' φ) : MemFacts P φ :=
  e ▸ h

theorem MemFacts.and {P : FAssn} {φ ψ : Prop} (h₁ : MemFacts P φ) (h₂ : MemFacts P ψ) :
    MemFacts P (φ ∧ ψ) :=
  fun m r rF hh hp hs => ⟨h₁ m r rF hh hp hs, h₂ m r rF hh hp hs⟩

/-- A **fact on demand**: a facts lemma (`@[fsym_facts]`) whose fact is `OnDemand φ` is not added
with the others. `fsym` adds `φ` only when a step is stuck with all of those and the arithmetic
solver failed on a bound `e ≤ c` or `e < c` by a closed number `c` whose normal form shares an
atom with `φ`'s (`addFacts`): a bound that most walks never use and whose disjunction would cost
each of their `omega` searches, such as an owned region's end (`MemFacts.region_end`).
Definitionally `φ`. -/
def OnDemand (φ : Prop) : Prop := φ

/-- The facts of the precondition, as an update that keeps it. -/
theorem _root_.Zig.MemFacts.eupd {P : FAssn} {φ : Prop} (h : MemFacts P φ) : EUpd P (⟪φ⟫ ⋆ P) :=
  fun m r rF hh hp hs => ⟨r, hh, sep_lift.mpr ⟨h m r rF hh hp hs, hp⟩⟩

/-- An update of the precondition, in any logic (a return of `()` bound to the program). -/
theorem pre_eupd (L : FLogic) {β : Type} {P P' : FAssn} {Q : β → FAssn} {c : MemM β}
    (h : EUpd P P') (t : L.T P' c Q) : L.T P c Q :=
  L.congr (fun _ _ => rfl) (L.bind (ret L (Q := fun _ => P') (v := ()) h) fun _ => t)

/-- A memory fact of the precondition, in the context (any logic). -/
theorem _root_.Zig.MemFacts.pre (L : FLogic) {β : Type} {P : FAssn} {c : MemM β} {Q : β → FAssn}
    {φ : Prop} (hX : MemFacts P φ) (t : φ → L.T P c Q) : L.T P c Q :=
  pre_eupd L hX.eupd (L.lift t)

/-- A fact of an assertion from the triple of a program that does nothing (`caseFact?`: the cases of
the assertion are walked as a precondition). -/
theorem MemFacts.of_triple {P : FAssn} {φ : Prop}
    (h : FTriple P (pure () : MemM Unit) fun _ _ => φ) : MemFacts P φ := fun m r rF hh hp hs =>
  let ⟨_, _, hφ, _⟩ := h m r rF hh hp hs
  hφ

/-- … where a case proves the fact. -/
theorem fact_ret (L : FLogic) {P : FAssn} {φ : Prop} (h : φ) :
    L.T P (pure () : MemM Unit) fun _ _ => φ :=
  L.ret' () fun _ _ => h

/-- A fact of a part `X` of the precondition that needs the memory, in the context. -/
theorem pre_mfact (L : FLogic) {β : Type} {R : FAssn} {Q : β → FAssn} {c : MemM β} {X : FAssn} {φ : Prop}
    (hX : MemFacts X φ) (t : φ → L.T (X ⋆ R) c Q) : L.T (X ⋆ R) c Q :=
  MemFacts.pre L hX.sepL t

section Facts

variable {p : Ptr} {A S a : Nat} {K : BlockKind} {bs : Array Byte}

/-- An owned region: the block of its pointer, a nonnegative offset, its alignment. -/
@[fsym_facts] theorem facts_region :
    AtomFacts (up (regionIn p A S K a bs)) ((∃ b, p.block = some b) ∧ 0 ≤ p.off ∧ (A + p.off.toNat) % a = 0) := by
  rintro r ⟨⟨ha, -, b, hb, h0, -⟩, -⟩; exact ⟨⟨b, hb⟩, h0, ha⟩

/-- Owned bytes: the block of their pointer, a nonnegative offset. -/
@[fsym_facts] theorem facts_bytes :
    AtomFacts (up (bytesAt p A S K bs)) ((∃ b, p.block = some b) ∧ 0 ≤ p.off) := by
  rintro r ⟨⟨b, hb, h0, -⟩, -⟩; exact ⟨⟨b, hb⟩, h0⟩

/-- A typed value: the block of its pointer, a nonnegative offset. -/
@[fsym_facts] theorem facts_pts {T : Type} [Enc T] {v : T} :
    AtomFacts (up (pts p a v)) ((∃ b, p.block = some b) ∧ 0 ≤ p.off) := by
  rintro r ⟨⟨-, -, -, -, -, -, -, ⟨b, hb, h0, -⟩, -⟩, -⟩; exact ⟨⟨b, hb⟩, h0⟩

/-- An atomic word: the block of its pointer, a nonnegative offset. -/
@[fsym_facts] theorem facts_apts {v : BitVec 64} :
    AtomFacts (apts p v) ((∃ b, p.block = some b) ∧ 0 ≤ p.off) := by
  rintro r ⟨-, -, -, -, -, -, -, -, -, -, b, hb, h0, -⟩; exact ⟨⟨b, hb⟩, h0⟩

/-- Two separately owned nonempty regions of one block do not overlap (by offsets;
`MemFacts.regions_apart` compares addresses, also across blocks). The premises come from the
context (blocks) and the arithmetic solver (sizes). -/
@[fsym_facts] theorem facts_regions_block {q : Ptr} {b : BlockId} {A' S' a' : Nat} {K' : BlockKind}
    {cs : Array Byte} (hp : p.block = some b) (hq : q.block = some b) (hn : 0 < bs.size)
    (hn' : 0 < cs.size) :
    AtomFacts (up (regionIn p A S K a bs) ⋆ up (regionIn q A' S' K' a' cs))
      (p.off.toNat + bs.size ≤ q.off.toNat ∨ q.off.toNat + cs.size ≤ p.off.toNat) := by
  rintro r ⟨r₁, r₂, hd, rfl, h1, h2⟩
  refine Classical.byContradiction fun hc => ?_
  -- the later start lies in both
  obtain ⟨x, hx1, hx2⟩ : ∃ x, (p.off.toNat ≤ x ∧ x < p.off.toNat + bs.size) ∧
      (q.off.toNat ≤ x ∧ x < q.off.toNat + cs.size) := by
    rcases Nat.le_total p.off.toNat q.off.toNat with h | h
    · exact ⟨q.off.toNat, by omega, by omega⟩
    · exact ⟨p.off.toNat, by omega, by omega⟩
  obtain ⟨f1, e1, -⟩ := Owns.region (a := a) (S := S) hp (i := x - p.off.toNat) (by omega) r₁ h1
  obtain ⟨f2, e2, -⟩ := Owns.region (a := a') (S := S') hq (i := x - q.off.toNat) (by omega) r₂ h2
  rw [show p.off.toNat + (x - p.off.toNat) = x by omega] at e1
  rw [show q.off.toNat + (x - q.off.toNat) = x by omega] at e2
  rcases hd (b, x) with e | e <;> simp_all

/-- Two owned nonempty regions of one block carry the block's labels: the same address and the
same kind up to `BlockKind.norm` (`Owns.block`). -/
@[fsym_facts] theorem facts_regions_labels {q : Ptr} {b : BlockId} {A' S' a' : Nat} {K' : BlockKind}
    {cs : Array Byte} (hp : p.block = some b) (hq : q.block = some b) (hn : 0 < bs.size)
    (hn' : 0 < cs.size) :
    MemFacts (up (regionIn p A S K a bs) ⋆ up (regionIn q A' S' K' a' cs)) (A = A' ∧ K.norm = K'.norm) := by
  intro m r rF hh hr _
  obtain ⟨b1, e1, -, -, -, a1, k1⟩ :=
    (Owns.within (Owns.region (a := a) (S := S) hp hn) (Within.sepL (Within.refl _))).block hh hr
  obtain ⟨b2, e2, -, -, -, a2, k2⟩ :=
    (Owns.within (Owns.region (a := a') (S := S') hq hn') (Within.sepR (Within.refl _))).block hh hr
  rw [e1] at e2; cases e2
  exact ⟨a1.symm.trans a2, k1.symm.trans k2⟩

end Facts

/-! ## Providers from atoms -/

section Providers

variable {b : BlockId} {A k : Nat}

/-- A nonempty owned byte range at `p` (in block `b`): the block's address. -/
theorem AddrOf.bytes {Y : Assn} {p : Ptr} (hpb : p.block = some b)
    (hy : ∀ h, Y h → ∃ S K bs, 0 < bs.size ∧ bytesAt p A S K bs h) : AddrOf b A (up Y) :=
  AddrOf.owned fun r hr => by
    obtain ⟨S, K, bs, hpos, hb⟩ := hy _ hr.1
    obtain ⟨b', hb', h0, hl⟩ := id hb
    rw [hpb] at hb'; cases hb'
    have hc : r.heap.erase (b, p.off.toNat + (bs.size - 1)) = some ⟨bs[bs.size - 1]!, A, S, K⟩ := by
      rw [hl]; simp only [true_and]; rw [if_pos ⟨by omega, by omega⟩]; congr 3; omega
    obtain ⟨fc, hfc, he⟩ := erase_cell hc
    exact ⟨_, fc, hfc, by rw [he]⟩

/-- A nonempty region: its block's address. -/
theorem AddrOf.region {p : Ptr} {A S : Nat} {K : BlockKind} {a : Nat} {bs : Array Byte}
    (hpb : p.block = some b) (hpos : 0 < bs.size) : AddrOf b A (up (regionIn p A S K a bs)) :=
  AddrOf.bytes hpb fun _ hr => ⟨S, K, bs, hpos, hr.2.2⟩

/-- Nonempty owned bytes of any kind (a stack local, a `[]const u8` argument that may be a
constant global): their block's address. -/
theorem AddrOf.bytesAt {p : Ptr} {A S : Nat} {K : BlockKind} {bs : Array Byte}
    (hpb : p.block = some b) (hpos : 0 < bs.size) : AddrOf b A (up (bytesAt p A S K bs)) :=
  AddrOf.bytes hpb fun _ hr => ⟨S, K, bs, hpos, hr⟩

end Providers

attribute [fsym_provider] AddrOf.known AddrOf.region AddrOf.bytesAt Reaches.share Reaches.bauth

/-! ## Providers over the whole precondition

A provider kind `K … P` (`AddrOf`, `Reaches`, `Live`, `Active`) has a lemma `K.of_within`: what
an atom `X` of the precondition provides, the precondition provides (`Within X P`). `fsym` proves
a provider goal by an atom lemma (`@[fsym_provider]` with the conclusion `K … X` of an atom `X`)
on one of the precondition's parts, or by a lemma about the whole precondition (the conclusion
`K … P` of a variable `P`), whose hypotheses (`Within X P`, providers, blocks, arithmetic) are
solved in turn. -/

/-- Every resource of `P` has the tag `t` active (`Act`): the root, or a ledger at its epoch whose
authority is a part of `P` under an active parent. A share tagged `t` gives its block while `t`
is active (`Holds.bshare`). -/
def _root_.Zig.Active (t : STag) (P : FAssn) : Prop := ∀ r, P r → Act r.gh.ls t

/-- Every memory that holds `P` has block `b` live with at least `k` bytes, live from offset `l`
on (at or above its first live offset, `BlockKind.mappedLo`): owned bytes from `l` to below `k`.
Two live blocks, one of them no read-only global (`OneMutable`), share no live byte (pointer `==` across blocks, `ptrEqAddr_live`); a share gives
no such bound (the bytes below an OS mapping's first live offset may be a thread's stack, MM-19). -/
def _root_.Zig.Live (b : BlockId) (l k : Nat) (P : FAssn) : Prop :=
  ∀ m r rF, Holds m r rF → P r → ∃ blk, m.blocks[b]? = some blk ∧ blk.live = true ∧
    blk.kind.mappedLo ≤ l ∧ k ≤ blk.bytes.size

section Whole

variable {b : BlockId} {A l k : Nat} {t : STag} {P X : FAssn}

theorem _root_.Zig.AddrOf.of_within (h : AddrOf b A X) (hw : Within X P) : AddrOf b A P :=
  fun m r rF hh hp => by obtain ⟨_, h'⟩ := hw r hp; exact h.sepL m r rF hh h'

theorem _root_.Zig.Reaches.of_within (h : Reaches b k X) (hw : Within X P) : Reaches b k P :=
  fun m r rF hh hp => by obtain ⟨_, h'⟩ := hw r hp; exact h.sepL m r rF hh h'

theorem _root_.Zig.Active.of_within (h : Active t X) (hw : Within X P) : Active t P :=
  fun r hp => by
    obtain ⟨_, r₁, r₂, -, rfl, h1, -⟩ := hw r hp
    exact (h r₁ h1).mono (Ghost.ls_add _ _)

theorem _root_.Zig.Live.of_within (h : Live b l k X) (hw : Within X P) : Live b l k P :=
  fun m r rF hh hp => by
    obtain ⟨_, r₁, r₂, hd, rfl, h1, -⟩ := hw r hp
    exact h m r₁ _ (Holds.split hd hh) h1

/-- The root tag is always active. -/
theorem _root_.Zig.Active.root : Active none P := fun _ _ => Act.root

/-- An allocator's own state keeps its tag active (`FAllocInv.act`). -/
theorem _root_.Zig.Active.allocOwn (I : FAllocInv) : Active I.tag I.own := I.act

/-- A ledger at its epoch under an active parent: its tag is active (`act_gauthP`). -/
theorem _root_.Zig.Active.gauthP {γ e : Nat} {M : GMap} {p : STag}
    (hw : Within (gauthP γ e M p) P) (hp : Active p P) : Active (some (γ, e)) P :=
  fun r hr => act_gauthP hw hr (hp r hr)

/-- A share whose tag is active: its block reaches the share's bound. -/
theorem _root_.Zig.Reaches.shareW {q : Frac} (hw : Within (bshare b q k t) P) (ha : Active t P) :
    Reaches b k P := fun m r rF hh hp => by
  obtain ⟨blk, hb, -, hk, -⟩ := hh.bshareW hw hp (ha r hp)
  exact ⟨blk, hb, hk⟩

/-- Owned byte `i` of a `bytesAt`. -/
theorem _root_.Zig.bytesAt_ownsAt_at {p : Ptr} {A S : Nat} {K : BlockKind} {bs : Array Byte}
    {h : Heap} (hb : bytesAt p A S K bs h) {i : Nat} (hi : i < bs.size) :
    ∃ b, p.block = some b ∧ 0 ≤ p.off ∧ ∃ c, h (b, p.off.toNat + i) = some c := by
  obtain ⟨b, hpb, h0, hl⟩ := hb
  refine ⟨b, hpb, h0, ⟨bs[i]!, A, S, K⟩, ?_⟩
  rw [hl]; simp only [true_and]; rw [if_pos ⟨by omega, by omega⟩]; congr 3; omega

/-- A nonempty owned byte range at `p` (in block `b`): the block is live from `p` on and reaches
the range's end. -/
theorem _root_.Zig.Live.bytes {Y : Assn} {p : Ptr} {n : Nat} (hpb : p.block = some b)
    (hy : ∀ h, Y h → ∃ A S K bs, 0 < bs.size ∧ n ≤ bs.size ∧ bytesAt p A S K bs h) :
    Live b p.off.toNat (p.off.toNat + n) (up Y) := fun m r rF hh hr => by
  obtain ⟨A, S, K, bs, hpos, hn, hb⟩ := hy _ hr.1
  have cell : ∀ i, i < bs.size → ∃ blk, m.blocks[b]? = some blk ∧ blk.live = true ∧
      p.off.toNat + i < blk.bytes.size ∧ blk.kind.mappedLo ≤ p.off.toNat + i := fun i hi => by
    obtain ⟨b', hb', -, c, hc⟩ := bytesAt_ownsAt_at hb hi
    rw [hpb] at hb'; cases hb'
    obtain ⟨fc, hfc, -⟩ := erase_cell hc
    obtain ⟨blk, hblk, hl, hj, hlo, -⟩ := hh.block hfc
    exact ⟨blk, hblk, hl, hj, hlo⟩
  obtain ⟨blk, hblk, hl, hj, -⟩ := cell (bs.size - 1) (by omega)
  obtain ⟨blk', hblk', -, -, hlo⟩ := cell 0 hpos
  rw [hblk] at hblk'; cases hblk'
  exact ⟨blk, hblk, hl, by omega, by omega⟩

/-- A nonempty region: its block is live from the region on and reaches its end. -/
theorem _root_.Zig.Live.region {p : Ptr} {A S : Nat} {K : BlockKind} {a : Nat} {bs : Array Byte}
    (hpb : p.block = some b) (hpos : 0 < bs.size) :
    Live b p.off.toNat (p.off.toNat + bs.size) (up (regionIn p A S K a bs)) :=
  Live.bytes hpb fun _ hr => ⟨A, S, K, bs, hpos, Nat.le_refl _, hr.2.2⟩

/-- A typed value at `p`: its block is live from `p` on and reaches one past it. -/
theorem _root_.Zig.Live.pts {T : Type} [Enc T] {p : Ptr} {a : Nat} {v : T} (hpb : p.block = some b)
    (hn : 0 < Enc.size T) : Live b p.off.toNat (p.off.toNat + Enc.size T) (up (Zig.pts p a v)) :=
  Live.bytes hpb fun _ hp => by
    obtain ⟨A, S, K, bs, -, hs, -, hb, -⟩ := hp
    exact ⟨A, S, K, bs, by omega, by omega, hb⟩

/-- A live block reaches its bound (owned bytes, `Live.region`/`Live.pts`). -/
theorem _root_.Zig.Reaches.of_live (h : Live b l k P) : Reaches b k P := fun m r rF hh hp => by
  obtain ⟨blk, hb, -, -, hk⟩ := h m r rF hh hp
  exact ⟨blk, hb, hk⟩

/-- A live block's extent from any bound it reaches: liveness and the first live offset `l` from
owned bytes (`hl`), the bound `k` from another part (a share's bound, `Reaches.shareW`, or owned
bytes further up). Not a provider (with `Reaches.of_live` it would cycle): rules take the two
apart (`ptrEqAddr_live`). -/
theorem _root_.Zig.Live.reach {k₀ : Nat} (hl : Live b l k₀ P) (hr : Reaches b k P) : Live b l k P :=
  fun m r rF hh hp => by
    obtain ⟨blk, hb, hlv, hlo, -⟩ := hl m r rF hh hp
    obtain ⟨blk', hb', hk⟩ := hr m r rF hh hp
    rw [hb] at hb'; cases hb'
    exact ⟨blk, hb, hlv, hlo, hk⟩

/-- Every memory that holds `P` has the block `b`, and it is no read-only global. Apart from `Live`, which raw
bytes of any kind provide: two read-only globals may have one address (SEM-07). -/
def _root_.Zig.Mutable (b : BlockId) (P : FAssn) : Prop :=
  ∀ m r rF, Holds m r rF → P r → ∃ blk, m.blocks[b]? = some blk ∧ blk.kind ≠ .constGlobal

theorem _root_.Zig.Mutable.of_within (h : Mutable b X) (hw : Within X P) : Mutable b P :=
  fun m r rF hh hp => by
    obtain ⟨_, r₁, r₂, hd, rfl, h1, -⟩ := hw r hp
    exact h m r₁ _ (Holds.split hd hh) h1

/-- A nonempty owned byte range that is no read-only global's (`Live.bytes`). -/
theorem _root_.Zig.Mutable.bytes {Y : Assn} {p : Ptr} (hpb : p.block = some b)
    (hy : ∀ h, Y h → ∃ A S K bs, 0 < bs.size ∧ K ≠ .constGlobal ∧ bytesAt p A S K bs h) :
    Mutable b (up Y) := fun m r rF hh hr => by
  obtain ⟨A, S, K, bs, hpos, hK, b', hb', -, hl⟩ := hy _ hr.1
  cases hpb.symm.trans hb'
  have hc := hl (b, p.off.toNat)
  rw [if_pos ⟨rfl, Nat.le_refl _, by omega⟩] at hc
  obtain ⟨fc, hfc, hcell⟩ := erase_cell hc
  obtain ⟨blk, hblk, -, -, -, -, hn⟩ := hh.block hfc
  exact ⟨blk, hblk, norm_ne_constGlobal hn.symm (by rw [hcell]; exact hK)⟩

theorem _root_.Zig.Mutable.region {p : Ptr} {A S : Nat} {K : BlockKind} {a : Nat} {bs : Array Byte}
    (hpb : p.block = some b) (hpos : 0 < bs.size) : Mutable b (up (regionIn p A S K a bs)) :=
  Mutable.bytes hpb fun _ hr => ⟨A, S, K, bs, hpos, hr.2.1, hr.2.2⟩

theorem _root_.Zig.Mutable.pts {T : Type} [Enc T] {p : Ptr} {a : Nat} {v : T} (hpb : p.block = some b)
    (hn : 0 < Enc.size T) : Mutable b (up (Zig.pts p a v)) :=
  Mutable.bytes hpb fun _ hp => by
    obtain ⟨A, S, K, bs, -, hs, -, hb, hK⟩ := hp
    exact ⟨A, S, K, bs, by omega, hK, hb⟩

/-- One of the blocks `b` and `b'` is no read-only global: then they have no live address in common
(`Mem.LiveDisjoint.addr_ne`). -/
def _root_.Zig.OneMutable (b b' : BlockId) (P : FAssn) : Prop := Mutable b P ∨ Mutable b' P

theorem _root_.Zig.OneMutable.of_within {b' : BlockId} (h : OneMutable b b' X) (hw : Within X P) : OneMutable b b' P :=
  h.imp (·.of_within hw) (·.of_within hw)

theorem _root_.Zig.OneMutable.left {b' : BlockId} (h : Mutable b P) : OneMutable b b' P := .inl h

theorem _root_.Zig.OneMutable.right {b' : BlockId} (h : Mutable b' P) : OneMutable b b' P := .inr h

end Whole

attribute [fsym_provider] Active.root Active.allocOwn Active.gauthP Live.region Live.pts
  Reaches.shareW Reaches.of_live Mutable.region Mutable.pts OneMutable.left OneMutable.right

/-- `ptrEqAddr p q` of pointers into blocks `b` and `b'` at the blocks' addresses. -/
theorem ptrEqAddr_blocks_run {m : Mem} {p q : Ptr} {b b' : BlockId} {blk blk' : Block}
    (hp : p.block = some b) (hb : m.blocks[b]? = some blk) (hq : q.block = some b')
    (hb' : m.blocks[b']? = some blk') :
    (ptrEqAddr p q).run m = pure (decide ((blk.addr : Int) + p.off = (blk'.addr : Int) + q.off), m) := by
  obtain ⟨pb, po⟩ := p
  obtain ⟨qb, qo⟩ := q
  simp only at hp hq; subst hp hq
  unfold ptrEqAddr
  simp only [StateT.run_bind, ptrAddr_run hb, pure_bind, ptrAddr_run hb', StateT.run_pure]

/-- **Pointer `==` of pointers into two live blocks** (possibly the same one): equal when the
blocks and the offsets are. Both pointers are at live bytes (from `l`, `l'` on, `Live`) in bounds,
or both are past a live byte (up to one past the end): two live blocks share no live byte
(`Mem.LiveDisjoint.addr_ne`) if one of them is no read-only global (`OneMutable`: two constants of equal
bytes may have one address, SEM-07), but one block's end may be the next one's start, and a byte below an
OS mapping's first live offset may be another block's (MM-19). Each block's first live offset
comes from owned bytes (`Live`) and its bound from any part that reaches it (`Reaches`: a share's
bound, or owned bytes further up; `Live.reach`): a pointer one past a full node lies past the
node's header and within its share. It reads only the blocks' addresses, so it holds in a thread
(`FTTotalTriple.of_read`: the blocks' disjointness is `Mem.LiveLayout`, part of `Mem.FConc`); the
sequential rule `FTotalTriple.ptrEqAddr_live` is its reading in one thread. -/
theorem FTTotalTriple.ptrEqAddr_live {p q : Ptr} {b b' : BlockId} {l l' k₀ k₀' k k' : Nat}
    {P : FAssn} (hpb : p.block = some b) (hqb : q.block = some b') (hp : Live b l k₀ P)
    (hpk : Reaches b k P) (hq : Live b' l' k₀' P) (hqk : Reaches b' k' P) (hM : OneMutable b b' P)
    (hk : ((l : Int) ≤ p.off ∧ p.off < k ∧ (l' : Int) ≤ q.off ∧ q.off < k') ∨
      ((l : Int) < p.off ∧ p.off ≤ k ∧ (l' : Int) < q.off ∧ q.off ≤ k')) :
    FTTotalTriple P (ptrEqAddr p q) (fun r => ⟪r = decide (b = b' ∧ p.off = q.off)⟫ ⋆ P) :=
  FTTotalTriple.of_read fun m r rF hh hr hs => by
    obtain ⟨blk, hb, hl, hlo, hsz⟩ := Live.reach hp hpk m r rF hh hr
    obtain ⟨blk', hb', hl', hlo', hsz'⟩ := Live.reach hq hqk m r rF hh hr
    rw [ptrEqAddr_blocks_run hpb hb hqb hb']
    congr 2
    by_cases hbb : b = b'
    · subst hbb
      rw [hb] at hb'; cases hb'
      exact decide_eq_decide.mpr ⟨fun h => ⟨rfl, by omega⟩, fun h => by omega⟩
    · have hK : blk.kind ≠ .constGlobal ∨ blk'.kind ≠ .constGlobal := hM.imp
        (fun h => let ⟨_, e, h⟩ := h m r rF hh hr; Option.some.inj (e.symm.trans hb) ▸ h)
        (fun h => let ⟨_, e, h⟩ := h m r rF hh hr; Option.some.inj (e.symm.trans hb') ▸ h)
      have hne : ∀ x x', l ≤ x → x < blk.bytes.size → l' ≤ x' → x' < blk'.bytes.size →
          blk.addr + x ≠ blk'.addr + x' :=
        fun x x' h0 hx h0' hx' => hs.2.2.1.addr_ne hbb hb hb' hl hl' hx hx' hK (by omega) (by omega)
      refine decide_eq_decide.mpr ⟨fun h => ?_, fun h => absurd h.1 hbb⟩
      rcases hk with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
      · exact absurd h (by
          have := hne p.off.toNat q.off.toNat (by omega) (by omega) (by omega) (by omega); omega)
      · exact absurd h (by
          have := hne (p.off.toNat - 1) (q.off.toNat - 1) (by omega) (by omega) (by omega) (by omega)
          omega)

/-- `FTTotalTriple.ptrEqAddr_live` read sequentially. -/
@[fsym] theorem FTotalTriple.ptrEqAddr_live {p q : Ptr} {b b' : BlockId} {l l' k₀ k₀' k k' : Nat}
    {P : FAssn} (hpb : p.block = some b) (hqb : q.block = some b') (hp : Live b l k₀ P)
    (hpk : Reaches b k P) (hq : Live b' l' k₀' P) (hqk : Reaches b' k' P) (hM : OneMutable b b' P)
    (hk : ((l : Int) ≤ p.off ∧ p.off < k ∧ (l' : Int) ≤ q.off ∧ q.off < k') ∨
      ((l : Int) < p.off ∧ p.off ≤ k ∧ (l' : Int) < q.off ∧ q.off ≤ k')) :
    FTotalTriple P (ptrEqAddr p q) (fun r => ⟪r = decide (b = b' ∧ p.off = q.off)⟫ ⋆ P) :=
  (FTTotalTriple.ptrEqAddr_live hpb hqb hp hpk hq hqk hM hk).toFTotalTriple

/-! ## Fields of typed values (`EncField`) -/

theorem result_pure_inj {α : Type} {a b : α} (h : (pure a : Result α) = pure b) : a = b := by
  have := congrArg (fun r : Result α => r.run) h
  simpa [pure, ExceptT.pure, ExceptT.mk, ExceptT.run] using this

theorem result_bind_of_pure {α β : Type} {x : Result α} {f : α → Result β} {a : α} {b : β}
    (hx : x = pure a) (hf : f a = pure b) : x >>= f = pure b := by
  rw [hx]; exact hf

theorem writeBytes_nested (bs cs : Array Byte) (o₁ o₂ n : Nat) (h₁ : o₁ + n ≤ bs.size)
    (h₂ : o₂ + cs.size ≤ n) :
    writeBytes bs (o₁ + o₂) cs = writeBytes bs o₁ (writeBytes (bs.extract o₁ (o₁ + n)) o₂ cs) := by
  apply Array.ext
  · simp [writeBytes_eq]; omega
  · intro i h1 h2
    simp only [writeBytes_eq, Array.size_append, Array.size_extract] at h1 h2
    simp only [writeBytes_eq, Array.getElem_append, Array.getElem_extract, Array.size_append,
      Array.size_extract]
    have e1 : Min.min (o₁ + o₂) bs.size = o₁ + o₂ := by omega
    have e2 : Min.min o₁ bs.size = o₁ := by omega
    have e3 : Min.min (o₁ + n) bs.size = o₁ + n := by omega
    simp only [e1, e2, e3, Nat.min_self, Nat.sub_zero, Nat.add_sub_cancel_left] at h1 h2 ⊢
    repeat' split
    all_goals first | rfl | omega | (congr 1; omega)

end Zig.Auto

namespace Zig

/-- **The field at byte `o`** of a typed value (`T`), a `U`: every encoding of `s` holds
`get s` there, and bytes that decode to `v` written there make an encoding of `set s v`. The
field rules (`FTotalTriple.encField_load`/`_store`, `Typed.lean`) read and write the fields of a
stored value through it. `fsym` derives it for any struct the translator generates (and for
`Slice`), a field of a field by `EncField.comp` (`Auto.lean` `encFieldOf?`); for a type that is not
a struct it takes the views that the library registers (`@[fsym]`, `Mem/EncViews.lean`). -/
structure EncField (T U : Type) [Enc T] [Enc U] (o : Nat) (get : T → U) (set : T → U → T) :
    Prop where
  fit : o + Enc.size U ≤ Enc.size T
  get_dec : ∀ {bs : Array Byte} {s : T}, bs.size = Enc.size T → Enc.decode bs = pure s →
    Enc.decode (bs.extract o (o + Enc.size U)) = pure (get s)
  set_dec : ∀ {bs cs : Array Byte} {s : T} {v : U}, bs.size = Enc.size T →
    Enc.decode bs = pure s → cs.size = Enc.size U → Enc.decode cs = pure v →
    Enc.decode (writeBytes bs o cs) = pure (set s v)

/-- The whole value (a view inside a view that ends at the value itself). -/
theorem EncField.refl {T : Type} [Enc T] : EncField T T 0 (fun s => s) (fun _ v => v) where
  fit := by omega
  get_dec {bs s} hs hd := by rwa [Nat.zero_add, Array.extract_eq_self_of_le (by omega)]
  set_dec {bs cs s v} hs hd hc hv := by rwa [writeBytes_all (by omega)]

/-- A field of a field. -/
theorem EncField.comp {T V U : Type} [Enc T] [Enc V] [Enc U] {o₁ o₂ : Nat} {g₁ : T → V}
    {s₁ : T → V → T} {g₂ : V → U} {s₂ : V → U → V} (h₁ : EncField T V o₁ g₁ s₁)
    (h₂ : EncField V U o₂ g₂ s₂) :
    EncField T U (o₁ + o₂) (fun s => g₂ (g₁ s)) (fun s v => s₁ s (s₂ (g₁ s) v)) where
  fit := by have := h₁.fit; have := h₂.fit; omega
  get_dec {bs s} hs hd := by
    have hx : (bs.extract o₁ (o₁ + Enc.size V)).size = Enc.size V := by
      have := h₁.fit; simp; omega
    have := h₂.get_dec hx (h₁.get_dec hs hd)
    rwa [Array.extract_extract, Nat.min_eq_left (by have := h₂.fit; omega), ← Nat.add_assoc]
      at this
  set_dec {bs cs s v} hs hd hc hv := by
    have hx : (bs.extract o₁ (o₁ + Enc.size V)).size = Enc.size V := by
      have := h₁.fit; simp; omega
    have hw := h₂.set_dec hx (h₁.get_dec hs hd) hc hv
    rw [Auto.writeBytes_nested bs cs o₁ o₂ (Enc.size V) (by have := h₁.fit; omega)
      (by have := h₂.fit; omega)]
    exact h₁.set_dec hs hd (by rw [writeBytes_size _ _ _ (by have := h₂.fit; omega), hx]) hw

/-! ### A field of a tuple

A tuple in memory is stored by a dictionary, not by an instance of its type (`Enc.tupleCons`,
`Enc.tupleLast`, `ZigLean/Mem/Tuple.lean`), so the dictionaries are arguments here. A field of any
tuple, at any offsets and element dictionaries, is the last field (`EncField.tupleLast`) or the
first of a level (`EncField.tupleHead`), under one `EncField.tupleTail` for each field before it;
`fsym` builds it so (`Auto.lean` `tupleFields?`). -/

/-- The last field. -/
theorem EncField.tupleLast {α : Type} {size align off : Nat} (enc : Enc α)
    (h : off + enc.size ≤ size) :
    @EncField α α (Enc.tupleLast size align off enc) enc off (fun s => s) (fun _ v => v) :=
  @EncField.mk α α (Enc.tupleLast size align off enc) enc off _ _ h (fun _ hd => hd)
    fun hs _ hc hv => Enc.tupleLast_decode_write (by rw [hs]; exact h) hc hv

/-- The first field, whose bytes the fields after it do not read (`rs` their ranges: a Boolean
fact on the offsets). -/
theorem EncField.tupleHead {α β : Type} {off : Nat} {rs : List (Nat × Nat)} (enc : Enc α)
    (rest : Enc β) (hr : rest.ReadsOnly rs) (h : off + enc.size ≤ rest.size)
    (hm : rangesMiss off enc.size rs = true) :
    @EncField (α × β) α (Enc.tupleCons off enc rest) enc off (fun s => s.1) (fun s v => (v, s.2)) :=
  @EncField.mk (α × β) α (Enc.tupleCons off enc rest) enc off _ _ h
    (fun _ hd => Enc.tupleCons_decode_extract hd)
    fun hs hd hc hv => Enc.tupleCons_decode_write (hr _ _ hm) h hs hd hc hv

/-- A field of the fields after the first, whose bytes are not the first's. -/
theorem EncField.tupleTail {α β U : Type} {off o : Nat} (enc : Enc α) {rest : Enc β} {eU : Enc U}
    {get : β → U} {set : β → U → β} (hf : @EncField β U rest eU o get set)
    (h : off + enc.size ≤ rest.size) (hd : o + eU.size ≤ off ∨ off + enc.size ≤ o) :
    @EncField (α × β) U (Enc.tupleCons off enc rest) eU o (fun s => get s.2)
      (fun s v => (s.1, set s.2 v)) :=
  @EncField.mk (α × β) U (Enc.tupleCons off enc rest) eU o _ _ hf.fit
    (fun hs hd => hf.get_dec hs (Enc.tupleCons_decode_rest hd))
    fun {bs cs _ _} hs hdec hc hv => by
      have hs' : bs.size = rest.size := hs
      have hc' : cs.size = eU.size := hc
      have hf' : o + eU.size ≤ rest.size := hf.fit
      exact Enc.tupleCons_decode_write_rest (by omega) (by omega) (by omega) hdec
        (hf.set_dec hs (Enc.tupleCons_decode_rest hdec) hc hv)

section RegionRes

open FAssn

/-- **A region splits** at `k`: the first `k` bytes keep its alignment, the rest is a region of
alignment `a'` when its start is `a'`-aligned (`Auto.up_region_split` as an update). -/
theorem up_regionIn_split {p : Ptr} {A S : Nat} {K : BlockKind} {a a' k : Nat} {bs : Array Byte}
    {r : Res} (hk : k ≤ bs.size) (ha : (A + p.off.toNat + k) % a' = 0)
    (h : up (regionIn p A S K a bs) r) :
    (up (regionIn p A S K a (bs.extract 0 k)) ⋆ up (regionIn (p.add k) A S K a' (bs.extract k bs.size))) r :=
  up_sep ⟨Region.regionIn_split h.1 hk ha, h.2⟩

/-- **Two adjacent regions** of one block with the same labels are one (`Auto.up_region_join` as
an update). -/
theorem up_regionIn_join {p q : Ptr} {A S : Nat} {K : BlockKind} {a a' : Nat} {bs bs' : Array Byte}
    {r : Res} (hq : q = p.add bs.size)
    (h : (up (regionIn p A S K a bs) ⋆ up (regionIn q A S K a' bs')) r) :
    up (regionIn p A S K a (bs ++ bs')) r := by
  subst hq
  have h' := sep_up h
  exact ⟨Region.regionIn_join h'.1, h'.2⟩

end RegionRes

end Zig

namespace Zig.Auto

open FAssn

/-! Steps of a derived field (`Auto.lean` `encFieldOf?`): a generated struct decodes its fields
one after the other (`do pure { f := ← Enc.decodeAt bs o, … }`); after `result_bind_eq_pure`
splits the decoding, these give a field (`get`) and a write into one (`set`). The field's
encoding is the one it is stored with (its storage dictionary, a tuple's for example), so it is
read off the statement, not synthesized. -/

/-- A field that is all of the bytes (a struct of one field). -/
theorem decode_extract_full {U : Type} {_ : Enc U} {bs : Array Byte} {N : Nat} {v : U}
    (hs : bs.size = N) (hN : N = 0 + Enc.size U) (h : Enc.decode bs = pure v) :
    Enc.decode (bs.extract 0 (0 + Enc.size U)) = pure v := by
  rwa [Array.extract_eq_self_of_le (by omega)]

/-- A field (bytes `[lo, hi)`) that the write does not touch. -/
theorem decode_write_other {U : Type} {_ : Enc U} {bs cs : Array Byte} {N n o lo hi : Nat} {a : U}
    (hs : bs.size = N) (hc : cs.size = n) (hfit : o + n ≤ N ∧ lo ≤ hi ∧ hi ≤ N)
    (hd : o + n ≤ lo ∨ hi ≤ o) (h : Enc.decode (bs.extract lo hi) = pure a) :
    Enc.decode ((writeBytes bs o cs).extract lo hi) = pure a := by
  have := extract_writeBytes_disjoint bs o cs lo (hi - lo) (by omega) (by omega) (by omega)
  rw [Nat.add_sub_cancel' hfit.2.1] at this
  rwa [this]

/-- The written field (bytes `[o, hi)`). -/
theorem decode_write_same {U : Type} {_ : Enc U} {bs cs : Array Byte} {N o hi : Nat} {v : U}
    (hs : bs.size = N) (hc : cs.size = Enc.size U) (hfit : hi = o + Enc.size U ∧ hi ≤ N)
    (hv : Enc.decode cs = pure v) :
    Enc.decode ((writeBytes bs o cs).extract o hi) = pure v := by
  have := extract_writeBytes bs o cs (by omega)
  rw [hc, ← hfit.1] at this; rwa [this]

/-- The written field that is all of the bytes. -/
theorem decode_write_full {U : Type} {_ : Enc U} {bs cs : Array Byte} {N : Nat} {v : U}
    (hs : bs.size = N) (hc : cs.size = Enc.size U) (hN : N = Enc.size U)
    (hv : Enc.decode cs = pure v) : Enc.decode (writeBytes bs 0 cs) = pure v := by
  rwa [writeBytes_all (by omega)]

/-! ## Memory and pointer rules -/

-- Rules registered later are tried first: `ptrProject_elemOf_of` before `ptrProject_of`, which
-- also matches `(·.elem size i)` by unfolding and would leave the item pointer as `p.add k`
-- (no longer the item pointer of the array rules, `Mem/Arr`). Only the any-width item rule is
-- registered; it matches a 64-bit `p.elem size i` by unfolding (why: `Mem/Arr`, the item rules).
attribute [fsym] FTotalTriple.load FTotalTriple.store FTotalTriple.ptrAddr_of
  FTotalTriple.ptrAddrOf_of FTotalTriple.checkAlign_of FTotalTriple.ptrEqAddr_of
  FTotalTriple.ptrProject_of FTotalTriple.ptrProject_elemOf_of

-- Zero-size loads and stores (`Ops.lean`, `docs/sep-full-state.md` §Zero-size accesses): from the
-- block's extent authority and its address; their size hypothesis keeps them off every other access.
attribute [fsym] FTotalTriple.load_zeroSize FTotalTriple.store_zeroSize

-- A block kind's first live offset (`BlockKind.mappedLo`) for the arithmetic solver: a rule's
-- side goal `K.mappedLo ≤ o` (the zero-size rules, the word rules) at a known kind is closed by
-- its value (`.mapped lo` gives `lo`, every other kind 0).
attribute [fsym_arith] BlockKind.mappedLo_mapped BlockKind.mappedLo_stack BlockKind.mappedLo_heap
  BlockKind.mappedLo_global BlockKind.mappedLo_constGlobal

/-- The size of written bytes, for the arithmetic solver (a region written after its
allocation, or twice). -/
@[fsym_arith] theorem _root_.Zig.size_writeBytes (a : Array Byte) (o : Nat) (bs : Array Byte) :
    (writeBytes a o bs).size = Min.min o a.size + bs.size + (a.size - (o + bs.size)) := by
  simp [writeBytes_eq]; omega

attribute [fsym_arith] Array.size_replicate

/-! ## Overflow-checked arithmetic -/

section Arith

variable {w : Nat} {P : FAssn}

/-- A word result with its value: the step rules below leave `r` opaque with the fact
`r.toNat = …` (a symbolic execution in SSA form), so later terms mention `r` and not the
growing expression that computed it. -/
theorem read_val {v : BitVec w} {n : Nat} (h : v.toNat = n) :
    FTotalTriple P (pure v : MemM (BitVec w)) (fun r => ⟪r.toNat = n⟫ ⋆ P) :=
  (FTotalTriple.ret (Q := fun r => ⟪r.toNat = n⟫ ⋆ P) v).pre fun _ hp => sep_lift.mpr ⟨h, hp⟩

/-- An unsigned `+` that does not overflow is its wrapped sum (the step rules of every
backend: `add_step`, `WP.liftMem_add`, the literal simproc's `add_lit`). `safe` (`add_safe` or
plain `add`) decides only the error of an overflow, so every rule holds for both. -/
theorem add_ok {a b : BitVec w} {safe : Bool} (h : a.toNat + b.toNat < 2 ^ w) :
    Zig.add false a b safe = pure (a + b) := by
  simp only [Zig.add, BitVec.uaddOverflow, Bool.false_eq_true, ↓reduceIte]
  rw [if_neg (by simp; omega)]

/-- An unsigned `-` that does not overflow is its wrapped difference. -/
theorem sub_ok {a b : BitVec w} {safe : Bool} (h : b.toNat ≤ a.toNat) :
    Zig.sub false a b safe = pure (a - b) := by
  simp only [Zig.sub, BitVec.usubOverflow, Bool.false_eq_true, ↓reduceIte]
  rw [if_neg (by simp; omega)]

/-- An unsigned `*` that does not overflow is its wrapped product. -/
theorem mul_ok {a b : BitVec w} {safe : Bool} (h : a.toNat * b.toNat < 2 ^ w) :
    Zig.mul false a b safe = pure (a * b) := by
  simp only [Zig.mul, BitVec.umulOverflow, Bool.false_eq_true, ↓reduceIte]
  rw [if_neg (by simp; omega)]

/-- The value of `sub_ok`'s difference, stated without truncated subtraction (which `omega`
would case-split on). -/
theorem sub_val {a b : BitVec w} (h : b.toNat ≤ a.toNat) : (a - b).toNat + b.toNat = a.toNat := by
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)]; omega

/-- An unsigned `+` that does not overflow. -/
@[fsym] theorem add_step {a b : BitVec w} {safe : Bool} (h : a.toNat + b.toNat < 2 ^ w) :
    FTotalTriple P (StateT.lift (Zig.add false a b safe) : MemM (BitVec w))
      (fun r => ⟪r.toNat = a.toNat + b.toNat⟫ ⋆ P) := by
  rw [add_ok h]; exact read_val (BitVec.toNat_add_of_lt h)

/-- An unsigned `-` that does not overflow (its value as `sub_val`). -/
@[fsym] theorem sub_step {a b : BitVec w} {safe : Bool} (h : b.toNat ≤ a.toNat) :
    FTotalTriple P (StateT.lift (Zig.sub false a b safe) : MemM (BitVec w))
      (fun r => ⟪r.toNat + b.toNat = a.toNat⟫ ⋆ P) := by
  rw [sub_ok h]
  exact (FTotalTriple.ret (Q := fun r => ⟪r.toNat + b.toNat = a.toNat⟫ ⋆ P) (a - b)).pre
    fun _ hp => sep_lift.mpr ⟨sub_val h, hp⟩

/-- An unsigned `*` that does not overflow (`mul_safe` or plain `mul`). -/
@[fsym] theorem mul_step {a b : BitVec w} {safe : Bool} (h : a.toNat * b.toNat < 2 ^ w) :
    FTotalTriple P (StateT.lift (Zig.mul false a b safe) : MemM (BitVec w))
      (fun r => ⟪r.toNat = a.toNat * b.toNat⟫ ⋆ P) := by
  rw [mul_ok h]; exact read_val (BitVec.toNat_mul_of_lt h)

/-- A `Result` contract `pre → ∃ v, x = pure v ∧ post v` as the step rule of the command
`StateT.lift x`: the frame `P` is kept, the summary is a fact. A callee's contract is given to the
walk as `fsym [result_step c]` (`docs/vcs.md`); the converse is `FTotalTriple.result_spec`
(`Init.lean`). -/
theorem result_step {α : Type} {P : FAssn} {x : Result α} {pre : Prop} {post : α → Prop}
    (contract : pre → ∃ v, x = pure v ∧ post v) (h : pre) :
    FTotalTriple P (StateT.lift x : MemM α) (fun v => ⟪post v⟫ ⋆ P) := by
  obtain ⟨v, rfl, hv⟩ := contract h
  exact (FTotalTriple.ret (Q := fun r => ⟪post r⟫ ⋆ P) v).pre fun _ hp => sep_lift.mpr ⟨hv, hp⟩

/-- Signed `+`, checked (`add_safe`) or plain (`safe := false`, the form without runtime safety),
without signed overflow: `safe` only decides the error of an overflow. -/
@[fsym] theorem add_signed_step (a b : BitVec w) {safe : Bool} (h : a.saddOverflow b = false) :
    FTotalTriple P (StateT.lift (Zig.add true a b safe) : MemM (BitVec w))
      (fun v => ⟪v = a + b⟫ ⋆ P) :=
  result_step (fun h => ⟨a + b, by simp [Zig.add, h], rfl⟩) h

/-- Signed `-` without signed overflow, checked or plain. -/
@[fsym] theorem sub_signed_step (a b : BitVec w) {safe : Bool} (h : a.ssubOverflow b = false) :
    FTotalTriple P (StateT.lift (Zig.sub true a b safe) : MemM (BitVec w))
      (fun v => ⟪v = a - b⟫ ⋆ P) :=
  result_step (fun h => ⟨a - b, by simp [Zig.sub, h], rfl⟩) h

/-- Signed `*` without signed overflow, checked or plain. -/
@[fsym] theorem mul_signed_step (a b : BitVec w) {safe : Bool} (h : a.smulOverflow b = false) :
    FTotalTriple P (StateT.lift (Zig.mul true a b safe) : MemM (BitVec w))
      (fun v => ⟪v = a * b⟫ ⋆ P) :=
  result_step (fun h => ⟨a * b, by simp [Zig.mul, h], rfl⟩) h

/-- The payload of an optional that is not null (`.?`, `orelse unreachable`): some `v` with
`o = some v`. -/
@[fsym] theorem optPayload_step {α : Type} {o : Option α} (h : o.isSome = true) :
    FTotalTriple P (StateT.lift (optPayload o) : MemM α) (fun v => ⟪o = some v⟫ ⋆ P) := by
  obtain ⟨v, rfl⟩ := Option.isSome_iff_exists.mp h
  exact (FTotalTriple.ret (Q := fun r => ⟪some v = some r⟫ ⋆ P) v).pre fun _ hp => sep_lift.mpr ⟨rfl, hp⟩

/-- An operation that depends on the address of a pointer (`ptrObserve`) passes for one that is not
`undefined`. The side goal follows from the pointer's block or its offset, which the facts of an owned
atom give (`isUndef_eq_false`). -/
@[fsym] theorem ptrObserve_step {p : Ptr} (hu : p.isUndef = false) :
    FTotalTriple P (StateT.lift (ptrObserve p) : MemM Unit) (fun _ => P) := by
  rw [show ptrObserve p = pure () by simp [ptrObserve, hu]]
  exact FTotalTriple.ret (Q := fun _ => P) ()

/-- **The null test of an optional pointer** (`?*T`, `?[]T`): `false` at null, else the payload is
observed (`ptrObserve`). The walk splits at `o.isSome` first, as at a branch on it, so an assertion by
cases on `o` (a list segment, an allocator's result) is opened before the payload's atoms have to
show that it is not `undefined`. -/
theorem optPtrIsSome_cases (o : Option Ptr) : optPtrIsSome o =
    if o.isSome = true then optPayload o >>= fun p => ptrObserve p >>= fun _ => pure true
    else pure false := by
  cases o <;> rfl

/-- `optPtrIsSome_cases` of `== null`. -/
theorem optPtrIsNull_cases (o : Option Ptr) : optPtrIsNull o =
    if o.isSome = true then optPayload o >>= fun p => ptrObserve p >>= fun _ => pure false
    else pure true := by
  cases o with
  | none => rfl
  | some p => cases h : p.isUndef <;> simp [optPtrIsNull, optPtrIsSome, optPayload, ptrObserve, h] <;> rfl

attribute [fsym_norm] optPtrIsSome_cases optPtrIsNull_cases Option.isSome_map

/-- The payload of an error union that holds one (`try`, `catch unreachable`). -/
@[fsym] theorem unwrapPayload_step {α : Type} (e : Except ErrName α) (h : Zig.isNonErr e = true) :
    FTotalTriple P (StateT.lift (Zig.unwrapPayload e) : MemM α) (fun v => ⟪e = .ok v⟫ ⋆ P) :=
  result_step (fun h => by cases e with | error => cases h | ok v => exact ⟨v, rfl, rfl⟩) h

/-- The error of an error union that holds one (`catch |err|`). -/
@[fsym] theorem unwrapErr_step {α : Type} (e : Except ErrName α) (h : Zig.isErr e = true) :
    FTotalTriple P (StateT.lift (Zig.unwrapErr e) : MemM ErrName) (fun v => ⟪e = .error v⟫ ⋆ P) :=
  result_step (fun h => by cases e with | error v => exact ⟨v, rfl, rfl⟩ | ok => cases h) h

/-- Bits that are `valid` as a packed value (`@bitCast` to a packed struct, its `fromInt`): the
value of those bits (`Packed.ofBits?`). -/
@[fsym] theorem packedOfBits_step {α : Type} {n : Nat} [Packed α n] {b : BitVec n}
    (h : Packed.valid (α := α) b = true) :
    FTotalTriple P (StateT.lift (Packed.ofBits? (α := α) b) : MemM α)
      (fun r => ⟪r = Packed.ofBits b⟫ ⋆ P) := by
  rw [Packed.ofBits?_of_valid h]
  exact (FTotalTriple.ret (Q := fun r => ⟪r = Packed.ofBits b⟫ ⋆ P) _).pre fun _ hp => sep_lift.mpr ⟨rfl, hp⟩

/-! Tests of an optional as constructor equations (facts of `if o != null`, `orelse`), so a
`match o` of the precondition reduces (`destruct`, `substCtor`). -/

theorem opt_isSome_true {α : Type _} {o : Option α} (h : o.isSome = true) : ∃ a, o = some a :=
  Option.isSome_iff_exists.mp h

theorem opt_not_isSome {α : Type _} {o : Option α} (h : ¬o.isSome = true) : o = none :=
  Option.not_isSome_iff_eq_none.mp h

theorem opt_isSome_false {α : Type _} {o : Option α} (h : o.isSome = false) : o = none :=
  Option.not_isSome_iff_eq_none.mp (by simp [h])

theorem opt_isNone_true {α : Type _} {o : Option α} (h : o.isNone = true) : o = none :=
  Option.isNone_iff_eq_none.mp h

theorem opt_not_isNone {α : Type _} {o : Option α} (h : ¬o.isNone = true) : ∃ a, o = some a :=
  Option.isSome_iff_exists.mp (by cases o <;> simp_all)

theorem opt_isNone_false {α : Type _} {o : Option α} (h : o.isNone = false) : ∃ a, o = some a :=
  Option.isSome_iff_exists.mp (by cases o <;> simp_all)

/-- A slice's end check (`s[start..][0..len]`) within the source's length, for a `usize` of any
width. -/
@[fsym] theorem checkSliceEnd_of {n : Nat} {srcLen start len : BitVec n} {extra : Nat}
    (h : start.toNat + len.toNat + extra ≤ srcLen.toNat) :
    FTotalTriple P (checkSliceEnd srcLen start len extra) (fun _ => P) := by
  unfold checkSliceEnd; rw [if_pos h]; exact FTotalTriple.ret (Q := fun _ => P) ()

/-- An item index (`s[i]`, `&s[i]`) within the operand's length. -/
@[fsym] theorem checkIndex_of {n : Nat} {len i : BitVec n} (h : i.toNat < len.toNat) :
    FTotalTriple P (checkIndex len i) (fun _ => P) := by
  unfold checkIndex; rw [if_pos h]; exact FTotalTriple.ret (Q := fun _ => P) ()

/-- The equal item counts of `@memmove`'s operands. -/
@[fsym] theorem checkCopyLen_of {n : Nat} {a b : BitVec n} (h : a = b) :
    FTotalTriple P (checkCopyLen a b) (fun _ => P) := by
  unfold checkCopyLen; rw [if_pos h]; exact FTotalTriple.ret (Q := fun _ => P) ()

/-- A checked unsigned `%` by a nonzero divisor. -/
@[fsym] theorem rem_step {a b : BitVec w} (h : b ≠ 0) :
    FTotalTriple P (StateT.lift (Zig.rem false a b) : MemM (BitVec w))
      (fun r => ⟪r.toNat = a.toNat % b.toNat⟫ ⋆ P) := by
  have e : Zig.rem false a b = pure (a % b) := by
    simp only [Zig.rem, h, Bool.false_eq_true, ↓reduceIte]; rfl
  rw [e]; exact read_val BitVec.toNat_umod

/-- A checked unsigned `/` by a nonzero divisor. -/
@[fsym] theorem divTrunc_step {a b : BitVec w} (h : b ≠ 0) :
    FTotalTriple P (StateT.lift (Zig.divTrunc false a b) : MemM (BitVec w))
      (fun r => ⟪r.toNat = a.toNat / b.toNat⟫ ⋆ P) := by
  have e : Zig.divTrunc false a b = pure (a / b) := by
    simp only [Zig.divTrunc, h, Bool.false_eq_true, ↓reduceIte]; rfl
  rw [e]; exact read_val BitVec.toNat_udiv

/-- An `@intCast` (either signedness on either side) whose value fits in the target type. The
result is stated by its value (the arithmetic solver reads a signed one, `r.toInt`, from it). -/
@[fsym] theorem intCast_step {s₁ s₂ safe : Bool} {m : Nat} {a : BitVec w}
    (h : Zig.intLo s₂ m ≤ Zig.val s₁ a ∧ Zig.val s₁ a ≤ Zig.intHi s₂ m) :
    FTotalTriple P (StateT.lift (Zig.intCast s₁ s₂ m a safe) : MemM (BitVec m))
      (fun r : BitVec m => ⟪r.toNat = (BitVec.ofInt m (Zig.val s₁ a)).toNat⟫ ⋆ P) := by
  have e : Zig.intCast s₁ s₂ m a safe = pure (BitVec.ofInt m (Zig.val s₁ a)) := by
    simp only [Zig.intCast, h, and_self, ↓reduceIte]
  rw [e]; exact read_val rfl

end Arith

/-! ## Junk -/

-- The library's `Junk` (`Alloc/AllocSpec.lean`) stays opaque: `fsym` absorbs `up` parts into it.
attribute [fsym_atom] Junk

-- A grant's token in a ledger: also the key of the registered updates that free, shrink or grow a grant, so that
-- a return of a state without a grant does not plan them.
attribute [fsym_atom] gfrag

/-! ## Entailment combinators (the proofs `fsym` builds for returns) -/

section Imp

variable {P X Y A B A' B' : FAssn}

theorem imp_refl : ∀ r, P r → P r := fun _ h => h

theorem imp_sep_emp : ∀ r, (P ⋆ emp) r → P r := fun _ h => sep_emp.mp h

theorem imp_emp_sep : ∀ r, (emp ⋆ P) r → P r := fun _ h => sep_emp.mp (sep_comm h)

theorem imp_sep (ha : ∀ r, A' r → A r) (hb : ∀ r, B' r → B r) : ∀ r, (A' ⋆ B') r → (A ⋆ B) r :=
  fun _ h => sep_mono ha hb h

theorem imp_ex {γ : Type} {F : γ → FAssn} (w : γ) (h : ∀ r, X r → F w r) : ∀ r, X r → FAssn.ex F r :=
  fun r hx => ⟨w, h r hx⟩

theorem imp_trans (h₁ : ∀ r, X r → Y r) (h₂ : ∀ r, Y r → P r) : ∀ r, X r → P r :=
  fun r h => h₂ r (h₁ r h)

theorem imp_eq (e : X = Y) : ∀ r, X r → Y r := fun _ h => e ▸ h

/-- An existential assertion of a resource (a hypothesis of a `WP` walk: a segment's post). -/
theorem ex_apply {γ : Type} {F : γ → FAssn} {r : Res} : FAssn.ex F r ↔ ∃ x, F x r := Iff.rfl

/-- A branch of an assertion-level `if`, with its condition as a fact. -/
theorem imp_ite_pos {c : Prop} [Decidable c] : ∀ r, (⟪c⟫ ⋆ X) r → (if c then X else Y) r :=
  fun _ h => by obtain ⟨hc, hx⟩ := sep_lift.mp h; rw [if_pos hc]; exact hx

theorem imp_ite_neg {c : Prop} [Decidable c] : ∀ r, (⟪¬c⟫ ⋆ Y) r → (if c then X else Y) r :=
  fun _ h => by obtain ⟨hc, hy⟩ := sep_lift.mp h; rw [if_neg hc]; exact hy

theorem imp_lift {φ : Prop} (hφ : φ) (h : ∀ r, X r → Y r) : ∀ r, X r → (⟪φ⟫ ⋆ Y) r :=
  fun r hx => sep_lift.mpr ⟨hφ, h r hx⟩

theorem imp_junk_emp : ∀ r, emp r → Junk r := fun _ h => junk_emp h

theorem imp_junk_up {Z : Assn} (h : ∀ r, X r → Junk r) : ∀ r, (up Z ⋆ X) r → Junk r :=
  fun _ hx => junk_absorb (sep_mono_right h hx)

theorem imp_junk_one {Z : Assn} : ∀ r, up Z r → Junk r :=
  fun _ hx => junk_absorb (sep_emp.mpr hx |> sep_mono_right fun _ h => junk_emp h)

theorem imp_junk_junk (h : ∀ r, X r → Junk r) : ∀ r, (Junk ⋆ X) r → Junk r := by
  intro r hx
  obtain ⟨r₁, r₂, hd, rfl, ⟨j1, h1⟩, h2⟩ := hx
  obtain ⟨j2, h2⟩ := h _ h2
  exact junk_absorb ⟨r₁, r₂, hd, rfl, h1, ⟨j2, h2⟩⟩

/-- A local update, reordered: the planner's step. -/
theorem eupd_frame_ac {R P' : FAssn} (h : EUpd X Y) (e1 : P = (X ⋆ R)) (e2 : (Y ⋆ R) = P') :
    EUpd P P' := e1 ▸ e2 ▸ h.frame

theorem eupd_ac {P' : FAssn} (h : EUpd X Y) (e1 : P = X) (e2 : Y = P') : EUpd P P' := e1 ▸ e2 ▸ h

end Imp

/-! ## Regions and shares (the planner's local steps) -/

/-- A pointer restated from another pointer of its block (the walk's rebase of a literal pointer
onto the region that holds it, `rebaseLitPtr?`). -/
theorem ptr_eq_add_off_sub {q p : Ptr} (h : q.block = p.block) : q = p.add (q.off - p.off) := by
  cases q; cases p
  simp only [Ptr.add, Ptr.mk.injEq] at h ⊢
  exact ⟨h, by omega⟩

section Plan

variable {p : Ptr} {A S : Nat} {K : BlockKind} {a a' : Nat} {bs bs' : Array Byte}

theorem up_region_split {k : Nat} (hk : k ≤ bs.size) (ha : (A + p.off.toNat + k) % a' = 0) :
    EUpd (up (regionIn p A S K a bs))
      (up (regionIn p A S K a (bs.extract 0 k)) ⋆ up (regionIn (p.add k) A S K a' (bs.extract k bs.size))) :=
  EUpd.of_imp fun _ h => up_regionIn_split hk ha h

theorem up_region_join :
    EUpd (up (regionIn p A S K a bs) ⋆ up (regionIn (p.add bs.size) A S K a' bs'))
      (up (regionIn p A S K a (bs ++ bs'))) :=
  EUpd.of_imp fun _ h => up_regionIn_join rfl h

theorem up_region_weaken (hd : a' ∣ a) :
    EUpd (up (regionIn p A S K a bs)) (up (regionIn p A S K a' bs)) :=
  EUpd.of_imp fun _ h => ⟨Region.regionIn_weaken h.1 hd, h.2⟩

/-- A region at an address that is a multiple of `a'` has alignment `a'`, whatever its label
(`up_region_weaken` where `a'` does not divide it: a part cut at an address the program computed). -/
theorem up_region_realign (ha : (A + p.off.toNat) % a' = 0) :
    EUpd (up (regionIn p A S K a bs)) (up (regionIn p A S K a' bs)) :=
  EUpd.of_imp fun _ h => ⟨⟨ha, h.1.2⟩, h.2⟩

/-- **An empty region** beside a region of its address and kind (which shows that the kind is not a
`const` global's): it owns nothing, so any aligned pointer into a block has one. -/
theorem up_region_empty {q : Ptr} {b : BlockId} (hb : q.block = some b) (h0 : 0 ≤ q.off)
    (ha : (A + q.off.toNat) % a' = 0) :
    EUpd (up (regionIn p A S K a bs)) (up (regionIn q A S K a' #[]) ⋆ up (regionIn p A S K a bs)) :=
  EUpd.of_imp fun _ h => sep_mono_left
    (fun _ he => up_imp (P := Assn.emp) (fun _ (hh : _ = _) => hh ▸ Region.regionIn_empty (by simp [hb]) h0 ha h.1.2.1)
      (up_emp.mpr he))
    (sep_comm (sep_emp.mpr h))

/-- **A region as owned bytes** with its alignment and kind (`@[fsym_view]`: a rule about the
bytes, `Ops.lean`'s `…_bytesAt`). -/
@[fsym_view] theorem regionIn_view :
    EUpd (up (regionIn p A S K a bs))
      (⟪(A + p.off.toNat) % a = 0 ∧ K ≠ .constGlobal⟫ ⋆ up (bytesAt p A S K bs)) :=
  EUpd.of_imp fun _ h => sep_lift.mpr ⟨⟨h.1.1, h.1.2.1⟩, h.1.2.2, h.2⟩

/-- **Owned bytes as a region** again (`@[fsym_view]`: the view a postcondition names). -/
@[fsym_view] theorem regionIn_fold (ha : (A + p.off.toNat) % a = 0) (hK : K ≠ .constGlobal) :
    EUpd (up (bytesAt p A S K bs)) (up (regionIn p A S K a bs)) :=
  EUpd.of_imp fun _ h => ⟨⟨ha, hK, h.1⟩, h.2⟩

variable {b : BlockId} {q : Frac} {k k' : Nat} {t : STag}

theorem share_halves : EUpd (bshare b q k t) (bshare b q.half k t ⋆ bshare b q.half k t) :=
  EUpd.of_imp fun _ h => (bshare_split (Frac.half_pos h.1) (Frac.half_pos h.1)).mp
    (by rw [Frac.half_add_half]; exact h)

theorem share_weaken (h : k' ≤ k) : EUpd (bshare b q k t) (bshare b q k' t) := EUpd.weaken h

theorem share_join {q₂ : Frac} {k₂ : Nat} :
    EUpd (bshare b q k t ⋆ bshare b q₂ k₂ t) (bshare b (q.add q₂) (Max.max k k₂) t) := EUpd.join

/-- **Raise a share's bound** with another share of the block: both at the higher bound, the
fractions unchanged (join, then split back). A grant that grows in place takes its new bound
from the allocator's share of the block. -/
theorem share_raise {q₂ : Frac} {k₂ : Nat} :
    EUpd (bshare b q k t ⋆ bshare b q₂ k₂ t)
      (bshare b q (Max.max k k₂) t ⋆ bshare b q₂ (Max.max k k₂) t) := fun m r rF hh hp hs => by
  obtain ⟨r₁, r₂, -, -, h1, h2⟩ := id hp
  obtain ⟨r', hh', hp'⟩ := EUpd.join m r rF hh hp hs
  exact ⟨r', hh', (bshare_split h1.1 h2.1).mp hp'⟩

/-! The authority over a block's extent (`bauth`; `bext` is the fraction `Frac.one`): untagged
shares go back into it (`EUpd.unlend`) and come out of it (`EUpd.lend`); a share's bound rises up
to the block's size. -/

theorem auth_unlend {S : Nat} {K : BlockKind} {q₁ q₂ : Frac} :
    EUpd (bauth b S K q₁ ⋆ bshare b q₂ k) (bauth b S K (q₁.add q₂)) := EUpd.unlend

theorem auth_lend {S : Nat} {K : BlockKind} {q₁ q₂ : Frac} (hk : k ≤ S) (hq : 0 < q₂.val) :
    EUpd (bauth b S K (q₁.add q₂)) (bauth b S K q₁ ⋆ bshare b q₂ k) := EUpd.lend hk hq

/-- **Raise a share's bound** with the authority of its block: up to the block's size. -/
theorem auth_raise {S : Nat} {K : BlockKind} {q₁ q₂ : Frac} (hk : k' ≤ S) :
    EUpd (bauth b S K q₁ ⋆ bshare b q₂ k) (bauth b S K q₁ ⋆ bshare b q₂ k') := fun m r rF hh hp hs => by
  have hq : 0 < q₂.val := by obtain ⟨_, _, _, _, _, h2⟩ := hp; exact h2.1
  exact (EUpd.unlend.trans (EUpd.lend hk hq)) m r rF hh hp hs

/-- An authority whose fraction is known otherwise. -/
theorem auth_eq {S : Nat} {K : BlockKind} {q₁ q₂ : Frac} (h : q₁ = q₂) :
    bauth b S K q₁ = bauth b S K q₂ := h ▸ rfl

theorem one_half_pos : 0 < Frac.one.half.val := Frac.half_pos (by decide)

theorem frac_pos_of_eq {a c : Frac} (h : a = c) (ha : 0 < a.val) : 0 < c.val := h ▸ ha

/-- **Knowledge from ownership**, as an update: a nonempty region of block `b` whose cells have
the address `A` gives `known b A`. -/
theorem known_of_region {p : Ptr} {A S a : Nat} {K : BlockKind} {bs : Array Byte}
    (hpb : p.block = some b) (hpos : 0 < bs.size) :
    EUpd (up (regionIn p A S K a bs)) (up (regionIn p A S K a bs) ⋆ known b A) := by
  intro m r rF hh hp hs
  obtain ⟨hr, hk, hg⟩ := id hp
  obtain ⟨r', hh', hp'⟩ := known_of_bytesAt hpb hpos m r rF hh ⟨hr.2.2, hk, hg⟩ hs
  exact ⟨r', hh', sep_mono_left (fun _ h => ⟨⟨hr.1, hr.2.1, h.1⟩, h.2⟩) hp'⟩

/-- Knowledge can be forgotten. -/
@[fsym_drop] theorem known_drop {A : Nat} {R : FAssn} : EUpd (known b A ⋆ R) R := by
  rintro m _ rF hh ⟨r₁, r₂, -, rfl, ⟨e1, -, e3⟩, hp⟩ -
  obtain ⟨hd, hm, hkn, hkF, hg⟩ := hh
  simp only [e1, e3, FHeap.empty_union, Ghost.unit_add] at hd hm hg
  exact ⟨r₂, ⟨hd, hm, Know.Sub.right hkn, hkF, hg⟩, hp⟩

theorem ite_pos_eq {c : Prop} [Decidable c] (h : c) (X Y : FAssn) : (if c then X else Y) = X := if_pos h
theorem ite_neg_eq {c : Prop} [Decidable c] (h : ¬c) (X Y : FAssn) : (if c then X else Y) = Y := if_neg h

end Plan

theorem sep_emp_eq' (P : FAssn) : (P ⋆ emp) = P := funext fun _ => propext sep_emp
theorem emp_sep_eq' (P : FAssn) : (emp ⋆ P) = P := by rw [sep_comm_eq]; exact sep_emp_eq' P

theorem atom_eq {X Y : FAssn} (e : X = Y) : EUpd X Y := e ▸ EUpd.of_imp fun _ h => h

/-- A counted atom at zero is nothing: any state holds it (`@[fsym_plan]`, a zero). -/
theorem zero_intro {X P : FAssn} (e : X = emp) : EUpd P (X ⋆ P) := atom_eq (by rw [e, emp_sep_eq'])

/-- A fact of the state of an update goes into the context. -/
theorem eupd_lift_pre {φ : Prop} {R Q : FAssn} (h : φ → EUpd R Q) : EUpd (⟪φ⟫ ⋆ R) Q :=
  fun m r rF hh hp hs => (h (sep_lift.mp hp).1) m r rF hh (sep_lift.mp hp).2 hs

/-- An existential of the state of an update is opened. -/
theorem eupd_ex_pre {β : Type} {F : β → FAssn} {R Q : FAssn} (h : ∀ x, EUpd (F x ⋆ R) Q) :
    EUpd (FAssn.ex F ⋆ R) Q := fun m r rF hh hp hs => by
  obtain ⟨x, hx⟩ := sep_ex.mp hp
  exact h x m r rF hh hx hs

theorem eupd_pre_eq {P P' Q : FAssn} (e : P = P') (h : EUpd P' Q) : EUpd P Q := e ▸ h

/-- A value `n` that the plan of an update determined, written as the term `v` that it is (`refold?`). -/
theorem eupd_at {α : Type} {P : FAssn} {v n : α} {F : α → FAssn} (h : EUpd P (⟪v = n⟫ ⋆ F n)) : EUpd P (F v) :=
  h.trans (EUpd.lift fun e => EUpd.of_imp fun _ hr => e ▸ hr)

theorem ptr_ext' {p q : Ptr} (h1 : p.block = q.block) (h2 : p.off = q.off) : p = q := by
  cases p; cases q; simp_all

/-! ## Simp sets -/

theorem lift_bind {α β : Type} (x : Result α) (g : α → Result β) :
    (StateT.lift (x >>= g) : MemM β) = StateT.lift x >>= fun a => StateT.lift (g a) := by
  funext m
  show ((x >>= g) >>= fun a => pure (a, m)) =
    ((x >>= fun a => pure (a, m)) >>= fun p => (g p.1 >>= fun a => pure (a, p.2)))
  simp only [bind_assoc, pure_bind]

theorem lift_ite {α : Type} {c : Prop} [Decidable c] (x y : Result α) :
    (StateT.lift (if c then x else y) : MemM α) = if c then StateT.lift x else StateT.lift y := by
  split <;> rfl

theorem lift_optPayload_some {α : Type} (a : α) :
    (StateT.lift (optPayload (some a)) : MemM α) = pure a := rfl

theorem run_ite' {σ α : Type} {m : Type → Type} [Monad m] {c : Prop} [Decidable c]
    (x y : StateT σ m α) (s : σ) : (if c then x else y).run s = if c then x.run s else y.run s := by
  split <;> rfl

theorem run_throw' {σ α : Type} (e : Error) (s : σ) : (throw e : StateT σ Result α).run s = throw e := rfl

theorem result_throw_bind {α β : Type} (e : Error) (f : α → Result β) : (throw e : Result α) >>= f = throw e :=
  rfl

attribute [fsym_norm] run_ite' run_throw' result_throw_bind lift_ite lift_optPayload_some Option.elim_none Option.elim_some
  Zig.call StateT.run_monadLift StateT.run_lift liftM monadLift MonadLift.monadLift StateT.run_get StateT.run_modify

/-- A store of `undefined` is the store of its undefined bytes (the byte rules execute it). -/
theorem storeUndef_eq {α : Type} [Enc α] (a : Nat) (p : Ptr) :
    Zig.storeUndef α a p = Zig.storeBytes p a (Array.replicate (Enc.size α) .undef) := rfl

attribute [fsym_norm] storeUndef_eq

/-- `alloc` of a stack block is `allocStack` (the form of generated code), whose rules take a
stack block (`FTriple.allocStack`; `FTriple.alloc` is every other kind). -/
theorem alloc_stack_eq (size align : Nat) : Zig.alloc .stack size align = Zig.allocStack size align :=
  rfl

attribute [fsym_norm] alloc_stack_eq

/-- The payload and the error of an error union whose tag is known. -/
theorem unwrapPayload_ok {α : Type} (v : α) : Zig.unwrapPayload (.ok v : Except ErrName α) = pure v := rfl
theorem unwrapErr_error {α : Type} (e : ErrName) : Zig.unwrapErr (.error e : Except ErrName α) = pure e := rfl

/-- Item `0` of a pointer, the index a `usize` of any width: the pointer (`Norm.elem_zero` at
64 bits). -/
theorem elemOf_zero (p : Ptr) (size : Nat) {w : Nat} : p.elemOf size (0 : BitVec w) = p := by
  simp [Ptr.elemOf, Ptr.add]

attribute [fsym_norm] StateT.run'_eq StateT.run_pure Norm.run_callM Norm.run_callR
  Norm.run_liftM Norm.run_liftR Norm.run_ite Norm.ite_bind Norm.run_throw Norm.throw_bind
  Norm.lift_pure Norm.lift_throw Norm.sub_zero Norm.elem_zero elemOf_zero Ptr.elemOf_64
  Norm.run_get Norm.run_modify
  Norm.add_zero_ptr pure_bind map_pure Norm.beq_true_iff
  bind_pure_unit Zig.isNonErr Zig.isErr Bool.not_false Bool.not_true Bool.false_eq_true
  Norm.isSome_ite Norm.elim_bind unwrapPayload_ok unwrapErr_error

/-! ### Rewrites that keep the instruction names of generated code (P08, residual-air-site)

The translator binds each command's result to `i<id>` (`_i<id>` when unused), the canonical ID
of its AIR instruction. The rewrites of the program normal form that rebind a continuation
(`StateT.run_bind`, `lift_bind`, `bind_assoc`, `bind_map_left`, `map_bind`) are simprocs that give the new
binder the generated name of the continuation that receives its value, so a residual goal's
command keeps its instruction (`Report.record`, `docs/counterexamples.md` §Residual goals) and
the walk's results are named `i<id>`. Each proof is the lemma's; only a binder name differs,
so the rewrite is the lemma's up to α-equivalence. A binder that no generated binder names
keeps the lemma's name: the report then has no instruction, never another one. -/

open Report (instBinder? packsBound)

open Lean Meta Simp in
/-- `e` rewritten by the equation `lem` (from left to right, the match at simp's `instances`
transparency, instance arguments synthesized), the continuation binder of the result
(`x >>= fun _ => …`) named `n` when `n` is a generated instruction binder. -/
def rewriteNaming (lem : Name) (e : Expr) (n : Name) : SimpM Step := do
  let thm ← mkConstWithFreshMVarLevels lem
  let (xs, bis, ty) ← forallMetaTelescopeReducing (← inferType thm)
  let some (_, lhs, rhs) := ty.eq? | return .continue
  unless ← withTransparency .instances (isDefEq lhs e) do return .continue
  for x in xs, bi in bis do
    if bi.isInstImplicit && !(← x.mvarId!.isAssigned) then
      let some inst ← synthInstance? (← inferType x) | return .continue
      unless ← isDefEq x inst do return .continue
  let pf ← instantiateMVars (mkAppN thm xs)
  if pf.hasExprMVar || pf.hasLevelMVar then return .continue
  let rhs ← instantiateMVars rhs
  let rhs := match instBinder? n, rhs with
    | some _, .app f (.lam _ t b bi) =>
      if rhs.isAppOfArity ``Bind.bind 6 then .app f (.lam n t b bi) else rhs
    | _, _ => rhs
  return .visit { expr := rhs, proof? := some pf }

open Lean in
/-- The binder of a continuation `fun n => …` (anonymous otherwise). -/
def contBinder (f : Expr) : Name :=
  match f.consumeMData with
  | .lam n _ _ _ => n
  | _ => .anonymous

open Lean Meta Simp in
/-- `StateT.run (x >>= f) s`: the pair's binder takes `f`'s. -/
simproc [fsym_norm] runBindNaming (StateT.run (_ >>= _) _) := fun e => do
  unless e.isAppOfArity ``StateT.run 5 do return .continue
  let x := (e.getArg! 3).consumeMData
  unless x.isAppOfArity ``Bind.bind 6 do return .continue
  rewriteNaming ``StateT.run_bind e (contBinder (x.getArg! 5))

open Lean Meta Simp in
/-- `StateT.lift (x >>= g)`: the lifted result's binder takes `g`'s. -/
simproc [fsym_norm] liftBindNaming (StateT.lift (_ >>= _)) := fun e => do
  unless e.isAppOfArity ``StateT.lift 5 do return .continue
  let x := (e.getArg! 4).consumeMData
  unless x.isAppOfArity ``Bind.bind 6 do return .continue
  rewriteNaming ``lift_bind e (contBinder (x.getArg! 5))

open Lean Meta Simp in
/-- `(x >>= f) >>= g`: the result of `x` keeps `f`'s generated name, else, when `f` only packs it
with a state (`fun a => pure (a, s)`: a `StateT.run` step), takes `g`'s. A continuation that
drops or recomputes the value (`fun _ => pure (c, s)`) gives no name. -/
simproc [fsym_norm] bindAssocNaming ((_ >>= _) >>= _) := fun e => do
  unless e.isAppOfArity ``Bind.bind 6 do return .continue
  let x := (e.getArg! 4).consumeMData
  unless x.isAppOfArity ``Bind.bind 6 do return .continue
  let f := (x.getArg! 5).consumeMData
  let nf := contBinder f
  let n := match instBinder? nf, f with
    | some _, _ => nf
    | none, .lam _ _ b _ => if packsBound b then contBinder (e.getArg! 5) else .anonymous
    | none, _ => .anonymous
  rewriteNaming ``bind_assoc e n

open Lean Meta Simp in
/-- `(h <$> x) >>= g`: the result of `x` takes `g`'s binder. -/
simproc [fsym_norm] bindMapNaming ((_ <$> _) >>= _) := fun e => do
  unless e.isAppOfArity ``Bind.bind 6 do return .continue
  unless (e.getArg! 4).consumeMData.isAppOfArity ``Functor.map 6 do return .continue
  rewriteNaming ``bind_map_left e (contBinder (e.getArg! 5))

open Lean Meta Simp in
/-- `h <$> (x >>= g)`: the result of `x` keeps `g`'s binder. -/
simproc [fsym_norm] mapBindNaming (_ <$> (_ >>= _)) := fun e => do
  unless e.isAppOfArity ``Functor.map 6 do return .continue
  let x := (e.getArg! 5).consumeMData
  unless x.isAppOfArity ``Bind.bind 6 do return .continue
  rewriteNaming ``map_bind e (contBinder (x.getArg! 5))

theorem add_lit {n : Nat} {a b : BitVec n} {safe : Bool} (h : decide (a.toNat + b.toNat < 2 ^ n) = true) :
    Zig.add false a b safe = pure (a + b) :=
  add_ok (of_decide_eq_true h)
theorem sub_lit {n : Nat} {a b : BitVec n} {safe : Bool} (h : decide (b.toNat ≤ a.toNat) = true) :
    Zig.sub false a b safe = pure (a - b) :=
  sub_ok (of_decide_eq_true h)
theorem mul_lit {n : Nat} {a b : BitVec n} {safe : Bool} (h : decide (a.toNat * b.toNat < 2 ^ n) = true) :
    Zig.mul false a b safe = pure (a * b) :=
  mul_ok (of_decide_eq_true h)

open Lean Meta Simp in
/-- Unsigned `+ - *` of two word literals that does not overflow: its value (`pure (a - b)`,
then evaluated by Lean's `BitVec` simprocs). Generated code computes constants such as
`alignment - 1` at run time. The side condition is decided on the literals. Either form (`safe`,
the last argument) reduces. -/
def reduceLitArithCore (op lem : Name) : Simproc := fun e => do
  unless e.isAppOfArity op 5 do return .continue
  let args := e.getAppArgs
  unless args[1]!.isConstOf ``Bool.false do return .continue
  let some ⟨w, a⟩ ← getBitVecValue? args[2]! | return .continue
  let some ⟨_, b⟩ ← getBitVecValue? args[3]! | return .continue
  let ok := if op == ``Zig.add then a.toNat + b.toNat < 2 ^ w
    else if op == ``Zig.sub then b.toNat ≤ a.toNat
    else a.toNat * b.toNat < 2 ^ w
  unless ok do return .continue
  let f ← mkAppOptM lem #[none, args[2]!, args[3]!, args[4]!]
  let hTy := (← whnfR (← inferType f)).bindingDomain!
  let pf := mkApp f (← mkExpectedTypeHint (← mkEqRefl (mkConst ``Bool.true)) hTy)
  let rhs := (← inferType pf).appArg!
  return .visit { expr := rhs, proof? := some pf }

simproc [fsym_norm] reduceLitAdd (Zig.add false _ _ _) := reduceLitArithCore ``Zig.add ``add_lit
simproc [fsym_norm] reduceLitSub (Zig.sub false _ _ _) := reduceLitArithCore ``Zig.sub ``sub_lit
simproc [fsym_norm] reduceLitMul (Zig.mul false _ _ _) := reduceLitArithCore ``Zig.mul ``mul_lit

theorem intCast_lit {n m : Nat} {s₁ s₂ safe : Bool} {a : BitVec n} (r : BitVec m)
    (h : Zig.intLo s₂ m ≤ Zig.val s₁ a ∧ Zig.val s₁ a ≤ Zig.intHi s₂ m)
    (hr : BitVec.ofInt m (Zig.val s₁ a) = r) :
    Zig.intCast s₁ s₂ m a safe = pure r := by
  simp only [Zig.intCast, if_pos h, hr]
theorem intCast_lit_out {n m : Nat} {s₁ s₂ safe : Bool} {a : BitVec n}
    (h : ¬(Zig.intLo s₂ m ≤ Zig.val s₁ a ∧ Zig.val s₁ a ≤ Zig.intHi s₂ m)) :
    Zig.intCast s₁ s₂ m a safe = throw (.ifSafe safe .overflow) := by
  simp only [Zig.intCast, if_neg h]

open Lean Meta Simp in
/-- The step `e = r` of a closed-word simproc: `r` computed, the equation decided by evaluation
(`of_decide_eq_true rfl`). -/
def litStep (e r : Expr) : MetaM Simp.Step := do
  return .done { expr := r, proof? := some (← mkDecideProof (← mkEq e r)) }

/-- A Boolean literal (`true`, `false`): the signedness arguments of casts and values. -/
def boolLit? (x : Lean.Expr) : Option Bool :=
  if x.isConstOf ``Bool.true then some true else if x.isConstOf ``Bool.false then some false
  else none

open Lean Meta Simp in
/-- A bit count (`Zig.ctz`, `Zig.clz`, `Zig.popcount`) or a truncation (`Zig.trunc`) `f m a` of a
word literal `a` to a literal result width `m`: its value, computed here and decided on the
literal (`litStep`). Generated pure helpers compute constants this way
(`mem_Alignment.fromByteUnits 8`: `ctz`, then `intCast`, then `val`; ledger #21a). -/
def reduceLitWordCore (op : Name) (f : {n : Nat} → (m : Nat) → BitVec n → BitVec m) : Simproc :=
  fun e => do
    unless e.isAppOfArity op 3 do return .continue
    let some ⟨_, a⟩ ← getBitVecValue? e.appArg! | return .continue
    let some m ← getNatValue? (e.getArg! 1) | return .continue
    litStep e (toExpr (f m a))

simproc [fsym_norm, fsym_arith] reduceLitCtz (Zig.ctz _ _) := reduceLitWordCore ``Zig.ctz Zig.ctz
simproc [fsym_norm, fsym_arith] reduceLitClz (Zig.clz _ _) := reduceLitWordCore ``Zig.clz Zig.clz
simproc [fsym_norm, fsym_arith] reduceLitPopcount (Zig.popcount _ _) :=
  reduceLitWordCore ``Zig.popcount Zig.popcount
simproc [fsym_norm, fsym_arith] reduceLitTrunc (Zig.trunc _ _) := reduceLitWordCore ``Zig.trunc Zig.trunc

open Lean Meta Simp in
/-- The value (`Zig.val`) of a word literal with a literal signedness (`litStep`). -/
simproc [fsym_norm, fsym_arith] reduceLitVal (Zig.val _ _) := fun e => do
  unless e.isAppOfArity ``Zig.val 3 do return .continue
  let some ⟨_, a⟩ ← getBitVecValue? e.appArg! | return .continue
  let some s := boolLit? (e.getArg! 1) | return .continue
  litStep e (toExpr (Zig.val s a))

open Lean Meta Simp in
/-- `@intCast` of a word literal to a literal width: `pure` of its value when it fits, else its
`throw` (`intCast_lit`, `intCast_lit_out`; the range decided on the literal). -/
simproc [fsym_norm] reduceLitIntCast (Zig.intCast _ _ _ _ _) := fun e => do
  unless e.isAppOfArity ``Zig.intCast 6 do return .continue
  let args := e.getAppArgs
  let (some s₁, some s₂) := (boolLit? args[1]!, boolLit? args[2]!) | return .continue
  let some m ← getNatValue? args[3]! | return .continue
  let some ⟨_, a⟩ ← getBitVecValue? args[4]! | return .continue
  let v := Zig.val s₁ a
  -- the lemma's side conditions are its own hypotheses' types, each decided on the literal
  let lits := #[none, some args[3]!, some args[1]!, some args[2]!, some args[5]!, some args[4]!]
  let pf ← if Zig.intLo s₂ m ≤ v ∧ v ≤ Zig.intHi s₂ m then do
      let f ← mkAppOptM ``intCast_lit (lits.push (some (toExpr (BitVec.ofInt m v))))
      let .forallE _ hTy (.forallE _ hrTy _ _) _ ← inferType f
        | throwError "reduceLitIntCast: {f} takes no side conditions"
      pure (mkApp2 f (← mkDecideProof hTy) (← mkDecideProof hrTy))
    else do
      let f ← mkAppOptM ``intCast_lit_out lits
      pure (mkApp f (← mkDecideProof (← inferType f).bindingDomain!))
  return .visit { expr := (← inferType pf).appArg!, proof? := some pf }

open Lean Meta Simp in
/-- A field accessor of generated code applied to a structure value (`mem_Alignment.toBits ⟨x⟩`
is `x`): a user definition whose body is a projection of one of its parameters. -/
dsimproc [fsym_norm, fsym_arith] reduceAccessor (_) := fun e => do
  let .const c _ := e.getAppFn | return .continue
  if e.getAppNumArgs == 0 then return .continue
  let env ← getEnv
  if isLibraryConst env c then return .continue
  let some (.defnInfo info) := env.find? c | return .continue
  let isAccessor ← lambdaTelescope info.value fun xs body => do
    let body := body.consumeMData
    if xs.size != e.getAppNumArgs then return false
    match body with
    | .proj _ _ s => return s.isFVar && xs.contains s
    | _ =>
      let .const f _ := body.getAppFn | return false
      let some pi ← getProjectionFnInfo? f | return false
      let some s := body.getAppArgs[pi.numParams]? | return false
      return body.getAppNumArgs == pi.numParams + 1 && s.isFVar && xs.contains s
  unless isAccessor do return .continue
  let some e' ← withTransparency .default (unfoldDefinition? e) | return .continue
  let e' ← withTransparency .default (whnfCore e'.headBeta)
  if e' != e && (e.find? (· == e')).isSome then return .done e'
  return .continue

open Lean Meta Simp in
/-- **A field of a structure value that a user definition builds** (`(B A1 A0).cap` of
`def B … : FBuf := ⟨bufp, 16, …⟩`): the field's value, when the definition evaluates (`whnf`) to
the structure's constructor (ledger #48: `bnd (B A1 A0)` in an entailment's bounds). -/
dsimproc [fsym_norm, fsym_arith] reduceUserProj (_) := fun e => do
  let .const c _ := e.getAppFn | return .continue
  let some info ← getProjectionFnInfo? c | return .continue
  if info.fromClass then return .continue
  let some s := e.getAppArgs[info.numParams]? | return .continue
  let .const d _ := s.getAppFn | return .continue
  let env ← getEnv
  if isLibraryConst env d then return .continue
  let some (.defnInfo _) := env.find? d | return .continue
  let v ← whnfDCached s
  let .const vc _ := v.getAppFn | return .continue
  let some (.ctorInfo ci) := env.find? vc | return .continue
  let some f := v.getAppArgs[ci.numParams + info.i]? | return .continue
  return .visit (mkAppN f (e.getAppArgs.extract (info.numParams + 1) e.getAppNumArgs))

open Lean Meta Simp in
/-- **A generated function evaluated to a constructor** (ledger #37, #40): an application of a
user definition whose value is a constructor of an inductive type that is not a structure (an
enumeration, a union's tag, a loop's `again` test of an exit: `ResetMode.tag .free_all` is
`.free_all`, `again19 .rep19` is `true`). The definition is evaluated (`whnf`) and the result is
kept only if it is a constructor application, so a `match` on it reduces (in a program, in an
assertion's `if`). Definitional: no proof. -/
dsimproc [fsym_norm, fsym_arith] evalUserCtor (_) := fun e => do
  let .const c _ := e.getAppFn | return .continue
  if e.getAppNumArgs == 0 || e.hasLooseBVars then return .continue
  let env ← getEnv
  if isLibraryConst env c then return .continue
  let some (.defnInfo _) := env.find? c | return .continue
  if (← getProjectionFnInfo? c).isSome || isMatcherCore env c || isAuxRecursor env c then return .continue
  if (← isInstance c) then return .continue
  -- the result's type, as stated: an inductive type with several constructors, not a number
  -- (arithmetic, `unfoldUserValue`), not a structure (a record's fields stay folded) and not a
  -- definition over one (`Zig.Result`: a program's value stays `pure v`)
  let ty ← instantiateMVars (← inferType e)
  let .const tn _ := ty.getAppFn | return .continue
  if tn == ``Nat || tn == ``Int then return .continue
  let some (.inductInfo ii) := env.find? tn | return .continue
  if ii.ctors.length < 2 || isStructure env tn then return .continue
  if ← isProp ty then return .continue
  let v ← whnfDCached e
  let .const vc _ := v.getAppFn | return .continue
  let some (.ctorInfo _) := env.find? vc | return .continue
  return .done v

open Lean Meta Simp in
/-- **An equation of values of a generated structure** (a non-exhaustive enum's value and its
named value, `⟨x⟩ = Code.ok` of `def Code.ok : Code := ⟨0⟩`): the equations of their fields
(`x = 0`), when both sides evaluate (`whnf`) to the structure's constructor. The structure's own
`injEq` theorem at the evaluated sides, which are the equation's sides by definition. A library
structure (a pointer, a slice) keeps its equations, and so does a side that is no constructor
value (a variable). -/
simproc [fsym_arith] reduceUserStructEq (@Eq _ _ _) := fun e => do
  let_expr Eq T a b := e | return .continue
  if a.hasLooseBVars || b.hasLooseBVars || a.hasMVar || b.hasMVar then return .continue
  let T ← whnfR T
  let .const tn us := T.getAppFn | return .continue
  let env ← getEnv
  if isLibraryConst env tn || !isStructure env tn then return .continue
  let ctor := getStructureCtor env tn
  let arity := ctor.numParams + ctor.numFields
  let a' ← whnfDCached a
  unless a'.isAppOfArity ctor.name arity do return .continue
  let b' ← whnfDCached b
  unless b'.isAppOfArity ctor.name arity do return .continue
  let inj := mkConst (ctor.name ++ `injEq) us
  unless env.contains (ctor.name ++ `injEq) do return .continue
  let pf := mkAppN inj (T.getAppArgs ++ a'.getAppArgs[ctor.numParams:] ++
    b'.getAppArgs[ctor.numParams:])
  let some (_, _, rhs) := (← inferType pf).eq? | return .continue
  return .visit { expr := rhs, proof? := some (← mkExpectedTypeHint pf (← mkEq e rhs)) }

open Lean Meta Simp in
/-- `enumOf` of a generated enum's `ofInt?` of a value that is not closed: the `ofInt?`
unfolded (any non-library definition there, inlined as a generated call is), so that its cases
are the program's (`enumOf_ite`, `enumOf_some`, `enumOf_none`): a non-exhaustive enum's range
test, which the walk decides or splits. An exhaustive enum's `ofInt?` is a lookup in its tag tree
(`Zig.TagTree.find?`): it stays folded, and no rule takes it (a residual). A closed one evaluates
(`reduceEnumOfLit`, `Wrappers.lean`). Definitional. -/
dsimproc [fsym_norm] unfoldEnumOfUser (Zig.enumOf _ _) := fun e => do
  unless e.isAppOfArity ``Zig.enumOf 3 do return .continue
  let o := e.getAppArgs[1]!
  if !o.hasFVar || o.hasLooseBVars || o.hasMVar then return .continue
  let .const c _ := o.getAppFn | return .continue
  let env ← getEnv
  if isLibraryConst env c then return .continue
  let some (.defnInfo _) := env.find? c | return .continue
  if (← getProjectionFnInfo? c).isSome || isMatcherCore env c then return .continue
  let some o' ← withTransparency .default (unfoldDefinition? o) | return .continue
  let o' := o'.headBeta
  -- (named, not imported: `ZigLean.TagTree` comes with `Auto`)
  if o'.isAppOf `Zig.TagTree.find? then return .continue
  return .visit (mkAppN e.getAppFn (e.getAppArgs.set! 1 o'))

/-- `enumOf` of a value's cases: the cases' `enumOf`s. -/
theorem enumOf_ite {α : Type} {c : Prop} [Decidable c] (a b : Option α) (safe : Bool) :
    Zig.enumOf (if c then a else b) safe = if c then Zig.enumOf a safe else Zig.enumOf b safe := by
  split <;> rfl

/-- `enumOf` of a named value is that value; of none, the error of an unnamed value. -/
theorem enumOf_some {α : Type} (a : α) (safe : Bool) : Zig.enumOf (some a) safe = pure a := rfl
theorem enumOf_none {α : Type} (safe : Bool) :
    Zig.enumOf (none : Option α) safe = throw (.ifSafe safe .panic) := rfl

attribute [fsym_norm] enumOf_ite enumOf_some enumOf_none

/-! ## Facts about byte arrays (`keepsPrefix` of `resizePost`/`remapPost`) -/

theorem kp_refl (bs : Array Byte) : keepsPrefix bs bs := rfl

theorem kp_extract (bs : Array Byte) (n : Nat) : keepsPrefix bs (bs.extract 0 n) := by
  unfold keepsPrefix; simp only [Array.extract_extract, Nat.zero_add, Array.size_extract]
  congr 1; omega

theorem kp_append (bs t : Array Byte) : keepsPrefix bs (bs ++ t) := by
  unfold keepsPrefix
  rw [Array.extract_append_left]
  simp only [Array.size_append, Array.extract_size]
  exact (Array.extract_eq_self_of_le (by omega)).symm

theorem kp_extract_append (bs t : Array Byte) (n : Nat) : keepsPrefix bs ((bs ++ t).extract 0 n) := by
  unfold keepsPrefix
  apply Array.ext
  · simp only [Array.size_extract, Array.size_append]; omega
  · intro i h1 h2
    simp only [Array.size_extract, Array.size_append] at h1 h2
    simp only [Array.getElem_extract, Nat.zero_add]
    rw [Array.getElem_append_left (by omega)]

theorem kp_extract_append_append (bs t u : Array Byte) (n : Nat) :
    keepsPrefix bs ((bs ++ t ++ u).extract 0 n) := by
  rw [Array.append_assoc]; exact kp_extract_append bs (t ++ u) n

/-- A prefix of a prefix of `bs ++ t` keeps `bs`'s prefix. -/
theorem kp_extract_extract_append (bs t : Array Byte) (m n : Nat) :
    keepsPrefix bs (((bs ++ t).extract 0 m).extract 0 n) := by
  rw [Array.extract_extract]; simp only [Nat.zero_add]
  exact kp_extract_append bs t (Nat.min n m)

end Zig.Auto

/-- Library facts that are not arithmetic; extend with `macro_rules`. -/
syntax "fsym_fact" : tactic
macro_rules
  | `(tactic| fsym_fact) => `(tactic| first
      | with_reducible exact Zig.Auto.kp_refl _
      | with_reducible exact Zig.Auto.kp_extract _ _
      | with_reducible exact Zig.Auto.kp_append _ _
      | with_reducible exact Zig.Auto.kp_extract_append _ _ _
      | with_reducible exact Zig.Auto.kp_extract_extract_append _ _ _ _
      | with_reducible exact Zig.Auto.kp_extract_append_append _ _ _ _
      | with_reducible exact Zig.Frac.half_add_half _
      | with_reducible exact Zig.Auto.one_half_pos
      | with_reducible assumption
      | (apply Eq.symm; with_reducible assumption))
