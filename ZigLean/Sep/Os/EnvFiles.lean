import ZigLean.Sep.Iface.FileIface
import ZigLean.Sep.Os.EnvHostThread

/-!
# The open files of the host: one token per file (premises ENV-01, ENV-03)

The contracts of `std.Io`'s file slots (`FileIface.lean`) give a client one resource per open file
(`Open f l`, with the file's log `l`) next to the implementation's shared part `R`. The host rules
(`EnvHost.lean`) have one resource for the whole host, `hostOwn H`. This module connects the two,
for every implementation whose files are the host's handles:

* `hostFiles errs γ` (the shared part `R`) holds the host, whatever it is, with ENV-01's contract,
  and the authority of a ledger `γ` (`gauth`) whose grants are the files.
* `openFile γ fd l` is the token of the open descriptor `fd`: the host has it open, no other token
  names it, and `l` is what the host's event log records for it since it was opened
  (`fileLog`). `closedFile γ fd l` is what a close leaves: the event log has the close, and `l` is
  what it records for the descriptor up to there.
* **`close_hostFiles`**: `os.linux.close` of an open file takes its token and gives the closed one.
  The other files keep their tokens: ENV-01 says that a close leaves the other handles open
  (`closeFrame`).
* `hostOwn_files`: a program that holds the host shares it as `hostFiles` and one token for each
  handle that is open.

A token names its descriptor by a grant id of the ledger and not by the descriptor, so a closed
file's token says nothing about a later file with the same number.
-/

namespace Zig

namespace Env

/-- What one event does to the log of the handle `h`: a write and a read append their bytes, and
after a close the handle's next log starts empty. -/
def fileStep (h : Handle) (l : FileLog) : Event → FileLog
  | .wrote h' b => if h' = h then { l with wrote := l.wrote ++ b } else l
  | .received h' b => if h' = h then { l with read := l.read ++ b } else l
  | .closed h' => if h' = h then {} else l
  | .failed _ _ | .called _ => l

/-- What the events `evs` record for the handle `h` since it was last closed. -/
def fileLog (h : Handle) (evs : List Event) : FileLog := evs.foldl (fileStep h) {}

theorem fileLog_append (h : Handle) (evs : List Event) (e : Event) :
    fileLog h (evs ++ [e]) = fileStep h (fileLog h evs) e := by simp [fileLog]

/-- The events have a close of `h`, up to which they record `l` for it. -/
def ClosedWith (h : Handle) (l : FileLog) (evs : List Event) : Prop :=
  ∃ a b, evs = a ++ .closed h :: b ∧ fileLog h a = l

theorem ClosedWith.append {h : Handle} {l : FileLog} {evs : List Event} (hc : ClosedWith h l evs)
    (es : List Event) : ClosedWith h l (evs ++ es) := by
  obtain ⟨a, b, rfl, hl⟩ := hc
  exact ⟨a, b ++ es, by simp, hl⟩

/-! ## A file's state as a grant of a ledger -/

/-- A byte string as a number (base 256, digits 1 to 256). -/
def codeBytes : List UInt8 → Nat
  | [] => 0
  | b :: bs => codeBytes bs * 256 + b.toNat + 1

theorem codeBytes_inj : ∀ {bs cs : List UInt8}, codeBytes bs = codeBytes cs → bs = cs
  | [], [], _ => rfl
  | [], _ :: _, h => by simp only [codeBytes] at h; omega
  | _ :: _, [], h => by simp only [codeBytes] at h; omega
  | b :: bs, c :: cs, h => by
    simp only [codeBytes] at h
    have hb := b.toNat_lt
    have hc := c.toNat_lt
    rw [codeBytes_inj (show codeBytes bs = codeBytes cs by omega),
      UInt8.toNat_inj.mp (show b.toNat = c.toNat by omega)]

/-- The state of a file as a grant (`GRegion`, the one kind of data a ledger's token carries): is it
open, its handle and its log. No byte of memory is meant. -/
def fileGrant (isOpen : Bool) (h : Handle) (l : FileLog) : GRegion :=
  (⟨some h, isOpen.toNat⟩, codeBytes l.wrote, Frac.zero, codeBytes l.read, .heap, Frac.zero)

theorem fileGrant_inj {o o' : Bool} {h h' : Handle} {l l' : FileLog}
    (e : fileGrant o h l = fileGrant o' h' l') : o = o' ∧ h = h' ∧ l = l' := by
  simp only [fileGrant, Prod.mk.injEq, Ptr.mk.injEq, Option.some.injEq] at e
  obtain ⟨⟨rfl, ho⟩, hw, -, hr, -⟩ := e
  refine ⟨by cases o <;> cases o' <;> simp_all, rfl, ?_⟩
  cases l; cases l'
  simp only at hw hr
  rw [codeBytes_inj hw, codeBytes_inj hr]

/-- The grants `M` describe files of the host `H`: an open one is open in the host, under one grant
only, with the log that the host's events record; a closed one was closed with its log. -/
structure FilesOf (H : Host) (M : GMap) : Prop where
  isOpen : ∀ {i h l}, M i = some (fileGrant true h l) →
    H.ops.isOpen H.env h = true ∧ fileLog h H.log = l
  one : ∀ {i j h l l'}, M i = some (fileGrant true h l) → M j = some (fileGrant true h l') → i = j
  closed : ∀ {i h l}, M i = some (fileGrant false h l) → ClosedWith h l H.log

theorem FilesOf.empty (H : Host) : FilesOf H GMap.empty where
  isOpen h := nomatch h
  one h := nomatch h
  closed h := nomatch h

/-- One more open file of the host, which no grant names as open. -/
theorem FilesOf.add {H : Host} {M : GMap} (hf : FilesOf H M) {i : Nat} {h : Handle}
    (ho : H.ops.isOpen H.env h = true) (hn : ∀ j l, M j ≠ some (fileGrant true h l)) :
    FilesOf H (M.set i (some (fileGrant true h (fileLog h H.log)))) := by
  refine ⟨fun {j h' l'} hj => ?_, fun {j k h' l' l''} hj hk => ?_, fun {j h' l'} hj => ?_⟩
  · by_cases hji : j = i
    · subst hji
      rw [GMap.set_same] at hj
      obtain ⟨-, rfl, rfl⟩ := fileGrant_inj (Option.some.inj hj)
      exact ⟨ho, rfl⟩
    · rw [GMap.set_ne _ _ hji] at hj; exact hf.isOpen hj
  · by_cases hji : j = i <;> by_cases hki : k = i
    · rw [hji, hki]
    · subst hji
      rw [GMap.set_same] at hj; rw [GMap.set_ne _ _ hki] at hk
      obtain ⟨-, rfl, -⟩ := fileGrant_inj (Option.some.inj hj)
      exact absurd hk (hn k l'')
    · subst hki
      rw [GMap.set_same] at hk; rw [GMap.set_ne _ _ hji] at hj
      obtain ⟨-, rfl, -⟩ := fileGrant_inj (Option.some.inj hk)
      exact absurd hj (hn j l')
    · rw [GMap.set_ne _ _ hji] at hj; rw [GMap.set_ne _ _ hki] at hk; exact hf.one hj hk
  · by_cases hji : j = i
    · subst hji
      rw [GMap.set_same] at hj
      cases (fileGrant_inj (Option.some.inj hj)).1
    · rw [GMap.set_ne _ _ hji] at hj; exact hf.closed hj

/-- **A close of an open file**: its grant becomes the closed one, the others stay. -/
theorem FilesOf.close {H : Host} {errs : List IoError} (hC : Contract H.ops errs) {M : GMap}
    (hf : FilesOf H M) {i : Nat} {h : Handle} {l : FileLog} (hi : M i = some (fileGrant true h l)) :
    FilesOf (H.afterClose h) (M.set i (some (fileGrant false h l))) := by
  have other : ∀ {j h' l'}, j ≠ i → M j = some (fileGrant true h' l') → h' ≠ h := by
    rintro j h' l' hj hj' rfl; exact hj (hf.one hj' hi)
  refine ⟨fun {j h' l'} hj => ?_, fun {j k h' l' l''} hj hk => ?_, fun {j h' l'} hj => ?_⟩
  · by_cases hji : j = i
    · subst hji
      rw [GMap.set_same] at hj
      cases (fileGrant_inj (Option.some.inj hj)).1
    · rw [GMap.set_ne _ _ hji] at hj
      have hne := other hji hj
      obtain ⟨ho, hl⟩ := hf.isOpen hj
      refine ⟨(hC.closeFrame H.env h h' hne).trans ho, ?_⟩
      show fileLog h' (H.log ++ [.closed h]) = l'
      rw [fileLog_append, hl]
      exact if_neg (Ne.symm hne)
  · by_cases hji : j = i
    · subst hji
      rw [GMap.set_same] at hj
      cases (fileGrant_inj (Option.some.inj hj)).1
    by_cases hki : k = i
    · subst hki
      rw [GMap.set_same] at hk
      cases (fileGrant_inj (Option.some.inj hk)).1
    rw [GMap.set_ne _ _ hji] at hj; rw [GMap.set_ne _ _ hki] at hk; exact hf.one hj hk
  · by_cases hji : j = i
    · subst hji
      rw [GMap.set_same] at hj
      obtain ⟨-, rfl, rfl⟩ := fileGrant_inj (Option.some.inj hj)
      exact ⟨H.log, [], rfl, (hf.isOpen hi).2⟩
    · rw [GMap.set_ne _ _ hji] at hj; exact (hf.closed hj).append _

/-- **A request on the handle `h`** took the host from `H` to `H'`: ENV-01's contract holds after it,
the same handles are open, and the events record nothing new for another handle. -/
structure FileRequest (errs : List IoError) (h : Handle) (H H' : Host) : Prop where
  contract : Contract H'.ops errs
  isOpen : ∀ h', H'.ops.isOpen H'.env h' = H.ops.isOpen H.env h'
  other : ∀ h', h' ≠ h → fileLog h' H'.log = fileLog h' H.log
  events : ∃ es, H'.log = H.log ++ es

theorem FileRequest.refl {errs : List IoError} {h : Handle} {H : Host} (hC : Contract H.ops errs) :
    FileRequest errs h H H := ⟨hC, fun _ => rfl, fun _ _ => rfl, [], (List.append_nil _).symm⟩

/-- A request with one event `e` of the handle `h`. -/
theorem FileRequest.of_event {errs : List IoError} {h : Handle} {H H' : Host} {e : Event}
    (hC : Contract H.ops errs) (hops : H'.ops = H.ops)
    (hopen : ∀ h', H.ops.isOpen H'.env h' = H.ops.isOpen H.env h') (hlog : H'.log = H.log ++ [e])
    (he : ∀ h', h' ≠ h → ∀ l, fileStep h' l e = l) : FileRequest errs h H H' :=
  ⟨hops ▸ hC, fun h' => by rw [hops]; exact hopen h', fun h' hne => by
    rw [hlog, fileLog_append, he h' hne], [e], hlog⟩

/-- **A request on an open file**: its grant takes the new log, the others stay. -/
theorem FilesOf.request {errs : List IoError} {H H' : Host} {M : GMap} (hf : FilesOf H M) {i : Nat}
    {h : Handle} {l : FileLog} (hi : M i = some (fileGrant true h l)) (hr : FileRequest errs h H H') :
    FilesOf H' (M.set i (some (fileGrant true h (fileLog h H'.log)))) := by
  have other : ∀ {j h' l'}, j ≠ i → M j = some (fileGrant true h' l') → h' ≠ h := by
    rintro j h' l' hj hj' rfl; exact hj (hf.one hj' hi)
  refine ⟨fun {j h' l'} hj => ?_, fun {j k h' l' l''} hj hk => ?_, fun {j h' l'} hj => ?_⟩
  · by_cases hji : j = i
    · subst hji
      rw [GMap.set_same] at hj
      obtain ⟨-, rfl, rfl⟩ := fileGrant_inj (Option.some.inj hj)
      exact ⟨(hr.isOpen _).trans (hf.isOpen hi).1, rfl⟩
    · rw [GMap.set_ne _ _ hji] at hj
      obtain ⟨ho, hl⟩ := hf.isOpen hj
      exact ⟨(hr.isOpen _).trans ho, (hr.other _ (other hji hj)).trans hl⟩
  · by_cases hji : j = i <;> by_cases hki : k = i
    · rw [hji, hki]
    · subst hji
      rw [GMap.set_same] at hj; rw [GMap.set_ne _ _ hki] at hk
      obtain ⟨-, rfl, -⟩ := fileGrant_inj (Option.some.inj hj)
      exact absurd rfl (other hki hk)
    · subst hki
      rw [GMap.set_same] at hk; rw [GMap.set_ne _ _ hji] at hj
      obtain ⟨-, rfl, -⟩ := fileGrant_inj (Option.some.inj hk)
      exact absurd rfl (other hji hj)
    · rw [GMap.set_ne _ _ hji] at hj; rw [GMap.set_ne _ _ hki] at hk; exact hf.one hj hk
  · by_cases hji : j = i
    · subst hji
      rw [GMap.set_same] at hj
      cases (fileGrant_inj (Option.some.inj hj)).1
    · rw [GMap.set_ne _ _ hji] at hj
      obtain ⟨es, he⟩ := hr.events
      exact he ▸ (hf.closed hj).append es

end Env

open FAssn Env Env.Linux

/-- **The host shared between its files**: some host that meets ENV-01's contract with the errors
`errs`, and the ledger `γ` of its files. -/
def hostFiles (errs : List IoError) (γ : Nat) : FAssn :=
  FAssn.ex fun H : Host => FAssn.ex fun M : GMap =>
    ⟪Contract H.ops errs ∧ FilesOf H M⟫ ⋆ (hostOwn H ⋆ gauth γ 0 M)

/-- **The open file `fd`**, with the log `l`. -/
def openFile (γ : Nat) (fd : BitVec 32) (l : FileLog) : FAssn :=
  FAssn.ex fun h : Handle => FAssn.ex fun i : Nat =>
    ⟪handle? fd = some h⟫ ⋆ gfrag γ 0 i (fileGrant true h l)

/-- **The closed file `fd`**, which had the log `l`. -/
def closedFile (γ : Nat) (fd : BitVec 32) (l : FileLog) : FAssn :=
  FAssn.ex fun h : Handle => FAssn.ex fun i : Nat =>
    ⟪handle? fd = some h⟫ ⋆ gfrag γ 0 i (fileGrant false h l)

-- The rules below speak of these assertions only; `fsym` keeps them closed.
attribute [fsym_atom] hostFiles openFile closedFile

variable {errs : List IoError} {γ : Nat} {fd : BitVec 32} {l : FileLog}

/-- What the shared part and a file's token say together: the host, with the file open in it. -/
theorem hostFiles_openFile {m : Mem} {r rF : Res} (hh : Holds m r rF)
    (hp : (hostFiles errs γ ⋆ openFile γ fd l) r) :
    ∃ (H : Host) (M : GMap) (h : Handle) (i : Nat), Contract H.ops errs ∧ FilesOf H M ∧
      handle? fd = some h ∧ M i = some (fileGrant true h l) ∧
      (hostOwn H ⋆ (gauth γ 0 M ⋆ gfrag γ 0 i (fileGrant true h l))) r := by
  obtain ⟨H, hp⟩ := sep_ex.mp hp
  obtain ⟨M, hp⟩ := sep_ex.mp hp
  obtain ⟨⟨hC, hf⟩, hp⟩ := sep_lift.mp (sep_assoc hp)
  obtain ⟨h, hp⟩ := sep_ex.mp (sep_comm hp)
  obtain ⟨i, hp⟩ := sep_ex.mp hp
  obtain ⟨hfd, hp⟩ := sep_lift.mp (sep_assoc hp)
  have hp := sep_assoc (sep_comm hp)
  obtain ⟨r₁, r₂, -, rfl, h1, -⟩ := sep_comm hp
  exact ⟨H, M, h, i, hC, hf, hfd, gfrag_mem h1 (Ghost.Ok.assoc.mp hh.ghost.1), hp⟩

/-- **`close` of an open file**: the call returns 0, the file's token becomes the closed one, and
every other file keeps its own. -/
theorem FTotalTriple.close_hostFiles :
    FTotalTriple (hostFiles errs γ ⋆ openFile γ fd l) (Env.Linux.close fd)
      (fun v => ⟪v = 0⟫ ⋆ (hostFiles errs γ ⋆ closedFile γ fd l)) := by
  refine FTotalTriple.eupd (P' := FAssn.ex fun H : Host => FAssn.ex fun M : GMap =>
    FAssn.ex fun h : Handle => FAssn.ex fun i : Nat =>
      ⟪Contract H.ops errs ∧ FilesOf H M ∧ handle? fd = some h ∧
        M i = some (fileGrant true h l)⟫ ⋆
      (hostOwn H ⋆ (gauth γ 0 M ⋆ gfrag γ 0 i (fileGrant true h l)))) (fun m r rF hh hp _ => ?_) ?_
  · obtain ⟨H, M, h, i, hC, hf, hfd, hi, hp⟩ := hostFiles_openFile hh hp
    exact ⟨r, hh, H, M, h, i, sep_lift.mpr ⟨⟨hC, hf, hfd, hi⟩, hp⟩⟩
  refine .ex fun H => .ex fun M => .ex fun h => .ex fun i => .lift fun ⟨hC, hf, hfd, hi⟩ => ?_
  refine ((FTotalTriple.close_hostOwn hfd (hf.isOpen hi).1).frame).eupd_post fun v => ?_
  refine EUpd.trans (EUpd.of_imp fun _ hq => sep_assoc hq) (EUpd.trans (EUpd.frameL (EUpd.frameL
    (EUpd.of_upd (Upd.reassign (fileGrant false h l))))) (EUpd.of_imp fun r hq => ?_))
  obtain ⟨hv, hq⟩ := sep_lift.mp hq
  refine sep_lift.mpr ⟨hv, sep_ex.mpr ⟨H.afterClose h, sep_ex.mpr ⟨_, sep_assoc'
    (sep_lift.mpr ⟨⟨hC, hf.close hC hi⟩, ?_⟩)⟩⟩⟩
  exact sep_mono_right (fun _ hq => ⟨h, i, sep_lift.mpr ⟨hfd, hq⟩⟩) (sep_assoc' hq)

/-- **`close` of an open file is local** to the thread that holds the shared part and the token. -/
@[fsym_provider] theorem ThreadLocal.close_hostFiles {P : FAssn} (hw : Within (hostFiles errs γ) P)
    (ho : Within (openFile γ fd l) P) : ThreadLocal P (Env.Linux.close fd) := by
  intro m r rF hh hp hc hr
  obtain ⟨R, hR⟩ := hw r hp
  obtain ⟨H, hR⟩ := sep_ex.mp hR
  obtain ⟨M, hR⟩ := sep_ex.mp hR
  obtain ⟨⟨-, hf⟩, hR⟩ := sep_lift.mp (sep_assoc hR)
  obtain ⟨R', hF⟩ := ho r hp
  obtain ⟨h, hF⟩ := sep_ex.mp hF
  obtain ⟨i, hF⟩ := sep_ex.mp hF
  obtain ⟨hfd, hF⟩ := sep_lift.mp (sep_assoc hF)
  -- the ledger's cell of the thread's part has the authority and the token
  have hA : 0 < (r.gh.led γ).auth (0, M, none) := by
    obtain ⟨r₁, r₂, -, rfl, ⟨r₃, r₄, -, rfl, -, h4⟩, -⟩ := hR
    simp only [Ghost.add, GCell.add, h4.2.2, Ghost.at, GCell.auth1, ↓reduceIte]; omega
  have hT : 0 < (r.gh.led γ).frag (0, i, fileGrant true h l) := by
    obtain ⟨r₁, r₂, -, rfl, h1, -⟩ := hF
    simp only [Ghost.add, GCell.add, h1.2.2, Ghost.at, GCell.frag1, ↓reduceIte]; omega
  have hi : M i = some (fileGrant true h l) := by
    rcases hh.ghost.1.1.1 γ with h0 | ⟨e, M', p, -, h1, h2, -⟩
    · have := h0 (0, M, none); simp only [Ghost.add, GCell.add] at this; omega
    · have he : (0, M, none) = (e, M', p) := Classical.byContradiction fun hne => by
        have := h1 _ hne; simp only [Ghost.add, GCell.add] at this; omega
      cases he
      exact (h2 i _).2 (by simp only [Ghost.add, GCell.add]; omega)
  exact ThreadLocal.env_close (P := fun r' => r' = r) (fun _ e => ⟨_, e ▸ sep_assoc hR⟩) hfd
    (hf.isOpen hi).1 m r rF hh rfl hc hr

attribute [fsym] FTotalTriple.close_hostFiles

/-- The parts of `hostFiles_openFile` beside another assertion `P`. -/
private theorem hostFiles_openFile_sep {P : FAssn} {m : Mem} {r rF : Res} (hh : Holds m r rF)
    (hp : ((hostFiles errs γ ⋆ openFile γ fd l) ⋆ P) r) :
    ∃ (H : Host) (M : GMap) (h : Handle) (i : Nat), (Contract H.ops errs ∧ FilesOf H M ∧
      handle? fd = some h ∧ M i = some (fileGrant true h l)) ∧
      ((hostOwn H ⋆ P) ⋆ (gauth γ 0 M ⋆ gfrag γ 0 i (fileGrant true h l))) r := by
  obtain ⟨r₁, r₂, hd, rfl, h1, h2⟩ := hp
  obtain ⟨H, M, h, i, hC, hf, hfd, hi, hq⟩ := hostFiles_openFile (Holds.split hd hh) h1
  refine ⟨H, M, h, i, ⟨hC, hf, hfd, hi⟩, ?_⟩
  have hq : ((hostOwn H ⋆ (gauth γ 0 M ⋆ gfrag γ 0 i (fileGrant true h l))) ⋆ P) _ :=
    ⟨r₁, r₂, hd, rfl, hq, h2⟩
  have e : ((hostOwn H ⋆ (gauth γ 0 M ⋆ gfrag γ 0 i (fileGrant true h l))) ⋆ P) =
      ((hostOwn H ⋆ P) ⋆ (gauth γ 0 M ⋆ gfrag γ 0 i (fileGrant true h l))) := by ac_rfl
  exact (congrFun e _).mp hq

/-- **A request on an open file of the shared host**, from its rule on the host itself: the rule holds
for every host that meets ENV-01's contract and has the file open with the log `l`, and it leaves a
host that a request on this handle may leave (`FileRequest`). The file's token takes the new log. -/
theorem FTotalTriple.of_hostFiles {α : Type} {cmd : MemM α} {P : FAssn} {Q : α → FileLog → FAssn}
    (h : ∀ (H : Host) (h : Handle), Contract H.ops errs → handle? fd = some h →
      H.ops.isOpen H.env h = true → fileLog h H.log = l →
      FTotalTriple (hostOwn H ⋆ P) cmd (fun v => FAssn.ex fun H' : Host =>
        ⟪FileRequest errs h H H'⟫ ⋆ (hostOwn H' ⋆ Q v (fileLog h H'.log)))) :
    FTotalTriple ((hostFiles errs γ ⋆ openFile γ fd l) ⋆ P) cmd
      (fun v => FAssn.ex fun l' : FileLog => (hostFiles errs γ ⋆ openFile γ fd l') ⋆ Q v l') := by
  refine FTotalTriple.eupd (P' := FAssn.ex fun H : Host => FAssn.ex fun M : GMap =>
    FAssn.ex fun h : Handle => FAssn.ex fun i : Nat =>
      ⟪Contract H.ops errs ∧ FilesOf H M ∧ handle? fd = some h ∧
        M i = some (fileGrant true h l)⟫ ⋆
      ((hostOwn H ⋆ P) ⋆ (gauth γ 0 M ⋆ gfrag γ 0 i (fileGrant true h l)))) (fun m r rF hh hp _ => ?_) ?_
  · obtain ⟨H, M, h, i, hφ, hp⟩ := hostFiles_openFile_sep hh hp
    exact ⟨r, hh, H, M, h, i, sep_lift.mpr ⟨hφ, hp⟩⟩
  refine .ex fun H => .ex fun M => .ex fun h' => .ex fun i => .lift fun ⟨hC, hf, hfd, hi⟩ => ?_
  obtain ⟨ho, hl⟩ := hf.isOpen hi
  refine ((h H h' hC hfd ho hl).frame).eupd_post fun v => EUpd.ex fun H' => ?_
  refine EUpd.trans (EUpd.of_imp fun _ hq => sep_assoc hq) (EUpd.lift fun hr => ?_)
  refine EUpd.trans (EUpd.frameL (EUpd.of_upd (Upd.reassign (fileGrant true h' (fileLog h' H'.log)))))
    (EUpd.of_imp fun r hq => ⟨fileLog h' H'.log, ?_⟩)
  have e : ∀ A B C D : FAssn, ((A ⋆ B) ⋆ (C ⋆ D)) = (((A ⋆ C) ⋆ D) ⋆ B) := fun _ _ _ _ => by ac_rfl
  exact sep_mono_left (fun _ hq => sep_mono
    (fun _ hq => ⟨H', _, sep_lift.mpr ⟨⟨hr.contract, hf.request hi hr⟩, hq⟩⟩)
    (fun _ hq => ⟨h', i, sep_lift.mpr ⟨hfd, hq⟩⟩) hq) ((congrFun (e _ _ _ _) r).mp hq)

/-- **A request on an open file of the shared host is local** to the thread that holds the shared part,
the token and `P`, when it is local to a thread that holds the host itself and `P`. -/
theorem ThreadLocal.of_hostFiles {α : Type} {cmd : MemM α} {P : FAssn}
    (h : ∀ (H : Host) (h : Handle), Contract H.ops errs → handle? fd = some h →
      H.ops.isOpen H.env h = true → fileLog h H.log = l → ThreadLocal (hostOwn H ⋆ P) cmd) :
    ThreadLocal ((hostFiles errs γ ⋆ openFile γ fd l) ⋆ P) cmd := by
  intro m r rF hh hp hc hr
  obtain ⟨H, M, h', i, ⟨hC, hf, hfd, hi⟩, hp⟩ := hostFiles_openFile_sep hh hp
  exact (h H h' hC hfd (hf.isOpen hi).1 (hf.isOpen hi).2).frame m r rF hh hp hc hr

/-! ## The start: a program that holds the host shares it -/

/-- The nonnegative descriptors `fds`, all open and different. -/
def OpenFds (H : Host) (fds : List (BitVec 32)) : Prop :=
  fds.Nodup ∧ ∀ fd ∈ fds, 0 ≤ fd.toInt ∧ H.ops.isOpen H.env fd.toNat = true

/-- One token for each descriptor of `fds`, with what the host's events record for it. -/
def openFiles (γ : Nat) (H : Host) (fds : List (BitVec 32)) : FAssn :=
  eachFile (openFile γ) (fds.map fun fd => (fd, fileLog fd.toNat H.log))

/-- The tokens of `fds`, of a ledger that names none of them as open. -/
private theorem issue_files {H : Host} (hC : Contract H.ops errs) :
    ∀ {fds : List (BitVec 32)} {M : GMap}, OpenFds H fds → FilesOf H M → M.Fin →
      (∀ fd ∈ fds, ∀ j l, M j ≠ some (fileGrant true fd.toNat l)) →
      EUpd (hostOwn H ⋆ gauth γ 0 M) (hostFiles errs γ ⋆ openFiles γ H fds)
  | [], M, _, hf, _, _ => EUpd.of_imp fun _ h =>
    sep_emp.mpr ⟨H, M, sep_lift.mpr ⟨⟨hC, hf⟩, h⟩⟩
  | fd :: fds, M, ⟨hnd, ho⟩, hf, hfin, hn => by
    obtain ⟨i, hi⟩ := hfin.fresh
    obtain ⟨h0, ho'⟩ := ho fd (List.mem_cons_self ..)
    obtain ⟨hnfd, hnd⟩ := List.nodup_cons.mp hnd
    have ih := issue_files hC (fds := fds)
      (M := M.set i (some (fileGrant true fd.toNat (fileLog fd.toNat H.log))))
      ⟨hnd, fun x hx => ho x (List.mem_cons_of_mem _ hx)⟩
      (hf.add ho' (hn fd (List.mem_cons_self ..))) (hfin.set _ _) fun x hx j l hj => by
        by_cases hji : j = i
        · subst hji
          rw [GMap.set_same] at hj
          have := (fileGrant_inj (Option.some.inj hj)).2.1
          exact hnfd (BitVec.eq_of_toNat_eq this ▸ hx)
        · rw [GMap.set_ne _ _ hji] at hj
          exact hn x (List.mem_cons_of_mem _ hx) j l hj
    refine EUpd.trans (EUpd.frameL (EUpd.of_upd (Upd.issue
      (fileGrant true fd.toNat (fileLog fd.toNat H.log)) hi))) (EUpd.trans
        (EUpd.of_imp fun _ h => sep_assoc' h) (EUpd.trans (EUpd.frame ih)
          (EUpd.of_imp fun r h => ?_)))
    have hfd : handle? fd = some fd.toNat := if_neg (by omega)
    exact sep_mono_right (fun _ h => sep_mono_left
      (fun _ h => ⟨fd.toNat, i, sep_lift.mpr ⟨hfd, h⟩⟩) (sep_comm h)) (sep_assoc h)

/-- **The start**: a program that holds a host with ENV-01's contract can share it between the
descriptors `fds` that are open in it. -/
theorem hostOwn_files {H : Host} (hC : Contract H.ops errs) {fds : List (BitVec 32)}
    (ho : OpenFds H fds) :
    EUpd (hostOwn H) (FAssn.ex fun γ => hostFiles errs γ ⋆ openFiles γ H fds) := by
  refine EUpd.trans (EUpd.of_imp fun _ h => sep_emp.mpr h) (EUpd.trans
    (EUpd.frameL (EUpd.of_upd (Upd.alloc none))) (EUpd.trans (EUpd.of_imp fun _ h => sep_comm h)
      (EUpd.ex fun γ => EUpd.trans (EUpd.of_imp fun _ h => sep_assoc' (sep_comm h))
        (EUpd.trans EUpd.dropEp (EUpd.trans (issue_files hC ho (.empty H) GMap.empty_fin
          fun _ _ _ _ h => nomatch h) (EUpd.of_imp fun _ h => ⟨γ, h⟩))))))

end Zig
