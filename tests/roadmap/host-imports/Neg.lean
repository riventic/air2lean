import HostProofs

/-!
# What ENV-04 does not say

Two hosts that both meet ENV-04's sentence on `boxhub_panic`: `recording` returns from every call
(the browser workers of our production client), `throwing` ends the activation in `boxhub_panic` (its
test hosts). With them, and with a host that meets no sentence at all, each other wording of the
premise that a client could want is refuted: the claim is a triple of a translated function, and
one run from a memory that holds its precondition contradicts it.
-/
namespace HostImports.Neg
open Zig Zig.FAssn Zig.Env Zig.Env.Linux HostImports.Proofs

/-- A host that returns from every call but the ones that `ends` selects. -/
def host (ends : ImportCall → Bool) : Host :=
  { ops := { Ops.closedAll with call := fun hist c => (!ends c, hist ++ [.call c]) } }

def recording : Host := host fun _ => false
def throwing : Host := host (·.name == "boxhub_panic")

theorem recording_log : Boxhub.LogResumes recording.ops := fun _ _ _ => rfl
theorem throwing_log : Boxhub.LogResumes throwing.ops := fun _ _ _ => rfl

/-- The message `no`, at the start of a global. -/
def msg : List UInt8 := [110, 111]
def msgPtr : Ptr := ⟨some 0, 0⟩
def globals1 : List (Array Byte × Nat × BlockKind) := [(received msg, 1, .global)]
def mem (H : Host) : Mem := (Mem.ofGlobals .fresh globals1).putEnv .host H

/-- `mem H` holds the precondition of every client below. -/
theorem mem_holds (H : Host) : ∃ A r rF, Holds (mem H) r rF ∧
    (hostOwn H ⋆ up (bytesAt msgPtr A 2 .global (received msg))) r ∧ (mem H).FSeq := by
  obtain ⟨hh, hp⟩ := initRes_holds_env_plain .fresh globals1 (by decide) .host H
  have hg : globals globals1 = gblock 0 (received msg) 1 .global := by
    simp [globals, globals1, sepN, sep_emp_eq]
  rw [hg, gblock, show (received msg).size = 2 from received_size _, sep_ex_eq, sep_comm_eq,
    sep_ex_eq] at hp
  obtain ⟨A, hp⟩ := hp
  have hp' : (⟪0 < A ∧ (0 < 1 → A % 1 = 0)⟫ ⋆
      ((hostOwn H ⋆ up (bytesAt msgPtr A 2 .global (received msg))) ⋆
        (plain ⋆ known 0 A ⋆ gext 0 2 .global))) _ := ac_cast hp (by ac_rfl)
  obtain ⟨r₁, r₂, hd, he, hq, -⟩ := (sep_lift.mp hp').2
  rw [he] at hh
  exact ⟨A, r₁, _, Holds.split hd hh, hq,
    (Mem.init_fseq .fresh globals1 (by simp [Mem.GlobalsFit, globals1, received_size, msg])).putEnv .host H⟩

/-- The error of a run, if it has one. -/
def errorOf (c : MemM Unit) (m : Mem) : Option Error :=
  match (c.run m).run with
  | some (.error e) => some e
  | _ => none

theorem errorOf_throw {c : MemM Unit} {m : Mem} {e : Error}
    (h : c.run m = MonadExcept.throw e) : errorOf c m = some e := by rw [errorOf, h]; rfl

theorem errorOf_pure {c : MemM Unit} {m : Mem} {x : Unit × Mem} (h : c.run m = pure x) :
    errorOf c m = none := by rw [errorOf, h]; rfl

/-- **"`boxhub_panic` does not return" is no consequence of ENV-04**: the handler without a `@trap()`
does not stop the module for every host. The recording host runs on. -/
theorem failOpen_returns : ¬ ∀ (H : Host) (A : Nat), FErrTriple (fun _ => True)
    (hostOwn H ⋆ up (bytesAt msgPtr A 2 .global (received msg))) (failOpen msgPtr 2)
    (fun _ => ⟪False⟫) := by
  intro h
  obtain ⟨A, r, rF, hh, hp, hs⟩ := mem_holds recording
  obtain ⟨e, -, he⟩ := (h recording A).run_err hh hp hs
  have hn : errorOf (failOpen msgPtr 2) (mem recording) = none := by decide +kernel
  cases (errorOf_throw he).symm.trans hn

/-- **"`boxhub_panic` returns" is no consequence of ENV-04**: for the throwing host the same handler
has no result. -/
theorem failOpen_ends : ¬ ∀ (H : Host) (A : Nat), FTotalTriple
    (hostOwn H ⋆ up (bytesAt msgPtr A 2 .global (received msg))) (failOpen msgPtr 2)
    (fun _ _ => True) := by
  intro h
  obtain ⟨A, r, rF, hh, hp, hs⟩ := mem_holds throwing
  obtain ⟨v, m', r', hr, -⟩ := (h throwing A).runs hh hp hs
  have hn : errorOf (failOpen msgPtr 2) (mem throwing) = some .trap := by decide +kernel
  cases (errorOf_pure hr).symm.trans hn

/-- **Without "`boxhub_log` returns"** a client that logs has no total proof: a host may end the
activation in the log call. -/
theorem logShort_needs_return : ¬ ∀ (H : Host) (A : Nat), FTotalTriple
    (hostOwn H ⋆ up (bytesAt msgPtr A 2 .global (received msg))) (logShort msgPtr 2 8)
    (fun _ _ => True) := by
  intro h
  obtain ⟨A, r, rF, hh, hp, hs⟩ := mem_holds (host fun _ => true)
  obtain ⟨v, m', r', hr, -⟩ := (h (host fun _ => true) A).runs hh hp hs
  have hn : errorOf (logShort msgPtr 2 8) (mem (host fun _ => true)) = some .trap := by
    decide +kernel
  cases (errorOf_pure hr).symm.trans hn

/-- The same clients under what ENV-04 does say, from the same memory: the recording host has the
message in its log when the module stops itself, and the log call reaches it. -/
theorem runs :
    errorOf (fail msgPtr 2 >>= nofun) (mem recording) = some .panic ∧
    errorOf (fail msgPtr 2 >>= nofun) (mem throwing) = some .trap ∧
    ((logShort msgPtr 2 8).run (mem throwing)).run.map (·.toOption.map (·.2.host.log)) =
      some (some [.called ⟨"boxhub_log", [1], msg⟩]) := by
  decide +kernel

end HostImports.Neg
