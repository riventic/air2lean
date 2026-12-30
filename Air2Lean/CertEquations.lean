import Air2Lean.CanonChain

/-!
# The equations of the functions that a certificate evaluates

`cbv` and `simp` unfold a function by its equation lemmas and a `match` by its splitter. Lean proves these when a
proof first asks for them, and a file that only imports the function proves them again: for the rewrites, whose matches
have an arm for each operation, minutes in every certificate with theorems about the exported functions. This module
asks for them, so that they are in its object file.
-/

open Lean Meta

/-- Prove the equations of the definitions of this library that the bodies of `roots` reach. -/
private def proveEquations (roots : Array Name) : MetaM Unit := do
  let mut todo := roots
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let name := todo.back!
    todo := todo.pop
    if seen.contains name then continue
    seen := seen.insert name
    let env ← getEnv
    let some module := env.getModuleIdxFor? name | continue
    unless (`Air2Lean).isPrefixOf env.header.moduleNames[module]! do continue
    let some (.defnInfo info) := env.find? name | continue
    todo := todo ++ info.value.getUsedConstants
    if ← isMatcher name then discard <| Match.getEquationsFor name
    else unless ← isProp info.type do
      discard <| getEqnsFor? name
      discard <| getUnfoldEqnFor? name (nonRec := true)

run_meta proveEquations #[``Air2Lean.Sem.Step.chain, ``Air2Lean.Sem.callsTo]
