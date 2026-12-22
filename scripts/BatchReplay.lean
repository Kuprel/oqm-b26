import Lean.CoreM
import Lean.Replay

/-!
Replay the local modules in dependency order, importing the external libraries
once. The proof files do not import this runner. Each call to Environment.replay
feeds the current module's declarations to Lean's kernel, using only previously
replayed local modules and the external libraries as dependencies.
-/
open Lean

def readLocalModule (name : Name) : IO ModuleData := do
  let path ← findOLean name
  let mut files := #[path]
  for level in [OLeanLevel.server, OLeanLevel.private] do
    let extra := level.adjustFileName path
    if ← extra.pathExists then files := files.push extra
  let parts ← readModuleDataParts files
  let some (data, _) := parts.back? | throw <| IO.userError s!"Missing data in {path}"
  return data

/-- Check the entire dependency graph from the kernel environment, including
private helper lemmas and imported proofs. Cache visited names across all roots. -/
def auditDependencies (env : Environment) (roots : Array Name) : IO Unit := do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let kernel := env.toKernelEnv
  let mut pending := roots
  let mut visited : NameSet := {}
  let mut axioms : NameSet := {}
  while !pending.isEmpty do
    let key := pending.back!
    pending := pending.pop
    if visited.contains key then continue
    visited := visited.insert key
    let some ci := kernel.find? key
      | throw <| IO.userError s!"Declaration missing from kernel environment {key}"
    if let .axiomInfo _ := ci then
      if !allowed.contains key then
        throw <| IO.userError s!"Disallowed axiom {key}"
      axioms := axioms.insert key
    for dep in ci.getUsedConstantsAsSet do
      if !visited.contains dep then pending := pending.push dep
  IO.println s!"Transitive axiom audit passed for all {roots.size} replayed declarations."
  IO.println s!"Axioms found in the full dependency graph: {axioms.toList}."

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let root := `B26
  let mut external := #[]
  let mut modules := #[]
  let mut seen : NameSet := {}
  for arg in args do
    let name := arg.toName
    if !root.isPrefixOf name || seen.contains name then
      throw <| IO.userError s!"Unexpected module {name}"
    let info ← readLocalModule name
    for dep in info.imports do
      if root.isPrefixOf dep.module then
        if !seen.contains dep.module then
          throw <| IO.userError s!"{name} needs {dep.module} first"
      else if !external.contains dep then
        external := external.push dep
    seen := seen.insert name
    modules := modules.push (name, info)
  if !seen.contains root then throw <| IO.userError "Missing B26 root"
  let mut env ← importModules external {}
  for dep in env.header.moduleNames do
    if root.isPrefixOf dep then
      throw <| IO.userError s!"Unexpected local import {dep} in external environment"
  let mut roots := #[]
  let mut compilerExtras := 0
  for (name, info) in modules do
    let mut entries := {}
    if info.constNames.size != info.constants.size then
      throw <| IO.userError s!"Malformed module {name}"
    for key in info.constNames, ci in info.constants do
      -- Lean sometimes generates a separate implementation for a recursive definition.
      -- The kernel replays the logical definition. Lean.Replay ignores the
      -- compiler helper. Refuse any other unsafe or partial declaration.
      if (ci.isUnsafe || ci.isPartial) && key.toString.endsWith "._unsafe_rec" &&
          info.constNames.contains key.getPrefix then
        compilerExtras := compilerExtras + 1
        continue
      if ci.isUnsafe || ci.isPartial then
        throw <| IO.userError s!"Unsupported declaration {key}"
      if let .axiomInfo _ := ci then throw <| IO.userError s!"Local axiom {key}"
      entries := entries.insert key ci
      roots := roots.push key
    IO.println s!"replaying {name}"
    (← IO.getStdout).flush
    env ← env.replay entries
  auditDependencies env roots
  IO.println s!"Compiler-only recursion helpers excluded: {compilerExtras}."
  IO.println s!"Kernel replay finished for {modules.size} modules, {roots.size} declarations."
