import FermionBounds
import ColorCorner
import FiveFamily
import Spectral
import ThreeJoin
import ThreeReal
import TwentyTwo

/-! Every declaration in this folder may use only the three standard axioms,
and every file in it must be covered by this check. -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let files := (← System.FilePath.readDir "lean").filterMap fun f =>
    if f.path.extension == some "lean" then f.path.fileStem else none
  let ours := files.map (·.toName) |>.erase `Audit
  let mut nDecls : Nat := 0
  let mut seen : Nat := 0
  for mod in env.header.modules, data in env.header.moduleData do
    unless ours.contains mod.module do continue
    seen := seen + 1
    for name in data.constNames, decl in data.constants do
      if let .axiomInfo _ := decl then throwError "New axiom {name}"
      for ax in ← collectAxioms name do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{name} depends on {ax}"
      nDecls := nDecls + 1
  unless seen == ours.size do throwError "Only {seen} of {ours.size} files are imported here"
  logInfo m!"Checked {nDecls} declarations in {seen} modules."
