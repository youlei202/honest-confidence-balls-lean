module

import ConfidenceBalls
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-! Inspect transitive proof dependencies by their originating Lean module.
The default build also runs this check on every imported project declaration. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let auditFile ← IO.FS.realPath (← getFileName)
  let some root := auditFile.parent | throwError "Cannot locate the package root"
  let mut modules : Nat := 0
  for path in ← (root / "ConfidenceBalls").walkDir do
    unless path.extension == some "lean" do continue
    let some stem := path.fileStem | throwError "Missing module name for {path}"
    let relative := (path.withFileName stem).components.drop root.components.length
    let name := relative.foldl Name.str .anonymous
    unless env.header.moduleNames.contains name do
      throwError "Project source is missing from the public imports: {name}"
    modules := modules + 1
  if modules == 0 then throwError "Found no project modules"
  let mut checked : Nat := 0
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for (decl, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? decl | continue
    unless `ConfidenceBalls |>.isPrefixOf env.header.moduleNames[idx]! do continue
    let deps ← collectAxioms decl
    let extra := deps.filter (!allowed.contains ·)
    unless extra.isEmpty do
      throwError "{decl} depends on unapproved axioms: {extra}"
    checked := checked + 1
  if checked == 0 then throwError "No project declarations found"
  logInfo m!"Checked the transitive axioms of {checked} project declarations from {modules} source modules."
