import SingFoli
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-!
Check the transitive axiom dependencies of all theorems in all imported project
modules, including private and generated theorems. Check declarations by their
defining module, independently of the namespace in which they were introduced.
-/

open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut roots : Array Name := #[]
  let mut modules := 0
  for modName in env.header.moduleNames, data in env.header.moduleData do
    if (`SingFoli).isPrefixOf modName then
      modules := modules + 1
      for info in data.constants do
        match info with
        -- The compiler stores unsafe executable specializations as axiomInfo.
        -- Inspect every logical axiom here. Below we also trace the dependencies
        -- of every theorem without filtering the names of those dependencies.
        | .axiomInfo d =>
          unless d.isUnsafe do throwError "Project axiom: {d.name}"
        | .thmInfo d => roots := roots.push d.name
        | _ => pure ()
  if roots.isEmpty then throwError "No project theorems found"
  let (_, state) := ((roots.forM CollectAxioms.collect).run env).run {}
  for ax in state.axioms do
    unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
      throwError "Unexpected axiom: {ax}"
  logInfo m!"Checked {roots.size} theorem declarations in {modules} modules (including generated declarations). Axioms: {state.axioms}"

#print axioms SingFoli.GermModel.proposition_5_3
#print axioms SingFoli.SmoothModel.global_polynomial_frame
#print axioms SingFoli.SmoothModel.theorem_B
#print axioms SingFoli.SphereModel.theorem_A
#print axioms SingFoli.SmoothGerm.proposition_8_1
#print axioms SingFoli.SphereModel.sphere_with_reductions
