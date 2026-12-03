module

import all IntervalsTuran.OriginalProof.Unconditional
import all Solution
import Lean

/-!
# Audit of Theorem 1.1 along the LPS route

Type ascriptions check the closed signatures. The checks below inspect the
arithmetic bridge, the original proof endpoints and the Solution selected by
Comparator. For dependencies outside this module they use
Lean's transitive axiom collector, which reads the summaries in compiled imports.
-/

open IntervalsTuran

example : OriginalProof.Section2.LPS.SequenceCuspHeckeEigenvalueBound :=
  @OriginalProof.Section2.LPS.sequenceCuspHeckeEigenvalueBound

example : MainTheoremStatement := @OriginalProof.main_theorem

example : ∀ r : ℕ, 3 ≤ r → ∃ δ : ℝ, 0 < δ ∧
    Set.Icc (1 - δ) 1 ⊆ turanSpectrum r :=
  @OriginalProof.main_theorem

example : ∀ r : ℕ, 3 ≤ r → ∃ δ : ℝ, 0 < δ ∧
    ∀ x : ℝ, 1 - δ ≤ x → x ≤ 1 →
      ∃ forbidden : Set (FiniteGraph r), SetFamily.turanDensity forbidden = x :=
  @OriginalProof.ordinary_density_terminal_interval

open Lean Elab Command

private def checkEdges (root : Name) (expected : List Name) : CommandElabM Unit := do
  let env ← getEnv
  let some (.thmInfo theoremInfo) := env.checked.get.find? root
    | throwError "No checked theorem body for {root}"
  let constants := theoremInfo.value.getUsedConstantsAsSet
  for target in expected do
    unless constants.contains target do
      throwError "{root}: missing direct proof dependency {target}"
    logInfo m!"Direct proof dependency: {root} uses {target}"
  let axioms ← collectAxioms root
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for ax in axioms do
    unless allowed.contains ax do
      throwError "{root}: unexpected transitive axiom {ax}"
  logInfo m!"Transitive axioms: {root} {axioms.toList}"

run_cmd do
  let bridge := ``OriginalProof.Section2.LPS.sequenceCuspHeckeEigenvalueBound
  checkEdges bridge [``OriginalProof.Section2.GeneralLPS.weightTwoHeckeBound]
  checkEdges ``OriginalProof.main_theorem
    [``OriginalProof.main_theorem_of_lps_cusp_hecke_eigenvalue_bound, bridge]
  checkEdges ``OriginalProof.ordinary_density_terminal_interval
    [``OriginalProof.ordinary_density_terminal_interval_of_lps_cusp_hecke_eigenvalue_bound, bridge]
  checkEdges ``IntervalsTuran.terminal_interval_of_turan_density_limits
    [``OriginalProof.ordinary_density_terminal_interval, ``SetFamily.extremalDensity_tendsto]
