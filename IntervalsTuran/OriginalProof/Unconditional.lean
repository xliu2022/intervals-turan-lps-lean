module

public import IntervalsTuran.OriginalProof.HeckeArithmeticReduction
public import IntervalsTuran.OriginalProof.Section2.GeneralSpectrumHecke

/-! # Liu–Pikhurko, Theorem 1.1, by the LPS route -/

@[expose] public section

namespace IntervalsTuran.OriginalProof

namespace Section2.LPS

/-- Apply the weight-two Hecke bound to each level of the paper's prime sequence. -/
theorem sequenceCuspHeckeEigenvalueBound : SequenceCuspHeckeEigenvalueBound := by
  intro j x f hf heig
  let : NeZero ((4 * primeSequence j)^2) := ⟨sequenceCuspLevel_ne_zero j⟩
  let : Fact (Nat.Prime 137) := ⟨by decide⟩
  have hfour : 4 ∣ (4 * primeSequence j)^2 :=
    ⟨primeSequence j * (4 * primeSequence j), by ring⟩
  exact GeneralLPS.weightTwoHeckeBound ((4 * primeSequence j)^2) 137
    (by decide) (sequenceCuspLevel_coprime j) hfour x f hf heig

end Section2.LPS

/-- The original-paper proof of the terminal interval for every uniformity at least three. -/
theorem main_theorem : MainTheoremStatement :=
  main_theorem_of_lps_cusp_hecke_eigenvalue_bound Section2.LPS.sequenceCuspHeckeEigenvalueBound

/-- The same theorem expanded to the ordinary Turán densities of forbidden families. -/
theorem ordinary_density_terminal_interval :
    ∀ r : ℕ, 3 ≤ r → ∃ δ : ℝ, 0 < δ ∧
      ∀ x : ℝ, 1 - δ ≤ x → x ≤ 1 →
        ∃ forbidden : Set (FiniteGraph r), SetFamily.turanDensity forbidden = x :=
  ordinary_density_terminal_interval_of_lps_cusp_hecke_eigenvalue_bound
    Section2.LPS.sequenceCuspHeckeEigenvalueBound

end IntervalsTuran.OriginalProof
