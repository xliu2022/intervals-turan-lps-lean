module

public import IntervalsTuran.Analysis.MaxPerturbation
public import IntervalsTuran.Construction.OuterOptimization

/-!
# The compact perturbation argument in Lemma 3.7

This is the paper's argument, specialized to its admissible choice `k = 30`.
The unperturbed mass objective has a unique maximizer at the uniform vector.
The first-order limit is obtained from compactness and continuity, not from
the stronger exact optimization theorem available elsewhere in the project.

Only the elementary cubic certificate and the corresponding uniqueness
statement are reused from `Construction.OuterOptimization`; neither its
exact reduced maximum nor its exact graph Lagrangian theorem is used.
-/

@[expose] public section

open scoped BigOperators Topology
open Filter Set

namespace IntervalsTuran.OriginalProof.Section3

noncomputable section

def massSimplex : Set (Fin 30 → ℝ) := {w | ProbabilityWeights w}

def uniformMass : Fin 30 → ℝ := fun _ => 1 / 30

def massBase (w : Fin 30 → ℝ) : ℝ := 1 - Construction.sumCubes w

/-- The perturbation in equation (3.9), with `2D/3+3 = 95`. -/
def massPerturbation (w : Fin 30 → ℝ) : ℝ :=
  95 * Construction.sumCubes w - 3 * Construction.sumSquares w

theorem massSimplex_isCompact : IsCompact massSimplex :=
  probabilityWeights_isCompact

theorem uniformMass_mem : uniformMass ∈ massSimplex :=
  Construction.uniform_probability

theorem massBase_continuous : Continuous massBase := by
  unfold massBase Construction.sumCubes
  fun_prop

theorem massPerturbation_continuous : Continuous massPerturbation := by
  unfold massPerturbation Construction.sumCubes Construction.sumSquares
  fun_prop

theorem massBase_uniform : massBase uniformMass = Spectral.limitValue := by
  norm_num [massBase, uniformMass, Construction.sumCubes, Spectral.limitValue]

theorem massPerturbation_uniform :
    massPerturbation uniformMass = Spectral.firstOrderCoefficient := by
  norm_num [massPerturbation, uniformMass, Construction.sumCubes,
    Construction.sumSquares, Spectral.firstOrderCoefficient]

/-- The unique maximum of the unperturbed objective, as used in Lemma 3.7. -/
theorem massBase_le (w : Fin 30 → ℝ) (hw : w ∈ massSimplex) :
    massBase w ≤ massBase uniformMass := by
  have h := Construction.sumCubes_ge w hw
  rw [massBase_uniform]
  norm_num [massBase, Spectral.limitValue]
  linarith only [h]

theorem massBase_eq_iff (w : Fin 30 → ℝ) (hw : w ∈ massSimplex) :
    massBase w = massBase uniformMass ↔ w = uniformMass := by
  constructor
  · intro h
    have hc : Construction.sumCubes w = 1 / 900 := by
      rw [massBase_uniform] at h
      norm_num [massBase, Spectral.limitValue] at h
      linarith only [h]
    funext i
    exact Construction.uniform_of_sumCubes_eq w hw hc i
  · rintro rfl
    rfl

/-- The maximum in Lemma 3.7, with an exposed definition for later comparisons. -/
def massMaximum (h : (Fin 30 → ℝ) → ℝ) (t : ℝ) : ℝ :=
  sSup ((fun w => massBase w + t * h w) '' massSimplex)

/-- Lemma 3.7: an arbitrary continuous perturbation has the right derivative
given by its value at the uniform mass vector. -/
theorem lemma_3_7 (h : (Fin 30 → ℝ) → ℝ) (hh : ContinuousOn h massSimplex) :
    Tendsto (fun t : ℝ => (massMaximum h t - Spectral.limitValue) / t)
      (𝓝[>] 0) (𝓝 (h uniformMass)) := by
  have hlex : ∀ w ∈ massSimplex,
      massBase w = massBase uniformMass → h w ≤ h uniformMass := by
    intro w hw heq
    rw [(massBase_eq_iff w hw).mp heq]
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨t₀, ht₀, hu⟩ := Analysis.exists_uniform_perturbation_upper
    massSimplex_isCompact massBase_continuous.continuousOn hh
    (fun w hw => massBase_le w hw) hlex (half_pos hε)
  filter_upwards [Ioo_mem_nhdsGT ht₀] with t ht
  have hc : ContinuousOn (fun w => massBase w + t * h w) massSimplex :=
    massBase_continuous.continuousOn.add (continuousOn_const.mul hh)
  have hlo : massBase uniformMass + t * h uniformMass ≤ massMaximum h t :=
    le_csSup (massSimplex_isCompact.bddAbove_image hc)
      (Set.mem_image_of_mem _ uniformMass_mem)
  have hhi : massMaximum h t ≤ massBase uniformMass + t * (h uniformMass + ε / 2) := by
    apply csSup_le (Nonempty.image _ ⟨uniformMass, uniformMass_mem⟩)
    rintro _ ⟨w, hw, rfl⟩
    exact hu t ht.1.le ht.2 w hw
  rw [massBase_uniform] at hlo hhi
  have hl : h uniformMass ≤ (massMaximum h t - Spectral.limitValue) / t := by
    apply (le_div_iff₀ ht.1).mpr
    nlinarith only [hlo]
  have hh' : (massMaximum h t - Spectral.limitValue) / t ≤ h uniformMass + ε / 2 := by
    apply (div_le_iff₀ ht.1).mpr
    nlinarith only [hhi]
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- The right-hand maximum in equation (3.9). -/
def upperEnvelope (m : ℝ) : ℝ :=
  massMaximum massPerturbation (1 / m)

theorem reducedOuter_eq_perturbation (m : ℝ) (w : Fin 30 → ℝ) :
    Construction.reducedOuter m w = massBase w + (1 / m) * massPerturbation w := by
  unfold Construction.reducedOuter massBase massPerturbation
  ring

theorem reducedOuter_le_upperEnvelope (m : ℝ) (w : Fin 30 → ℝ)
    (hw : ProbabilityWeights w) : Construction.reducedOuter m w ≤ upperEnvelope m := by
  rw [reducedOuter_eq_perturbation]
  unfold upperEnvelope massMaximum
  apply le_csSup
  · exact massSimplex_isCompact.bddAbove_image
      (massBase_continuous.continuousOn.add
        (continuousOn_const.mul massPerturbation_continuous.continuousOn))
  · exact Set.mem_image_of_mem _ hw

/-- The perturbation maximum has precisely the first-order coefficient
`c₀ = 1/180` along any positive divergent sequence of gadget orders. -/
theorem upperEnvelope_scaled_limit {m : ℕ → ℝ}
    (hmpos : ∀ j, 0 < m j) (hmtop : Tendsto m atTop atTop) :
    Tendsto (fun j => m j * (upperEnvelope (m j) - Spectral.limitValue))
      atTop (𝓝 Spectral.firstOrderCoefficient) := by
  have hinv : Tendsto (fun j => 1 / m j) atTop (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hmtop
    · exact Eventually.of_forall fun j => one_div_pos.mpr (hmpos j)
  have h := (lemma_3_7 massPerturbation massPerturbation_continuous.continuousOn).comp hinv
  rw [massPerturbation_uniform] at h
  convert h using 1
  ext j
  dsimp only [Function.comp_def, upperEnvelope]
  field_simp [ne_of_gt (hmpos j)]

end

end IntervalsTuran.OriginalProof.Section3
