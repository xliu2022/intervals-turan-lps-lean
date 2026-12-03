module

public import IntervalsTuran.OriginalProof.Section4.AConfiguration
public import IntervalsTuran.OriginalProof.Section2.LimitCharacterization

/-!
# Realizing the baseline endpoint by finite recursive configurations

The side sequence may approach the base coefficient from above. At stage n
we use n recursive levels, each with side graph H_n. These actual finite
graphs have Lagrangians squeezed between the n-th constant-base iterate and
the constant fixed-point value at lambda(H_n). Both limits are mu.
The realization direction of Theorem 2.2 therefore supplies the endpoint.

Author and maintainer: Xizhi Liu.
-/

@[expose] public section

namespace IntervalsTuran.OriginalProof

open Filter Topology Spectrum Analysis

noncomputable section

def endpointTemplate (m : ℕ) (H : ℕ → FiniteGraph 3) (n : ℕ) : FiniteGraph 3 :=
  configurationTemplate m (fun _ => H n) 0 n

theorem endpointTemplate_pos (m : ℕ) (H : ℕ → FiniteGraph 3)
    (hH : ∀ n, 0 < (H n).1) (n : ℕ) : 0 < (endpointTemplate m H n).1 :=
  configurationTemplate_pos m (fun _ => H n) (fun _ => hH n) 0 n

theorem endpointTemplate_lagrangian_tendsto
    (m : ℕ) (H : ℕ → FiniteGraph 3) (hH : ∀ n, 0 < (H n).1)
    (a : DensityInterval) (ha : ∀ n, (a : ℝ) ≤ (H n).2.lagrangian)
    (hlim : Tendsto (fun n => (H n).2.lagrangian) atTop (𝓝 (a : ℝ))) :
    Tendsto (fun n => (endpointTemplate m H n).2.lagrangian)
      atTop (𝓝 (cliqueRatioValue m a)) := by
  let b : ℕ → DensityInterval := fun n =>
    ⟨(H n).2.lagrangian, (H n).2.lagrangian_nonneg, (H n).2.lagrangian_le_one⟩
  have heq (n : ℕ) : (endpointTemplate m H n).2.lagrangian =
      ((cliqueRecursiveSystem m).truncation (fun _ => b n) n : ℝ) := by
    rw [endpointTemplate, configurationTemplate_lagrangian m _ (fun _ => hH n)]
    rfl
  have hlo : Tendsto (fun n => ((cliqueRecursiveSystem m).truncation (fun _ => a) n : ℝ))
      atTop (𝓝 (cliqueRatioValue m a)) := by
    have h := (cliqueRecursiveSystem m).tendsto_truncation_real (fun _ => a)
    change Tendsto _ _ (𝓝 (cliqueSequenceValue m (fun _ => a))) at h
    rwa [cliqueSequenceValue_constant] at h
  have hhi : Tendsto (fun n => cliqueRatioValue m (b n)) atTop
      (𝓝 (cliqueRatioValue m a)) :=
    (cliqueRatioValue_lipschitz m).continuous.continuousAt.tendsto.comp hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi
  · intro n
    dsimp only
    rw [heq]
    exact (cliqueRecursiveSystem m).truncation_parameter_mono (fun _ => ha n) n
  · intro n
    dsimp only
    rw [heq, ← cliqueSequenceValue_constant m (b n)]
    exact (cliqueRecursiveSystem m).truncation_le_value (fun _ => b n) n

/-- The missing endpoint is realized without assuming closedness of the
whole Turán spectrum and without changing the Section 4 configuration family. -/
theorem baseline_mem_turanSpectrum_of_side_sequence
    (m : ℕ) (H : ℕ → FiniteGraph 3) (hH : ∀ n, 0 < (H n).1)
    (a : DensityInterval) (ha : ∀ n, (a : ℝ) ≤ (H n).2.lagrangian)
    (hlim : Tendsto (fun n => (H n).2.lagrangian) atTop (𝓝 (a : ℝ))) :
    cliqueRatioValue m a ∈ turanSpectrum 3 :=
  mem_turanSpectrum_of_lagrangian_limit (endpointTemplate m H)
    (endpointTemplate_lagrangian_tendsto m H hH a ha hlim)

end
end IntervalsTuran.OriginalProof
