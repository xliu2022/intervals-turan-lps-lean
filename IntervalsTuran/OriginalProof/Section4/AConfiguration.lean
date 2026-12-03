module

public import IntervalsTuran.OriginalProof.Section4.ConfigurationFamily
public import IntervalsTuran.Construction.RecursivePattern
public import IntervalsTuran.Construction.CompleteGraphs

/-!
# The actual finite A-configuration templates

Author and maintainer: Xizhi Liu.
Source: Liu--Pikhurko, arXiv:2605.25914v1, Construction 4.2 and Lemma 4.9.

There are `m + 2` parts: the first contains the recursive continuation, the
second contains the next actual finite side graph, and all other parts have
no internal edges. Arbitrary blow-ups of these canonical finite templates
allow arbitrary part sizes and arbitrary clone sizes in every side graph.
The forbidden family is defined by nonembeddability into these configurations.
-/

@[expose] public section

namespace IntervalsTuran.OriginalProof

open Filter Topology Spectrum Analysis

noncomputable section

def configurationLeaf : FiniteGraph 3 := ⟨1, RGraph.empty (Fin 1) 3⟩

def configurationChildren (m : ℕ) (T H : FiniteGraph 3)
    (i : Fin (m + 2)) : FiniteGraph 3 :=
  if i = 0 then T else if i = 1 then H else configurationLeaf

theorem configurationChildren_pos (m : ℕ) (T H : FiniteGraph 3)
    (hT : 0 < T.1) (hH : 0 < H.1) (i : Fin (m + 2)) :
    0 < (configurationChildren m T H i).1 := by
  unfold configurationChildren
  split
  · exact hT
  · split
    · exact hH
    · exact Nat.zero_lt_one

theorem configurationChildren_lagrangian (m : ℕ) (T H : FiniteGraph 3) :
    (fun i => (configurationChildren m T H i).2.lagrangian) =
      twoCoefficients m T.2.lagrangian H.2.lagrangian := by
  funext i
  unfold configurationChildren twoCoefficients
  split
  · rename_i h0
    rw [ite_eq_left h0]
  · rename_i h0
    rw [ite_eq_right h0]
    split
    · rename_i h1
      rw [ite_eq_left h1]
    · rename_i h1
      rw [ite_eq_right h1]
      exact RGraph.lagrangian_empty (Fin 1) 3

/-- The finite template obtained by stopping after `depth` levels. -/
def configurationTemplate (m : ℕ) (H : ℕ → FiniteGraph 3)
    (start : ℕ) : ℕ → FiniteGraph 3
  | 0 => configurationLeaf
  | depth + 1 => finiteSubstitute (RGraph.clique (Fin (m + 2)) 3)
      (configurationChildren m (configurationTemplate m H (start + 1) depth) (H start))

theorem configurationTemplate_pos (m : ℕ) (H : ℕ → FiniteGraph 3)
    (hH : ∀ i, 0 < (H i).1) (start depth : ℕ) :
    0 < (configurationTemplate m H start depth).1 := by
  induction depth generalizing start with
  | zero => exact Nat.zero_lt_one
  | succ depth ih =>
    change 0 < Fintype.card
      (Sigma fun i : Fin (m + 2) => Fin
        (configurationChildren m (configurationTemplate m H (start + 1) depth) (H start) i).1)
    apply Fintype.card_pos_iff.mpr
    exact ⟨⟨0, ⟨0, configurationChildren_pos m _ _ (ih (start + 1)) (hH start) 0⟩⟩⟩

def configurationCoefficients (H : ℕ → FiniteGraph 3) (start : ℕ) :
    ℕ → DensityInterval := fun i =>
  ⟨(H (i + start)).2.lagrangian,
    (H (i + start)).2.lagrangian_nonneg, (H (i + start)).2.lagrangian_le_one⟩

theorem configurationCoefficients_shift (H : ℕ → FiniteGraph 3) (start : ℕ) :
    (fun i => configurationCoefficients H start (i + 1)) =
      configurationCoefficients H (start + 1) := by
  funext i
  apply Subtype.ext
  change (H (i + 1 + start)).2.lagrangian = (H (i + (start + 1))).2.lagrangian
  rw [show i + 1 + start = i + (start + 1) by omega]

/-- The finite recursion value is the Lagrangian of the actual finite graph. -/
theorem configurationTemplate_lagrangian (m : ℕ) (H : ℕ → FiniteGraph 3)
    (hH : ∀ i, 0 < (H i).1) (start depth : ℕ) :
    (configurationTemplate m H start depth).2.lagrangian =
      ((cliqueRecursiveSystem m).truncation (configurationCoefficients H start) depth : ℝ) := by
  induction depth generalizing start with
  | zero => exact RGraph.lagrangian_empty (Fin 1) 3
  | succ depth ih =>
    rw [configurationTemplate, finiteSubstitute_lagrangian _ (by omega) _
      (configurationChildren_pos m _ _ (configurationTemplate_pos m H hH _ _) (hH start))]
    rw [configurationChildren_lagrangian]
    change cliqueStep m (configurationTemplate m H (start + 1) depth).2.lagrangian
      (H start).2.lagrangian = _
    rw [ih (start + 1)]
    change cliqueStep m _ (H start).2.lagrangian =
      cliqueStep m ((cliqueRecursiveSystem m).truncation
        (fun i => configurationCoefficients H start (i + 1)) depth : ℝ)
        (configurationCoefficients H start 0 : ℝ)
    rw [configurationCoefficients_shift]
    change cliqueStep m _ (H start).2.lagrangian =
      cliqueStep m _ (H (0 + start)).2.lagrangian
    rw [Nat.zero_add]

/-- The infinite recursive value attached to this actual side-graph sequence. -/
def configurationValue (m : ℕ) (H : ℕ → FiniteGraph 3) : ℝ :=
  cliqueSequenceValue m (configurationCoefficients H 0)

theorem configurationTemplate_lagrangian_le (m : ℕ) (H : ℕ → FiniteGraph 3)
    (hH : ∀ i, 0 < (H i).1) (depth : ℕ) :
    (configurationTemplate m H 0 depth).2.lagrangian ≤ configurationValue m H := by
  rw [configurationTemplate_lagrangian m H hH]
  exact (cliqueRecursiveSystem m).truncation_le_value (configurationCoefficients H 0) depth

theorem configurationTemplate_lagrangian_tendsto (m : ℕ) (H : ℕ → FiniteGraph 3)
    (hH : ∀ i, 0 < (H i).1) :
    Tendsto (fun depth => (configurationTemplate m H 0 depth).2.lagrangian)
      atTop (𝓝 (configurationValue m H)) := by
  simp_rw [configurationTemplate_lagrangian m H hH]
  exact (cliqueRecursiveSystem m).tendsto_truncation_real (configurationCoefficients H 0)

/-- The nonembeddability family in Construction 4.2, with the supplied side
sequence already indexed by the chosen infinite set A. -/
def aConfigurationForbidden (m : ℕ) (H : ℕ → FiniteGraph 3) : Set (FiniteGraph 3) :=
  configurationForbidden (configurationTemplate m H 0)

/-- Lemma 4.9 for the actual finite recursive templates and their blow-ups.
No Lagrangian-cap family is used to realize this value. -/
theorem aConfiguration_turanDensity_eq (m : ℕ) (H : ℕ → FiniteGraph 3)
    (hH : ∀ i, 0 < (H i).1) :
    SetFamily.turanDensity (aConfigurationForbidden m H) = configurationValue m H :=
  configuration_turanDensity_eq_of_tendsto (by omega) _
    (configurationTemplate_lagrangian_le m H hH)
    (configurationTemplate_lagrangian_tendsto m H hH)

/-- Version displaying the increasing enumeration of the paper's set A. -/
theorem aConfiguration_turanDensity_eq_subsequence (m : ℕ)
    (H : ℕ → FiniteGraph 3) (hH : ∀ i, 0 < (H i).1)
    (a : ℕ → ℕ) (_ha : StrictMono a) :
    SetFamily.turanDensity (aConfigurationForbidden m (H ∘ a)) =
      configurationValue m (H ∘ a) :=
  aConfiguration_turanDensity_eq m (H ∘ a) (fun i => hH (a i))

end
end IntervalsTuran.OriginalProof
