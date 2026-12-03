module

public import IntervalsTuran.OriginalProof.Section5.WitnessSequence
public import IntervalsTuran.OriginalProof.Section2.LimitCharacterization
public import IntervalsTuran.Construction.CompleteGraphs

/-!
# The concrete graph-limit values used in Section 5

This records the actual finite witnesses carried from the configurations.
It does not assume the converse of the general Turán-spectrum
characterization. Samples give simultaneous ordinary-density and Lagrangian
witnesses whenever the Section 5 constructions need them.

Author and maintainer: Xizhi Liu.
-/

@[expose] public section

namespace IntervalsTuran.OriginalProof.Section5

open Filter Topology

def FiniteLagrangianLimit (r : ℕ) (x : ℝ) : Prop :=
  ∃ T : ℕ → FiniteGraph r, (∀ n, 0 < (T n).1) ∧
    Tendsto (fun n => (T n).2.lagrangian) atTop (𝓝 x)

namespace FiniteLagrangianLimit

variable {r : ℕ} {x : ℝ}

theorem mem_turanSpectrum (h : FiniteLagrangianLimit r x) : x ∈ turanSpectrum r := by
  obtain ⟨T, _, hlim⟩ := h
  exact mem_turanSpectrum_of_lagrangian_limit T hlim

theorem nonneg (h : FiniteLagrangianLimit r x) : 0 ≤ x := by
  obtain ⟨T, _, hlim⟩ := h
  exact ge_of_tendsto hlim (Eventually.of_forall fun n => (T n).2.lagrangian_nonneg)

theorem le_one (h : FiniteLagrangianLimit r x) : x ≤ 1 := by
  obtain ⟨T, _, hlim⟩ := h
  exact le_of_tendsto hlim (Eventually.of_forall fun n => (T n).2.lagrangian_le_one)

/-- Theorem 2.2's simultaneous witness property for our concretely
constructed values. The reverse realization direction is proved separately. -/
theorem exists_tightSequence (h : FiniteLagrangianLimit r x) :
    ∃ G : ℕ → FiniteGraph r,
      (∀ n, (G n).1 = n + r + 1) ∧
      Tendsto (fun n => (G n).1) atTop atTop ∧
      Tendsto (fun n => ordinaryDensity (G n)) atTop (𝓝 x) ∧
      Tendsto (fun n => (G n).2.lagrangian) atTop (𝓝 x) := by
  obtain ⟨T, hT, hlim⟩ := h
  exact ⟨witnessSequence T hT, witnessSequence_order T hT,
    witnessSequence_order_tendsto T hT, witnessSequence_density_tendsto T hT hlim,
    witnessSequence_lagrangian_tendsto T hT hlim⟩

theorem one (r : ℕ) : FiniteLagrangianLimit r 1 :=
  ⟨fun n => ⟨n + 1, RGraph.complete (Fin (n + 1)) r⟩,
    fun n => Nat.succ_pos n, RGraph.complete_lagrangian_tendsto r⟩

/-- The original complete-join argument preserves the concrete limit class.
Its input graphs have simultaneous ordinary-density and Lagrangian limits. -/
theorem completeJoin (h : FiniteLagrangianLimit r x) (hr : 0 < r)
    (M : ℕ) (hM : 0 < M) :
    FiniteLagrangianLimit r (1 - (1 - x) / (M : ℝ) ^ (r - 1)) := by
  obtain ⟨T, hT, hlim⟩ := h
  obtain ⟨G, -, hG, -, -, hlimG⟩ :=
    exists_completeJoin_witnessSequence T hT hlim hr M hM
  exact ⟨G, hG, hlimG⟩

end FiniteLagrangianLimit

end IntervalsTuran.OriginalProof.Section5
