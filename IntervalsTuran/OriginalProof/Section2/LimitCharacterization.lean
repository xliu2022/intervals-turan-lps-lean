module

public import IntervalsTuran.Turan.LagrangianCap

/-!
# Realization of a limit of actual finite Lagrangians

Author and maintainer: Xizhi Liu.

This proves the realization direction needed from Theorem 2.2. The family
consists of finite graphs with no homomorphism into any sufficiently late
template. Its ordinary Turán density is the limit of the template
Lagrangians. No approach from below is required and no Lagrangian-cap family
is used. We do not assert the converse characterization for arbitrary
Turán densities in this file.
-/

@[expose] public section

namespace IntervalsTuran.OriginalProof

open Filter Topology

variable {r : ℕ}

def eventualForbidden (T : ℕ → FiniteGraph r) : Set (FiniteGraph r) :=
  {F | ∀ᶠ n in atTop, F.2.HomFree (T n).2}

theorem frequently_hom_of_free_eventualForbidden (T : ℕ → FiniteGraph r)
    (G : FiniteGraph r) (hG : SetFamily.Free (eventualForbidden T) G.2) :
    ∃ᶠ n in atTop, ∃ f, G.2.IsHom (T n).2 f := by
  have hn : G ∉ eventualForbidden T := by
    intro h
    exact hG G h ⟨id, Function.injective_id, G.2.isHom_id⟩
  exact hn

theorem lagrangian_le_of_free_eventualForbidden
    (T : ℕ → FiniteGraph r) {x : ℝ}
    (hlim : Tendsto (fun n => (T n).2.lagrangian) atTop (𝓝 x))
    (G : FiniteGraph r) (hG : SetFamily.Free (eventualForbidden T) G.2) :
    G.2.lagrangian ≤ x := by
  apply ge_of_tendsto_of_frequently hlim
  exact (frequently_hom_of_free_eventualForbidden T G hG).mono
    fun n ⟨f, hf⟩ => hf.lagrangian_le

theorem eventualForbidden_turanDensity_le
    (T : ℕ → FiniteGraph r) {x : ℝ}
    (hlim : Tendsto (fun n => (T n).2.lagrangian) atTop (𝓝 x)) :
    SetFamily.turanDensity (eventualForbidden T) ≤ x := by
  have hx0 : 0 ≤ x := ge_of_tendsto hlim
    (Eventually.of_forall fun n => (T n).2.lagrangian_nonneg)
  apply le_of_tendsto (SetFamily.normalizedExtremalDensity_tendsto (eventualForbidden T))
  filter_upwards [eventually_ge_atTop 1] with n hn
  by_cases hz : SetFamily.extremalNumber (eventualForbidden T) n = 0
  · simpa [SetFamily.normalizedExtremalDensity, hz] using hx0
  obtain ⟨G, hG, hc⟩ := SetFamily.exists_extremal_of_ne_zero (eventualForbidden T) n hz
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h := G.normalizedPolynomial_le_lagrangian _ probabilityWeights_uniform
  rw [← G.oneEdge_homDensity_polynomial] at h
  have hu := h.trans (lagrangian_le_of_free_eventualForbidden T hlim ⟨n, G⟩ hG)
  simpa [RGraph.oneEdge_homDensity, SetFamily.normalizedExtremalDensity, hc] using hu

theorem eventually_homFree_finite_eventualForbidden
    (T : ℕ → FiniteGraph r) (E : Finset (FiniteGraph r))
    (hE : (E : Set (FiniteGraph r)) ⊆ eventualForbidden T) :
    ∀ᶠ n in atTop, familyHomFree E (T n).2 := by
  classical
  have h : ∀ A ∈ E, ∀ᶠ n in atTop, A.2.HomFree (T n).2 := fun A hA => hE hA
  exact (eventually_all_finset E).mpr h

theorem le_eventualForbidden_turanDensity
    (T : ℕ → FiniteGraph r) {x : ℝ}
    (hlim : Tendsto (fun n => (T n).2.lagrangian) atTop (𝓝 x)) :
    x ≤ SetFamily.turanDensity (eventualForbidden T) := by
  rw [SetFamily.turanDensity_eq_sInf_finite]
  apply le_csInf (SetFamily.finiteDensityValues_nonempty _)
  rintro z ⟨E, hE, rfl⟩
  apply le_of_tendsto hlim
  filter_upwards [eventually_homFree_finite_eventualForbidden T E hE] with n hn
  exact (T n).2.lagrangian_le_familyTuranDensity E hn

/-- A general limit-realization result, not restricted to increasing or
from-below approximating sequences. -/
theorem eventualForbidden_turanDensity_eq
    (T : ℕ → FiniteGraph r) {x : ℝ}
    (hlim : Tendsto (fun n => (T n).2.lagrangian) atTop (𝓝 x)) :
    SetFamily.turanDensity (eventualForbidden T) = x :=
  le_antisymm (eventualForbidden_turanDensity_le T hlim)
    (le_eventualForbidden_turanDensity T hlim)

theorem mem_turanSpectrum_of_lagrangian_limit
    (T : ℕ → FiniteGraph r) {x : ℝ}
    (hlim : Tendsto (fun n => (T n).2.lagrangian) atTop (𝓝 x)) :
    x ∈ turanSpectrum r :=
  ⟨eventualForbidden T, eventualForbidden_turanDensity_eq T hlim⟩

end IntervalsTuran.OriginalProof
