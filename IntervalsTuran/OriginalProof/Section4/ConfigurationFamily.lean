module

public import IntervalsTuran.Turan.LagrangianCap
public import IntervalsTuran.Hypergraph.Blowup

/-!
# The forbidden family of a hereditary blow-up configuration class

Author and maintainer: Xizhi Liu.
Source: Liu--Pikhurko, arXiv:2605.25914v1, Construction 4.2 and Lemma 4.9.

For actual finite templates `T j`, the forbidden family is defined by failure
to embed into every blow-up of every template. It is not a Lagrangian cap.
The homomorphism characterization below is proved using actual blow-ups.
The density proof uses ordinary free extremal hosts for the upper bound and
finite-template blow-ups for the lower bound.

The imported cap module supplies generic ordinary-density bounds and notation;
none of the results below uses the cap-family realization theorem.
-/

@[expose] public section

namespace IntervalsTuran.OriginalProof

open Filter Topology

variable {r : ℕ}

/-- Embeddability into a genuine blow-up, with all clone classes nonempty. -/
def EmbedsInConfiguration (T : ℕ → FiniteGraph r) (F : FiniteGraph r) : Prop :=
  ∃ j, ∃ sizes : Fin (T j).1 → ℕ, (∀ v, 0 < sizes v) ∧
    ∃ f, F.2.IsEmbedding ((T j).2.blowup sizes) f

/-- The paper's nonembeddability forbidden family for these finite templates. -/
def configurationForbidden (T : ℕ → FiniteGraph r) : Set (FiniteGraph r) :=
  {F | ¬ EmbedsInConfiguration T F}

/-- A homomorphism into a template is equivalent to an ordinary embedding
into one of its blow-ups. Clone labels retain every source vertex. -/
theorem embedsInConfiguration_iff (T : ℕ → FiniteGraph r) (F : FiniteGraph r) :
    EmbedsInConfiguration T F ↔ ∃ j, ∃ f, F.2.IsHom (T j).2 f := by
  constructor
  · rintro ⟨j, sizes, _, f, hf⟩
    exact ⟨j, _, ((T j).2.blowup_projection sizes).comp hf.isHom⟩
  · rintro ⟨j, f, hf⟩
    obtain ⟨g, hg⟩ := F.2.embedding_blowup_of_hom (T j).2 hf (F.1 + 1)
      (by simp)
    exact ⟨j, fun _ => F.1 + 1, fun _ => Nat.succ_pos _, g, hg⟩

/-- Ordinary avoidance of the nonembeddability family is exactly membership
in the hereditary configuration class. -/
theorem free_configurationForbidden_iff (T : ℕ → FiniteGraph r)
    (G : FiniteGraph r) :
    SetFamily.Free (configurationForbidden T) G.2 ↔ EmbedsInConfiguration T G := by
  classical
  constructor
  · intro hG
    by_contra hn
    exact hG G hn ⟨id, Function.injective_id, G.2.isHom_id⟩
  · intro hG F hF
    rintro ⟨f, hf⟩
    obtain ⟨j, g, hg⟩ := (embedsInConfiguration_iff T G).mp hG
    exact hF ((embedsInConfiguration_iff T F).mpr ⟨j, _, hg.comp hf.isHom⟩)

/-- The configuration class is closed under blow-ups, so ordinary and
homomorphism avoidance agree for its defining forbidden family. -/
theorem homFree_configurationForbidden_iff (T : ℕ → FiniteGraph r)
    (G : FiniteGraph r) :
    SetFamily.HomFree (configurationForbidden T) G.2 ↔ EmbedsInConfiguration T G := by
  constructor
  · intro hG
    exact (free_configurationForbidden_iff T G).mp hG.free
  · intro hG F hF
    rintro ⟨f, hf⟩
    obtain ⟨j, g, hg⟩ := (embedsInConfiguration_iff T G).mp hG
    exact hF ((embedsInConfiguration_iff T F).mpr ⟨j, _, hg.comp hf⟩)

theorem template_homFree_configurationForbidden (T : ℕ → FiniteGraph r) (j : ℕ) :
    SetFamily.HomFree (configurationForbidden T) (T j).2 :=
  (homFree_configurationForbidden_iff T (T j)).mpr
    ((embedsInConfiguration_iff T (T j)).mpr ⟨j, id, (T j).2.isHom_id⟩)

/-- The upper bound comes from an actual homomorphism to a finite template. -/
theorem lagrangian_le_of_free_configurationForbidden
    (T : ℕ → FiniteGraph r) {a : ℝ} (ha : ∀ j, (T j).2.lagrangian ≤ a)
    (G : FiniteGraph r) (hG : SetFamily.Free (configurationForbidden T) G.2) :
    G.2.lagrangian ≤ a := by
  obtain ⟨j, f, hf⟩ := (embedsInConfiguration_iff T G).mp
    ((free_configurationForbidden_iff T G).mp hG)
  exact hf.lagrangian_le.trans (ha j)

theorem configuration_turanDensity_le (_hr : 0 < r)
    (T : ℕ → FiniteGraph r) {a : ℝ} (ha : ∀ j, (T j).2.lagrangian ≤ a) :
    SetFamily.turanDensity (configurationForbidden T) ≤ a := by
  have ha0 : 0 ≤ a := (T 0).2.lagrangian_nonneg.trans (ha 0)
  apply le_of_tendsto (SetFamily.normalizedExtremalDensity_tendsto
    (configurationForbidden T))
  filter_upwards [eventually_ge_atTop 1] with n hn
  by_cases hz : SetFamily.extremalNumber (configurationForbidden T) n = 0
  · simpa [SetFamily.normalizedExtremalDensity, hz] using ha0
  obtain ⟨G, hG, hcard⟩ := SetFamily.exists_extremal_of_ne_zero
    (configurationForbidden T) n hz
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h := G.normalizedPolynomial_le_lagrangian _ probabilityWeights_uniform
  rw [← G.oneEdge_homDensity_polynomial] at h
  have hu := h.trans (lagrangian_le_of_free_configurationForbidden T ha ⟨n, G⟩ hG)
  simpa [RGraph.oneEdge_homDensity, SetFamily.normalizedExtremalDensity, hcard] using hu

/-- The lower bound is supplied by genuine blow-ups of each finite template. -/
theorem template_lagrangian_le_configuration_turanDensity
    (T : ℕ → FiniteGraph r) (j : ℕ) :
    (T j).2.lagrangian ≤ SetFamily.turanDensity (configurationForbidden T) :=
  SetFamily.lagrangian_le_turanDensity_of_homFree _ (T j).2
    (template_homFree_configurationForbidden T j)

/-- Lemma 4.9's realization mechanism: a bounded sequence of actual finite
configuration templates approaching `a` defines a forbidden family of density
exactly `a`, by nonembeddability into their blow-ups. -/
theorem configuration_turanDensity_eq_of_tendsto (hr : 0 < r)
    (T : ℕ → FiniteGraph r) {a : ℝ}
    (hbound : ∀ j, (T j).2.lagrangian ≤ a)
    (hlim : Tendsto (fun j => (T j).2.lagrangian) atTop (𝓝 a)) :
    SetFamily.turanDensity (configurationForbidden T) = a := by
  apply le_antisymm (configuration_turanDensity_le hr T hbound)
  exact le_of_tendsto hlim
    (Eventually.of_forall (template_lagrangian_le_configuration_turanDensity T))

end IntervalsTuran.OriginalProof
