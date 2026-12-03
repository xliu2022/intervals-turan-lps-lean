/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section4.AConfiguration
public import IntervalsTuran.Density.FamilyUpper
public import IntervalsTuran.Hypergraph.LagrangianHom
public import IntervalsTuran.Construction.CompleteJoinBounds
public import IntervalsTuran.OriginalProof.Section2.LimitCharacterization

/-!
# Original proof, Section 5: simultaneous density and Lagrangian witnesses

For each nonempty finite template, choose a largest-edge sample from a
Lagrangian-maximizing real probability weighting. The exact first moment
puts the sample's ordinary binomial edge density above the template's
Lagrangian. The sample projection puts its Lagrangian below the template's,
and the uniform weighting bounds it from below by the binomial sampling
factor times its ordinary density.

As the sample order grows, that factor tends to one. Thus a convergent
sequence of actual template Lagrangians gives actual graphs of growing order
whose ordinary densities and Lagrangians both approach the same value.
The samples remain in the hereditary blow-up configuration class, so the
specialization below supplies the paper's witnesses for configurationValue.
No general characterization of the entire Turan spectrum is assumed.
-/

@[expose] public section

namespace IntervalsTuran.OriginalProof.Section5

open Filter Set Density RGraph
open scoped Topology BigOperators

noncomputable section

variable {r : ℕ}

/-- The ordinary edge density, with binomial rather than ordered-tuple
normalization. All witnesses below have order at least the uniformity. -/
def ordinaryDensity (G : FiniteGraph r) : ℝ :=
  (G.2.edges.card : ℝ) / (G.1.choose r : ℝ)

theorem samplingFactor_pos {N : ℕ} (hN : 0 < N) (hr : r ≤ N) :
    0 < samplingFactor r N := by
  unfold samplingFactor
  exact div_pos
    (mul_pos (by exact_mod_cast Nat.factorial_pos r)
      (by exact_mod_cast Nat.choose_pos hr))
    (pow_pos (by exact_mod_cast hN) r)

/-- Uniform weights bound the ordinary density times the exact sampling
factor by the finite graph's real-weight Lagrangian. -/
theorem samplingFactor_mul_ordinaryDensity_le (G : FiniteGraph r)
    (hN : 0 < G.1) (hr : r ≤ G.1) :
    samplingFactor r G.1 * ordinaryDensity G ≤ G.2.lagrangian := by
  let _ : Nonempty (Fin G.1) := ⟨⟨0, hN⟩⟩
  have h := G.2.normalizedPolynomial_le_lagrangian _ probabilityWeights_uniform
  rw [← G.2.oneEdge_homDensity_polynomial, G.2.oneEdge_homDensity] at h
  have hc : (G.1.choose r : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hr).ne'
  have hn : (G.1 : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  calc
    samplingFactor r G.1 * ordinaryDensity G =
        (r.factorial : ℝ) * G.2.edges.card / (G.1 : ℝ)^r := by
      unfold samplingFactor ordinaryDensity
      field_simp [hc, hn]
    _ ≤ _ := by simpa only [Fintype.card_fin] using h

theorem ordinaryDensity_le_lagrangian_div (G : FiniteGraph r)
    (hN : 0 < G.1) (hr : r ≤ G.1) :
    ordinaryDensity G ≤ G.2.lagrangian / samplingFactor r G.1 := by
  apply (le_div_iff₀ (samplingFactor_pos hN hr)).mpr
  simpa only [mul_comm] using samplingFactor_mul_ordinaryDensity_le G hN hr

/-- Some genuine finite sample has ordinary density at least the real-weight
Lagrangian of its nonempty template. This is a finite maximum/first-moment
argument, with no rational approximation of the maximizing weights. -/
theorem exists_sample_density_ge (G : FiniteGraph r) (hG : 0 < G.1)
    (N : ℕ) (hN : r ≤ N) :
    ∃ f : Fin N → Fin G.1,
      G.2.lagrangian ≤ ordinaryDensity ⟨N, G.2.sample N f⟩ := by
  classical
  let _ : Nonempty (Fin G.1) := ⟨⟨0, hG⟩⟩
  obtain ⟨x, hx, hmax⟩ := G.2.exists_lagrangian_maximizer
  obtain ⟨f, _, hf⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Fin N → Fin G.1))
    (fun f => ((G.2.sample N f).edges.card : ℝ)) Finset.univ_nonempty
  have hmean := weightedMean_mono x hx.1 (fun g => hf g (Finset.mem_univ g))
  rw [G.2.weightedMean_sample_card x hx.2, weightedMean_const x hx.2, hmax] at hmean
  have hc : (0 : ℝ) < N.choose r := by exact_mod_cast Nat.choose_pos hN
  refine ⟨f, (le_div_iff₀ hc).mpr ?_⟩
  simpa only [mul_comm] using hmean

/-- A selected actual sample at the prescribed order. -/
def sampleWitness (G : FiniteGraph r) (hG : 0 < G.1) (N : ℕ) (hN : r ≤ N) :
    FiniteGraph r :=
  ⟨N, G.2.sample N (Classical.choose (exists_sample_density_ge G hG N hN))⟩

@[simp] theorem sampleWitness_order (G : FiniteGraph r) (hG : 0 < G.1)
    (N : ℕ) (hN : r ≤ N) : (sampleWitness G hG N hN).1 = N := rfl

theorem sampleWitness_hom (G : FiniteGraph r) (hG : 0 < G.1)
    (N : ℕ) (hN : r ≤ N) :
    ∃ f, (sampleWitness G hG N hN).2.IsHom G.2 f :=
  ⟨_, G.2.sample_projection N _⟩

theorem sampleWitness_lagrangian_le (G : FiniteGraph r) (hG : 0 < G.1)
    (N : ℕ) (hN : r ≤ N) :
    (sampleWitness G hG N hN).2.lagrangian ≤ G.2.lagrangian :=
  (G.2.sample_projection N _).lagrangian_le

theorem lagrangian_le_sampleWitness_density (G : FiniteGraph r) (hG : 0 < G.1)
    (N : ℕ) (hN : r ≤ N) :
    G.2.lagrangian ≤ ordinaryDensity (sampleWitness G hG N hN) :=
  Classical.choose_spec (exists_sample_density_ge G hG N hN)

/-- Samples of order `n+r+1` from the `n`th actual finite template. -/
def witnessSequence (T : ℕ → FiniteGraph r) (hT : ∀ n, 0 < (T n).1)
    (n : ℕ) : FiniteGraph r :=
  sampleWitness (T n) (hT n) (n + r + 1) (by omega)

@[simp] theorem witnessSequence_order (T : ℕ → FiniteGraph r)
    (hT : ∀ n, 0 < (T n).1) (n : ℕ) :
    (witnessSequence T hT n).1 = n + r + 1 := rfl

theorem witnessSequence_order_tendsto (T : ℕ → FiniteGraph r)
    (hT : ∀ n, 0 < (T n).1) :
    Tendsto (fun n => (witnessSequence T hT n).1) atTop atTop := by
  simpa only [witnessSequence_order, Nat.add_assoc] using
    (tendsto_add_atTop_nat (r + 1))

theorem witnessSequence_lagrangian_le (T : ℕ → FiniteGraph r)
    (hT : ∀ n, 0 < (T n).1) (n : ℕ) :
    (witnessSequence T hT n).2.lagrangian ≤ (T n).2.lagrangian :=
  sampleWitness_lagrangian_le _ _ _ _

theorem lagrangian_le_witnessSequence_density (T : ℕ → FiniteGraph r)
    (hT : ∀ n, 0 < (T n).1) (n : ℕ) :
    (T n).2.lagrangian ≤ ordinaryDensity (witnessSequence T hT n) :=
  lagrangian_le_sampleWitness_density _ _ _ _

theorem witnessSequence_factor_tendsto (T : ℕ → FiniteGraph r)
    (hT : ∀ n, 0 < (T n).1) :
    Tendsto (fun n => samplingFactor r (witnessSequence T hT n).1) atTop (𝓝 1) :=
  (samplingFactor_tendsto r).comp (witnessSequence_order_tendsto T hT)

/-- The sample Lagrangians converge to the template limit by a two-sided
finite bound with the exact binomial sampling factor. -/
theorem witnessSequence_lagrangian_tendsto (T : ℕ → FiniteGraph r)
    (hT : ∀ n, 0 < (T n).1) {x : ℝ}
    (hlim : Tendsto (fun n => (T n).2.lagrangian) atTop (𝓝 x)) :
    Tendsto (fun n => (witnessSequence T hT n).2.lagrangian) atTop (𝓝 x) := by
  have hlo : Tendsto (fun n => samplingFactor r (witnessSequence T hT n).1 *
      (T n).2.lagrangian) atTop (𝓝 x) := by
    simpa only [one_mul] using (witnessSequence_factor_tendsto T hT).mul hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hlim
    (fun n => ?_) (witnessSequence_lagrangian_le T hT)
  have hp : 0 < samplingFactor r (witnessSequence T hT n).1 :=
    samplingFactor_pos (by simp only [witnessSequence_order]; omega) (by simp only [witnessSequence_order]; omega)
  exact (mul_le_mul_of_nonneg_left (lagrangian_le_witnessSequence_density T hT n) hp.le).trans
    (samplingFactor_mul_ordinaryDensity_le _ (by simp only [witnessSequence_order]; omega) (by simp only [witnessSequence_order]; omega))

/-- The ordinary binomial edge densities converge to that same limit. -/
theorem witnessSequence_density_tendsto (T : ℕ → FiniteGraph r)
    (hT : ∀ n, 0 < (T n).1) {x : ℝ}
    (hlim : Tendsto (fun n => (T n).2.lagrangian) atTop (𝓝 x)) :
    Tendsto (fun n => ordinaryDensity (witnessSequence T hT n)) atTop (𝓝 x) := by
  have hhi : Tendsto (fun n => (T n).2.lagrangian /
      samplingFactor r (witnessSequence T hT n).1) atTop (𝓝 x) := by
    convert hlim.div (witnessSequence_factor_tendsto T hT)
      (by norm_num : (1 : ℝ) ≠ 0) using 1 <;> simp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlim hhi
    (lagrangian_le_witnessSequence_density T hT) (fun n => ?_)
  have hp : 0 < samplingFactor r (witnessSequence T hT n).1 :=
    samplingFactor_pos (by simp only [witnessSequence_order]; omega) (by simp only [witnessSequence_order]; omega)
  exact (ordinaryDensity_le_lagrangian_div _ (by simp only [witnessSequence_order]; omega) (by simp only [witnessSequence_order]; omega)).trans
    (div_le_div_of_nonneg_right (witnessSequence_lagrangian_le T hT n) hp.le)

/-- The witnesses embed into actual blow-ups of their templates, hence avoid
the paper's nonembeddability forbidden family. -/
theorem witnessSequence_configuration_free (T : ℕ → FiniteGraph r)
    (hT : ∀ n, 0 < (T n).1) (n : ℕ) :
    SetFamily.Free (configurationForbidden T) (witnessSequence T hT n).2 := by
  obtain ⟨f, hf⟩ := sampleWitness_hom (T n) (hT n) (n + r + 1) (by omega)
  apply (free_configurationForbidden_iff T (witnessSequence T hT n)).mpr
  exact (embedsInConfiguration_iff T _).mpr ⟨n, f, hf⟩

/-- Joint density/Lagrangian witnesses for the actual infinite A-configuration
value. The forbidden family is its genuine nonembeddability family. -/
theorem exists_aConfiguration_witnessSequence (m : ℕ) (H : ℕ → FiniteGraph 3)
    (hH : ∀ i, 0 < (H i).1) :
    ∃ G : ℕ → FiniteGraph 3,
      (∀ n, (G n).1 = n + 4) ∧
      (∀ n, SetFamily.Free (aConfigurationForbidden m H) (G n).2) ∧
      (∀ n, (G n).2.lagrangian ≤ configurationValue m H) ∧
      Tendsto (fun n => (G n).1) atTop atTop ∧
      Tendsto (fun n => ordinaryDensity (G n)) atTop (𝓝 (configurationValue m H)) ∧
      Tendsto (fun n => (G n).2.lagrangian) atTop (𝓝 (configurationValue m H)) := by
  let T : ℕ → FiniteGraph 3 := configurationTemplate m H 0
  have hT : ∀ n, 0 < (T n).1 := configurationTemplate_pos m H hH 0
  refine ⟨witnessSequence T hT, ?_, ?_, ?_, witnessSequence_order_tendsto T hT,
    witnessSequence_density_tendsto T hT (configurationTemplate_lagrangian_tendsto m H hH),
    witnessSequence_lagrangian_tendsto T hT (configurationTemplate_lagrangian_tendsto m H hH)⟩
  · intro n
    simp only [witnessSequence_order]
  · exact witnessSequence_configuration_free T hT
  · intro n
    exact (witnessSequence_lagrangian_le T hT n).trans
      (configurationTemplate_lagrangian_le m H hH n)


/-! ## The actual complete joins in Lemma 5.3 -/

/-- `M` copies of the finite input, with every transversal-to-parts edge
added, then relabeled on an initial segment of the natural numbers. -/
def finiteCompleteJoin (G : FiniteGraph r) (M : ℕ) : FiniteGraph r :=
  ⟨Fintype.card (Fin M × Fin G.1),
    (G.2.completeJoin (Fin M)).pullback
      (Fintype.equivFin (Fin M × Fin G.1)).symm.toEmbedding⟩

@[simp] theorem finiteCompleteJoin_order (G : FiniteGraph r) (M : ℕ) :
    (finiteCompleteJoin G M).1 = M * G.1 := by
  simp only [finiteCompleteJoin, Fintype.card_prod, Fintype.card_fin]

theorem finiteCompleteJoin_lagrangian (G : FiniteGraph r) (M : ℕ) :
    (finiteCompleteJoin G M).2.lagrangian =
      (G.2.completeJoin (Fin M)).lagrangian :=
  le_antisymm
    ((G.2.completeJoin (Fin M)).pullback_equiv_embedding
      (Fintype.equivFin (Fin M × Fin G.1)).symm).isHom.lagrangian_le
    ((G.2.completeJoin (Fin M)).pullback_equiv_inverse
      (Fintype.equivFin (Fin M × Fin G.1)).symm).isHom.lagrangian_le

/-- The exact finite edge count retains both within-part collision terms. -/
theorem finiteCompleteJoin_edges (G : FiniteGraph r) (hr : 0 < r) (M : ℕ) :
    ((finiteCompleteJoin G M).2.edges.card : ℝ) =
      ((M * G.1).choose r : ℝ) - (M : ℝ) * (G.1.choose r : ℝ) +
        (M : ℝ) * (G.2.edges.card : ℝ) := by
  have hrel := (G.2.completeJoin (Fin M)).pullback_equiv_polynomial
    (Fintype.equivFin (Fin M × Fin G.1)).symm (fun _ => (1 : ℝ))
  have hcard : ((finiteCompleteJoin G M).2.edges.card : ℝ) =
      ((G.2.completeJoin (Fin M)).edges.card : ℝ) := by
    simpa only [finiteCompleteJoin, Function.comp_def, RGraph.edgePolynomial_uniform,
      one_pow, mul_one] using hrel
  have h := G.2.completeJoin_normalizedPolynomial hr (I := Fin M) (fun _ => (1 : ℝ))
  simp only [RGraph.edgePolynomial_uniform, one_pow, mul_one,
    RGraph.complete_edge_card, Fintype.card_prod, Fintype.card_fin,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  rw [hcard]
  have hf : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  nlinarith

theorem finiteCompleteJoin_lagrangian_le (G : FiniteGraph r) (hr : 0 < r)
    (M : ℕ) (hM : 0 < M) :
    (finiteCompleteJoin G M).2.lagrangian ≤
      1 - (1 - G.2.lagrangian) / (M : ℝ) ^ (r - 1) := by
  let _ : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  rw [finiteCompleteJoin_lagrangian]
  simpa only [Fintype.card_fin] using G.2.completeJoin_lagrangian_le hr (Fin M)

/-- The ordered edge density is the ordinary binomial density multiplied
by the exact sampling factor. -/
theorem homDensity_eq_factor_density (G : FiniteGraph r)
    (hG : 0 < G.1) (hrG : r ≤ G.1) :
    (oneEdge r).homDensity G.2 = samplingFactor r G.1 * ordinaryDensity G := by
  have hc : (G.1.choose r : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hrG).ne'
  have hn : (G.1 : ℝ) ≠ 0 := by exact_mod_cast hG.ne'
  rw [G.2.oneEdge_homDensity]
  simp only [Fintype.card_fin, samplingFactor, ordinaryDensity]
  field_simp [hc, hn]

/-- Exact ordered density of an actual finite complete join. The two
sampling factors are what correct the ideal infinite-join expression. -/
theorem finiteCompleteJoin_homDensity (G : FiniteGraph r) (hr : 0 < r)
    (hG : 0 < G.1) (M : ℕ) (hM : 0 < M) :
    (oneEdge r).homDensity (finiteCompleteJoin G M).2 =
      samplingFactor r (M * G.1) -
        (samplingFactor r G.1 - (oneEdge r).homDensity G.2) /
          (M : ℝ) ^ (r - 1) := by
  have hm : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hn : (G.1 : ℝ) ≠ 0 := by exact_mod_cast hG.ne'
  rw [RGraph.oneEdge_homDensity, finiteCompleteJoin_edges G hr,
    RGraph.oneEdge_homDensity]
  simp only [Fintype.card_fin, finiteCompleteJoin_order, samplingFactor, Nat.cast_mul]
  obtain ⟨s, rfl⟩ : ∃ s : ℕ, r = s + 1 := ⟨r - 1, (Nat.sub_add_cancel hr).symm⟩
  simp only [Nat.add_sub_cancel, mul_pow, pow_succ]
  field_simp [hm, hn]
  <;> ring


theorem homDensity_le_lagrangian (G : FiniteGraph r) (hG : 0 < G.1) :
    (oneEdge r).homDensity G.2 ≤ G.2.lagrangian := by
  let _ : Nonempty (Fin G.1) := ⟨⟨0, hG⟩⟩
  rw [G.2.oneEdge_homDensity_polynomial]
  exact G.2.normalizedPolynomial_le_lagrangian _ probabilityWeights_uniform

theorem homDensity_tendsto_of_density (G : ℕ → FiniteGraph r)
    (hG : ∀ n, 0 < (G n).1) (hrG : ∀ n, r ≤ (G n).1)
    (horder : Tendsto (fun n => (G n).1) atTop atTop) {x : ℝ}
    (hdensity : Tendsto (fun n => ordinaryDensity (G n)) atTop (𝓝 x)) :
    Tendsto (fun n => (oneEdge r).homDensity (G n).2) atTop (𝓝 x) := by
  have h : Tendsto (fun n => samplingFactor r (G n).1 * ordinaryDensity (G n))
      atTop (𝓝 x) := by
    simpa only [one_mul, Function.comp_def] using ((samplingFactor_tendsto r).comp horder).mul hdensity
  exact h.congr fun n => (homDensity_eq_factor_density (G n) (hG n) (hrG n)).symm

theorem density_tendsto_of_homDensity (G : ℕ → FiniteGraph r)
    (hG : ∀ n, 0 < (G n).1) (hrG : ∀ n, r ≤ (G n).1)
    (horder : Tendsto (fun n => (G n).1) atTop atTop) {x : ℝ}
    (hhom : Tendsto (fun n => (oneEdge r).homDensity (G n).2) atTop (𝓝 x)) :
    Tendsto (fun n => ordinaryDensity (G n)) atTop (𝓝 x) := by
  have h : Tendsto (fun n => (oneEdge r).homDensity (G n).2 /
      samplingFactor r (G n).1) atTop (𝓝 x) := by
    convert hhom.div ((samplingFactor_tendsto r).comp horder)
      (by norm_num : (1 : ℝ) ≠ 0) using 1 <;> first | rfl | simp
  apply h.congr
  intro n
  rw [homDensity_eq_factor_density (G n) (hG n) (hrG n)]
  exact mul_div_cancel_left₀ _ (samplingFactor_pos (hG n) (hrG n)).ne'

theorem finiteCompleteJoin_order_tendsto (G : ℕ → FiniteGraph r)
    (horder : Tendsto (fun n => (G n).1) atTop atTop) (M : ℕ) (hM : 0 < M) :
    Tendsto (fun n => (finiteCompleteJoin (G n) M).1) atTop atTop := by
  simpa only [finiteCompleteJoin_order] using horder.const_mul_atTop' hM

/-- Ordinary-density convergence of the input determines the ordered density
of its actual complete joins. No asymptotic graph replacement is used. -/
theorem finiteCompleteJoin_homDensity_tendsto (G : ℕ → FiniteGraph r)
    (hr : 0 < r) (hG : ∀ n, 0 < (G n).1) (hrG : ∀ n, r ≤ (G n).1)
    (horder : Tendsto (fun n => (G n).1) atTop atTop) {x : ℝ}
    (hdensity : Tendsto (fun n => ordinaryDensity (G n)) atTop (𝓝 x))
    (M : ℕ) (hM : 0 < M) :
    Tendsto (fun n => (oneEdge r).homDensity (finiteCompleteJoin (G n) M).2)
      atTop (𝓝 (1 - (1 - x) / (M : ℝ) ^ (r - 1))) := by
  have hs : Tendsto (fun n => samplingFactor r (G n).1) atTop (𝓝 1) :=
    (samplingFactor_tendsto r).comp horder
  have hsM : Tendsto (fun n => samplingFactor r (M * (G n).1)) atTop (𝓝 1) :=
    (samplingFactor_tendsto r).comp (horder.const_mul_atTop' hM)
  have hhom := homDensity_tendsto_of_density G hG hrG horder hdensity
  have h := hsM.sub ((hs.sub hhom).div_const ((M : ℝ) ^ (r - 1)))
  apply h.congr
  intro n
  exact (finiteCompleteJoin_homDensity (G n) hr (hG n) M hM).symm

theorem finiteCompleteJoin_density_tendsto (G : ℕ → FiniteGraph r)
    (hr : 0 < r) (hG : ∀ n, 0 < (G n).1) (hrG : ∀ n, r ≤ (G n).1)
    (horder : Tendsto (fun n => (G n).1) atTop atTop) {x : ℝ}
    (hdensity : Tendsto (fun n => ordinaryDensity (G n)) atTop (𝓝 x))
    (M : ℕ) (hM : 0 < M) :
    Tendsto (fun n => ordinaryDensity (finiteCompleteJoin (G n) M))
      atTop (𝓝 (1 - (1 - x) / (M : ℝ) ^ (r - 1))) := by
  apply density_tendsto_of_homDensity (fun n => finiteCompleteJoin (G n) M)
    (fun n => by simpa only [finiteCompleteJoin_order] using Nat.mul_pos hM (hG n))
    (fun n => ?_) (finiteCompleteJoin_order_tendsto G horder M hM)
    (finiteCompleteJoin_homDensity_tendsto G hr hG hrG horder hdensity M hM)
  simp only [finiteCompleteJoin_order]
  exact (hrG n).trans (by nlinarith [hM])

/-- If ordinary density and Lagrangian of the input have the same limit,
then the complete joins have the transformed Lagrangian limit. This is the
original Lemma 5.3 squeeze: uniform density below, weighted join bound above. -/
theorem finiteCompleteJoin_lagrangian_tendsto (G : ℕ → FiniteGraph r)
    (hr : 0 < r) (hG : ∀ n, 0 < (G n).1) (hrG : ∀ n, r ≤ (G n).1)
    (horder : Tendsto (fun n => (G n).1) atTop atTop) {x : ℝ}
    (hdensity : Tendsto (fun n => ordinaryDensity (G n)) atTop (𝓝 x))
    (hlagrangian : Tendsto (fun n => (G n).2.lagrangian) atTop (𝓝 x))
    (M : ℕ) (hM : 0 < M) :
    Tendsto (fun n => (finiteCompleteJoin (G n) M).2.lagrangian)
      atTop (𝓝 (1 - (1 - x) / (M : ℝ) ^ (r - 1))) := by
  have hlo := finiteCompleteJoin_homDensity_tendsto G hr hG hrG horder hdensity M hM
  have hhi : Tendsto (fun n => 1 - (1 - (G n).2.lagrangian) /
      (M : ℝ) ^ (r - 1)) atTop (𝓝 (1 - (1 - x) / (M : ℝ) ^ (r - 1))) :=
    tendsto_const_nhds.sub ((tendsto_const_nhds.sub hlagrangian).div_const _)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi
    (fun n => homDensity_le_lagrangian _
      (by simpa only [finiteCompleteJoin_order] using Nat.mul_pos hM (hG n)))
    (fun n => finiteCompleteJoin_lagrangian_le (G n) hr M hM)

/-- Original Lemma 5.3, with explicit growing finite witnesses and both
limits retained. Sampling first makes the input sequence tight; the output
is then exactly the `M`-part complete join of those samples. -/
theorem exists_completeJoin_witnessSequence (T : ℕ → FiniteGraph r)
    (hT : ∀ n, 0 < (T n).1) {x : ℝ}
    (hlim : Tendsto (fun n => (T n).2.lagrangian) atTop (𝓝 x))
    (hr : 0 < r) (M : ℕ) (hM : 0 < M) :
    ∃ G : ℕ → FiniteGraph r,
      (∀ n, (G n).1 = M * (n + r + 1)) ∧
      (∀ n, 0 < (G n).1) ∧
      Tendsto (fun n => (G n).1) atTop atTop ∧
      Tendsto (fun n => ordinaryDensity (G n))
        atTop (𝓝 (1 - (1 - x) / (M : ℝ) ^ (r - 1))) ∧
      Tendsto (fun n => (G n).2.lagrangian)
        atTop (𝓝 (1 - (1 - x) / (M : ℝ) ^ (r - 1))) := by
  let S := witnessSequence T hT
  have hS : ∀ n, 0 < (S n).1 := by
    intro n
    simp only [S, witnessSequence_order]
    omega
  have hrS : ∀ n, r ≤ (S n).1 := by
    intro n
    simp only [S, witnessSequence_order]
    omega
  have horder := witnessSequence_order_tendsto T hT
  have hdensity := witnessSequence_density_tendsto T hT hlim
  have hlagrangian := witnessSequence_lagrangian_tendsto T hT hlim
  refine ⟨fun n => finiteCompleteJoin (S n) M, ?_, ?_,
    finiteCompleteJoin_order_tendsto S horder M hM,
    finiteCompleteJoin_density_tendsto S hr hS hrS horder hdensity M hM,
    finiteCompleteJoin_lagrangian_tendsto S hr hS hrS horder hdensity hlagrangian M hM⟩
  · intro n
    simp only [finiteCompleteJoin_order, S, witnessSequence_order]
  · intro n
    simpa only [finiteCompleteJoin_order] using Nat.mul_pos hM (hS n)

/-- The same explicit sequence realizes the joined value as an ordinary
Turán density through the eventual-homomorphism forbidden family. -/
theorem completeJoin_mem_turanSpectrum_of_lagrangian_limit
    (T : ℕ → FiniteGraph r) (hT : ∀ n, 0 < (T n).1) {x : ℝ}
    (hlim : Tendsto (fun n => (T n).2.lagrangian) atTop (𝓝 x))
    (hr : 0 < r) (M : ℕ) (hM : 0 < M) :
    1 - (1 - x) / (M : ℝ) ^ (r - 1) ∈ turanSpectrum r := by
  obtain ⟨G, _, _, _, _, hG⟩ := exists_completeJoin_witnessSequence T hT hlim hr M hM
  exact mem_turanSpectrum_of_lagrangian_limit G hG

end

end IntervalsTuran.OriginalProof.Section5
