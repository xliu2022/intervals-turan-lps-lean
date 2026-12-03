/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.SpectralEigenvalues

/-!
# The exceptional eigenvalues of a connected finite Cayley graph

A sum-of-squares identity describes the equality cases at the valency and
its negative. Generation forces a valency eigenvector to be constant. A
nonzero eigenvector at negative valency gives an actual ±1-valued function
which changes sign across every generator edge.

Thus an ordinary Ramanujan statement excluding both exceptional values,
together with generation and absence of a bipartite sign function, implies
the full zero-sum bound needed by the hypergraph construction.
-/

@[expose] public section

open scoped BigOperators

namespace IntervalsTuran.Spectral.FiniteCayley

noncomputable section

/-- Exact signed edge-energy identity for the actual Cayley operator. -/
theorem sum_signed_difference_sq (G : FiniteCayley) (f : G.Vertex → ℝ) (ε : ℝ) :
    (∑ s ∈ G.generators, ∑ u, (f (u * s) - ε * f u)^2) =
      (1 + ε^2) * (G.valency : ℝ) * (∑ u, (f u)^2) -
        2 * ε * (∑ u, f u * G.adjacency f u) := by
  have hpoint (s : G.Vertex) :
      (∑ u, (f (u * s) - ε * f u)^2) =
        (∑ u, (f (u * s))^2) + ε^2 * (∑ u, (f u)^2) -
          (2 * ε) * (∑ u, f u * f (u * s)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro u _
    ring
  have hcross : (∑ s ∈ G.generators, ∑ u, f u * f (u * s)) =
      ∑ u, f u * G.adjacency f u := by
    simp only [adjacency, Finset.mul_sum]
    exact Finset.sum_comm
  simp_rw [hpoint, G.sum_right_translate (fun u => (f u)^2)]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hcross]
  simp only [Finset.sum_const, nsmul_eq_mul, valency]
  ring

/-- At either signed extremal eigenvalue, every generator edge satisfies
the corresponding pointwise equality. -/
theorem generator_relation_of_signed_eigenvector (G : FiniteCayley)
    (f : G.Vertex → ℝ) {ε : ℝ} (hε : ε^2 = 1)
    (heigen : G.adjacency f = fun u => (ε * (G.valency : ℝ)) * f u) :
    ∀ u s, s ∈ G.generators → f (u * s) = ε * f u := by
  have hcross : (∑ u, f u * G.adjacency f u) =
      (ε * (G.valency : ℝ)) * (∑ u, (f u)^2) := by
    rw [heigen, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    ring
  have henergy : (∑ s ∈ G.generators, ∑ u, (f (u * s) - ε * f u)^2) = 0 := by
    rw [G.sum_signed_difference_sq, hcross]
    calc
      _ = (1 - ε^2) * (G.valency : ℝ) * (∑ u, (f u)^2) := by ring
      _ = 0 := by rw [hε]; ring
  intro u s hs
  have hs0 : (∑ u, (f (u * s) - ε * f u)^2) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun t _ =>
      Finset.sum_nonneg (fun v _ => sq_nonneg _))).mp henergy s hs
  have hu0 : (f (u * s) - ε * f u)^2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => sq_nonneg _)).mp hs0 u (Finset.mem_univ u)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hu0)

/-- Invariance under all generators propagates to the generated subgroup. -/
theorem eq_const_of_generators_invariant (G : FiniteCayley)
    (hgen : Subgroup.closure (G.generators : Set G.Vertex) = ⊤)
    (f : G.Vertex → ℝ)
    (hinvariant : ∀ u s, s ∈ G.generators → f (u * s) = f u) :
    ∀ u, f u = f 1 := by
  have hclosure (s : G.Vertex)
      (hs : s ∈ Subgroup.closure (G.generators : Set G.Vertex)) :
      ∀ u, f (u * s) = f u := by
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hs
    · intro s hs u
      exact hinvariant u s hs
    · intro u
      simp
    · intro a b ha hb hA hB u
      rw [← mul_assoc, hB, hA]
    · intro a ha hA u
      simpa only [mul_assoc, inv_mul_cancel, mul_one] using (hA (u * a⁻¹)).symm
  intro u
  have hu : u ∈ Subgroup.closure (G.generators : Set G.Vertex) := by rw [hgen]; trivial
  simpa only [one_mul] using hclosure u hu 1

/-- In a generated Cayley graph, a zero-sum valency eigenvector is zero. -/
theorem zero_of_zeroSum_valency_eigenvector (G : FiniteCayley)
    (hgen : Subgroup.closure (G.generators : Set G.Vertex) = ⊤)
    (f : G.Vertex → ℝ) (hzero : ∑ u, f u = 0)
    (heigen : G.adjacency f = fun u => (G.valency : ℝ) * f u) : f = 0 := by
  have hinvariant : ∀ u s, s ∈ G.generators → f (u * s) = f u := by
    simpa only [one_mul] using G.generator_relation_of_signed_eigenvector f
      (ε := 1) (by norm_num) (by simpa only [one_mul] using heigen)
  have hconst := G.eq_const_of_generators_invariant hgen f hinvariant
  have hsum : (G.order : ℝ) * f 1 = 0 := by
    simpa only [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, order] using hzero
  have h1 : f 1 = 0 := (mul_eq_zero.mp hsum).resolve_left G.order_real_ne_zero
  funext u
  exact (hconst u).trans h1

/-- An actual two-colouring by real signs, reversed by every generator
edge. This definition refers directly to the group action. -/
def HasBipartiteSign (G : FiniteCayley) : Prop :=
  ∃ σ : G.Vertex → ℝ, (∀ u, σ u = 1 ∨ σ u = -1) ∧
    ∀ u s, s ∈ G.generators → σ (u * s) = -σ u

/-- The negative-valency exception produces a genuine ±1 sign function
when the generators generate the group. -/
theorem bipartiteSign_of_neg_valency_eigenvector (G : FiniteCayley)
    (hgen : Subgroup.closure (G.generators : Set G.Vertex) = ⊤)
    (f : G.Vertex → ℝ) (hf : f ≠ 0)
    (heigen : G.adjacency f = fun u => -(G.valency : ℝ) * f u) :
    G.HasBipartiteSign := by
  classical
  have hflip : ∀ u s, s ∈ G.generators → f (u * s) = -f u := by
    simpa only [neg_one_mul] using G.generator_relation_of_signed_eigenvector f
      (ε := -1) (by norm_num) (by simpa only [neg_one_mul] using heigen)
  have hsquare : ∀ u, (f u)^2 = (f 1)^2 :=
    G.eq_const_of_generators_invariant hgen (fun u => (f u)^2)
      (fun u s hs => by rw [hflip u s hs, neg_sq])
  have hex : ∃ v, f v ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (funext h)
  obtain ⟨v, hv⟩ := hex
  have hnonzero (u : G.Vertex) : f u ≠ 0 := by
    intro hu
    have h1 := hsquare u
    have h2 := hsquare v
    rw [hu] at h1
    nlinarith [sq_pos_of_ne_zero hv]
  let σ : G.Vertex → ℝ := fun u => if 0 < f u then 1 else -1
  refine ⟨σ, fun u => ?_, fun u s hs => ?_⟩
  · dsimp only [σ]
    split_ifs <;> simp
  · change (if 0 < f (u * s) then (1 : ℝ) else -1) =
      -(if 0 < f u then (1 : ℝ) else -1)
    rw [hflip u s hs]
    by_cases hp : 0 < f u
    · have hn : ¬ 0 < -f u := by linarith
      simp only [ite_eq_left hp, ite_eq_right hn]
    · have hn : 0 < -f u := by
        have hlt : f u < 0 := lt_of_le_of_ne (le_of_not_gt hp) (hnonzero u)
        linarith
      simp only [ite_eq_right hp, ite_eq_left hn, neg_neg]

/-- The ordinary real-eigenvalue Ramanujan formulation, which exempts both
valency and negative valency. This statement alone does not bound the
entire zero-sum space. -/
def HasNontrivialEigenvalueBound (G : FiniteCayley) (θ : ℝ) : Prop :=
  ∀ (μ : ℝ) (f : G.Vertex → ℝ), f ≠ 0 →
    μ ≠ (G.valency : ℝ) → μ ≠ -(G.valency : ℝ) →
    G.adjacency f = (fun u => μ * f u) → |μ| ≤ θ

/-- Ordinary Ramanujan eigenvalue bounds give the required full zero-sum
norm bound after both exceptional eigenspaces have been excluded. -/
theorem hasZeroSumBound_of_ramanujan_generation_noSign (G : FiniteCayley)
    {θ : ℝ} (hθ : 0 ≤ θ) (hbound : G.HasNontrivialEigenvalueBound θ)
    (hgen : Subgroup.closure (G.generators : Set G.Vertex) = ⊤)
    (hnoSign : ¬ G.HasBipartiteSign) : G.HasZeroSumBound θ := by
  apply G.hasZeroSumBound_of_eigenvalueBound hθ
  intro μ f hzero hf heigen
  apply hbound μ f hf ?_ ?_ heigen
  · intro hμ
    subst μ
    exact hf (G.zero_of_zeroSum_valency_eigenvector hgen f hzero heigen)
  · intro hμ
    subst μ
    exact hnoSign (G.bipartiteSign_of_neg_valency_eigenvector hgen f hf heigen)

end

end IntervalsTuran.Spectral.FiniteCayley

namespace IntervalsTuran.OriginalProof.Section2.LPS

/-- Exact eigenvalue version of the remaining spectral input. -/
def SequenceZeroSumEigenvalueBound : Prop :=
  ∀ j, (sequenceGraph j).HasZeroSumEigenvalueBound (2 * Real.sqrt 137)

theorem sequenceZeroSumBound_iff_eigenvalueBound :
    SequenceZeroSumBound ↔ SequenceZeroSumEigenvalueBound := by
  constructor
  · intro h j
    exact (sequenceGraph j).hasZeroSumEigenvalueBound_of_bound (h j)
  · intro h j
    exact (sequenceGraph j).hasZeroSumBound_of_eigenvalueBound
      (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (h j)

/-- A precise sufficient form of the ordinary LPS Ramanujan statement.
All three hypotheses here remain explicit mathematical obligations. -/
theorem sequenceZeroSumBound_of_ramanujan_generation_noSign
    (hbound : ∀ j, (sequenceGraph j).HasNontrivialEigenvalueBound (2 * Real.sqrt 137))
    (hgen : SequenceGenerates)
    (hnoSign : ∀ j, ¬ (sequenceGraph j).HasBipartiteSign) : SequenceZeroSumBound := by
  intro j
  exact (sequenceGraph j).hasZeroSumBound_of_ramanujan_generation_noSign
    (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (hbound j) (hgen j) (hnoSign j)

end IntervalsTuran.OriginalProof.Section2.LPS
