/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.SpectralConnectivity
public import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Eigenvalue and full zero-sum norm formulations for the actual Cayley operator

The inverse-closed generator set makes the actual finite-sum adjacency
operator symmetric on real Euclidean space. Its zero-sum subspace is
invariant. The finite-dimensional spectral theorem on that subspace turns
bounds on all its nonzero real eigenvectors into the full norm estimate.

All spectral bounds in this module are explicit hypotheses. In particular,
this bridge does not prove the Ramanujan bound for the LPS generators.
-/

@[expose] public section

open scoped BigOperators

namespace IntervalsTuran.OriginalProof.Section2

/-- A real finite-dimensional symmetric operator is norm-bounded once all
of its nonzero eigenvectors have eigenvalues in the specified interval. -/
theorem symmetric_norm_le_of_eigenvector_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (T : E →ₗ[ℝ] E) (hT : T.IsSymmetric)
    {θ : ℝ} (hθ : 0 ≤ θ)
    (heigen : ∀ (μ : ℝ) (v : E), v ≠ 0 → T v = μ • v → |μ| ≤ θ)
    (v : E) : ‖T v‖ ≤ θ * ‖v‖ := by
  let b := hT.eigenvectorBasis rfl
  have he (i : Fin (Module.finrank ℝ E)) : |hT.eigenvalues rfl i| ≤ θ :=
    heigen _ _ (hT.hasEigenvector_eigenvectorBasis rfl i).2
      (hT.apply_eigenvectorBasis rfl i)
  have he2 (i : Fin (Module.finrank ℝ E)) : (hT.eigenvalues rfl i)^2 ≤ θ^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (he i) 2
  have hsq : ‖T v‖^2 ≤ (θ * ‖v‖)^2 := by
    calc
      ‖T v‖^2 = ∑ i, (b.repr (T v) i)^2 := by
        rw [← b.repr.norm_map (T v), EuclideanSpace.real_norm_sq_eq]
      _ = ∑ i, (hT.eigenvalues rfl i)^2 * (b.repr v i)^2 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hT.eigenvectorBasis_apply_self_apply rfl v i, mul_pow]
        rfl
      _ ≤ ∑ i, θ^2 * (b.repr v i)^2 :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (he2 i) (sq_nonneg _))
      _ = (θ * ‖v‖)^2 := by
        rw [← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq, b.repr.norm_map, mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hθ (norm_nonneg _))).mp hsq

end IntervalsTuran.OriginalProof.Section2

namespace IntervalsTuran.Spectral.FiniteCayley

noncomputable section

/-- The finite inverse-closed generator sum is invariant under inversion. -/
theorem sum_generators_inv (G : FiniteCayley) (f : G.Vertex → ℝ) :
    ∑ s ∈ G.generators, f s⁻¹ = ∑ s ∈ G.generators, f s := by
  classical
  have hS : G.generators.image Inv.inv = G.generators := by
    ext s
    constructor
    · rintro hs
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
      exact G.inverse_closed t ht
    · intro hs
      exact Finset.mem_image.mpr ⟨s⁻¹, G.inverse_closed s hs, inv_inv s⟩
  calc
    _ = ∑ s ∈ G.generators.image Inv.inv, f s :=
      (Finset.sum_image (fun a _ b _ h => inv_injective h)).symm
    _ = _ := by rw [hS]

/-- The finite sum identity establishing self-adjointness of the actual
adjacency operator; it uses right-translation and inversion bijections. -/
theorem sum_adjacency_mul_eq (G : FiniteCayley) (f g : G.Vertex → ℝ) :
    ∑ u, G.adjacency f u * g u = ∑ u, f u * G.adjacency g u := by
  have hshift (s : G.Vertex) :
      ∑ u, f (u * s) * g u = ∑ u, f u * g (u * s⁻¹) := by
    simpa only [mul_assoc, mul_inv_cancel, mul_one] using
      G.sum_right_translate (fun u => f u * g (u * s⁻¹)) s
  simp only [adjacency, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun u s => f u * g (u * s))]
  simp_rw [hshift]
  exact G.sum_generators_inv (fun s => ∑ u, f u * g (u * s))

/-- The actual adjacency map acting on finite real Euclidean space. -/
def adjacencyLinear (G : FiniteCayley) :
    EuclideanSpace ℝ G.Vertex →ₗ[ℝ] EuclideanSpace ℝ G.Vertex where
  toFun f := WithLp.toLp 2 (G.adjacency f)
  map_add' f g := by
    ext u
    simp [adjacency, Finset.sum_add_distrib]
  map_smul' c f := by
    ext u
    simp [adjacency, Finset.mul_sum]

@[simp] theorem adjacencyLinear_apply (G : FiniteCayley)
    (f : EuclideanSpace ℝ G.Vertex) (u : G.Vertex) :
    G.adjacencyLinear f u = G.adjacency f u := rfl

theorem adjacencyLinear_isSymmetric (G : FiniteCayley) :
    G.adjacencyLinear.IsSymmetric := by
  intro f g
  simpa only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply,
    star_trivial, adjacencyLinear_apply, mul_comm] using G.sum_adjacency_mul_eq f g

/-- The zero-sum subspace, formed inside Euclidean space so that its
inherited norm is the actual finite `l2Norm`. -/
def zeroSumSpace (G : FiniteCayley) : Submodule ℝ (EuclideanSpace ℝ G.Vertex) where
  carrier := {f | ∑ u, f u = 0}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg
    change ∑ u, f u = 0 at hf
    change ∑ u, g u = 0 at hg
    change ∑ u, (f + g) u = 0
    simp only [PiLp.add_apply, Finset.sum_add_distrib, hf, hg, add_zero]
  smul_mem' := by
    intro c f hf
    change ∑ u, f u = 0 at hf
    change ∑ u, (c • f) u = 0
    simp only [PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum, hf, mul_zero]

@[simp] theorem mem_zeroSumSpace (G : FiniteCayley) (f : EuclideanSpace ℝ G.Vertex) :
    f ∈ G.zeroSumSpace ↔ ∑ u, f u = 0 := Iff.rfl

theorem adjacencyLinear_zeroSum_invariant (G : FiniteCayley) :
    ∀ f ∈ G.zeroSumSpace, G.adjacencyLinear f ∈ G.zeroSumSpace := by
  intro f hf
  change ∑ u, G.adjacency f u = 0
  rw [G.sum_adjacency, (G.mem_zeroSumSpace f).mp hf, mul_zero]

/-- Adjacency restricted to the actual zero-sum subspace. -/
def adjacencyOnZeroSum (G : FiniteCayley) : G.zeroSumSpace →ₗ[ℝ] G.zeroSumSpace :=
  G.adjacencyLinear.restrict G.adjacencyLinear_zeroSum_invariant

theorem adjacencyOnZeroSum_isSymmetric (G : FiniteCayley) :
    G.adjacencyOnZeroSum.IsSymmetric :=
  G.adjacencyLinear_isSymmetric.restrict_invariant G.adjacencyLinear_zeroSum_invariant

theorem norm_toLp_eq_l2Norm (G : FiniteCayley) (f : G.Vertex → ℝ) :
    ‖WithLp.toLp 2 f‖ = G.l2Norm f := by
  simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs, l2Norm]

/-- The real eigenvalue formulation on all nonzero zero-sum functions. -/
def HasZeroSumEigenvalueBound (G : FiniteCayley) (θ : ℝ) : Prop :=
  ∀ (μ : ℝ) (f : G.Vertex → ℝ), (∑ u, f u) = 0 → f ≠ 0 →
    G.adjacency f = (fun u => μ * f u) → |μ| ≤ θ

/-- The finite-dimensional spectral theorem supplies the full zero-sum
operator estimate from its real-eigenvector formulation. -/
theorem hasZeroSumBound_of_eigenvalueBound (G : FiniteCayley) {θ : ℝ}
    (hθ : 0 ≤ θ) (hbound : G.HasZeroSumEigenvalueBound θ) :
    G.HasZeroSumBound θ := by
  intro f hf
  let v : G.zeroSumSpace := ⟨WithLp.toLp 2 f, hf⟩
  have heigen : ∀ (μ : ℝ) (w : G.zeroSumSpace), w ≠ 0 →
      G.adjacencyOnZeroSum w = μ • w → |μ| ≤ θ := by
    intro μ w hw he
    apply hbound μ (fun u => (w : EuclideanSpace ℝ G.Vertex) u) w.property
    · intro hz
      apply hw
      apply Subtype.ext
      ext u
      exact congrFun hz u
    · funext u
      exact congrArg (fun z : G.zeroSumSpace => (z : EuclideanSpace ℝ G.Vertex) u) he
  have h := OriginalProof.Section2.symmetric_norm_le_of_eigenvector_bound
    G.adjacencyOnZeroSum G.adjacencyOnZeroSum_isSymmetric hθ heigen v
  change ‖WithLp.toLp 2 (G.adjacency f)‖ ≤ θ * ‖WithLp.toLp 2 f‖ at h
  simpa only [G.norm_toLp_eq_l2Norm] using h

theorem l2Norm_const_mul (G : FiniteCayley) (c : ℝ) (f : G.Vertex → ℝ) :
    G.l2Norm (fun u => c * f u) = |c| * G.l2Norm f := by
  unfold l2Norm
  simp_rw [mul_pow]
  rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

theorem hasZeroSumEigenvalueBound_of_bound (G : FiniteCayley) {θ : ℝ}
    (hbound : G.HasZeroSumBound θ) : G.HasZeroSumEigenvalueBound θ := by
  intro μ f hf hn he
  have hn' : ∃ u, f u ≠ 0 := by
    by_contra h
    push Not at h
    exact hn (funext h)
  have hp := G.l2Norm_pos_of_exists_ne_zero f hn'
  have h := hbound f hf
  rw [he, G.l2Norm_const_mul] at h
  exact (mul_le_mul_iff_left₀ hp).mp h

theorem hasZeroSumBound_iff_eigenvalueBound (G : FiniteCayley) {θ : ℝ}
    (hθ : 0 ≤ θ) : G.HasZeroSumBound θ ↔ G.HasZeroSumEigenvalueBound θ :=
  ⟨G.hasZeroSumEigenvalueBound_of_bound, G.hasZeroSumBound_of_eigenvalueBound hθ⟩

end

end IntervalsTuran.Spectral.FiniteCayley
