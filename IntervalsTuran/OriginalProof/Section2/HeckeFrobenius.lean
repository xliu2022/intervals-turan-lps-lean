/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# A genuine linear-algebra bridge from Frobenius purity to a Hecke bound

For actual commuting operators `F,T` with `F²-TF+p=0`, every eigenvalue of
`T` has a common nonzero eigenvector with `F`. If the actual eigenvalues of
`F` have norm `sqrt p`, the corresponding Hecke eigenvalues have norm at
most `2*sqrt p`.

This module proves the generic implication. It does not construct Frobenius
on any modular curve, identify an actual geometric Hecke correspondence,
or assert purity for such a construction.
-/

@[expose] public section

namespace IntervalsTuran.OriginalProof.Section2.HeckeFrobenius

section Algebraic

variable {K : Type*} [Field K] [IsAlgClosed K]
  {E : Type*} [AddCommGroup E] [Module K E] [FiniteDimensional K E]

/-- Restricting one operator to the nonzero eigenspace of the other
produces a common eigenvector over an algebraically closed field. -/
theorem exists_common_eigenvector_of_commute (F T : Module.End K E)
    (hcomm : Commute F T) {μ : K} (hμ : T.HasEigenvalue μ) :
    ∃ α : K, ∃ v : E, v ≠ 0 ∧ F v = α • v ∧ T v = μ • v := by
  have hinv : ∀ v ∈ T.eigenspace μ, F v ∈ T.eigenspace μ := by
    intro v hv
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    have hc := congrArg (fun L : Module.End K E => L v) hcomm.eq
    change F (T v) = T (F v) at hc
    rw [← hc, hv, map_smul]
  let : Nontrivial (T.eigenspace μ) := Submodule.nontrivial_iff_ne_bot.mpr hμ
  obtain ⟨α,hα⟩ := Module.End.exists_eigenvalue (F.restrict hinv)
  obtain ⟨v,hv⟩ := hα.exists_hasEigenvector
  have hv0 : (v : E) ≠ 0 := by
    intro hz
    exact hv.2 (Subtype.ext hz)
  have hF := congrArg (fun w : T.eigenspace μ => (w : E)) hv.apply_eq_smul
  change F (v : E) = α • (v : E) at hF
  exact ⟨α,v,hv0,hF,Module.End.mem_eigenspace_iff.mp v.property⟩

/-- The actual operator identity implies the quadratic relation for a
genuine eigenvalue of `F` associated with any genuine eigenvalue of `T`. -/
theorem exists_eigenvalue_quadratic_of_commute (F T : Module.End K E)
    (hcomm : Commute F T) (p : K)
    (hrel : F*F - T*F + p • (1 : Module.End K E) = 0)
    {μ : K} (hμ : T.HasEigenvalue μ) :
    ∃ α : K, F.HasEigenvalue α ∧ α^2 - μ*α + p = 0 := by
  obtain ⟨α,v,hv0,hF,hT⟩ := exists_common_eigenvector_of_commute F T hcomm hμ
  refine ⟨α,Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.mpr hF,hv0⟩,?_⟩
  have hvrel := congrArg (fun L : Module.End K E => L v) hrel
  change F (F v) - T (F v) + p • v = 0 at hvrel
  rw [hF,map_smul,hF,map_smul,hT,smul_smul,smul_smul] at hvrel
  have hscalar : (α^2 - μ*α + p) • v = 0 := by
    simpa only [pow_two,sub_smul,add_smul,mul_comm μ α] using hvrel
  exact (smul_eq_zero.mp hscalar).resolve_right hv0

end Algebraic

/-- The elementary complex-number estimate behind the weight-two bound. -/
theorem norm_le_two_mul_sqrt_of_quadratic {p : ℝ} (hp : 0 < p) {α μ : ℂ}
    (hα : ‖α‖ = Real.sqrt p) (hquad : α^2 - μ*α + (p : ℂ) = 0) :
    ‖μ‖ ≤ 2 * Real.sqrt p := by
  have hs : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp
  have hα0 : α ≠ 0 := norm_pos_iff.mp (hα.symm ▸ hs)
  have he : μ = α + (p : ℂ)/α := by
    calc
      μ = (α^2 + (p : ℂ))/α := (eq_div_iff hα0).mpr (by linear_combination -hquad)
      _ = α + (p : ℂ)/α := by field_simp
  have hdiv : p / Real.sqrt p = Real.sqrt p :=
    (div_eq_iff hs.ne').mpr (by nlinarith [Real.sq_sqrt hp.le])
  calc
    ‖μ‖ = ‖α + (p : ℂ)/α‖ := by rw [he]
    _ ≤ ‖α‖ + ‖(p : ℂ)/α‖ := norm_add_le _ _
    _ = Real.sqrt p + p / Real.sqrt p := by
      rw [norm_div,hα,Complex.norm_of_nonneg hp.le]
    _ = 2 * Real.sqrt p := by rw [hdiv]; ring

section ComplexOperators

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]

/-- Purity of the actual Frobenius eigenvalues and the genuine commuting
operator relation imply the sharp magnitude bound for every actual
eigenvalue of `T`. No diagonalizability of either operator is assumed. -/
theorem norm_eigenvalue_le_two_mul_sqrt (F T : Module.End ℂ E)
    (hcomm : Commute F T) {p : ℝ} (hp : 0 < p)
    (hrel : F*F - T*F + (p : ℂ) • (1 : Module.End ℂ E) = 0)
    (hpure : ∀ α : ℂ, F.HasEigenvalue α → ‖α‖ = Real.sqrt p)
    {μ : ℂ} (hμ : T.HasEigenvalue μ) : ‖μ‖ ≤ 2 * Real.sqrt p := by
  obtain ⟨α,hα,hquad⟩ := exists_eigenvalue_quadratic_of_commute F T hcomm (p : ℂ) hrel hμ
  exact norm_le_two_mul_sqrt_of_quadratic hp (hpure α hα) hquad

/-- A real Hecke eigenvalue, regarded as an eigenvalue of an actual complex
operator, satisfies the corresponding real absolute-value bound. -/
theorem real_eigenvalue_abs_le_two_mul_sqrt (F T : Module.End ℂ E)
    (hcomm : Commute F T) {p : ℝ} (hp : 0 < p)
    (hrel : F*F - T*F + (p : ℂ) • (1 : Module.End ℂ E) = 0)
    (hpure : ∀ α : ℂ, F.HasEigenvalue α → ‖α‖ = Real.sqrt p)
    {μ : ℝ} (hμ : T.HasEigenvalue (μ : ℂ)) : |μ| ≤ 2 * Real.sqrt p := by
  simpa only [Complex.norm_real,Real.norm_eq_abs] using
    norm_eigenvalue_le_two_mul_sqrt F T hcomm hp hrel hpure hμ

end ComplexOperators

end IntervalsTuran.OriginalProof.Section2.HeckeFrobenius
