/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import IntervalsTuran.OriginalProof.Section2.HeckeFrobenius
public import IntervalsTuran.OriginalProof.Section2.HeckePolynomialTransfer
public import IntervalsTuran.OriginalProof.Section2.HeckePurePolynomial

@[expose] public section

/-!
# Complex root bounds from a pure Frobenius annihilator

A rational finite-dimensional model supplies a characteristic polynomial
for a Hecke operator.  After scalar extension to the complex numbers,
annihilation by a polynomial with pure roots supplies the actual
Frobenius eigenvalue hypothesis of `HeckeFrobenius`.

The construction is compatible with zero-dimensional spaces and with
nonsemisimple operators.  No embedding of a Tate coefficient field into
the complex numbers is used.
-/

noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.HeckePureRoots

open Polynomial Module
open scoped TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

/-- Positive pure root norm excludes a zero constant coefficient. -/
theorem coeff_zero_ne_zero_of_pure_roots (P : ℚ[X]) (p : ℚ)
    (hp : 0 < (p : ℝ))
    (hpure : ∀ α : ℂ, (P.map (algebraMap ℚ ℂ)).IsRoot α →
      ‖α‖ = Real.sqrt (p : ℝ)) : P.coeff 0 ≠ 0 := by
  intro hzero
  have hroot : (P.map (algebraMap ℚ ℂ)).IsRoot 0 := by
    rw [IsRoot.def, ← coeff_zero_eq_eval_zero, coeff_map, hzero, map_zero]
  have hnorm := hpure 0 hroot
  rw [norm_zero] at hnorm
  exact (Real.sqrt_pos.mpr hp).ne' hnorm.symm

/-- A pure annihilating polynomial over a rational model bounds all complex
roots of the Hecke characteristic polynomial.  The assumptions are actual
operator identities; no semisimplicity or positive dimension is required. -/
theorem norm_root_charpoly_map_le_two_mul_sqrt
    (P : ℚ[X]) (F T : Module.End ℚ V) (p : ℚ)
    (hp : 0 < (p : ℝ)) (hcomm : Commute F T)
    (hrel : F * F - T * F + p • (1 : Module.End ℚ V) = 0)
    (hP : aeval F P = 0)
    (hpure : ∀ α : ℂ, (P.map (algebraMap ℚ ℂ)).IsRoot α →
      ‖α‖ = Real.sqrt (p : ℝ))
    {μ : ℂ} (hμ : (T.charpoly.map (algebraMap ℚ ℂ)).IsRoot μ) :
    ‖μ‖ ≤ 2 * Real.sqrt (p : ℝ) := by
  let σ := Module.End.baseChangeHom ℚ ℂ V
  have hcomm' : Commute (F.baseChange ℂ) (T.baseChange ℂ) := hcomm.map σ
  have hrel' : F.baseChange ℂ * F.baseChange ℂ -
      T.baseChange ℂ * F.baseChange ℂ +
      (p : ℂ) • (1 : Module.End ℂ (ℂ ⊗[ℚ] V)) = 0 := by
    have h := congrArg σ hrel
    simp only [map_add, map_sub, map_mul, map_smul, map_one, map_zero] at h
    have hs : (p : ℂ) • (1 : Module.End ℂ (ℂ ⊗[ℚ] V)) =
        p • (1 : Module.End ℂ (ℂ ⊗[ℚ] V)) :=
      IsScalarTower.algebraMap_smul ℂ p _
    rw [hs]
    exact h
  have hP' : aeval (F.baseChange ℂ) (P.map (algebraMap ℚ ℂ)) = 0 := by
    rw [aeval_map_algebraMap]
    change aeval (σ F) P = 0
    rw [aeval_algHom_apply, hP, map_zero]
  have hpure' : ∀ α : ℂ, Module.End.HasEigenvalue (F.baseChange ℂ) α →
      ‖α‖ = Real.sqrt (p : ℝ) := by
    intro α hα
    exact hpure α ((Module.End.isRoot_of_hasEigenvalue hα).dvd
      (minpoly.dvd ℂ (F.baseChange ℂ) hP'))
  have hμ' : Module.End.HasEigenvalue (T.baseChange ℂ) μ := by
    apply (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr
    simpa only [LinearMap.charpoly_baseChange] using hμ
  exact HeckeFrobenius.norm_eigenvalue_le_two_mul_sqrt
    (F.baseChange ℂ) (T.baseChange ℂ) hcomm' hp (by simpa using hrel') hpure' hμ'

open HeckePurePolynomial

/-- The actual universal rational Hecke annihilator constructed in the
quotient algebra has the expected sharp complex root bound. -/
theorem norm_root_heckePolynomial_le_two_mul_sqrt
    (P : ℚ[X]) (hP : P.Monic) (p : ℚ) (hp : 0 < (p : ℝ))
    (hpure : ∀ α : ℂ, (P.map (algebraMap ℚ ℂ)).IsRoot α →
      ‖α‖ = Real.sqrt (p : ℝ))
    {μ : ℂ} (hμ : ((heckePolynomial P hP p).map (algebraMap ℚ ℂ)).IsRoot μ) :
    ‖μ‖ ≤ 2 * Real.sqrt (p : ℝ) := by
  let := hP.finite_adjoinRoot
  have hP0 := coeff_zero_ne_zero_of_pure_roots P p hp hpure
  exact norm_root_charpoly_map_le_two_mul_sqrt P
    (frobeniusLinear P) (heckeLinear P p) p hp
    (frobeniusLinear_commute_heckeLinear P p)
    (frobeniusLinear_quadratic P hP0 p) (aeval_frobeniusLinear P) hpure hμ

section OtherCoefficientField

variable {K W : Type*} [Field K] [CharZero K]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]

/-- The complete algebraic implication from a pure Frobenius annihilator
and a common characteristic-polynomial square to a sharp complex root
bound.  The actual realization can lie over any characteristic-zero field.

The common rational Hecke annihilator is constructed and proved to vanish,
rather than supplied as an extra hypothesis. Purity itself proves that
the constant coefficient of `P` is nonzero. The quadratic identity then
identifies `T` with a polynomial in `F`, so no separate commutation
assumption is needed. Neither positive dimension nor semisimplicity is
assumed, and there is no map from `K` to the complex numbers. -/
theorem norm_root_le_of_charpoly_sq_of_pure_annihilator
    (P Q : ℚ[X]) (hP : P.Monic) (hQ : Q.Monic)
    (p : ℚ) (hp : 0 < (p : ℝ)) (F T : Module.End K W)
    (hPF : aeval F (P.map (algebraMap ℚ K)) = 0)
    (hquad : F * F - T * F + (p : K) • (1 : Module.End K W) = 0)
    (hchar : T.charpoly = (Q ^ 2).map (algebraMap ℚ K))
    (hpure : ∀ α : ℂ, (P.map (algebraMap ℚ ℂ)).IsRoot α →
      ‖α‖ = Real.sqrt (p : ℝ))
    {μ : ℂ} (hμ : (Q.map (algebraMap ℚ ℂ)).IsRoot μ) :
    ‖μ‖ ≤ 2 * Real.sqrt (p : ℝ) := by
  let : Algebra ℚ (Module.End K W) :=
    Algebra.compHom (Module.End K W) (algebraMap ℚ K)
  let : IsScalarTower ℚ K (Module.End K W) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hP0 := coeff_zero_ne_zero_of_pure_roots P p hp hpure
  have hPF' : aeval F P = 0 := by
    rwa [aeval_map_algebraMap] at hPF
  have hquad' : F * F - T * F + p • (1 : Module.End K W) = 0 := by
    have hs : (p : K) • (1 : Module.End K W) = p • (1 : Module.End K W) :=
      IsScalarTower.algebraMap_smul K p _
    rwa [hs] at hquad
  have hR : aeval T ((heckePolynomial P hP p).map (algebraMap ℚ K)) = 0 := by
    rw [aeval_map_algebraMap]
    exact aeval_heckePolynomial_eq_zero P hP hP0 p F T hPF' hquad'
  have hroot := HeckePolynomialTransfer.isRoot_of_charpoly_eq_map_sq_of_aeval_map_eq_zero
    (algebraMap ℚ K) (algebraMap ℚ K).injective (algebraMap ℚ ℂ)
    Q (heckePolynomial P hP p) hQ T hchar hR hμ
  exact norm_root_heckePolynomial_le_two_mul_sqrt P hP p hp hpure hroot

end OtherCoefficientField

end IntervalsTuran.OriginalProof.Section2.HeckePureRoots
