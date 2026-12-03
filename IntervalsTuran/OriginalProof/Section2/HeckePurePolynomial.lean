/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NoncommRing

/-!
# A rational Hecke annihilator from a Frobenius annihilator

For a monic rational polynomial `P` with nonzero constant coefficient, the
class of `X` in `AdjoinRoot P` has a polynomial inverse. The characteristic
polynomial of multiplication by `X + p / X` supplies a common rational
annihilator for every realization of `P(F) = 0` and `F² - T*F + p = 0`.

The construction includes `P = 1`: then the quotient algebra is the zero
algebra, and its characteristic polynomial is still defined. No positive
degree, nontrivial space, semisimplicity, or additional arithmetic input is
assumed here. Root bounds for this polynomial are a separate statement.
-/

@[expose] public section

noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.HeckePurePolynomial

open Polynomial

/-- A polynomial representing the inverse of `X` modulo `P`. -/
def inversePolynomial (P : ℚ[X]) : ℚ[X] :=
  C (-(P.coeff 0)⁻¹) * P.divX

/-- The polynomial giving the Hecke transform `x + p*x⁻¹` modulo `P`. -/
def heckeTransform (P : ℚ[X]) (p : ℚ) : ℚ[X] :=
  X + C p * inversePolynomial P

theorem X_mul_inversePolynomial (P : ℚ[X]) (hP0 : P.coeff 0 ≠ 0) :
    X * inversePolynomial P = 1 - C (P.coeff 0)⁻¹ * P := by
  have h := X_mul_divX_add P
  have hc : C (P.coeff 0) * C (P.coeff 0)⁻¹ = (1 : ℚ[X]) := by
    rw [← C_mul, mul_inv_cancel₀ hP0, C_1]
  unfold inversePolynomial
  rw [C_neg]
  linear_combination -C (P.coeff 0)⁻¹ * h + hc

section Realizations

variable {B : Type*} [Ring B] [Algebra ℚ B]

/-- Every realization of `P` has the indicated right inverse. -/
theorem mul_aeval_inversePolynomial (P : ℚ[X]) (hP0 : P.coeff 0 ≠ 0)
    (F : B) (hPF : aeval F P = 0) :
    F * aeval F (inversePolynomial P) = 1 := by
  have h := congrArg (aeval F) (X_mul_inversePolynomial P hP0)
  simpa only [map_mul, aeval_X, map_sub, map_one, hPF, mul_zero, sub_zero] using h

/-- The same polynomial is also a left inverse. -/
theorem aeval_inversePolynomial_mul (P : ℚ[X]) (hP0 : P.coeff 0 ≠ 0)
    (F : B) (hPF : aeval F P = 0) :
    aeval F (inversePolynomial P) * F = 1 := by
  have hpoly : inversePolynomial P * X = 1 - C (P.coeff 0)⁻¹ * P := by
    rw [mul_comm, X_mul_inversePolynomial P hP0]
  have h := congrArg (aeval F) hpoly
  simpa only [map_mul, aeval_X, map_sub, map_one, hPF, mul_zero, sub_zero] using h

/-- The Frobenius quadratic relation identifies the Hecke operator with
the polynomial transform. The target algebra may be noncommutative. -/
theorem eq_aeval_heckeTransform_of_quadratic (P : ℚ[X]) (hP0 : P.coeff 0 ≠ 0)
    (p : ℚ) (F T : B) (hPF : aeval F P = 0)
    (hquad : F * F - T * F + p • (1 : B) = 0) :
    T = aeval F (heckeTransform P p) := by
  let I := aeval F (inversePolynomial P)
  have hFI : F * I = 1 := mul_aeval_inversePolynomial P hP0 F hPF
  have hTF : T * F = F * F + p • (1 : B) := by
    have h : F * F + p • (1 : B) - T * F = 0 := by
      simpa only [sub_add_eq_add_sub] using hquad
    exact (sub_eq_zero.mp h).symm
  calc
    T = T * (F * I) := by rw [hFI, mul_one]
    _ = (F * F + p • (1 : B)) * I := by rw [← mul_assoc, hTF]
    _ = F + p • I := by rw [add_mul, mul_assoc, hFI, mul_one, smul_mul_assoc, one_mul]
    _ = aeval F (heckeTransform P p) := by
      simp only [heckeTransform, map_add, aeval_X, map_mul, aeval_C]
      rw [Algebra.smul_def]

/-- Conversely, the polynomial transform obeys the Hecke quadratic relation. -/
theorem quadratic_aeval_heckeTransform (P : ℚ[X]) (hP0 : P.coeff 0 ≠ 0)
    (p : ℚ) (F : B) (hPF : aeval F P = 0) :
    F * F - aeval F (heckeTransform P p) * F + p • (1 : B) = 0 := by
  have hIF := aeval_inversePolynomial_mul P hP0 F hPF
  have hT : aeval F (heckeTransform P p) = F + p • aeval F (inversePolynomial P) := by
    simp only [heckeTransform, map_add, aeval_X, map_mul, aeval_C, Algebra.smul_def]
  rw [hT, add_mul, smul_mul_assoc, hIF]
  noncomm_ring

end Realizations

/-- The universal quotient-algebra Hecke element. -/
def heckeElement (P : ℚ[X]) (p : ℚ) : AdjoinRoot P :=
  aeval (AdjoinRoot.root P) (heckeTransform P p)

/-- Multiplication by the universal Frobenius element. -/
def frobeniusLinear (P : ℚ[X]) : Module.End ℚ (AdjoinRoot P) :=
  Algebra.lmul ℚ (AdjoinRoot P) (AdjoinRoot.root P)

/-- Multiplication by the universal Hecke element. -/
def heckeLinear (P : ℚ[X]) (p : ℚ) : Module.End ℚ (AdjoinRoot P) :=
  Algebra.lmul ℚ (AdjoinRoot P) (heckeElement P p)

theorem aeval_frobeniusLinear (P : ℚ[X]) :
    aeval (frobeniusLinear P) P = 0 := by
  rw [frobeniusLinear, aeval_algHom_apply]
  simp

theorem frobeniusLinear_commute_heckeLinear (P : ℚ[X]) (p : ℚ) :
    Commute (frobeniusLinear P) (heckeLinear P p) :=
  (Commute.all (AdjoinRoot.root P) (heckeElement P p)).map (Algebra.lmul ℚ (AdjoinRoot P))

theorem frobeniusLinear_quadratic (P : ℚ[X]) (hP0 : P.coeff 0 ≠ 0) (p : ℚ) :
    frobeniusLinear P * frobeniusLinear P - heckeLinear P p * frobeniusLinear P +
      p • (1 : Module.End ℚ (AdjoinRoot P)) = 0 := by
  have hroot : aeval (AdjoinRoot.root P) P = 0 := by simp
  have h := quadratic_aeval_heckeTransform P hP0 p (AdjoinRoot.root P) hroot
  have hm := congrArg (Algebra.lmul ℚ (AdjoinRoot P)) h
  simpa only [map_mul, map_sub, map_add, map_smul, map_one, map_zero,
    frobeniusLinear, heckeLinear, heckeElement] using hm

/-- A common rational Hecke annihilator, including the constant-polynomial
case. Monicity supplies the finite-dimensional quotient algebra. -/
def heckePolynomial (P : ℚ[X]) (hP : P.Monic) (p : ℚ) : ℚ[X] := by
  letI := hP.finite_adjoinRoot
  exact (heckeLinear P p).charpoly

theorem heckePolynomial_monic (P : ℚ[X]) (hP : P.Monic) (p : ℚ) :
    (heckePolynomial P hP p).Monic := by
  let := hP.finite_adjoinRoot
  exact LinearMap.charpoly_monic (heckeLinear P p)

/-- The universal element is annihilated by its multiplication characteristic
polynomial, using Cayley--Hamilton in the actual quotient algebra. -/
theorem aeval_heckeElement_heckePolynomial (P : ℚ[X]) (hP : P.Monic) (p : ℚ) :
    aeval (heckeElement P p) (heckePolynomial P hP p) = 0 := by
  let := hP.finite_adjoinRoot
  exact Algebra.aeval_self_charpoly_lmul (heckeElement P p)

/-- A polynomial divisibility certificate independent of a realization. -/
theorem dvd_heckePolynomial_comp (P : ℚ[X]) (hP : P.Monic) (p : ℚ) :
    P ∣ (heckePolynomial P hP p).comp (heckeTransform P p) := by
  apply (AdjoinRoot.mk_eq_zero (f := P)).mp
  rw [← AdjoinRoot.aeval_eq, aeval_comp]
  exact aeval_heckeElement_heckePolynomial P hP p

/-- The common rational polynomial annihilates every actual realization of
the Frobenius annihilation and Hecke quadratic relation. -/
theorem aeval_heckePolynomial_eq_zero {B : Type*} [Ring B] [Algebra ℚ B]
    (P : ℚ[X]) (hP : P.Monic) (hP0 : P.coeff 0 ≠ 0)
    (p : ℚ) (F T : B) (hPF : aeval F P = 0)
    (hquad : F * F - T * F + p • (1 : B) = 0) :
    aeval T (heckePolynomial P hP p) = 0 := by
  rw [eq_aeval_heckeTransform_of_quadratic P hP0 p F T hPF hquad, ← aeval_comp]
  exact aeval_eq_zero_of_dvd_aeval_eq_zero (dvd_heckePolynomial_comp P hP p) hPF

end IntervalsTuran.OriginalProof.Section2.HeckePurePolynomial
