/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.AlgebraicCurveStructure
public import IntervalsTuran.OriginalProof.Section2.SimpleFieldPrincipalDivisors
public import IntervalsTuran.OriginalProof.Section2.GaloisPrincipalDivisors
public import IntervalsTuran.OriginalProof.Section2.FunctionFieldDifferentials
public import IntervalsTuran.OriginalProof.Section2.FunctionFieldGlobalResidue

/-! # The function-field curve structure of the actual Fricke field

All three conditions are supplied on the original field: principal divisors,
finite residue fields at every place, and the native one-dimensional Kähler
module. Principal divisors are then available for every actual field element.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.FunctionFieldCurve

open AlgebraicCurve LevelNFunctionField FunctionFieldRamification
open scoped LevelNFunctionField LevelNFunctionAction LevelNFixedField FunctionFieldFiber

variable (N : ℕ) [NeZero N]

scoped instance basePrincipalDivisors : HasPrincipalDivisors ℂ (BaseField N) :=
  SimpleFieldPlace.hasPrincipalDivisors (jField N) (transcendental_jField N)

scoped instance principalDivisors : HasPrincipalDivisors ℂ (FunctionField N) :=
  GaloisPrincipalDivisors.hasPrincipalDivisors_of_isGalois (F := BaseField N)

scoped instance isCurveOver : IsCurveOver ℂ (FunctionField N) where
  toHasPrincipalDivisors := principalDivisors N
  finiteResidue := FunctionFieldGlobalResidue.finiteResidue N
  kaehler_free_rank_one := FunctionFieldDifferentials.kaehler_free_rank_one N

theorem base_finite_support (f : BaseField N) :
    {P : Place ℂ (BaseField N) | P.ord f ≠ 0}.Finite :=
  finite_setOf_ord_ne_zero_of_hasPrincipalDivisors f

theorem finite_support (f : FunctionField N) :
    {P : Place ℂ (FunctionField N) | P.ord f ≠ 0}.Finite :=
  finite_setOf_ord_ne_zero_of_hasPrincipalDivisors f

def principalDivisor (f : FunctionField N) : Divisor ℂ (FunctionField N) :=
  divisorOfFiniteSupport f (finite_support N f)

@[simp]
theorem principalDivisor_apply (f : FunctionField N) (P : Place ℂ (FunctionField N)) :
    principalDivisor N f P = P.ord f := rfl

@[simp]
theorem principalDivisor_degree (f : FunctionField N) :
    Divisor.degree (principalDivisor N f) = 0 :=
  degree_divisorOfFiniteSupport f (finite_support N f)

@[simp]
theorem principalDivisor_zero : principalDivisor N 0 = 0 := by
  ext P
  simp

theorem principalDivisor_mul {f g : FunctionField N} (hf : f ≠ 0) (hg : g ≠ 0) :
    principalDivisor N (f * g) = principalDivisor N f + principalDivisor N g := by
  ext P
  simp only [principalDivisor_apply, Finsupp.add_apply]
  exact P.ord_mul hf hg

@[simp]
theorem principalDivisor_inv (f : FunctionField N) :
    principalDivisor N f⁻¹ = -principalDivisor N f := by
  ext P
  simp only [principalDivisor_apply, Finsupp.neg_apply, Place.ord_inv]

@[simp]
theorem principalDivisor_algebraMap (c : ℂ) :
    principalDivisor N (algebraMap ℂ (FunctionField N) c) = 0 := by
  ext P
  simp only [principalDivisor_apply, Place.ord_algebraMap, Finsupp.zero_apply]

theorem sum_ord_eq_zero (f : FunctionField N) :
    ∑ P ∈ (principalDivisor N f).support, P.ord f = 0 := by
  have h := principalDivisor_degree N f
  rw [Divisor.degree_eq_sum] at h
  simpa only [principalDivisor_apply, FunctionFieldGlobalResidue.deg_eq_one,
    Nat.cast_one, mul_one] using h

end IntervalsTuran.OriginalProof.Section2.FunctionFieldCurve
