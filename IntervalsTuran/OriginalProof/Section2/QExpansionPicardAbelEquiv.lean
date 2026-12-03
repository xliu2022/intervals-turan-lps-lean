/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.QExpansionPicardAbelMap
public import IntervalsTuran.OriginalProof.Section2.QExpansionAbelSufficiency

/-! # The original complex Picard group and the original period quotient

Both directions of Abel's theorem have been proved for actual principal
divisors of the original q-expansion field. Their kernels agree, so the
previously constructed surjective Picard-to-period map is an equivalence.
-/

@[expose] public section
set_option autoImplicit false
set_option Elab.async false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.AnalyticOrbitPicard

open AlgebraicCurve UpperHalfPlane _root_.ModularCurve
open scoped MatrixGroups

attribute [local irreducible] _root_.ModularCurve.JacobianBaseChange.pic0Congr
  _root_.ModularCurve.JacobianBaseChange.complexPic0EquivJHC

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
local notation "ΓH" => CohCarrier.GammaH M H
local notation "CF" => laurentBaseChange ℂ (xHFunctionField M H)
local instance : Algebra ℂ CF := (laurentBaseChange ℂ (xHFunctionField M H)).toSubalgebra.algebra
local instance : IsCurveOver ℂ CF := JacobianBaseChange.complex_xHFunctionField_isCurveOver M H
local instance : (CohCarrier.GammaH M H).FiniteIndex :=
  Subgroup.finiteIndex_of_le (Gamma1_le_GammaH M H)

variable (D : ComplexPlaceDictionaryOf (CohCarrier.GammaH M H) (xHFunctionField M H))

/-- Vanishing of actual integral periods implies a principal divisor in the
original function field. -/
theorem ker_abel_le_ker_toPic0 :
    (AnalyticOrbitDivisors.abel ΓH).ker ≤ (toPic0 M H D).ker := by
  intro c hc
  obtain ⟨a, rfl⟩ := AnalyticOrbitDivisors.projectDegreeZero_surjective ΓH c
  have hΛ : (a.val.sum fun τ n => n • periodAlongOf ΓH I τ) ∈ periodLatticeOf ΓH := by
    change AnalyticOrbitDivisors.abel ΓH (AnalyticOrbitDivisors.projectDegreeZero ΓH a) = 0 at hc
    rw [AnalyticOrbitDivisors.abel_projectDegreeZero, AbelPathMap.classMap_apply,
      Submodule.Quotient.mk_eq_zero, AbelPathMap.aj_apply] at hc
    exact hc
  have hdeg : Divisor.degree (Finsupp.mapDomain D.pt a.val) = 0 := by
    rw [← toDivisor_project, degree_toDivisor, AnalyticOrbitDivisors.degree_project]
    exact a.2
  have hp := ComplexPlaceDictionaryOf.isPrincipal_of_abelJacobi_mem_periodLatticeOf_gammaH
    M H D a.val hdeg hΛ
  change toPic0 M H D (AnalyticOrbitDivisors.projectDegreeZero ΓH a) = 0
  apply (toPic0_eq_zero_iff M H D _).2
  change (toDivisor M H D (AnalyticOrbitDivisors.project ΓH a.val)).IsPrincipal
  rwa [toDivisor_project]

/-- The two kernels agree on genuine modular-orbit divisors. -/
theorem ker_toPic0_eq_ker_abel :
    (toPic0 M H D).ker = (AnalyticOrbitDivisors.abel ΓH).ker :=
  le_antisymm (ker_toPic0_le_ker_abel M H D) (ker_abel_le_ker_toPic0 M H D)

/-- The actual Picard-to-period map is injective. -/
theorem toPeriod_injective : Function.Injective (toPeriod M H D) := by
  intro x y hxy
  obtain ⟨c, rfl⟩ := toPic0_surjective M H D x
  obtain ⟨d, rfl⟩ := toPic0_surjective M H D y
  rw [toPeriod_toPic0, toPeriod_toPic0] at hxy
  have hc : AnalyticOrbitDivisors.abel ΓH (c - d) = 0 := by
    rw [map_sub, hxy, sub_self]
  have hz : toPic0 M H D (c - d) = 0 := ker_abel_le_ker_toPic0 M H D hc
  exact sub_eq_zero.mp (by simpa only [map_sub] using hz)

/-- The original algebraic Picard group is the original analytic period quotient. -/
def toPeriodEquiv : Pic0 ℂ CF ≃+ AnalyticOrbitDivisors.PeriodQuotient ΓH :=
  AddEquiv.ofBijective (toPeriod M H D)
    ⟨toPeriod_injective M H D, toPeriod_surjective M H D⟩

@[simp] theorem toPeriodEquiv_apply (x : Pic0 ℂ CF) :
    toPeriodEquiv M H D x = toPeriod M H D x := rfl

@[simp] theorem toPeriodEquiv_toPic0 (c : AnalyticOrbitDivisors.degreeZero ΓH) :
    toPeriodEquiv M H D (toPic0 M H D c) = AnalyticOrbitDivisors.abel ΓH c :=
  toPeriod_toPic0 M H D c

/-- The original named complex carrier has the same injective Abel map. -/
theorem jhcToPeriod_injective : Function.Injective (jhcToPeriod M H D) :=
  (toPeriod_injective M H D).comp (JacobianBaseChange.complexPic0EquivJHC M H).symm.injective

/-- The same equivalence on the user's original named complex Jacobian carrier. -/
def jhcToPeriodEquiv : JHC M H ℂ ≃+ AnalyticOrbitDivisors.PeriodQuotient ΓH :=
  AddEquiv.ofBijective (jhcToPeriod M H D)
    ⟨jhcToPeriod_injective M H D, jhcToPeriod_surjective M H D⟩

@[simp] theorem jhcToPeriodEquiv_apply (x : JHC M H ℂ) :
    jhcToPeriodEquiv M H D x = jhcToPeriod M H D x := rfl

@[simp] theorem jhcToPeriodEquiv_toJHC (c : AnalyticOrbitDivisors.degreeZero ΓH) :
    jhcToPeriodEquiv M H D (toJHC M H D c) = AnalyticOrbitDivisors.abel ΓH c :=
  jhcToPeriod_toJHC M H D c

/-- A definite equivalence using the proved canonical dictionary of the
original q-expansion field, with no dictionary input. -/
def actualPic0PeriodEquiv : Pic0 ℂ CF ≃+ AnalyticOrbitDivisors.PeriodQuotient ΓH :=
  toPeriodEquiv M H (complexPlaceDictionaryH M H)

/-- A definite equivalence from the original named complex Jacobian to the
original integral-period quotient. -/
def actualJHCPeriodEquiv : JHC M H ℂ ≃+ AnalyticOrbitDivisors.PeriodQuotient ΓH :=
  jhcToPeriodEquiv M H (complexPlaceDictionaryH M H)

end IntervalsTuran.OriginalProof.Section2.AnalyticOrbitPicard
