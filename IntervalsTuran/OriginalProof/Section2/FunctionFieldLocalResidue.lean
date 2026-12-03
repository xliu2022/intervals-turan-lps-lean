/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.PlaceLocalResidue
public import IntervalsTuran.OriginalProof.Section2.PlaceDifferentialCalculus
public import IntervalsTuran.OriginalProof.Section2.FunctionFieldCanonicalDivisors
public import IntervalsTuran.OriginalProof.Section2.FunctionFieldIntegralDifferentials
public import Mathlib.RingTheory.Trace.Defs

/-! # Local residues of the actual native differentials
The original local functional is constructed at every original place. Its
fixed-uniformizer uniqueness follows the actual full constant residue field.
Composing coefficient extraction, this functional and the residue-field trace
gives the original complex-valued differential residue and proves finite support.
This does not assert coordinate independence or the global sum-zero theorem.
-/
@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.FunctionFieldLocalResidue
open AlgebraicCurve LevelNFunctionField FunctionFieldDifferentials KaehlerDifferential
open scoped LevelNFunctionField LevelNFunctionAction LevelNFixedField FunctionFieldCurve
open scoped FunctionFieldDifferentialCoordinates
variable (N : ℕ) [NeZero N]

scoped instance canonicalLocalResidueData : HasCanonicalLocalResidueKStar ℂ (FunctionField N) where
  dataKStar P := P.canonicalLocalResidueDataKOfExtend

theorem residueField_algebraMap_surjective (P : Place ℂ (FunctionField N)) :
    Function.Surjective (algebraMap ℂ P.ResidueField) := by
  let := FunctionFieldGlobalResidue.finiteResidue N P
  let := Algebra.IsIntegral.of_finite ℂ P.ResidueField
  exact (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ) (K := P.ResidueField)).2

theorem canonicalLocalResidue_unique (P : Place ℂ (FunctionField N))
    (R₁ R₂ : P.CanonicalLocalResidueDataK) : R₁.res = R₂.res := by
  ext f
  obtain ⟨n, hn⟩ := P.exists_mem_poleSubmodule f
  exact P.canonicalLocalResidueDataK_agree_on_poleSubmodule_of_surj
    (residueField_algebraMap_surjective N P) R₁ R₂ n hn

theorem canonicalLocalResidue_eq (P : Place ℂ (FunctionField N))
    (R : P.CanonicalLocalResidueDataK) : R.res = P.localResidue :=
  canonicalLocalResidue_unique N P R ((canonicalLocalResidueData N).dataKStar P)

def coefficientResidue (P : Place ℂ (FunctionField N)) : FunctionField N →ₗ[ℂ] ℂ :=
  (Algebra.trace ℂ P.ResidueField).comp P.localResidue

@[simp]
theorem coefficientResidue_apply (P : Place ℂ (FunctionField N)) (f : FunctionField N) :
    coefficientResidue N P f = Algebra.trace ℂ P.ResidueField (P.localResidue f) := rfl

theorem coefficientResidue_of_mem (P : Place ℂ (FunctionField N))
    {f : FunctionField N} (hf : f ∈ P.toValuationSubring) : coefficientResidue N P f = 0 := by
  rw [coefficientResidue_apply, P.localResidue_of_mem hf, map_zero]

theorem coefficientResidue_uniformizer_inv (P : Place ℂ (FunctionField N)) :
    coefficientResidue N P P.uniformizer⁻¹ = 1 := by
  rw [coefficientResidue_apply, P.gate_localResidue_uniformizer_inv]
  rw [← map_one (algebraMap ℂ P.ResidueField), Algebra.trace_algebraMap]
  have h := FunctionFieldGlobalResidue.deg_eq_one N P
  change Module.finrank ℂ P.ResidueField = 1 at h
  simp [h]

theorem coefficientResidue_higherPoleMonomial (P : Place ℂ (FunctionField N))
    (n : ℕ) (hn : 1 ≤ n) : coefficientResidue N P (P.uniformizer ^ (n + 1))⁻¹ = 0 := by
  rw [coefficientResidue_apply, P.localResidue_higherPoleMonomial n hn, map_zero]

def differentialResidue (P : Place ℂ (FunctionField N)) : Ω[FunctionField N⁄ℂ] →ₗ[ℂ] ℂ :=
  (coefficientResidue N P).comp (P.differentialCoeffLinearMap.restrictScalars ℂ)

@[simp]
theorem differentialResidue_apply (P : Place ℂ (FunctionField N)) (ω : Ω[FunctionField N⁄ℂ]) :
    differentialResidue N P ω =
      Algebra.trace ℂ P.ResidueField (P.localResidue (P.differentialCoeff ω)) := rfl

theorem differentialResidue_smul_dCoord (P : Place ℂ (FunctionField N)) (f : FunctionField N) :
    differentialResidue N P (f • P.dCoord) = coefficientResidue N P f := by
  simp only [differentialResidue_apply, P.differentialCoeff_smul,
    P.differentialCoeff_dCoord, mul_one, coefficientResidue_apply]

theorem differentialResidue_uniformizer_inv (P : Place ℂ (FunctionField N)) :
    differentialResidue N P (P.uniformizer⁻¹ • D ℂ (FunctionField N) P.uniformizer) = 1 := by
  change differentialResidue N P (P.uniformizer⁻¹ • P.dCoord) = 1
  rw [differentialResidue_smul_dCoord, coefficientResidue_uniformizer_inv]

theorem differentialResidue_of_ord_nonneg (P : Place ℂ (FunctionField N))
    {ω : Ω[FunctionField N⁄ℂ]} (hω : 0 ≤ P.ordDifferential ω) :
    differentialResidue N P ω = 0 := by
  rw [differentialResidue_apply, P.localResidue_eq_zero_of_ord_nonneg (Or.inr hω), map_zero]

theorem differentialResidue_of_regular (P : Place ℂ (FunctionField N))
    {ω : Ω[FunctionField N⁄ℂ]} (hω : ω ∈ regularDifferentials ℂ (FunctionField N)) :
    differentialResidue N P ω = 0 :=
  differentialResidue_of_ord_nonneg N P
    ((FunctionFieldDifferentialCoordinates.mem_regularDifferentials_iff_ord_nonneg N ω).mp hω P)

theorem finite_support_differentialResidue (ω : Ω[FunctionField N⁄ℂ]) :
    (Function.support (fun P : Place ℂ (FunctionField N) => differentialResidue N P ω)).Finite := by
  by_cases hω : ω = 0
  · simp [hω]
  · apply (FunctionFieldCanonicalDivisors.finite_support N hω).subset
    intro P hP
    change P.ordDifferential ω ≠ 0
    intro h
    exact hP (differentialResidue_of_ord_nonneg N P h.ge)

theorem differentialResidue_D_uniformizer_pow_inv (P : Place ℂ (FunctionField N)) (n : ℕ) :
    differentialResidue N P (D ℂ (FunctionField N) (P.uniformizer ^ (n + 1))⁻¹) = 0 := by
  have hpow : (P.uniformizer ^ (n + 1))⁻¹ = P.uniformizer ^ (-((n + 1 : ℕ) : ℤ)) := by
    rw [zpow_neg, zpow_natCast]
  have hpred : -((n + 1 : ℕ) : ℤ) - 1 = -((n + 2 : ℕ) : ℤ) := by omega
  rw [hpow, Derivation.leibniz_zpow, map_zsmul, hpred, zpow_neg, zpow_natCast]
  change (-((n + 1 : ℕ) : ℤ)) •
    differentialResidue N P ((P.uniformizer ^ (n + 2))⁻¹ • P.dCoord) = 0
  rw [differentialResidue_smul_dCoord,
    coefficientResidue_higherPoleMonomial N P (n + 1) (by omega), smul_zero]

theorem differentialResidue_D_of_mem_poleSubmodule (P : Place ℂ (FunctionField N))
    (n : ℕ) (f : FunctionField N) (hf : f ∈ P.poleSubmodule n) :
    differentialResidue N P (D ℂ (FunctionField N) f) = 0 := by
  induction n generalizing f with
  | zero =>
    have hf' : f ∈ P.toValuationSubring := by
      simpa only [Place.mem_poleSubmodule, pow_zero, one_mul] using hf
    exact differentialResidue_of_ord_nonneg N P
      (FunctionFieldIntegralDifferentials.ordDifferential_D_nonneg N P hf')
  | succ n ih =>
    obtain ⟨c, hc⟩ := residueField_algebraMap_surjective N P
      (P.laurentTailCoeff (n + 1) ⟨f, hf⟩)
    have hclift : IsLocalRing.residue _ (algebraMap ℂ P.toValuationSubring c) =
        P.laurentTailCoeff (n + 1) ⟨f, hf⟩ := by
      rw [← hc, IsScalarTower.algebraMap_apply ℂ P.toValuationSubring P.ResidueField,
        IsLocalRing.ResidueField.algebraMap_eq]
    have hrem : f - (algebraMap ℂ (FunctionField N) c) * (P.uniformizer ^ (n + 1))⁻¹
        ∈ P.poleSubmodule n := by
      have := P.laurentTail_remainder_mem_poleSubmodule hf hclift
      rwa [P.coe_algebraMap] at this
    have hremres := ih _ hrem
    have hmon : differentialResidue N P
        (D ℂ (FunctionField N) ((algebraMap ℂ (FunctionField N) c) *
          (P.uniformizer ^ (n + 1))⁻¹)) = 0 := by
      rw [← Algebra.smul_def, Derivation.map_smul, map_smul,
        differentialResidue_D_uniformizer_pow_inv N P n, smul_zero]
    rw [map_sub, map_sub, hmon, sub_zero] at hremres
    exact hremres

theorem differentialResidue_D (P : Place ℂ (FunctionField N)) (f : FunctionField N) :
    differentialResidue N P (D ℂ (FunctionField N) f) = 0 := by
  obtain ⟨n, hn⟩ := P.exists_mem_poleSubmodule f
  exact differentialResidue_D_of_mem_poleSubmodule N P n f hn

end IntervalsTuran.OriginalProof.Section2.FunctionFieldLocalResidue
