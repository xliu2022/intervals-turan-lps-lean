/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.QExpansionReductionDimension
public import IntervalsTuran.OriginalProof.Section2.QExpansionFrobeniusDegree
public import IntervalsTuran.OriginalProof.Section2.QExpansionJacobian
public import IntervalsTuran.OriginalProof.Vendor.TianyiFrobenius.ResidueField

/-! # Actual residue q-expansion curves and their Frobenius degree

The finite one-variable generation is proved by the integral j-series and
Gauss reduction. It is not a premise of the theorems here.
The prime characteristic of the residue field is obtained from the valuation
lying over the stated prime. No good-reduction or genus-invariance claim is
made by these curve and purely inseparable degree statements.
-/

@[expose] public section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open scoped MatrixGroups
open IntervalsTuran.OriginalProof.Section2.AlgebraicCurve

namespace ModularCurve.ResidualCurve

section GeneralResidue
variable {L : Type*} [Field L] [Algebra ℚ L]
variable (A : ValuationSubring L) (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
local notation "kA" => IsLocalRing.ResidueField A
local notation "FA" => qExpFunctionFieldC kA Γ

theorem finite_transcendental (hT : ModularGroup.T ∈ Γ) :
    ∃ x : FA, Transcendental kA x ∧
      FiniteDimensional (IntermediateField.adjoin kA ({x} : Set FA)) FA := by
  obtain ⟨x, _, hx, hfin, _⟩ :=
    exists_transcendental_finiteDimensional_qExpFunctionFieldC_residueField L A Γ hT
  exact ⟨x, hx, hfin⟩

theorem isCurveOver [IsAlgClosed L] (hT : ModularGroup.T ∈ Γ) :
    IsCurveOver kA FA := by
  letI : IsAlgClosed kA := ValuationSubring.isAlgClosed_residueField A
  exact QExpWeilTorsion.qExpFunctionField_isCurveOver kA Γ
    (finite_transcendental A Γ hT)

theorem nonempty_place [IsAlgClosed L] (hT : ModularGroup.T ∈ Γ) :
    Nonempty (Place kA FA) := by
  letI : IsAlgClosed kA := ValuationSubring.isAlgClosed_residueField A
  obtain ⟨x, hx, hfin⟩ := finite_transcendental A Γ hT
  exact exists_place_of_perfectField_of_transcendental hx hfin
end GeneralResidue

section RationalClosure
variable (A : ValuationSubring (AlgebraicClosure ℚ))
variable (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
local notation "kA" => IsLocalRing.ResidueField A

theorem finrankAlong_frobenius (hT : ModularGroup.T ∈ Γ)
    (p : ℕ) [Fact p.Prime] (hA : A.LiesOverPrime p) :
    letI : CharP kA p := ValuationSubring.charP_residueField_of_liesOverPrime p A hA
    finrankAlong (F := qExpFunctionFieldC kA Γ) (F' := qExpFunctionFieldC kA Γ) kA (qExpFrobeniusModL kA Γ p) = p := by
  letI : CharP kA p := ValuationSubring.charP_residueField_of_liesOverPrime p A hA
  letI : IsAlgClosed kA := ValuationSubring.isAlgClosed_residueField A
  exact QExpWeilTorsion.finrankAlong_qExpFrobeniusModL kA Γ p
    (finite_transcendental A Γ hT)

theorem finiteAlong_frobenius (hT : ModularGroup.T ∈ Γ)
    (p : ℕ) [Fact p.Prime] (hA : A.LiesOverPrime p) :
    letI : CharP kA p := ValuationSubring.charP_residueField_of_liesOverPrime p A hA
    FiniteAlong kA (qExpFrobeniusModL kA Γ p) := by
  letI : CharP kA p := ValuationSubring.charP_residueField_of_liesOverPrime p A hA
  letI : IsAlgClosed kA := ValuationSubring.isAlgClosed_residueField A
  exact QExpWeilTorsion.finiteAlong_qExpFrobeniusModL kA Γ p
    (finite_transcendental A Γ hT)
end RationalClosure

section GammaH
variable (A : ValuationSubring (AlgebraicClosure ℚ))
variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
local notation "ΓH" => CohCarrier.GammaH M H
local notation "kA" => IsLocalRing.ResidueField A

local instance gammaH_finiteIndex : (CohCarrier.GammaH M H).FiniteIndex :=
  Subgroup.finiteIndex_of_le (Gamma1_le_GammaH M H)

theorem gammaH_finite_transcendental :
    ∃ x : xHFunctionFieldC kA M H, Transcendental kA x ∧
      FiniteDimensional
        (IntermediateField.adjoin kA ({x} : Set (xHFunctionFieldC kA M H)))
        (xHFunctionFieldC kA M H) :=
  finite_transcendental A ΓH (translation_mem_GammaH M H)

theorem gammaH_isCurveOver :
    IsCurveOver kA (xHFunctionFieldC kA M H) :=
  isCurveOver A ΓH (translation_mem_GammaH M H)

theorem gammaH_nonempty_place :
    Nonempty (Place kA (xHFunctionFieldC kA M H)) :=
  nonempty_place A ΓH (translation_mem_GammaH M H)

theorem gammaH_finrankAlong_frobenius
    (p : ℕ) [Fact p.Prime] (hA : A.LiesOverPrime p) :
    letI : CharP kA p := ValuationSubring.charP_residueField_of_liesOverPrime p A hA
    finrankAlong (F := qExpFunctionFieldC kA ΓH) (F' := qExpFunctionFieldC kA ΓH) kA (qExpFrobeniusModL kA ΓH p) = p :=
  finrankAlong_frobenius A ΓH (translation_mem_GammaH M H) p hA

theorem gammaH_finiteAlong_frobenius
    (p : ℕ) [Fact p.Prime] (hA : A.LiesOverPrime p) :
    letI : CharP kA p := ValuationSubring.charP_residueField_of_liesOverPrime p A hA
    FiniteAlong kA (qExpFrobeniusModL kA ΓH p) :=
  finiteAlong_frobenius A ΓH (translation_mem_GammaH M H) p hA
end GammaH

end ModularCurve.ResidualCurve

