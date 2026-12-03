/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
-/
module
public import IntervalsTuran.OriginalProof.Section2.GammaZeroReductionDegree
public import IntervalsTuran.OriginalProof.Section2.QExpansionRegularProlongation
public import IntervalsTuran.OriginalProof.Section2.RegularProlongationGenusUpper
public import IntervalsTuran.OriginalProof.Section2.QExpansionResidualCurve

/-! # The actual upper genus inequality for good-prime Gamma-zero reduction

The proved preservation of j-field degree makes the actual Gauss reduction a
regular prolongation. Comparing its Riemann spaces proves that the residue
genus cannot exceed the original genus. The reverse inequality is separate.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 20000
open IntervalsTuran.OriginalProof.Section2
open IntervalsTuran.OriginalProof.Section2.AlgebraicCurve
open IntervalsTuran.OriginalProof.Section2.QExpDeuring
open scoped MatrixGroups IntermediateField

namespace ModularCurve.GammaZeroReductionDegree
variable {L : Type*} [Field L] [Algebra ℚ L] [IsAlgClosed L]
  (A : ValuationSubring L) (M : ℕ) [NeZero M]
local notation "Γ" => CongruenceSubgroup.Gamma0 M
local notation "kA" => IsLocalRing.ResidueField A
local notation "FF" => laurentBaseChange L (qExpFunctionFieldC ℚ Γ)
local notation "Fb" => qExpFunctionFieldC kA Γ

theorem genusFF_residue_le (p : ℕ) [Fact p.Prime] [CharP kA p] (hpM : ¬ p ∣ M) :
    genusFF kA Fb ≤ genusFF L FF := by
  letI : Algebra L FF := (laurentBaseChange L (qExpFunctionFieldC ℚ Γ)).toSubalgebra.algebra
  letI : Algebra kA Fb := (qExpFunctionFieldC kA Γ).toSubalgebra.algebra
  letI : IsAlgClosed kA := ValuationSubring.isAlgClosed_residueField A
  haveI := finite_adjoin_jF L Γ (translation_mem M)
  obtain ⟨hfinb, -⟩ := finiteDimensional_and_finrank_le A Γ
  haveI := hfinb
  obtain ⟨hchar, hres, -⟩ := degree_eq L A M p hpM
  have hdeg : Module.finrank L⟮(jF Γ : FF)⟯ FF =
      Module.finrank kA⟮(jbar Γ kA : Fb)⟯ Fb := hchar.trans hres.symm
  haveI : IsCurveOver L FF :=
    isCurveOver_of_perfectField_of_transcendental (transcendental_jF Γ) inferInstance
  haveI : IsCurveOver kA Fb := ResidualCurve.isCurveOver A Γ (translation_mem M)
  let R := regularProlongation A Γ hdeg.le
  let x : R.integers := ⟨jF Γ, jF_mem_gaussRing A Γ⟩
  have hx : R.residue x = jbar Γ kA := resF_jF A Γ _
  apply RegularProlongation.genusFF_residue_le_of_finrank_eq A R x
  · rw [hx]
    exact transcendental_jbar Γ kA
  · rw [hx, hres]
    exact dedekindPsi_pos M (NeZero.ne M)
  · change Module.finrank L⟮(jF Γ : FF)⟯ FF = _
    rw [hx]
    exact hdeg

end ModularCurve.GammaZeroReductionDegree
