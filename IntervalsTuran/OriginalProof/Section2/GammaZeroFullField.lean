/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
-/
module
public import IntervalsTuran.OriginalProof.Section2.GammaZeroReductionDegree
public import IntervalsTuran.OriginalProof.Section2.QExpansionBaseChange
public import IntervalsTuran.OriginalProof.Section2.ModularFullGenerationClosed

/-! # The original characteristic-zero Gamma-zero field is the full divisor-j field

The integral degeneracy maps give the actual subfield inclusion. The proven
full modular degree and analytic degree bound force this inclusion to be an
equality. This identifies the original model without any reduction premise.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
open IntermediateField CongruenceSubgroup
open scoped MatrixGroups
namespace ModularCurve.GammaZeroFullField
open IntervalsTuran.OriginalProof.Section2.QExpDeuring

theorem full_relfinrank (K : Type*) [Field K] [IsAlgClosed K]
    (M : ℕ) [NeZero M] (hM : (M : K) ≠ 0) :
    IntermediateField.relfinrank (IntermediateField.adjoin K ({jqModC K} : Set (LaurentSeries K)))
      (modularFunctionFieldFullC K M) = dedekindPsi M := by
  obtain ⟨hdegree, hgen⟩ := fullPackage_of_isAlgClosed K M hM
  rw [← hgen, modularFunctionFieldC, Set.pair_comm,
    IntervalsTuran.OriginalProof.Section2.ModularFullDegreeInduction.Source.ModularCurve.W1.relfinrank_adjoin_insert]
  exact hdegree

theorem original_eq_full (K : Type*) [Field K] [Algebra ℚ K] [IsAlgClosed K]
    (M : ℕ) [NeZero M] :
    laurentBaseChange K (qExpFunctionFieldC ℚ (Gamma0 M)) = modularFunctionFieldFullC K M := by
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  let Γ := Gamma0 M
  let E := laurentBaseChange K (qExpFunctionFieldC ℚ Γ)
  let F := modularFunctionFieldFullC K M
  let J := IntermediateField.adjoin K ({jqModC K} : Set (LaurentSeries K))
  haveI := finite_adjoin_jF K Γ (GammaZeroReductionDegree.translation_mem M)
  have hJF : J ≤ F := IntermediateField.adjoin_simple_le_iff.mpr (jqModC_mem_full K M)
  have hFE : F ≤ E := by
    change modularFunctionFieldFullC K M ≤ laurentBaseChange K (qExpFunctionFieldC ℚ (Gamma0 M))
    rw [laurentBaseChange_qExpFunctionFieldC]
    exact GammaZeroReductionDegree.full_le_qExp K M
  have hfull : IntermediateField.relfinrank J F = dedekindPsi M :=
    full_relfinrank K M (Nat.cast_ne_zero.mpr (NeZero.ne M))
  have hjrel : Module.finrank K⟮(jF Γ : E)⟯ E = IntermediateField.relfinrank J E :=
    FIdxAlg.finrank_adjoin_simple_eq_relfinrank E (jF Γ)
  have hpos : 0 < IntermediateField.relfinrank J E := by
    rw [← hjrel]
    exact Module.finrank_pos
  have hupper : Module.finrank K⟮(jF Γ : E)⟯ E ≤ dedekindPsi M := by
    have h := finrank_adjoin_jqModC_laurentBaseChange_qExpFunctionFieldC_le_index K Γ
      (GammaZeroReductionDegree.translation_mem M) Γ le_rfl (fun γ hγ => Or.inl hγ) (jF Γ) rfl
    simpa only [Γ, Gamma0_index M] using h
  have htower : IntermediateField.relfinrank J F * IntermediateField.relfinrank F E =
      IntermediateField.relfinrank J E := by
    simpa only [inf_of_le_left hJF] using
      IntermediateField.relfinrank_mul_relfinrank_eq_inf_relfinrank J hFE
  have hfacpos : 0 < IntermediateField.relfinrank F E := by
    by_contra h
    have hz : IntermediateField.relfinrank F E = 0 := by omega
    rw [hz, mul_zero] at htower
    omega
  have hfac : IntermediateField.relfinrank F E = 1 := by
    rw [hjrel, ← htower, hfull] at hupper
    have hpsi := dedekindPsi_pos M (NeZero.ne M)
    nlinarith
  exact le_antisymm (IntermediateField.relfinrank_eq_one_iff.mp hfac) hFE

theorem qExp_eq_full (K : Type*) [Field K] [Algebra ℚ K] [IsAlgClosed K]
    (M : ℕ) [NeZero M] :
    qExpFunctionFieldC K (Gamma0 M) = modularFunctionFieldFullC K M := by
  rw [← laurentBaseChange_qExpFunctionFieldC]
  exact original_eq_full K M

theorem xHFunctionFieldBar_top_eq_full (M : ℕ) [NeZero M] :
    xHFunctionFieldBar M ⊤ = modularFunctionFieldFullC (AlgebraicClosure ℚ) M := by
  change laurentBaseChange (AlgebraicClosure ℚ)
    (qExpFunctionFieldC ℚ (CohCarrier.GammaH M ⊤)) = _
  rw [CohCarrier.GammaH_top]
  exact original_eq_full (AlgebraicClosure ℚ) M

end ModularCurve.GammaZeroFullField
