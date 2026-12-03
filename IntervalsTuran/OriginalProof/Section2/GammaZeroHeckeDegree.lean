/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.GammaZeroFullField
public import IntervalsTuran.OriginalProof.Section2.QExpansionHeckeCorrespondence
public import Mathlib.Tactic

/-! # The degree of the actual Gamma-zero Hecke degeneracy map

The auxiliary group is Gamma0(Mp).  Both original q-expansion fields have
their proved divisor-j descriptions, so the tower law and the actual
Dedekind-psi degrees give p + 1 for the unchanged-series embedding.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

open IntermediateField CongruenceSubgroup
open IntervalsTuran.OriginalProof.Section2.AlgebraicCurve
open scoped MatrixGroups

namespace ModularCurve.HeckeCorrespondence

theorem gammaZero_aux_group (M p : ℕ) :
    CohCarrier.GammaH M ⊤ ⊓ Gamma0 (M * p) = Gamma0 (M * p) := by
  rw [CohCarrier.GammaH_top]
  apply inf_of_le_right
  intro γ hγ
  rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at hγ ⊢
  exact dvd_trans (by exact_mod_cast Nat.dvd_mul_right M p) hγ

theorem gammaZero_aux_field_eq_full
    (K : Type*) [Field K] [Algebra ℚ K] [IsAlgClosed K]
    (M p : ℕ) [NeZero M] [NeZero p] :
    laurentBaseChange K (xHTopFunctionFieldC ℚ M ⊤ (M * p)) =
      modularFunctionFieldFullC K (M * p) := by
  rw [xHTopFunctionFieldC, gammaZero_aux_group]
  exact GammaZeroFullField.original_eq_full K (M * p)

theorem finrankAlong_inclusion_eq_relfinrank
    {K E : Type*} [Field K] [Field E] [Algebra K E]
    {A B : IntermediateField K E} (h : A ≤ B) :
    finrankAlong K (IntermediateField.inclusion h) = IntermediateField.relfinrank A B := by
  exact (IntermediateField.relfinrank_eq_finrank_of_le h).symm

theorem gammaZero_finrankAlong_alpha
    (K : Type*) [Field K] [Algebra ℚ K] [IsAlgClosed K]
    (M : ℕ) [NeZero M] (p : ℕ) [Fact p.Prime] (hpM : ¬ p ∣ M) :
    finrankAlong K (alpha K M ⊤ p) = p + 1 := by
  have hp : p.Prime := Fact.out
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  let J := IntermediateField.adjoin K ({jqModC K} : Set (LaurentSeries K))
  let F := modularFunctionFieldFullC K M
  let G := modularFunctionFieldFullC K (M * p)
  have hF : laurentBaseChange K (xHFunctionField M ⊤) = F := by
    rw [xHFunctionField, xHFunctionFieldC_top]
    exact GammaZeroFullField.original_eq_full K M
  have hG : laurentBaseChange K (xHTopFunctionFieldC ℚ M ⊤ (M * p)) = G :=
    gammaZero_aux_field_eq_full K M p
  have hFG : F ≤ G := by
    rw [← hF, ← hG]
    exact field_le_aux K M ⊤ p
  have hJF : J ≤ F := IntermediateField.adjoin_simple_le_iff.mpr (jqModC_mem_full K M)
  have hdegF : IntermediateField.relfinrank J F = dedekindPsi M :=
    GammaZeroFullField.full_relfinrank K M (Nat.cast_ne_zero.mpr (NeZero.ne M))
  have hdegG : IntermediateField.relfinrank J G = dedekindPsi (M * p) :=
    GammaZeroFullField.full_relfinrank K (M * p) (Nat.cast_ne_zero.mpr (NeZero.ne (M * p)))
  have htower : IntermediateField.relfinrank J F * IntermediateField.relfinrank F G =
      IntermediateField.relfinrank J G := by
    simpa only [inf_of_le_left hJF] using
      IntermediateField.relfinrank_mul_relfinrank_eq_inf_relfinrank J hFG
  have hcop : Nat.Coprime M p := (hp.coprime_iff_not_dvd.mpr hpM).symm
  rw [hdegF, hdegG, dedekindPsi_mul_of_coprime M p hcop, dedekindPsi_prime p] at htower
  have hpsi := dedekindPsi_pos M (NeZero.ne M)
  have hrel : IntermediateField.relfinrank F G = p + 1 := by nlinarith
  change finrankAlong K (IntermediateField.inclusion (field_le_aux K M ⊤ p)) = _
  rw [finrankAlong_inclusion_eq_relfinrank, hF, hG]
  exact hrel

end ModularCurve.HeckeCorrespondence

#print axioms ModularCurve.HeckeCorrespondence.gammaZero_aux_group
#print axioms ModularCurve.HeckeCorrespondence.gammaZero_aux_field_eq_full
#print axioms ModularCurve.HeckeCorrespondence.gammaZero_finrankAlong_alpha
