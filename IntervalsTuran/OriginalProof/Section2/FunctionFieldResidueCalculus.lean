/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.FunctionFieldLocalResidue
public import IntervalsTuran.OriginalProof.Section2.FunctionFieldDerivativeOrders

/-! # Intrinsic characterization and logarithmic residues
The local residue vanishes on exact differentials. A logarithmic differential
has residue equal to the original normalized order. The functional is uniquely
characterized by vanishing on integral coefficients, normalization at the
simple pole and vanishing on higher negative uniformizer monomials.
-/
@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.FunctionFieldResidueCalculus
open AlgebraicCurve LevelNFunctionField FunctionFieldLocalResidue KaehlerDifferential
open scoped LevelNFunctionField LevelNFunctionAction LevelNFixedField FunctionFieldCurve
open scoped FunctionFieldDifferentialCoordinates FunctionFieldLocalResidue
variable (N : ℕ) [NeZero N]

theorem differentialResidue_log (P : Place ℂ (FunctionField N))
    {f : FunctionField N} (hf : f ≠ 0) :
    differentialResidue N P (f⁻¹ • D ℂ (FunctionField N) f) = (P.ord f : ℂ) := by
  obtain ⟨u, hu⟩ := P.exists_unit_mul_zpow hf P.irreducible_uniformizerSubring
  change f = ((u : P.toValuationSubring) : FunctionField N) * P.uniformizer ^ P.ord f at hu
  let a : FunctionField N := ((u : P.toValuationSubring) : FunctionField N)
  let n : ℤ := P.ord f
  have ha0 : a ≠ 0 := by simp [a, ne_eq, ZeroMemClass.coe_eq_zero]
  have hδ : P.localDerivation f = P.uniformizer ^ (n - 1) *
      ((n : FunctionField N) * a + P.uniformizer * P.localDerivation a) := by
    calc
      _ = P.localDerivation (a * P.uniformizer ^ n) := congrArg P.localDerivation hu
      _ = _ := FunctionFieldDerivativeOrders.localDerivation_mul_uniformizer_zpow N P a n
  have hz : P.uniformizer ^ (n - 1) = P.uniformizer ^ n * P.uniformizer⁻¹ := by
    rw [zpow_sub₀ P.uniformizer_ne_zero, zpow_one, div_eq_mul_inv]
  have hcoeff : f⁻¹ * P.localDerivation f =
      (n : FunctionField N) * P.uniformizer⁻¹ + a⁻¹ * P.localDerivation a := by
    calc
      _ = (a * P.uniformizer ^ n)⁻¹ *
          (P.uniformizer ^ (n - 1) *
            ((n : FunctionField N) * a + P.uniformizer * P.localDerivation a)) := by
        rw [← hu, hδ]
      _ = _ := by
        rw [hz]
        field_simp [ha0, P.uniformizer_ne_zero, zpow_ne_zero n P.uniformizer_ne_zero]
        <;> ring
  have haInv : a⁻¹ ∈ P.toValuationSubring := by
    apply P.mem_of_ord_nonneg (inv_ne_zero ha0)
    rw [P.ord_inv, show P.ord a = 0 from P.ord_coe_unit u, neg_zero]
  have hint : a⁻¹ * P.localDerivation a ∈ P.toValuationSubring :=
    P.toValuationSubring.mul_mem _ _ haInv
      (FunctionFieldIntegralDifferentials.differentialCoeff_D_mem N P
        (u : P.toValuationSubring).property)
  rw [differentialResidue_apply, P.differentialCoeff_smul]
  change coefficientResidue N P (f⁻¹ * P.localDerivation f) = (n : ℂ)
  rw [hcoeff, map_add, coefficientResidue_of_mem N P hint, add_zero]
  have hscalar : (n : FunctionField N) * P.uniformizer⁻¹ = (n : ℂ) • P.uniformizer⁻¹ := by
    simp [Algebra.smul_def]
  rw [hscalar, map_smul, coefficientResidue_uniformizer_inv, smul_eq_mul, mul_one]

theorem coefficientResidue_unique_of_normalized (P : Place ℂ (FunctionField N))
    (R : FunctionField N →ₗ[ℂ] ℂ)
    (hregular : ∀ f : FunctionField N, f ∈ P.toValuationSubring → R f = 0)
    (hsimple : R P.uniformizer⁻¹ = 1)
    (hhigher : ∀ n : ℕ, 1 ≤ n → R (P.uniformizer ^ (n + 1))⁻¹ = 0) :
    R = coefficientResidue N P := by
  have hmon : ∀ n : ℕ,
      R (P.uniformizer ^ (n + 1))⁻¹ = coefficientResidue N P (P.uniformizer ^ (n + 1))⁻¹ := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using hsimple.trans (coefficientResidue_uniformizer_inv N P).symm
    · rw [hhigher n hn, coefficientResidue_higherPoleMonomial N P n hn]
  have hpole : ∀ n : ℕ, ∀ f : FunctionField N, f ∈ P.poleSubmodule n →
      R f = coefficientResidue N P f := by
    intro n
    induction n with
    | zero =>
      intro f hf
      have hf' : f ∈ P.toValuationSubring := by
        simpa only [Place.mem_poleSubmodule, pow_zero, one_mul] using hf
      rw [hregular f hf', coefficientResidue_of_mem N P hf']
    | succ n ih =>
      intro f hf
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
      have h := ih _ hrem
      rw [map_sub, map_sub, ← Algebra.smul_def, map_smul, map_smul, hmon n] at h
      exact sub_left_inj.mp h
  ext f
  obtain ⟨n, hn⟩ := P.exists_mem_poleSubmodule f
  exact hpole n f hn

theorem differentialResidue_zpow_smul_D (P : Place ℂ (FunctionField N))
    (t : FunctionField N) (n : ℤ) (hn : n ≠ -1) :
    differentialResidue N P (t ^ n • D ℂ (FunctionField N) t) = 0 := by
  have h := differentialResidue_D N P (t ^ (n + 1))
  rw [Derivation.leibniz_zpow, map_zsmul, add_sub_cancel_right] at h
  have hn' : ((n + 1 : ℤ) : ℂ) ≠ 0 := by
    exact_mod_cast (show n + 1 ≠ 0 by omega)
  have hmul : ((n + 1 : ℤ) : ℂ) *
      differentialResidue N P (t ^ n • D ℂ (FunctionField N) t) = 0 := by
    simpa only [zsmul_eq_mul] using h
  exact (mul_eq_zero.mp hmul).resolve_left hn'

theorem differentialResidue_higherPole_parameter (P : Place ℂ (FunctionField N))
    (t : FunctionField N) (n : ℕ) (hn : 1 ≤ n) :
    differentialResidue N P ((t ^ (n + 1))⁻¹ • D ℂ (FunctionField N) t) = 0 := by
  have h := differentialResidue_zpow_smul_D N P t (-((n + 1 : ℕ) : ℤ)) (by omega)
  simpa only [zpow_neg, zpow_natCast] using h

end IntervalsTuran.OriginalProof.Section2.FunctionFieldResidueCalculus
