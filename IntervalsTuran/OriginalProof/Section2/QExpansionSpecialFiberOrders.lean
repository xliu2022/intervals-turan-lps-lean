/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
-/
module
public import IntervalsTuran.OriginalProof.Section2.QExpansionRamificationLocal
public import IntervalsTuran.OriginalProof.Section2.QExpansionOrdinaryJFibersAlgebraic
public import IntervalsTuran.OriginalProof.Section2.NativeFiberDegree
public import IntervalsTuran.OriginalProof.Section2.QExpansionJFinite

/-! # Characteristic-zero special j fibres have local orders at most three and two

The actual analytic place dictionary and the classical j multiplicities bound
the native discrete orders in the original arithmetic field. Summing the
genuine fibre degrees gives the numerical bounds needed in genus comparison.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
open IntervalsTuran.OriginalProof.Section2
open IntervalsTuran.OriginalProof.Section2.AlgebraicCurve
open scoped MatrixGroups IntermediateField

namespace ModularCurve.SpecialFiberOrders
open ComplexPlaceDictionaryOf.RamEqCard
open AnalyticJLocalOrder

theorem ord_sub_le_multiplicity_bound
    (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (hT : ModularGroup.T ∈ Γ)
    (y : laurentBaseChange ℂ (qExpFunctionFieldC ℚ Γ))
    (hy : (y : LaurentSeries ℂ) = jqModC ℂ) (a : ℂ) (n : ℕ)
    (hb : ∀ τ : UpperHalfPlane, jfun τ = a → jMultiplicity τ ≤ n)
    (P : Place ℂ (laurentBaseChange ℂ (qExpFunctionFieldC ℚ Γ))) :
    P.ord (y - algebraMap ℂ _ a) ≤ (n : ℤ) := by
  by_cases hpos : 0 < P.ord (y - algebraMap ℂ _ a)
  · let D := (exists_complexPlaceDictionaryOf Γ hT (qExpFunctionFieldC ℚ Γ) rfl).some
    have htr :=
      (transcendental_and_finiteDimensional_adjoin_laurentBaseChange_qExpFunctionFieldC_of_coe_eq_jqModC
        ℂ Γ hT y hy).1
    have hy0 : y ≠ 0 := fun h => htr (h ▸ isAlgebraic_zero)
    have hyreg := NativeFiberDegree.ord_nonneg_of_ord_sub_algebraMap_pos P a hpos
    obtain ⟨τ, hτ⟩ := D.exists_pt_eq_of_mem Γ hT (qExpFunctionFieldC ℚ Γ) rfl
      P y hy (P.mem_of_ord_nonneg hy0 hyreg)
    subst P
    have hja := jfun_eq_of_ord_pos hT D y hy hpos
    have hm := ord_mul_ramification hT D y hy τ
    rw [hja, ← AnalyticJOrbifoldMultiplicity.jMultiplicity_eq_card_stabilizer_div_two] at hm
    have hbound : (jMultiplicity τ : ℤ) ≤ n := by exact_mod_cast hb τ hja
    have he : (1 : ℤ) ≤ D.ramification τ := by exact_mod_cast D.ramification_pos τ
    have hle : (D.pt τ).ord (y - algebraMap ℂ _ a) ≤
        (D.pt τ).ord (y - algebraMap ℂ _ a) * (D.ramification τ : ℤ) :=
      le_mul_of_one_le_right hpos.le he
    exact hle.trans (hm.trans_le hbound)
  · exact le_trans (not_lt.mp hpos) (Int.natCast_nonneg n)

theorem complex_ord_j_le_three
    (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (hT : ModularGroup.T ∈ Γ)
    (y : laurentBaseChange ℂ (qExpFunctionFieldC ℚ Γ))
    (hy : (y : LaurentSeries ℂ) = jqModC ℂ)
    (P : Place ℂ (laurentBaseChange ℂ (qExpFunctionFieldC ℚ Γ))) : P.ord y ≤ 3 := by
  have h := ord_sub_le_multiplicity_bound Γ hT y hy 0 3 (fun τ _ => by
    unfold jMultiplicity
    split_ifs <;> norm_num) P
  simpa only [map_zero, sub_zero, Nat.cast_ofNat] using h

theorem complex_ord_j_sub_1728_le_two
    (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (hT : ModularGroup.T ∈ Γ)
    (y : laurentBaseChange ℂ (qExpFunctionFieldC ℚ Γ))
    (hy : (y : LaurentSeries ℂ) = jqModC ℂ)
    (P : Place ℂ (laurentBaseChange ℂ (qExpFunctionFieldC ℚ Γ))) : P.ord (y - 1728) ≤ 2 := by
  have h := ord_sub_le_multiplicity_bound Γ hT y hy 1728 2 (fun τ hj => by
    have h4 : ModularForm.E₄ τ ≠ 0 := by
      intro h4
      simp only [jfun, h4, zero_pow (by decide : 3 ≠ 0), zero_div] at hj
      norm_num at hj
    simp only [jMultiplicity, if_neg h4]
    split_ifs <;> norm_num) P
  simpa only [map_ofNat, Nat.cast_ofNat] using h

local notation "Qb" => AlgebraicClosure ℚ
local instance algebra_original_bar (M : ℕ) (H : Subgroup (ZMod M)ˣ) :
    Algebra Qb (xHFunctionFieldBar M H) := (xHFunctionFieldBar M H).toSubalgebra.algebra
local instance algebra_complex (F₀ : IntermediateField ℚ (LaurentSeries ℚ)) :
    Algebra ℂ (laurentBaseChange ℂ F₀) := (laurentBaseChange ℂ F₀).toSubalgebra.algebra

open JacobianBaseChange
variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)

theorem ord_j_le_three (y : xHFunctionFieldBar M H)
    (hy : (y : LaurentSeries Qb) = jqModC Qb) (P : Place Qb (xHFunctionFieldBar M H)) :
    P.ord y ≤ 3 := by
  have hyC : (phi (xHFunctionField M H) y : LaurentSeries ℂ) = jqModC ℂ := by
    rw [coe_phi, hy, coeffMap_jqModC]
  rw [← ord_liftPlace (xHFunctionField M H) P]
  exact complex_ord_j_le_three (CohCarrier.GammaH M H) (translation_mem_GammaH M H)
    (phi (xHFunctionField M H) y) hyC (liftPlace (xHFunctionField M H) P)

theorem ord_j_sub_1728_le_two (y : xHFunctionFieldBar M H)
    (hy : (y : LaurentSeries Qb) = jqModC Qb) (P : Place Qb (xHFunctionFieldBar M H)) :
    P.ord (y - 1728) ≤ 2 := by
  have hyC : (phi (xHFunctionField M H) y : LaurentSeries ℂ) = jqModC ℂ := by
    rw [coe_phi, hy, coeffMap_jqModC]
  rw [← ord_liftPlace (xHFunctionField M H) P, map_sub, map_ofNat]
  exact complex_ord_j_sub_1728_le_two (CohCarrier.GammaH M H) (translation_mem_GammaH M H)
    (phi (xHFunctionField M H) y) hyC (liftPlace (xHFunctionField M H) P)

end ModularCurve.SpecialFiberOrders

namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.NativeFiberDegree

theorem finrank_le_mul_card_zeros {K F : Type*} [Field K] [Field F] [Algebra K F]
    [IsAlgClosed K] (x : F) (hx : Transcendental K x) (c : K) (n : ℕ)
    [FiniteDimensional K⟮x⟯ F] [Algebra.IsSeparable K⟮x⟯ F]
    (hord : ∀ P : Place K F, P.ord (x - algebraMap K F c) ≤ (n : ℤ)) :
    Module.finrank K⟮x⟯ F ≤ n * Nat.card {P : Place K F // 0 < P.ord (x - algebraMap K F c)} := by
  classical
  haveI : IsCurveOver K F := isCurveOver_of_perfectField_of_transcendental hx inferInstance
  have hxc : x - algebraMap K F c ≠ 0 := by
    intro h
    exact hx (sub_eq_zero.mp h ▸ isAlgebraic_algebraMap c)
  obtain ⟨Z, hZ⟩ := exists_finset_zeros (K := K) hxc
  have hsum := sum_ord_sub_algebraMap_eq_finrank hx c Z hZ
  have hle := Finset.sum_le_sum (s := Z) (fun P _ => hord P)
  rw [hsum] at hle
  simp only [Finset.sum_const, nsmul_eq_mul] at hle
  rw [natCard_subtype_eq_card Z _ hZ]
  exact_mod_cast (show (Module.finrank K⟮x⟯ F : ℤ) ≤ n * Z.card by
    simpa only [mul_comm] using hle)

theorem finrank_le_mul_card_zeros_of_charZero
    {K F : Type*} [Field K] [Field F] [Algebra K F] [IsAlgClosed K] [CharZero K]
    (x : F) (hx : Transcendental K x) (c : K) (n : ℕ) [FiniteDimensional K⟮x⟯ F]
    (hord : ∀ P : Place K F, P.ord (x - algebraMap K F c) ≤ (n : ℤ)) :
    Module.finrank K⟮x⟯ F ≤ n * Nat.card {P : Place K F // 0 < P.ord (x - algebraMap K F c)} := by
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  haveI : Algebra.IsSeparable K⟮x⟯ F := Algebra.IsAlgebraic.isSeparable_of_perfectField
  exact finrank_le_mul_card_zeros x hx c n hord

end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.NativeFiberDegree

namespace ModularCurve.SpecialFiberOrders
local notation "Qb" => AlgebraicClosure ℚ
local instance algebra_original_bar' (M : ℕ) (H : Subgroup (ZMod M)ˣ) :
    Algebra Qb (xHFunctionFieldBar M H) := (xHFunctionFieldBar M H).toSubalgebra.algebra

set_option backward.isDefEq.respectTransparency false in
theorem finrank_le_card_special_fibres
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (y : xHFunctionFieldBar M H) (hy : (y : LaurentSeries Qb) = jqModC Qb) :
    Module.finrank Qb⟮y⟯ (xHFunctionFieldBar M H) ≤
        3 * Nat.card {P : Place Qb (xHFunctionFieldBar M H) // 0 < P.ord y} ∧
      Module.finrank Qb⟮y⟯ (xHFunctionFieldBar M H) ≤
        2 * Nat.card {P : Place Qb (xHFunctionFieldBar M H) // 0 < P.ord (y - 1728)} := by
  haveI : (CohCarrier.GammaH M H).FiniteIndex :=
    Subgroup.finiteIndex_of_le (Gamma1_le_GammaH M H)
  obtain ⟨htr, hfin⟩ :=
    transcendental_and_finiteDimensional_adjoin_laurentBaseChange_qExpFunctionFieldC_of_coe_eq_jqModC
      Qb (CohCarrier.GammaH M H) (translation_mem_GammaH M H) y hy
  haveI : FiniteDimensional Qb⟮y⟯ (xHFunctionFieldBar M H) := hfin
  constructor
  · have h := @NativeFiberDegree.finrank_le_mul_card_zeros_of_charZero
      Qb (xHFunctionFieldBar M H) _ _ _ _ _ y htr 0 3 hfin
      (fun P => by simpa only [map_zero, sub_zero, Nat.cast_ofNat] using ord_j_le_three M H y hy P)
    simpa only [map_zero, sub_zero] using h
  · have h := @NativeFiberDegree.finrank_le_mul_card_zeros_of_charZero
      Qb (xHFunctionFieldBar M H) _ _ _ _ _ y htr 1728 2 hfin
      (fun P => by simpa only [map_ofNat, Nat.cast_ofNat] using ord_j_sub_1728_le_two M H y hy P)
    simpa only [map_ofNat] using h

end ModularCurve.SpecialFiberOrders
