/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
-/
module
public import IntervalsTuran.OriginalProof.Section2.GammaZeroPositiveFiberOrders
public import IntervalsTuran.OriginalProof.Section2.GammaZeroReductionGenusUpper
public import IntervalsTuran.OriginalProof.Section2.GammaZeroFullField
public import IntervalsTuran.OriginalProof.Section2.NativeThreeFiberGenus
public import IntervalsTuran.OriginalProof.Section2.NativeThreeFiberGenusLower
public import IntervalsTuran.OriginalProof.Section2.QExpansionSpecialFiberOrders
public import IntervalsTuran.OriginalProof.Section2.ModularFullCuspCardinality
public import IntervalsTuran.OriginalProof.Section2.NativeFiberCardinality
public import IntervalsTuran.OriginalProof.Section2.FieldFiberTransport
public import IntervalsTuran.OriginalProof.Section2.QExpansionGoodReduction

/-! # Actual good reduction of the original level-divisible-by-four Gamma-zero field

The characteristic-zero and residual fields have the same j-degree. Their
cusps have a genuine bijection through the common arithmetic slots. The
explicit level-four model forces residual positive j orders divisible by three
and two; the analytic dictionary bounds the corresponding original orders by
three and two. The native Hurwitz and canonical-divisor equalities therefore
give genus preservation, and the actual regular prolongation gives the place,
divisor and Picard reduction inputs. No geometric preservation premise remains.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 50000
open IntervalsTuran.OriginalProof.Section2
open IntervalsTuran.OriginalProof.Section2.AlgebraicCurve
open IntervalsTuran.OriginalProof.Section2.QExpDeuring
open scoped IntermediateField MatrixGroups

namespace ModularCurve.GammaZeroGoodReduction
local notation "Qb" => AlgebraicClosure ℚ
variable (A : ValuationSubring Qb) (M : ℕ) [NeZero M]
local notation "Γ" => CongruenceSubgroup.Gamma0 M
local notation "kA" => IsLocalRing.ResidueField A
local notation "FF" => laurentBaseChange Qb (qExpFunctionFieldC ℚ Γ)
local notation "Fb" => qExpFunctionFieldC kA Γ

local instance originalAlgebra : Algebra Qb FF :=
  (laurentBaseChange Qb (qExpFunctionFieldC ℚ Γ)).toSubalgebra.algebra

theorem genusFF_eq (p : ℕ) [Fact p.Prime] [CharP kA p]
    (hp : 5 ≤ p) (hpM : ¬ p ∣ M) (h4M : 4 ∣ M) :
    genusFF kA Fb = genusFF Qb FF := by
  letI : IsAlgClosed kA := ValuationSubring.isAlgClosed_residueField A
  letI : Algebra Qb FF := (laurentBaseChange Qb (qExpFunctionFieldC ℚ Γ)).toSubalgebra.algebra
  letI : Algebra kA Fb := (qExpFunctionFieldC kA Γ).toSubalgebra.algebra
  letI : NeZero (M : kA) := ⟨fun h => hpM ((CharP.cast_eq_zero_iff kA p M).mp h)⟩
  letI : NeZero (M : Qb) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne M)⟩
  have h2 : (2 : kA) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (CharP.cast_eq_zero_iff kA p 2).mp h
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  have h3 : (3 : kA) ≠ 0 := by
    intro h
    have hd : p ∣ 3 := (CharP.cast_eq_zero_iff kA p 3).mp h
    have := Nat.le_of_dvd (by decide : 0 < 3) hd
    omega
  have hc : (1728 : kA) ≠ 0 := by
    rw [show (1728 : kA) = 2 ^ 6 * 3 ^ 3 by norm_num]
    exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)
  obtain ⟨hchar, hres, hfield⟩ := GammaZeroReductionDegree.degree_eq Qb A M p hpM
  let E := xHFunctionFieldBar M ⊤
  letI : Algebra Qb E := (xHFunctionFieldBar M ⊤).toSubalgebra.algebra
  let y : E := jF (CohCarrier.GammaH M ⊤)
  have hy : (y : LaurentSeries Qb) = jqModC Qb := rfl
  have hE : E = FF := by
    simp only [E, xHFunctionFieldBar, xHFunctionField, xHFunctionFieldC, CohCarrier.GammaH_top]
  have hd : Module.finrank Qb⟮y⟯ E = dedekindPsi M :=
    (FieldFiberTransport.finrank_adjoin hE y (jF Γ) rfl).trans hchar
  have hu : 2 * genusFF Qb E +
      Nat.card {P : Place Qb E // P.ord y < 0} +
      Nat.card {P : Place Qb E // 0 < P.ord y} +
      Nat.card {P : Place Qb E // 0 < P.ord (y - 1728)} ≤
      Module.finrank Qb⟮y⟯ E + 2 := by
    set_option backward.isDefEq.respectTransparency false in
      exact two_mul_genusFF_add_card_fibres_le_finrank_add_two_gammaH M ⊤ y hy
  have hcharBounds : Module.finrank Qb⟮y⟯ E ≤
      3 * Nat.card {P : Place Qb E // 0 < P.ord y} ∧
      Module.finrank Qb⟮y⟯ E ≤
      2 * Nat.card {P : Place Qb E // 0 < P.ord (y - 1728)} := by
    set_option backward.isDefEq.respectTransparency false in
      exact SpecialFiberOrders.finrank_le_card_special_fibres M ⊤ y hy
  rw [hd] at hu hcharBounds
  obtain ⟨hf, hs⟩ := ResidualCurve.finiteDimensional_and_isSeparable_j A Γ
    (GammaZeroReductionDegree.translation_mem M) (jbar Γ kA) rfl
  letI : FiniteDimensional kA⟮(jbar Γ kA : Fb)⟯ Fb := hf
  letI : Algebra.IsSeparable kA⟮(jbar Γ kA : Fb)⟯ Fb := hs
  have hb₀ : 3 * Nat.card {P : Place kA Fb // 0 < P.ord (jbar Γ kA)} ≤ dedekindPsi M := by
    have h := NativeFiberDegree.mul_card_zeros_le_finrank_of_dvd (K := kA)
      (jbar Γ kA) (transcendental_jbar Γ kA) 0 3 (by decide) (fun P hP => by
        have hP' : 0 < P.ord (jbar Γ kA) := by simpa only [map_zero, sub_zero] using hP
        simpa only [map_zero, sub_zero, Nat.cast_ofNat] using
          LevelFour.gammaZero_three_dvd_ord_j kA M h4M h2 (jbar Γ kA) rfl P hP')
    simpa only [map_zero, sub_zero, hres] using h
  have hb₁ : 2 * Nat.card {P : Place kA Fb // 0 < P.ord (jbar Γ kA - 1728)} ≤ dedekindPsi M := by
    have h := NativeFiberDegree.mul_card_zeros_le_finrank_of_dvd (K := kA)
      (jbar Γ kA) (transcendental_jbar Γ kA) 1728 2 (by decide) (fun P hP => by
        simpa only [Nat.cast_ofNat] using
          LevelFour.gammaZero_two_dvd_ord_j_sub kA M h4M h2 (jbar Γ kA) rfl P hP)
    simpa only [map_ofNat, hres] using h
  have hcard₀ : Nat.card {P : Place kA Fb // 0 < P.ord (jbar Γ kA)} ≤
      Nat.card {P : Place Qb E // 0 < P.ord y} := by
    have h := hcharBounds.1
    omega
  have hcard₁ : Nat.card {P : Place kA Fb // 0 < P.ord (jbar Γ kA - 1728)} ≤
      Nat.card {P : Place Qb E // 0 < P.ord (y - 1728)} := by
    have h := hcharBounds.2
    omega
  have hpoles : Nat.card {P : Place kA Fb // P.ord (jbar Γ kA) < 0} =
      Nat.card {P : Place Qb E // P.ord y < 0} := by
    have hb := FieldFiberTransport.natCard_poles hfield (jbar Γ kA)
      (ModularFullCuspSlots.Source.SlotExhaustModC.jF kA M) rfl
    have hq := FieldFiberTransport.natCard_poles
      (GammaZeroFullField.xHFunctionFieldBar_top_eq_full M) y
      (ModularFullCuspSlots.Source.SlotExhaustModC.jF Qb M) rfl
    exact hb.trans ((FullCuspCardinality.natCard_eq kA M Qb).trans hq.symm)
  have hl := ResidualCurve.finrank_add_two_le_two_mul_genusFF_add_card_fibres A Γ
    (GammaZeroReductionDegree.translation_mem M) (jbar Γ kA) rfl 1728 hc
  simp only [map_ofNat, hres, hpoles] at hl
  have hgen : genusFF Qb E ≤ genusFF kA Fb := by omega
  apply le_antisymm (GammaZeroReductionDegree.genusFF_residue_le A M p hpM)
  rw [← FieldFiberTransport.genus_eq hE]
  exact hgen

theorem reductionInputs (p : ℕ) [Fact p.Prime] [CharP kA p]
    (hp : 5 ≤ p) (hpM : ¬ p ∣ M) (h4M : 4 ∣ M) :
    ReductionInputsQExpModL A Γ := by
  apply reductionInputsQExpModL_of_finrank_le_of_genusFF_eq Γ
    (GammaZeroReductionDegree.translation_mem M) A
  · intro x y hx hy
    have hx' : x = jbar Γ kA := Subtype.ext hx
    have hy' : y = jF Γ := Subtype.ext hy
    subst x
    subst y
    obtain ⟨hchar, hres, -⟩ := GammaZeroReductionDegree.degree_eq Qb A M p hpM
    exact (hchar.trans hres.symm).le
  · exact genusFF_eq A M p hp hpM h4M

end ModularCurve.GammaZeroGoodReduction
