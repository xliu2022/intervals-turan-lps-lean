/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
-/
module
public import IntervalsTuran.OriginalProof.Section2.NativeHurwitz
public import IntervalsTuran.OriginalProof.Section2.NativeFiberDegree
public import IntervalsTuran.OriginalProof.Section2.QExpansionJSeparating

/-! # The three-fibre lower genus bound in arbitrary characteristic

The actual native Hurwitz inequality and the three genuine fibre-degree sums
give the lower bound for every separating parameter and two distinct finite
values. In particular it applies to the original residual modular j field.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.NativeThreeFiberGenusLower
open scoped IntermediateField
open NativeFiberDegree
variable {K F : Type*} [Field K] [Field F] [Algebra K F] [IsAlgClosed K]

theorem bound (x : F) (hx : Transcendental K x) (c : K) (hc : c ≠ 0)
    [FiniteDimensional K⟮x⟯ F] [Algebra.IsSeparable K⟮x⟯ F] :
    Module.finrank K⟮x⟯ F + 2 ≤ 2 * genusFF K F +
      Nat.card {P : Place K F // P.ord x < 0} +
      Nat.card {P : Place K F // 0 < P.ord x} +
      Nat.card {P : Place K F // 0 < P.ord (x - algebraMap K F c)} := by
  classical
  haveI : IsCurveOver K F := isCurveOver_of_perfectField_of_transcendental hx inferInstance
  have hx0 : x ≠ 0 := fun h => hx (h ▸ isAlgebraic_zero)
  have hxc : x - algebraMap K F c ≠ 0 := by
    intro h
    exact hx (sub_eq_zero.mp h ▸ isAlgebraic_algebraMap c)
  obtain ⟨Z₀, hZ₀⟩ := exists_finset_zeros (K := K) hx0
  obtain ⟨Zc, hZc⟩ := exists_finset_zeros (K := K) hxc
  obtain ⟨Pi, hPi⟩ := exists_finset_poles (K := K) hx0
  have hdisj : Disjoint Z₀ Zc := by
    rw [Finset.disjoint_left]
    intro P hP₀ hPc
    have h₀ : 0 < P.ord (x - algebraMap K F 0) := by
      simpa using (hZ₀ P).mp hP₀
    exact not_ord_sub_pos_of_ord_sub_pos P hc.symm h₀ ((hZc P).mp hPc)
  let a : Place K F → K := fun P => if P ∈ Z₀ then 0 else c
  have hmain := NativeHurwitz.sum_ord_sub_one_le x hx (Z₀ ∪ Zc) a (by
    intro P hP
    rcases Finset.mem_union.mp hP with h₀ | hc'
    · simpa only [a, if_pos h₀, map_zero, sub_zero] using (hZ₀ P).mp h₀
    · have h₀ : P ∉ Z₀ := fun h => Finset.disjoint_left.mp hdisj h hc'
      simpa only [a, if_neg h₀] using (hZc P).mp hc') Pi
      (fun P hP => (hPi P).mp hP)
  have hs₀ : ∑ P ∈ Z₀, P.ord x = (Module.finrank K⟮x⟯ F : ℤ) := by
    simpa using sum_ord_sub_algebraMap_eq_finrank hx 0 Z₀
      (fun P => by simpa using hZ₀ P)
  have hsc : ∑ P ∈ Zc, P.ord (x - algebraMap K F c) = (Module.finrank K⟮x⟯ F : ℤ) :=
    sum_ord_sub_algebraMap_eq_finrank hx c Zc hZc
  have hsi : ∑ P ∈ Pi, (-P.ord x) = (Module.finrank K⟮x⟯ F : ℤ) :=
    sum_neg_ord_eq_finrank hx Pi hPi
  have hsum : ∑ P ∈ Z₀ ∪ Zc, (P.ord (x - algebraMap K F (a P)) - 1) =
      2 * (Module.finrank K⟮x⟯ F : ℤ) - Z₀.card - Zc.card := by
    rw [Finset.sum_union hdisj]
    have h₀ : ∑ P ∈ Z₀, (P.ord (x - algebraMap K F (a P)) - 1) =
        (Module.finrank K⟮x⟯ F : ℤ) - Z₀.card := by
      calc _ = ∑ P ∈ Z₀, (P.ord x - 1) := Finset.sum_congr rfl fun P hP => by
              simp only [a, if_pos hP, map_zero, sub_zero]
        _ = _ := by rw [Finset.sum_sub_distrib, hs₀]; simp
    have hc' : ∑ P ∈ Zc, (P.ord (x - algebraMap K F (a P)) - 1) =
        (Module.finrank K⟮x⟯ F : ℤ) - Zc.card := by
      calc _ = ∑ P ∈ Zc, (P.ord (x - algebraMap K F c) - 1) :=
              Finset.sum_congr rfl fun P hP => by
                have hP₀ : P ∉ Z₀ := fun h => Finset.disjoint_left.mp hdisj h hP
                simp only [a, if_neg hP₀]
        _ = _ := by rw [Finset.sum_sub_distrib, hsc]; simp
    rw [h₀, hc']; ring
  have hsumInf : ∑ P ∈ Pi, (-P.ord x - 1) =
      (Module.finrank K⟮x⟯ F : ℤ) - Pi.card := by
    rw [Finset.sum_sub_distrib, hsi]; simp
  rw [hsum, hsumInf] at hmain
  rw [natCard_subtype_eq_card Pi _ hPi, natCard_subtype_eq_card Z₀ _ hZ₀,
    natCard_subtype_eq_card Zc _ hZc]
  omega

end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.NativeThreeFiberGenusLower

namespace ModularCurve.ResidualCurve
open IntervalsTuran.OriginalProof.Section2.AlgebraicCurve
open scoped MatrixGroups IntermediateField
variable {L : Type*} [Field L] [Algebra ℚ L] [IsAlgClosed L]
  (A : ValuationSubring L) (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]

theorem finrank_add_two_le_two_mul_genusFF_add_card_fibres
    (hT : ModularGroup.T ∈ Γ)
    (j : qExpFunctionFieldC (IsLocalRing.ResidueField A) Γ)
    (hj : (j : LaurentSeries (IsLocalRing.ResidueField A)) = jqModC (IsLocalRing.ResidueField A))
    (c : IsLocalRing.ResidueField A) (hc : c ≠ 0) :
    Module.finrank (IsLocalRing.ResidueField A)⟮j⟯
        (qExpFunctionFieldC (IsLocalRing.ResidueField A) Γ) + 2 ≤
      2 * genusFF (IsLocalRing.ResidueField A)
        (qExpFunctionFieldC (IsLocalRing.ResidueField A) Γ) +
      Nat.card {P : Place (IsLocalRing.ResidueField A)
        (qExpFunctionFieldC (IsLocalRing.ResidueField A) Γ) // P.ord j < 0} +
      Nat.card {P : Place (IsLocalRing.ResidueField A)
        (qExpFunctionFieldC (IsLocalRing.ResidueField A) Γ) // 0 < P.ord j} +
      Nat.card {P : Place (IsLocalRing.ResidueField A)
        (qExpFunctionFieldC (IsLocalRing.ResidueField A) Γ) //
          0 < P.ord (j - algebraMap _ _ c)} := by
  letI : IsAlgClosed (IsLocalRing.ResidueField A) := ValuationSubring.isAlgClosed_residueField A
  obtain ⟨hfin, hsep⟩ := finiteDimensional_and_isSeparable_j A Γ hT j hj
  haveI := hfin
  haveI := hsep
  have heq : j = QExpansionCuspPlace.jElement (IsLocalRing.ResidueField A) Γ := Subtype.ext hj
  have htr : Transcendental (IsLocalRing.ResidueField A) j := by
    rw [heq]
    exact QExpansionCuspPlace.transcendental_jElement _ Γ
  exact NativeThreeFiberGenusLower.bound j htr c hc

end ModularCurve.ResidualCurve
