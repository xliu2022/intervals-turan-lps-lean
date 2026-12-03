/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
Source: TianyiPeng/fermats-last-theorem at
9e5f05a13048588eeef806e16f4cb2161801bc8a,
S_ModularCurve_two_mul_genusFF_add_card_fibres_le_finrank_add_two_of_gamma1_le.
-/
module
public import IntervalsTuran.OriginalProof.Section2.AlgebraicallyClosedNativeRiemannRoch
public import IntervalsTuran.OriginalProof.Section2.NativeFiberDegree
public import IntervalsTuran.OriginalProof.Section2.PerfectDerivativeOrders
public import IntervalsTuran.OriginalProof.Section2.QExpansionOrdinaryJFibersAlgebraic
public import IntervalsTuran.OriginalProof.Section2.QExpansionJFinite

/-! # The native three-fibre genus bound for the original modular field

For a characteristic-zero function field unramified away from j=0,1728,infinity,
the divisor of the actual differential dj is supported on these three fibres.
Its proven native canonical degree and the actual fibre degree give the genus
bound. The original ΓH field supplies the order bound by its analytic dictionary.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve
open KaehlerDifferential NativeFiberDegree
open scoped IntermediateField
namespace NativeThreeFiberGenus

theorem sum_eq_sum_of_vanish {ι : Type*} [DecidableEq ι] (f : ι → ℤ) (S U : Finset ι)
    (hS : ∀ P, P ∉ S → f P = 0) (hU : ∀ P, P ∉ U → f P = 0) :
    ∑ P ∈ S, f P = ∑ P ∈ U, f P := by
  have h1 : ∑ P ∈ S, f P = ∑ P ∈ S ∪ U, f P :=
    Finset.sum_subset Finset.subset_union_left fun P _ hPS => hS P hPS
  have h2 : ∑ P ∈ U, f P = ∑ P ∈ S ∪ U, f P :=
    Finset.sum_subset Finset.subset_union_right fun P _ hPU => hU P hPU
  rw [h1, h2]

variable {K F : Type*} [Field K] [Field F] [Algebra K F] [IsAlgClosed K] [CharZero K]

theorem bound (y : F) (hytr : Transcendental K y)
    [FiniteDimensional K⟮y⟯ F]
    (hord : ∀ c : K, c ≠ 0 → c ≠ 1728 → ∀ v : Place K F,
      v.ord (y - algebraMap K F c) ≤ 1) :
    2 * genusFF K F + Nat.card {P : Place K F // P.ord y < 0} +
        Nat.card {P : Place K F // 0 < P.ord y} +
        Nat.card {P : Place K F // 0 < P.ord (y - 1728)} ≤
      Module.finrank K⟮y⟯ F + 2 := by
  classical
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  haveI : Algebra.IsSeparable K⟮y⟯ F := Algebra.IsAlgebraic.isSeparable_of_perfectField
  haveI : IsCurveOver K F := isCurveOver_of_perfectField_of_transcendental hytr inferInstance
  haveI : HasCanonicalDivisor (K := K) (F := F) := PerfectDifferentialSupport.hasCanonicalDivisor hytr
  haveI : ∀ P : Place K F, P.DCoordGenerates := PerfectLocalDifferentials.dCoordGenerates hytr
  have hω : D K F y ≠ 0 := by
    rw [← TranscendentalKaehler.basis_apply hytr]
    exact (TranscendentalKaehler.basis hytr).ne_zero ()
  let S : Finset (Place K F) := (canonicalDivisorOf hω).support
  have hS0 : ∀ P, P ∉ S → P.ordDifferential (D K F y) = 0 := by
    intro P hP
    simpa only [canonicalDivisorOf_apply] using (Finsupp.notMem_support_iff.mp hP)
  have hSsum : ∑ P ∈ S, P.ordDifferential (D K F y) = 2 * (genusFF K F : ℤ) - 2 := by
    have hdeg := (native_degree_and_riemannRoch_of_isAlgClosed ⟨y, hytr, inferInstance⟩).1 hω
    rw [← hdeg, degree_eq_sum_support']
    exact Finset.sum_congr rfl fun P _ => (canonicalDivisorOf_apply hω P).symm
  have hy0 : (y : F) ≠ 0 := fun h => hytr (h ▸ isAlgebraic_zero)
  have h1728F : (1728 : F) = algebraMap K F 1728 := (map_ofNat _ 1728).symm
  have hy1728 : y - algebraMap K F 1728 ≠ 0 := by
    intro h
    apply hytr
    rw [sub_eq_zero] at h
    rw [h]; exact isAlgebraic_algebraMap _
  obtain ⟨Z₀, hZ₀⟩ := exists_finset_zeros (K := K) hy0
  obtain ⟨Z₁, hZ₁⟩ := exists_finset_zeros (K := K) hy1728
  obtain ⟨Pinf, hPinf⟩ := exists_finset_poles (K := K) hy0

  have hsum₀ : ∑ v ∈ Z₀, v.ord y = (Module.finrank K⟮y⟯ F : ℤ) := by
    have h := sum_ord_sub_algebraMap_eq_finrank (K := K) hytr 0 Z₀
      (fun v => by rw [map_zero, sub_zero]; exact hZ₀ v)
    simpa using h
  have hsum₁ : ∑ v ∈ Z₁, v.ord (y - algebraMap K F 1728) = (Module.finrank K⟮y⟯ F : ℤ) :=
    sum_ord_sub_algebraMap_eq_finrank (K := K) hytr 1728 Z₁ hZ₁
  have hsuminf : ∑ v ∈ Pinf, (-v.ord y) = (Module.finrank K⟮y⟯ F : ℤ) :=
    sum_neg_ord_eq_finrank (K := K) hytr Pinf hPinf

  set f : Place K F → ℤ := fun v => v.ordDifferential (KaehlerDifferential.D K F y) with hf
  have hD1728 : KaehlerDifferential.D K F (y - algebraMap K F 1728) =
      KaehlerDifferential.D K F y := by
    rw [map_sub, Derivation.map_algebraMap, sub_zero]
  have hf_pole : ∀ v ∈ Pinf, f v = v.ord y - 1 := fun v hv => by
    have h : v.ord y ≠ 0 := by have := (hPinf v).mp hv; omega
    exact PerfectDerivativeOrders.ordDifferential_D_eq_sub_one_of_ord_ne_zero hytr v h
  have hf_zero : ∀ v ∈ Z₀, f v = v.ord y - 1 := fun v hv => by
    have h : v.ord y ≠ 0 := by have := (hZ₀ v).mp hv; omega
    exact PerfectDerivativeOrders.ordDifferential_D_eq_sub_one_of_ord_ne_zero hytr v h
  have hf_one : ∀ v ∈ Z₁, f v = v.ord (y - algebraMap K F 1728) - 1 := fun v hv => by
    have h : v.ord (y - algebraMap K F 1728) ≠ 0 := by have := (hZ₁ v).mp hv; omega
    change v.ordDifferential (KaehlerDifferential.D K F y) = _
    rw [← hD1728]
    exact PerfectDerivativeOrders.ordDifferential_D_eq_sub_one_of_ord_ne_zero hytr v h

  set U : Finset (Place K F) := Z₀ ∪ Z₁ ∪ Pinf with hU
  have hf_off : ∀ v, v ∉ U → f v = 0 := by
    intro v hv
    have hv₀ : v ∉ Z₀ := fun h => hv (by rw [hU]; exact Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have hv₁ : v ∉ Z₁ := fun h => hv (by rw [hU]; exact Finset.mem_union_left _ (Finset.mem_union_right _ h))
    have hvinf : v ∉ Pinf := fun h => hv (by rw [hU]; exact Finset.mem_union_right _ h)
    have hreg : 0 ≤ v.ord y := by
      by_contra h; exact hvinf ((hPinf v).mpr (not_le.mp h))
    obtain ⟨c, hc⟩ := exists_ord_sub_algebraMap_pos (K := K) v hytr hreg
    have hc₀ : c ≠ 0 := by
      rintro rfl
      rw [map_zero, sub_zero] at hc
      exact hv₀ ((hZ₀ v).mpr hc)
    have hc₁ : c ≠ 1728 := by
      rintro rfl
      exact hv₁ ((hZ₁ v).mpr hc)
    have hle := hord c hc₀ hc₁ v
    have heq : v.ord (y - algebraMap K F c) = 1 := le_antisymm hle hc
    have hDc : KaehlerDifferential.D K F (y - algebraMap K F c) =
        KaehlerDifferential.D K F y := by
      rw [map_sub, Derivation.map_algebraMap, sub_zero]
    change v.ordDifferential (KaehlerDifferential.D K F y) = 0
    rw [← hDc, PerfectDerivativeOrders.ordDifferential_D_eq_sub_one_of_ord_ne_zero hytr v (by rw [heq]; exact one_ne_zero), heq]
    ring

  have hUsum : ∑ v ∈ U, f v = 2 * (genusFF K F : ℤ) - 2 := by
    rw [← hSsum]
    exact (sum_eq_sum_of_vanish f S U hS0 hf_off).symm

  have h1728ne : (1728 : K) ≠ 0 := by norm_num
  have hd01 : Disjoint Z₀ Z₁ := by
    rw [Finset.disjoint_left]
    intro v hv₀ hv₁
    have h₀ : 0 < v.ord (y - algebraMap K F 0) := by rw [map_zero, sub_zero]; exact (hZ₀ v).mp hv₀
    exact not_ord_sub_pos_of_ord_sub_pos v h1728ne.symm h₀ ((hZ₁ v).mp hv₁)
  have hd0inf : Disjoint Z₀ Pinf := by
    rw [Finset.disjoint_left]
    intro v hv₀ hvinf
    have := (hZ₀ v).mp hv₀; have := (hPinf v).mp hvinf; omega
  have hd1inf : Disjoint Z₁ Pinf := by
    rw [Finset.disjoint_left]
    intro v hv₁ hvinf
    have h := ord_nonneg_of_ord_sub_algebraMap_pos v (1728 : K) ((hZ₁ v).mp hv₁)
    have := (hPinf v).mp hvinf; omega
  have hd01inf : Disjoint (Z₀ ∪ Z₁) Pinf := Finset.disjoint_union_left.mpr ⟨hd0inf, hd1inf⟩
  have hsplit : ∑ v ∈ U, f v = ∑ v ∈ Z₀, f v + ∑ v ∈ Z₁, f v + ∑ v ∈ Pinf, f v := by
    rw [hU, Finset.sum_union hd01inf, Finset.sum_union hd01]

  have hs₀ : ∑ v ∈ Z₀, f v = (Module.finrank K⟮y⟯ F : ℤ) - Z₀.card := by
    rw [Finset.sum_congr rfl hf_zero, Finset.sum_sub_distrib, hsum₀]
    simp
  have hs₁ : ∑ v ∈ Z₁, f v = (Module.finrank K⟮y⟯ F : ℤ) - Z₁.card := by
    rw [Finset.sum_congr rfl hf_one, Finset.sum_sub_distrib, hsum₁]
    simp
  have hsinf : ∑ v ∈ Pinf, f v = -(Module.finrank K⟮y⟯ F : ℤ) - Pinf.card := by
    rw [Finset.sum_congr rfl hf_pole, Finset.sum_sub_distrib, ← hsuminf, Finset.sum_neg_distrib]
    simp

  have hc₀ : Nat.card {P : Place K F // 0 < P.ord y} = Z₀.card :=
    natCard_subtype_eq_card Z₀ _ hZ₀
  have hc₁ : Nat.card {P : Place K F // 0 < P.ord (y - 1728)} = Z₁.card := by
    rw [h1728F]; exact natCard_subtype_eq_card Z₁ _ hZ₁
  have hcinf : Nat.card {P : Place K F // P.ord y < 0} = Pinf.card :=
    natCard_subtype_eq_card Pinf _ hPinf
  rw [hc₀, hc₁, hcinf]
  have key : 2 * (genusFF K F : ℤ) - 2 =
      (Module.finrank K⟮y⟯ F : ℤ) - Z₀.card - Z₁.card - Pinf.card := by
    rw [← hUsum, hsplit, hs₀, hs₁, hsinf]; ring
  omega

end NativeThreeFiberGenus
end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve

open IntervalsTuran.OriginalProof.Section2
open IntervalsTuran.OriginalProof.Section2.AlgebraicCurve
open scoped IntermediateField
namespace ModularCurve

local instance nativeGenus_originalAlgebra (M : ℕ) (H : Subgroup (ZMod M)ˣ) :
    Algebra (AlgebraicClosure ℚ) (xHFunctionFieldBar M H) :=
  (xHFunctionFieldBar M H).toSubalgebra.algebra

theorem two_mul_genusFF_add_card_fibres_le_finrank_add_two_gammaH
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (y : xHFunctionFieldBar M H)
    (hy : (y : LaurentSeries (AlgebraicClosure ℚ)) = jqModC (AlgebraicClosure ℚ)) :
    2 * genusFF (AlgebraicClosure ℚ) (xHFunctionFieldBar M H) +
        Nat.card {P : Place (AlgebraicClosure ℚ) (xHFunctionFieldBar M H) // P.ord y < 0} +
        Nat.card {P : Place (AlgebraicClosure ℚ) (xHFunctionFieldBar M H) // 0 < P.ord y} +
        Nat.card {P : Place (AlgebraicClosure ℚ) (xHFunctionFieldBar M H) // 0 < P.ord (y - 1728)} ≤
      Module.finrank (AlgebraicClosure ℚ)⟮y⟯ (xHFunctionFieldBar M H) + 2 := by
  haveI : (CohCarrier.GammaH M H).FiniteIndex :=
    Subgroup.finiteIndex_of_le (Gamma1_le_GammaH M H)
  obtain ⟨hytr, hfin⟩ :=
    transcendental_and_finiteDimensional_adjoin_laurentBaseChange_qExpFunctionFieldC_of_coe_eq_jqModC
      (AlgebraicClosure ℚ) (CohCarrier.GammaH M H) (translation_mem_GammaH M H) y hy
  haveI : FiniteDimensional (AlgebraicClosure ℚ)⟮y⟯ (xHFunctionFieldBar M H) := hfin
  exact NativeThreeFiberGenus.bound y hytr
    (fun c hc₀ hc₁₇₂₈ P => ord_sub_algebraMap_le_one_xHFunctionFieldBar M H y hy c hc₀ hc₁₇₂₈ P)

end ModularCurve
