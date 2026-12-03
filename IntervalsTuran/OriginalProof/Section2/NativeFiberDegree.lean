/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
Source: TianyiPeng/fermats-last-theorem at
9e5f05a13048588eeef806e16f4cb2161801bc8a,
S_ModularCurve_two_mul_genusFF_add_card_fibres_le_finrank_add_two_of_gamma1_le.
-/
module
public import IntervalsTuran.OriginalProof.Section2.SeparablePoleBasis
public import IntervalsTuran.OriginalProof.Section2.PlaceOrderBasics

/-! # Degrees of the actual finite fibres of a separating rational parameter -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.NativeFiberDegree
open scoped IntermediateField
variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem degree_eq_sum_support (D : Divisor K F) :
    D.degree = ∑ v ∈ D.support, D v * (v.deg : ℤ) := by
  simp [Divisor.degree, Finsupp.sum]

theorem degree_poleDivisor_eq_finrank_adjoin_of_isAlgClosed_of_transcendental
    (x : F) (hx : Transcendental K x)
    [FiniteDimensional K⟮x⟯ F] [Algebra.IsSeparable K⟮x⟯ F]
    (D : Divisor K F) (hD : ∀ P, D P = max 0 (-P.ord x)) :
    D.degree = (Module.finrank K⟮x⟯ F : ℤ) := by
  classical
  have hEq : D = SeparablePoleBasis.poleDivisor x hx := by
    ext P
    rw [hD P, SeparablePoleBasis.poleDivisor_apply]
    split_ifs with hP
    · rw [SeparablePoleBasis.ord_parameter_of_mem_inftyFiber x hx P hP,
        neg_neg, max_eq_right (Nat.cast_nonneg _)]
    · have hn : 0 ≤ P.ord x := le_of_not_gt
        (fun hn => hP ((SeparablePoleBasis.ord_parameter_neg_iff_mem_inftyFiber x hx P).mp hn))
      rw [max_eq_left (by omega)]
  rw [hEq]
  exact SeparablePoleBasis.degree_poleDivisor x hx

theorem ord_sub_algebraMap_of_ord_neg (v : Place K F) {x : F} (c : K) (hx : v.ord x < 0) :
    v.ord (x - algebraMap K F c) = v.ord x := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have hc0 : algebraMap K F c ≠ 0 := (map_ne_zero _).mpr hc
  have hxc : x - algebraMap K F c ≠ 0 := by
    intro h
    have : v.ord x = 0 := by
      rw [sub_eq_zero.mp h]; exact v.ord_algebraMap c
    omega
  have h1 := v.min_ord_le_ord_add hx0 (neg_ne_zero.mpr hc0) (by rwa [← sub_eq_add_neg])
  rw [← sub_eq_add_neg, ← map_neg, v.ord_algebraMap] at h1
  have h2 := v.min_ord_le_ord_add hxc hc0 (by rw [sub_add_cancel]; exact hx0)
  rw [sub_add_cancel, v.ord_algebraMap] at h2
  omega

theorem ord_neg_of_ord_sub_algebraMap_neg (v : Place K F) {x : F} (c : K)
    (hx : v.ord (x - algebraMap K F c) < 0) : v.ord x < 0 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simpa using hx
  have hc0 : algebraMap K F c ≠ 0 := (map_ne_zero _).mpr hc
  have hxc : x - algebraMap K F c ≠ 0 := by rintro h; rw [h] at hx; simp at hx
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [zero_sub, ← map_neg, v.ord_algebraMap] at hx
    exact lt_irrefl _ hx
  have h2 := v.min_ord_le_ord_add hxc hc0 (by rw [sub_add_cancel]; exact hx0)
  rw [sub_add_cancel, v.ord_algebraMap] at h2
  by_contra h
  have h1 := v.min_ord_le_ord_add hx0 (neg_ne_zero.mpr hc0) (by rwa [← sub_eq_add_neg])
  rw [← sub_eq_add_neg, ← map_neg, v.ord_algebraMap] at h1
  omega

theorem ord_nonneg_of_ord_sub_algebraMap_pos (v : Place K F) {x : F} (c : K)
    (h : 0 < v.ord (x - algebraMap K F c)) : 0 ≤ v.ord x := by
  by_contra hneg
  have := ord_sub_algebraMap_of_ord_neg v c (not_le.mp hneg)
  omega

theorem not_ord_sub_pos_of_ord_sub_pos (v : Place K F) {x : F} {c c' : K} (hcc' : c ≠ c')
    (h : 0 < v.ord (x - algebraMap K F c)) : ¬ 0 < v.ord (x - algebraMap K F c') := by
  intro h'
  have hne : x - algebraMap K F c ≠ 0 := by rintro hh; rw [hh] at h; simp at h
  have hne' : x - algebraMap K F c' ≠ 0 := by rintro hh; rw [hh] at h'; simp at h'
  have hd : algebraMap K F (c' - c) ≠ 0 := (map_ne_zero _).mpr (sub_ne_zero.mpr hcc'.symm)
  have hsum : (x - algebraMap K F c) + -(x - algebraMap K F c') = algebraMap K F (c' - c) := by
    rw [map_sub]; ring
  have key := v.min_ord_le_ord_add hne (neg_ne_zero.mpr hne') (by rw [hsum]; exact hd)
  rw [hsum, v.ord_algebraMap] at key
  have : v.ord (-(x - algebraMap K F c')) = v.ord (x - algebraMap K F c') := by
    rw [show -(x - algebraMap K F c') = (x - algebraMap K F c') * (-1) by ring,
      v.ord_mul hne' (by norm_num), show (-1 : F) = algebraMap K F (-1) by simp,
      v.ord_algebraMap, add_zero]
  rw [this] at key
  have hmin : 0 < min (v.ord (x - algebraMap K F c)) (v.ord (x - algebraMap K F c')) := lt_min h h'
  omega

theorem exists_finset_zeros [HasPrincipalDivisors K F] {f : F} (hf : f ≠ 0) :
    ∃ T : Finset (Place K F), ∀ v, v ∈ T ↔ 0 < v.ord f := by
  classical
  obtain ⟨D, hD, -⟩ := HasPrincipalDivisors.exists_divisor (K := K) f hf
  refine ⟨D.support.filter fun v => 0 < D v, fun v => ?_⟩
  rw [Finset.mem_filter, Finsupp.mem_support_iff, hD v]
  exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩

theorem exists_finset_poles [HasPrincipalDivisors K F] {f : F} (hf : f ≠ 0) :
    ∃ T : Finset (Place K F), ∀ v, v ∈ T ↔ v.ord f < 0 := by
  classical
  obtain ⟨D, hD, -⟩ := HasPrincipalDivisors.exists_divisor (K := K) f hf
  refine ⟨D.support.filter fun v => D v < 0, fun v => ?_⟩
  rw [Finset.mem_filter, Finsupp.mem_support_iff, hD v]
  exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩

theorem natCard_subtype_eq_card {γ : Type*} (T : Finset γ) (p : γ → Prop)
    (hT : ∀ v, v ∈ T ↔ p v) : Nat.card {v // p v} = T.card := by
  classical
  have e : {v // p v} ≃ {v // v ∈ T} := Equiv.subtypeEquivRight fun v => (hT v).symm
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

theorem ord_pos_of_mem_maximalIdeal (v : Place K F) {f : F} (hf0 : f ≠ 0)
    (hf : f ∈ v.toValuationSubring)
    (hmax : (⟨f, hf⟩ : v.toValuationSubring) ∈ IsLocalRing.maximalIdeal v.toValuationSubring) :
    0 < v.ord f := by
  have hle : v.adicValuation f ≤ 1 := v.mem_iff_adicValuation_le_one.mp hf
  have hne : v.adicValuation f ≠ 1 := by
    intro h1
    have hu : IsUnit (⟨f, hf⟩ : v.toValuationSubring) := (v.adicValuation_coe_eq_one_iff ⟨f, hf⟩).mp h1
    exact (IsLocalRing.mem_maximalIdeal _).mp hmax hu
  have hlt : v.adicValuation f < 1 := lt_of_le_of_ne hle hne
  rw [v.adicValuation_eq_exp_neg_ord hf0, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hlt
  omega

theorem mem_of_ord_nonneg (v : Place K F) {f : F} (h : 0 ≤ v.ord f) : f ∈ v.toValuationSubring := by
  rcases eq_or_ne f 0 with rfl | hf0
  · exact v.toValuationSubring.zero_mem
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible v.toValuationSubring
  obtain ⟨u, hu⟩ := v.exists_unit_mul_zpow hf0 hπ
  rw [hu]
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h
  rw [hn, zpow_natCast]
  exact mul_mem (u : v.toValuationSubring).2 (pow_mem π.2 n)

variable [IsAlgClosed K] [IsCurveOver K F]

theorem exists_ord_sub_algebraMap_pos (v : Place K F) {x : F} (hx : Transcendental K x)
    (h : 0 ≤ v.ord x) : ∃ c : K, 0 < v.ord (x - algebraMap K F c) := by
  have hxmem : x ∈ v.toValuationSubring := mem_of_ord_nonneg v h
  haveI : Module.Finite K v.ResidueField := IsCurveOver.finiteResidue v
  haveI : Algebra.IsIntegral K v.ResidueField := Algebra.IsIntegral.of_finite K v.ResidueField
  have hbij : Function.Bijective (algebraMap K v.ResidueField) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  obtain ⟨c, hc⟩ := hbij.2 (IsLocalRing.residue v.toValuationSubring ⟨x, hxmem⟩)
  refine ⟨c, ?_⟩
  have hsub_mem : x - algebraMap K F c ∈ v.toValuationSubring :=
    v.toValuationSubring.sub_mem hxmem (v.algebraMap_mem' c)
  have hne : x - algebraMap K F c ≠ 0 := by
    intro h0
    apply hx
    rw [sub_eq_zero] at h0
    rw [h0]; exact isAlgebraic_algebraMap c
  refine ord_pos_of_mem_maximalIdeal v hne hsub_mem ?_
  rw [← IsLocalRing.residue_eq_zero_iff]
  have hres : IsLocalRing.residue v.toValuationSubring ⟨x - algebraMap K F c, hsub_mem⟩ =
      IsLocalRing.residue v.toValuationSubring ⟨x, hxmem⟩ -
        IsLocalRing.residue v.toValuationSubring (algebraMap K v.toValuationSubring c) := by
    rw [← map_sub]
    congr 1
  rw [hres, ← hc]
  change algebraMap K v.ResidueField c -
    (IsLocalRing.residue v.toValuationSubring) (algebraMap K v.toValuationSubring c) = 0
  rw [sub_eq_zero]
  rfl

theorem degree_eq_sum_support' (D : Divisor K F) :
    Divisor.degree D = ∑ v ∈ D.support, D v := by
  rw [degree_eq_sum_support]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [IsCurveOver.deg_eq_one_of_isAlgClosed v]; simp

theorem sum_ord_sub_algebraMap_eq_finrank {x : F} (hx : Transcendental K x)
    [FiniteDimensional K⟮x⟯ F] [Algebra.IsSeparable K⟮x⟯ F] (c : K)
    (T : Finset (Place K F)) (hT : ∀ v, v ∈ T ↔ 0 < v.ord (x - algebraMap K F c)) :
    ∑ v ∈ T, v.ord (x - algebraMap K F c) = (Module.finrank K⟮x⟯ F : ℤ) := by
  classical
  set f := x - algebraMap K F c with hf
  have hf0 : f ≠ 0 := by
    intro h
    apply hx
    rw [hf, sub_eq_zero] at h
    rw [h]; exact isAlgebraic_algebraMap c
  obtain ⟨D, hD, hdeg⟩ := HasPrincipalDivisors.exists_divisor (K := K) f hf0
  set Dinf : Divisor K F := -(D.filter fun v => D v < 0) with hDinf
  have hDinf_apply : ∀ v, Dinf v = max 0 (-v.ord x) := by
    intro v
    rw [hDinf, Finsupp.neg_apply, Finsupp.filter_apply]
    split_ifs with h
    · rw [hD v] at h
      have hx' := ord_neg_of_ord_sub_algebraMap_neg v c h
      rw [hD v, ord_sub_algebraMap_of_ord_neg v c hx', max_eq_right (by omega)]
    · rw [hD v] at h
      have : 0 ≤ v.ord x := by
        by_contra hneg
        exact h (by rw [ord_sub_algebraMap_of_ord_neg v c (by omega)]; omega)
      rw [neg_zero, max_eq_left (by omega)]
  have hdegInf := degree_poleDivisor_eq_finrank_adjoin_of_isAlgClosed_of_transcendental x hx Dinf
    hDinf_apply
  have hsplit : (D.filter fun v => 0 < D v) + (D.filter fun v => D v < 0) = D := by
    ext v
    rw [Finsupp.add_apply, Finsupp.filter_apply, Finsupp.filter_apply]
    split_ifs with h1 h2 <;> omega
  have hdegpos : Divisor.degree (D.filter fun v => 0 < D v) = (Module.finrank K⟮x⟯ F : ℤ) := by
    have h := congrArg Divisor.degree hsplit
    rw [map_add, hdeg] at h
    have h2 : Divisor.degree (D.filter fun v => D v < 0) = -Divisor.degree Dinf := by
      rw [hDinf, map_neg, neg_neg]
    rw [h2, hdegInf] at h
    linarith
  rw [degree_eq_sum_support', Finsupp.support_filter] at hdegpos
  have hTeq : T = D.support.filter fun v => 0 < D v := by
    ext v
    rw [hT, Finset.mem_filter, Finsupp.mem_support_iff, hD v]
    constructor
    · intro h; exact ⟨by omega, h⟩
    · intro h; exact h.2
  rw [hTeq, ← hdegpos]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [Finsupp.filter_apply, if_pos (Finset.mem_filter.mp hv).2, hD v]

theorem sum_neg_ord_eq_finrank {x : F} (hx : Transcendental K x)
    [FiniteDimensional K⟮x⟯ F] [Algebra.IsSeparable K⟮x⟯ F]
    (T : Finset (Place K F)) (hT : ∀ v, v ∈ T ↔ v.ord x < 0) :
    ∑ v ∈ T, (-v.ord x) = (Module.finrank K⟮x⟯ F : ℤ) := by
  classical
  have hx0 : x ≠ 0 := by
    rintro rfl; exact hx isAlgebraic_zero
  obtain ⟨D, hD, -⟩ := HasPrincipalDivisors.exists_divisor (K := K) x hx0
  set Dinf : Divisor K F := -(D.filter fun v => D v < 0) with hDinf
  have hDinf_apply : ∀ v, Dinf v = max 0 (-v.ord x) := by
    intro v
    rw [hDinf, Finsupp.neg_apply, Finsupp.filter_apply, hD v]
    split_ifs with h
    · rw [max_eq_right (by omega)]
    · rw [neg_zero, max_eq_left (by omega)]
  have hdegInf := degree_poleDivisor_eq_finrank_adjoin_of_isAlgClosed_of_transcendental x hx Dinf
    hDinf_apply
  rw [degree_eq_sum_support'] at hdegInf
  have hTeq : T = Dinf.support := by
    ext v
    rw [hT, Finsupp.mem_support_iff, hDinf_apply]
    constructor
    · intro h; exact (lt_max_of_lt_right (by omega)).ne'
    · intro h
      by_contra h'
      exact h (max_eq_left (by omega))
  rw [hTeq, ← hdegInf]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [hDinf_apply]
  rw [Finsupp.mem_support_iff, hDinf_apply] at hv
  rcases le_or_gt 0 (v.ord x) with h | h
  · exact absurd (max_eq_left (by omega : -v.ord x ≤ 0)) hv
  · rw [max_eq_right (by omega)]


end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.NativeFiberDegree
