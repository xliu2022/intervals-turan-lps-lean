/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in the file LICENSE.
Source: TianyiPeng/fermats-last-theorem,
9e5f05a13048588eeef806e16f4cb2161801bc8a.
Exact source retained under verification/torsion-work/root/upstream/.
-/
module

public import IntervalsTuran.OriginalProof.Section2.TorsionDescentReduction
public import IntervalsTuran.OriginalProof.Section2.TorsionDescentPlaces
public import IntervalsTuran.OriginalProof.Section2.ConstantFieldDerivations
public import IntervalsTuran.OriginalProof.Section2.ConstantFieldPrincipalDescent

/-! # Genuine torsion descent through extension of algebraically closed constants

Every divisor whose nonzero integer multiple is principal becomes, modulo an
actual principal divisor, the extension of an original torsion divisor. The
proof uses the proved reduced divisor space, a derivation of the new constants,
its regular extension, local order bounds and the proved principal descent.
No torsion descent, genus bound or valuation-preserving derivation is assumed.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve
namespace TorsionDescentDeriv

section Main

variable {K F K' F' : Type*} [Field K] [Field F] [Field K'] [Field F'] [Algebra K F] [Algebra K' F']
  [Algebra K K'] [Algebra F F'] [Algebra K F'] [IsScalarTower K K' F'] [IsScalarTower K F F']

theorem main [IsAlgClosed K] [CharZero K] [IsAlgClosed K']
    (hfg : ∃ x : F, Transcendental K x ∧ FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F)
    (hfg' : ∃ x : F', Transcendental K' x ∧
      FiniteDimensional (IntermediateField.adjoin K' ({x} : Set F')) F')
    [IsCurveOver K F] [IsCurveOver K' F']
    (hgen : IntermediateField.adjoin K' (Set.range (algebraMap F F')) = ⊤)
    (n : ℕ) (hn : n ≠ 0) (D' : Divisor K' F')
    (hD' : ∃ g' : F', g' ≠ 0 ∧ ∀ v' : Place K' F', (n : ℤ) * D' v' = v'.ord g') :
    ∃ (D : Divisor K F) (h' : F'), h' ≠ 0 ∧
      (∃ g : F, g ≠ 0 ∧ ∀ v : Place K F, (n : ℤ) * D v = v.ord g) ∧
      (∀ (v : Place K F) (v' : Place K' F'),
        v'.toValuationSubring.comap (algebraMap F F') = v.toValuationSubring →
          D' v' = D v + v'.ord h') ∧
      (∀ v' : Place K' F',
        (∀ v : Place K F, v'.toValuationSubring.comap (algebraMap F F') ≠ v.toValuationSubring) →
          D' v' = v'.ord h') := by
  classical
  obtain ⟨x, hx, hxfd⟩ := id hfg
  obtain ⟨x', hx', hxfd'⟩ := id hfg'
  have := hxfd
  have := hxfd'
  have : CharZero K' := charZero_of_injective_algebraMap (algebraMap K K').injective
  have : CharZero F' := charZero_of_injective_algebraMap (algebraMap K' F').injective
  obtain ⟨g', hg'0, hg'⟩ := hD'
  have hnD' : (n : ℤ) • D' = divOf g' := by
    ext w
    rw [Finsupp.smul_apply, smul_eq_mul, hg' w, divOf_apply hg'0]

  have hlift := Place.exists_comap_algebraMap_eq_of_constantFieldExtension K F K' F' hfg hfg' hgen
  choose lift hliftOver hliftOrd hliftUniq using hlift
  have hU : ∀ (v : Place K F) (w₁ w₂ : Place K' F'), LiesOver w₁ v → LiesOver w₂ v → w₁ = w₂ :=
    fun v w₁ w₂ h₁ h₂ => (hliftUniq v w₁ h₁).trans (hliftUniq v w₂ h₂).symm
  have hV : ∀ (w' : Place K' F') (v₁ v₂ : Place K F), LiesOver w' v₁ → LiesOver w' v₂ → v₁ = v₂ :=
    fun w' v₁ v₂ h₁ h₂ => Place.ext (h₁.symm.trans h₂)

  let P : Place K F := Classical.choice (exists_place_of_finite_transcendental x hx)
  set P₀ : Place K' F' := lift P with hP₀
  have hP₀ : LiesOver P₀ P := hliftOver P
  have hdegP₀ : P₀.deg = 1 := IsCurveOver.deg_eq_one_of_isAlgClosed P₀

  set d : ℤ := Divisor.degree D' with hd
  set c₀ : Divisor K' F' := D' - d • Finsupp.single P₀ 1 with hc₀
  have hc₀deg : Divisor.degree c₀ = 0 := by
    simp only [hc₀, map_sub, map_zsmul, Divisor.degree_single, hdegP₀, Nat.cast_one, mul_one,
      smul_eq_mul, hd]
    ring
  obtain ⟨r, fr, hfr0, hfrmem, hfruniq⟩ := exists_reduced (K := K') (F := F') x' hx' c₀ hc₀deg P₀
  set A : Divisor K' F' := c₀ + (r : ℤ) • Finsupp.single P₀ 1 + divOf fr with hA
  have hA0 : 0 ≤ A := divOf_add_mem_lSpace hfr0 hfrmem
  have hA0w : ∀ w : Place K' F', 0 ≤ A w := fun w => by simpa using hA0 w

  set φ : F' := g' * fr ^ n with hφ
  have hφ0 : φ ≠ 0 := mul_ne_zero hg'0 (pow_ne_zero _ hfr0)
  have hφdiv : divOf φ = (n : ℤ) • A - ((n : ℤ) * ((r : ℤ) - d)) • Finsupp.single P₀ 1 := by
    rw [hφ, divOf_mul hg'0 (pow_ne_zero _ hfr0), divOf_pow, ← hnD']
    simp only [hA, hc₀]
    module
  have hordφ : ∀ w : Place K' F',
      w.ord φ = (n : ℤ) * A w - (n : ℤ) * ((r : ℤ) - d) * Finsupp.single P₀ (1 : ℤ) w := by
    intro w
    have := congrArg (fun E : Divisor K' F' => E w) hφdiv
    simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, divOf_apply hφ0] at this
    rw [this, mul_assoc]
  have hordφ_gen : ∀ w : Place K' F', IsGeneric K F w → w.ord φ = (n : ℤ) * A w := by
    intro w hw
    have hsP₀ : Finsupp.single P₀ (1 : ℤ) w = 0 := by
      rw [Finsupp.single_apply, ite_eq_right]
      rintro rfl
      exact hw P hP₀
    rw [hordφ, hsP₀, mul_zero, sub_zero]

  have hAsupp : ∀ w' ∈ A.support, ¬ IsGeneric K F w' := by
    intro w' hw' hgw

    obtain ⟨t, ht⟩ := hgw.exists_inMax_sub x
    have htK : t ∉ Set.range (algebraMap K K') := hgw.not_mem_range x hx ht
    have httr : Transcendental K t := transcendental_of_not_mem_range htK
    obtain ⟨δ, hδt⟩ := exists_derivation_apply_eq_one K K' t httr

    obtain ⟨Dd, hDF, hDE, hDreg⟩ :=
      AlgebraicCurve.exists_derivation_constantFieldExtension_map_mem K F K' F' hfg hfg' hgen δ

    set y : F' := Dd φ * φ⁻¹ with hy
    have hymem : y ∈ LSpace A := by
      rw [mem_lSpace_iff_ord]
      rcases eq_or_ne y 0 with hy0 | hy0
      · exact Or.inl hy0
      right
      intro w
      have hDφ0 : Dd φ ≠ 0 := by
        intro h; apply hy0; rw [hy, h, zero_mul]
      have hordy : w.ord y = w.ord (Dd φ) - w.ord φ := by
        rw [hy, Place.ord_mul _ hDφ0 (inv_ne_zero hφ0), Place.ord_inv]; ring
      by_cases hgen_w : IsGeneric K F w
      ·
        obtain ⟨π, hπ⟩ := exists_ord_eq_one w
        have hπ0 : π ≠ 0 := ne_zero_of_ord_ne_zero w (by rw [hπ]; exact one_ne_zero)
        have hπmem : π ∈ w.toValuationSubring :=
          (Place.mem_iff_ord_nonneg w hπ0).mpr (by rw [hπ]; exact zero_le_one)
        have hDπ : Dd π = 0 ∨ 1 - 1 ≤ w.ord (Dd π) := by
          by_cases h : Dd π = 0
          · exact Or.inl h
          · right
            rw [sub_self]
            exact ord_nonneg_of_mem w (hDreg w π hπmem)
        have h1 : w.ord φ - 1 ≤ w.ord (Dd φ) :=
          ord_sub_le_ord_apply w Dd (fun z hz => hDreg w z hz) hπ zero_le_one hDπ hφ0 hDφ0
        have hordφw : w.ord φ = (n : ℤ) * A w := hordφ_gen w hgen_w
        by_cases hAw : A w = 0
        · have hφmem : φ ∈ w.toValuationSubring :=
            (Place.mem_iff_ord_nonneg w hφ0).mpr (by rw [hordφw, hAw, mul_zero])
          have h2 := ord_nonneg_of_mem w (hDreg w φ hφmem)
          rw [hordy, hordφw, hAw]
          linarith
        · have hAw1 : 1 ≤ A w := by
            have := hA0w w
            omega
          rw [hordy]
          linarith
      ·
        simp only [IsGeneric, not_forall, not_not] at hgen_w
        obtain ⟨v, hv⟩ := hgen_w
        have hw : w = lift v := hU v w (lift v) hv (hliftOver v)
        obtain ⟨π₀, hπ₀⟩ := exists_ord_eq_one v
        have hπ : w.ord (algebraMap F F' π₀) = 1 := by rw [hw, hliftOrd, hπ₀]
        have hDπ : Dd (algebraMap F F' π₀) = 0 ∨ 1 - 0 ≤ w.ord (Dd (algebraMap F F' π₀)) :=
          Or.inl (hDF π₀)
        have h1 : w.ord φ - 0 ≤ w.ord (Dd φ) :=
          ord_sub_le_ord_apply w Dd (fun z hz => hDreg w z hz) hπ le_rfl hDπ hφ0 hDφ0
        have h2 := hA0w w
        rw [hordy]
        linarith

    have hyfr : y * fr ∈ LSpace (c₀ + (r : ℤ) • Finsupp.single P₀ 1) := by
      rw [hA] at hymem
      exact (mem_lSpace_add_divOf_iff hfr0).mp hymem
    obtain ⟨a, ha⟩ := hfruniq _ hyfr
    have hya : y = algebraMap K' F' a := by
      rw [Algebra.smul_def] at ha
      exact (mul_left_injective₀ hfr0 ha).symm
    have hDφ : Dd φ = algebraMap K' F' a * φ := by
      rw [← hya, hy, inv_mul_cancel_right₀ hφ0]

    have hAw' : 1 ≤ A w' := by
      have h1 := hA0w w'
      have h2 : A w' ≠ 0 := Finsupp.mem_support_iff.mp hw'
      omega
    have hn1 : (1 : ℤ) ≤ n := by
      have : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      exact_mod_cast this
    have hφpos : 0 < w'.ord φ := by
      rw [hordφ_gen w' hgw]
      nlinarith

    have hDy₀ : Dd (algebraMap F F' x - algebraMap K' F' t) = -1 := by
      rw [map_sub, hDF, hDE, hδt, map_one, zero_sub]
    rcases ht with hy00 | hy0pos
    · rw [hy00, map_zero] at hDy₀
      norm_num at hDy₀
    · have hy0ne : algebraMap F F' x - algebraMap K' F' t ≠ 0 := by
        intro h
        rw [h, Place.ord_zero] at hy0pos
        exact lt_irrefl _ hy0pos
      have hDy₀ne : Dd (algebraMap F F' x - algebraMap K' F' t) ≠ 0 := by
        rw [hDy₀]; norm_num
      have key := ord_le_ord_apply_of_eigen w' Dd (fun z hz => hDreg w' z hz) hφ0 hφpos
        (w'.algebraMap_mem' a) hDφ hy0ne hy0pos hDy₀ne
      rw [hDy₀, show (-1 : F') = algebraMap K' F' (-1) by simp, Place.ord_algebraMap] at key
      exact absurd key (not_le.mpr hy0pos)

  set B : Divisor K' F' := A + (d - r) • Finsupp.single P₀ 1 with hB
  have hBsupp : ∀ w' ∈ B.support, ∃ v : Place K F, LiesOver w' v := by
    intro w' hw'
    rcases Finset.mem_union.mp (Finsupp.support_add hw') with h | h
    · have := hAsupp w' h
      simp only [IsGeneric, not_forall, not_not] at this
      exact this
    · have h2 := Finsupp.support_smul h
      rw [Finsupp.mem_support_single] at h2
      exact ⟨P, h2.1 ▸ hP₀⟩
  have hD'B : D' = B + divOf fr⁻¹ := by
    rw [divOf_inv]
    simp only [hB, hA, hc₀, sub_smul]
    abel
  let π : Place K' F' → Place K F := fun w' =>
    if h : ∃ v : Place K F, LiesOver w' v then h.choose else P
  have hπ : ∀ (w' : Place K' F') (v : Place K F), LiesOver w' v → π w' = v := by
    intro w' v h
    have hex : ∃ v : Place K F, LiesOver w' v := ⟨v, h⟩
    simp only [π, dite_eq_left hex]
    exact hV w' _ _ hex.choose_spec h
  set R₀ : Divisor K F := Finsupp.mapDomain π B with hR₀
  have hR₀v : ∀ v : Place K F, R₀ v = B (lift v) := by
    intro v
    have hS : ((B.support : Finset (Place K' F')) : Set (Place K' F')) ⊆
        {w' : Place K' F' | ∃ v : Place K F, LiesOver w' v} := fun w' hw' => hBsupp w' hw'
    have hinjOn : Set.InjOn π {w' : Place K' F' | ∃ v : Place K F, LiesOver w' v} := by
      rintro w₁ ⟨v₁, h₁⟩ w₂ ⟨v₂, h₂⟩ heq
      rw [hπ w₁ v₁ h₁, hπ w₂ v₂ h₂] at heq
      subst heq
      exact hU v₁ w₁ w₂ h₁ h₂
    have := Finsupp.mapDomain_apply' _ B hS hinjOn (a := lift v) ⟨v, hliftOver v⟩
    rwa [hπ (lift v) v (hliftOver v)] at this
  have hB0 : ∀ w' : Place K' F', (∀ v : Place K F, ¬ LiesOver w' v) → B w' = 0 := by
    intro w' hw'
    by_contra hne
    obtain ⟨v, hv⟩ := hBsupp w' (Finsupp.mem_support_iff.mpr hne)
    exact hw' v hv

  have hprin : ((n : ℤ) • R₀).IsPrincipal := by
    apply Divisor.isPrincipal_of_constantFieldExtension K F K' F' hfg hfg' hgen
      ((n : ℤ) • R₀) ((n : ℤ) • B)
    · intro w' v hw'v
      have hw : w' = lift v := hU v w' (lift v) hw'v (hliftOver v)
      simp only [Finsupp.smul_apply, smul_eq_mul]
      rw [hR₀v v, hw]
    · intro w' hw'
      simp only [Finsupp.smul_apply, smul_eq_mul, hB0 w' hw', mul_zero]
    · refine isPrincipal_iff_eq_divOf.mpr ⟨g' * fr ^ n, mul_ne_zero hg'0 (pow_ne_zero _ hfr0), ?_⟩
      rw [divOf_mul hg'0 (pow_ne_zero _ hfr0), divOf_pow, ← hnD']
      have : B = D' + divOf fr := by
        rw [hD'B, divOf_inv]
        abel
      rw [this, smul_add]
  obtain ⟨g, hg0, hg⟩ := hprin
  refine ⟨R₀, fr⁻¹, inv_ne_zero hfr0, ⟨g, hg0, fun v => ?_⟩, fun v v' hv' => ?_, fun v' hv' => ?_⟩
  · have := hg v
    simpa only [Finsupp.smul_apply, smul_eq_mul] using this
  · have hw : v' = lift v := hU v v' (lift v) hv' (hliftOver v)
    rw [hD'B, Finsupp.add_apply, divOf_apply (inv_ne_zero hfr0), hw, hR₀v v]
  · rw [hD'B, Finsupp.add_apply, divOf_apply (inv_ne_zero hfr0), hB0 v' hv', zero_add]

end Main

end TorsionDescentDeriv

theorem Divisor.exists_torsion_descent_of_constantFieldExtension
    (K F K' F' : Type*) [Field K] [Field F] [Field K'] [Field F'] [Algebra K F] [Algebra K' F']
    [Algebra K K'] [Algebra F F'] [Algebra K F'] [IsScalarTower K K' F'] [IsScalarTower K F F']
    [IsAlgClosed K] [CharZero K] [IsAlgClosed K']
    (hfg : ∃ x : F, Transcendental K x ∧ FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F)
    (hfg' : ∃ x : F', Transcendental K' x ∧
      FiniteDimensional (IntermediateField.adjoin K' ({x} : Set F')) F')
    [IsCurveOver K F] [IsCurveOver K' F']
    (hgen : IntermediateField.adjoin K' (Set.range (algebraMap F F')) = ⊤)
    (n : ℕ) (hn : n ≠ 0) (D' : Divisor K' F')
    (hD' : ∃ g' : F', g' ≠ 0 ∧ ∀ v' : Place K' F', (n : ℤ) * D' v' = v'.ord g') :
    ∃ (D : Divisor K F) (h' : F'), h' ≠ 0 ∧
      (∃ g : F, g ≠ 0 ∧ ∀ v : Place K F, (n : ℤ) * D v = v.ord g) ∧
      (∀ (v : Place K F) (v' : Place K' F'),
        v'.toValuationSubring.comap (algebraMap F F') = v.toValuationSubring →
          D' v' = D v + v'.ord h') ∧
      (∀ v' : Place K' F',
        (∀ v : Place K F, v'.toValuationSubring.comap (algebraMap F F') ≠ v.toValuationSubring) →
          D' v' = v'.ord h') :=
  AlgebraicCurve.TorsionDescentDeriv.main hfg hfg' hgen n hn D' hD'

end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve
