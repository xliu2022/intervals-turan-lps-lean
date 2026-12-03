/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
Source: TianyiPeng/fermats-last-theorem,
9e5f05a13048588eeef806e16f4cb2161801bc8a.
Exact original retained in verification/resume-work/hecke/upstream/.
-/
module

public import IntervalsTuran.OriginalProof.Section2.PicardSemilinearAction
public import IntervalsTuran.OriginalProof.Section2.AlgebraicCurveFrobenius
public import IntervalsTuran.OriginalProof.Section2.AlgebraicCurveStructure
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Perfect

/-! # The actual Frobenius action is a constant-field semilinear action

The inverse q-power twist of the given endomorphism is a genuine field
automorphism. Restriction of places and the native divisor pushforward agree
with its inverse semilinear action, including the induced action on Pic0.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open IntermediateField

namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.FrobeniusSemilinearAction

section Frobenius

theorem char_data (k K F₀ F : Type*) [Field k] [Finite k] [Field K] [Field F₀] [Field F]
    [Algebra k F₀] [Algebra K F] [Algebra F₀ F] :
    ∃ p r : ℕ, p.Prime ∧ CharP k p ∧ Nat.card k = p ^ r ∧ 0 < r ∧ CharP F p ∧ CharP K p := by
  letI := Fintype.ofFinite k
  obtain ⟨n, hp, hcard⟩ := FiniteField.card k (ringChar k)
  haveI : CharP F₀ (ringChar k) := charP_of_injective_algebraMap (algebraMap k F₀).injective _
  haveI hF : CharP F (ringChar k) := charP_of_injective_algebraMap (algebraMap F₀ F).injective _
  haveI : CharP K (ringChar k) := ((algebraMap K F).charP_iff_charP (ringChar k)).mpr hF
  exact ⟨ringChar k, n, hp, inferInstance, by rw [Nat.card_eq_fintype_card, hcard], n.pos, hF,
    inferInstance⟩

variable {k K F₀ F : Type*} [Field k] [Finite k] [Field K] [IsAlgClosed K] [Field F₀] [Field F]
  [Algebra k F₀] [Algebra K F] [Algebra F₀ F]

variable (hgen : IntermediateField.adjoin K (Set.range (algebraMap F₀ F)) = ⊤)
  (φ : F →ₐ[K] F) (hφi : φ.toRingHom.IsIntegral)
  (hφ : ∀ x : F₀, φ (algebraMap F₀ F x) = algebraMap F₀ F (x ^ Nat.card k))

theorem card_ne_zero {p r : ℕ} [Fact p.Prime] (hq : Nat.card k = p ^ r) : Nat.card k ≠ 0 := by
  rw [hq]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero

theorem add_pow_card {p r : ℕ} [Fact p.Prime] [CharP F p] (hq : Nat.card k = p ^ r) (x y : F) :
    (x + y) ^ Nat.card k = x ^ Nat.card k + y ^ Nat.card k := by
  rw [hq]; exact add_pow_char_pow x y p r

theorem pow_card_injective {p r : ℕ} [Fact p.Prime] [CharP F p] (hq : Nat.card k = p ^ r) :
    Function.Injective fun x : F => x ^ Nat.card k := by
  intro x y hxy
  have : (x - y) ^ Nat.card k = 0 := by
    simp only at hxy
    rw [hq, sub_pow_char_pow, ← hq, hxy, sub_self]
  exact sub_eq_zero.mp (pow_eq_zero_iff (card_ne_zero (k := k) hq) |>.mp this)

include hgen hφ in

theorem isFrobeniusEndo : IsFrobeniusEndo (Nat.card k) φ := by
  obtain ⟨p, r, hp, _, hq, hr, hFp, hKp⟩ := char_data k K F₀ F
  haveI := Fact.mk hp
  haveI := hFp
  haveI := hKp
  have hq0 : 0 < Nat.card k := by rw [hq]; exact pow_pos hp.pos r
  have hφ' : ∀ x : F₀, φ (algebraMap F₀ F x) = (algebraMap F₀ F x) ^ Nat.card k := by
    intro x; rw [hφ, map_pow]
  have hmem : ∀ y : F, y ∈ IntermediateField.adjoin K (Set.range (algebraMap F₀ F)) := by
    intro y; rw [hgen]; exact IntermediateField.mem_top
  constructor
  · intro x
    refine IntermediateField.adjoin_induction (F := K)
      (p := fun x _ => ∃ y : F, φ y = x ^ Nat.card k) ?_ ?_ ?_ ?_ ?_ (hmem x)
    · rintro _ ⟨x₀, rfl⟩
      exact ⟨algebraMap F₀ F x₀, hφ' x₀⟩
    · intro c
      exact ⟨algebraMap K F (c ^ Nat.card k), by rw [AlgHom.commutes, map_pow]⟩
    · rintro x y - - ⟨a, ha⟩ ⟨b, hb⟩
      exact ⟨a + b, by rw [map_add, ha, hb, add_pow_card (k := k) hq]⟩
    · rintro x - ⟨a, ha⟩
      exact ⟨a⁻¹, by rw [map_inv₀, ha, inv_pow]⟩
    · rintro x y - - ⟨a, ha⟩ ⟨b, hb⟩
      exact ⟨a * b, by rw [map_mul, ha, hb, mul_pow]⟩
  · intro y
    refine IntermediateField.adjoin_induction (F := K)
      (p := fun y _ => ∃ x : F, φ y = x ^ Nat.card k) ?_ ?_ ?_ ?_ ?_ (hmem y)
    · rintro _ ⟨x₀, rfl⟩
      exact ⟨algebraMap F₀ F x₀, hφ' x₀⟩
    · intro c
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq c hq0
      exact ⟨algebraMap K F z, by rw [AlgHom.commutes, ← map_pow, hz]⟩
    · rintro x y - - ⟨a, ha⟩ ⟨b, hb⟩
      exact ⟨a + b, by rw [map_add, ha, hb, add_pow_card (k := k) hq]⟩
    · rintro x - ⟨a, ha⟩
      exact ⟨a⁻¹, by rw [map_inv₀, ha, inv_pow]⟩
    · rintro x y - - ⟨a, ha⟩ ⟨b, hb⟩
      exact ⟨a * b, by rw [map_mul, ha, hb, mul_pow]⟩

def rootTwist (h : IsFrobeniusEndo (Nat.card k) φ) {p r : ℕ} [Fact p.Prime] [CharP F p]
    (hq : Nat.card k = p ^ r) : F →+* F where
  toFun y := (h.mem_range_pow y).choose
  map_one' := by
    apply pow_card_injective (k := k) hq
    simp only
    rw [← (h.mem_range_pow 1).choose_spec, map_one, one_pow]
  map_mul' a b := by
    apply pow_card_injective (k := k) hq
    simp only
    rw [← (h.mem_range_pow (a * b)).choose_spec, map_mul, mul_pow,
      ← (h.mem_range_pow a).choose_spec, ← (h.mem_range_pow b).choose_spec]
  map_zero' := by
    apply pow_card_injective (k := k) hq
    simp only
    rw [← (h.mem_range_pow 0).choose_spec, map_zero, zero_pow (card_ne_zero (k := k) hq)]
  map_add' a b := by
    apply pow_card_injective (k := k) hq
    simp only
    rw [← (h.mem_range_pow (a + b)).choose_spec, map_add, add_pow_card (k := k) hq,
      ← (h.mem_range_pow a).choose_spec, ← (h.mem_range_pow b).choose_spec]

theorem rootTwist_pow (h : IsFrobeniusEndo (Nat.card k) φ) {p r : ℕ} [Fact p.Prime] [CharP F p]
    (hq : Nat.card k = p ^ r) (y : F) : (rootTwist φ h hq y) ^ Nat.card k = φ y :=
  (h.mem_range_pow y).choose_spec.symm

theorem rootTwist_bijective (h : IsFrobeniusEndo (Nat.card k) φ) {p r : ℕ} [Fact p.Prime]
    [CharP F p] (hq : Nat.card k = p ^ r) : Function.Bijective (rootTwist φ h hq) := by
  constructor
  · exact (rootTwist φ h hq).injective
  · intro z
    obtain ⟨y, hy⟩ := h.pow_mem_range z
    refine ⟨y, pow_card_injective (k := k) hq ?_⟩
    simp only
    rw [rootTwist_pow, hy]

def rootTwistEquiv (h : IsFrobeniusEndo (Nat.card k) φ) {p r : ℕ} [Fact p.Prime] [CharP F p]
    (hq : Nat.card k = p ^ r) : F ≃+* F :=
  RingEquiv.ofBijective (rootTwist φ h hq) (rootTwist_bijective φ h hq)

theorem rootTwistEquiv_apply (h : IsFrobeniusEndo (Nat.card k) φ) {p r : ℕ} [Fact p.Prime]
    [CharP F p] (hq : Nat.card k = p ^ r) (y : F) : rootTwistEquiv φ h hq y = rootTwist φ h hq y :=
  rfl

def basePow {p r : ℕ} [Fact p.Prime] [CharP K p] (_hq : Nat.card k = p ^ r) : K ≃+* K :=
  haveI : ExpChar K p := ExpChar.prime Fact.out
  RingEquiv.ofBijective (iterateFrobenius K p r) ⟨(iterateFrobenius K p r).injective, fun x => by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq x (pow_pos (Fact.out : p.Prime).pos r)
    exact ⟨z, by rw [iterateFrobenius_def, hz]⟩⟩

theorem basePow_apply {p r : ℕ} [Fact p.Prime] [CharP K p] (hq : Nat.card k = p ^ r) (x : K) :
    basePow (k := k) (K := K) hq x = x ^ Nat.card k := by
  haveI : ExpChar K p := ExpChar.prime Fact.out
  rw [hq]
  exact iterateFrobenius_def p r x

def twistSL (h : IsFrobeniusEndo (Nat.card k) φ) {p r : ℕ} [Fact p.Prime] [CharP F p] [CharP K p]
    (hq : Nat.card k = p ^ r) : SemilinearAut K F :=
  ⟨(rootTwistEquiv φ h hq, (basePow (k := k) (K := K) hq).symm), fun a => by
    change rootTwistEquiv φ h hq (algebraMap K F a) = algebraMap K F ((basePow (k := k) hq).symm a)
    apply pow_card_injective (k := k) hq
    simp only
    rw [rootTwistEquiv_apply, rootTwist_pow, AlgHom.commutes, ← map_pow, ← basePow_apply (K := K) hq,
      RingEquiv.apply_symm_apply]⟩

theorem twistSL_smul (h : IsFrobeniusEndo (Nat.card k) φ) {p r : ℕ} [Fact p.Prime] [CharP F p]
    [CharP K p] (hq : Nat.card k = p ^ r) (x : F) : twistSL φ h hq • x = rootTwist φ h hq x := rfl

theorem restrictAlong_twist_smul (h : IsFrobeniusEndo (Nat.card k) φ) {p r : ℕ} [Fact p.Prime]
    [CharP F p] [CharP K p] (hq : Nat.card k = p ^ r) (v : Place K F) :
    (twistSL φ h hq • v).restrictAlong φ hφi = v := by
  apply Place.ext
  ext x
  change φ x ∈ (twistSL φ h hq • v).toValuationSubring ↔ x ∈ v.toValuationSubring
  rw [SemilinearAut.smul_toValuationSubring, ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem,
    ← rootTwist_pow φ h hq x, ← twistSL_smul φ h hq x, smul_pow', inv_smul_smul]
  rw [← v.toValuationSubring.valuation_le_one_iff,
    ← v.toValuationSubring.valuation_le_one_iff, map_pow]
  exact pow_le_one_iff (card_ne_zero (k := k) hq)

theorem inertiaDegAlong_eq_one [IsCurveOver K F] (w : Place K F) : w.inertiaDegAlong φ hφi = 1 := by
  letI := algebraAlong φ
  haveI := isScalarTower_along φ
  haveI := isIntegral_along φ hφi
  have h := w.deg_restrict_mul_inertiaDeg (F := F)
  rw [IsCurveOver.deg_eq_one_of_isAlgClosed, IsCurveOver.deg_eq_one_of_isAlgClosed, one_mul] at h
  exact h

theorem restrictAlong_eq_inv_smul (h : IsFrobeniusEndo (Nat.card k) φ) {p r : ℕ} [Fact p.Prime]
    [CharP F p] [CharP K p] (hq : Nat.card k = p ^ r) (w : Place K F) :
    w.restrictAlong φ hφi = (twistSL φ h hq)⁻¹ • w := by
  conv_lhs => rw [← smul_inv_smul (twistSL φ h hq) w]
  exact restrictAlong_twist_smul φ hφi h hq _

theorem pushforwardAlong_eq_inv_smul [IsCurveOver K F] (h : IsFrobeniusEndo (Nat.card k) φ)
    {p r : ℕ} [Fact p.Prime] [CharP F p] [CharP K p] (hq : Nat.card k = p ^ r) (D : Divisor K F) :
    Divisor.pushforwardAlong φ hφi D = (twistSL φ h hq)⁻¹ • D := by
  induction D using Finsupp.induction with
  | zero => rw [map_zero, smul_zero]
  | single_add w n D _ _ ih =>
    rw [map_add, smul_add, ih, Divisor.pushforwardAlong_single, inertiaDegAlong_eq_one φ hφi w,
      Nat.cast_one, mul_one, SemilinearAut.smul_single, restrictAlong_eq_inv_smul φ hφi h hq]

theorem apply_eq_inv_smul [IsCurveOver K F] (h : IsFrobeniusEndo (Nat.card k) φ)
    {p r : ℕ} [Fact p.Prime] [CharP F p] [CharP K p] (hq : Nat.card k = p ^ r)
    (T : Pic0 K F →+ Pic0 K F)
    (hT : ∀ D : Divisor.degZero (K := K) (F := F),
      T (Pic0.mk D) = Pic0.mk ⟨Divisor.pushforwardAlong φ hφi D,
        Divisor.pushforwardAlong_mem_degZero φ hφi D.2⟩)
    (c : Pic0 K F) : T c = (twistSL φ h hq)⁻¹ • c := by
  obtain ⟨D, rfl⟩ := Pic0.mk_surjective c
  rw [hT, SemilinearAut.pic0_smul_mk]
  congr 1
  apply Subtype.ext
  rw [SemilinearAut.coe_degZeroSMulHom]
  exact pushforwardAlong_eq_inv_smul φ hφi h hq D

include hgen hφ in

theorem exists_semilinearAut [IsCurveOver K F]
    (T : Pic0 K F →+ Pic0 K F)
    (hT : ∀ D : Divisor.degZero (K := K) (F := F),
      T (Pic0.mk D) = Pic0.mk ⟨Divisor.pushforwardAlong φ hφi D,
        Divisor.pushforwardAlong_mem_degZero φ hφi D.2⟩) :
    ∃ β : SemilinearAut K F,
      (∀ x : F₀, β • algebraMap F₀ F x = algebraMap F₀ F x) ∧
      (∀ a : K, SemilinearAut.baseAut β a = a ^ Nat.card k) ∧
      (∀ c : Pic0 K F, T c = β • c) := by
  obtain ⟨p, r, hp, _, hq, hr, hFp, hKp⟩ := char_data k K F₀ F
  haveI := Fact.mk hp
  haveI := hFp
  haveI := hKp
  have h := isFrobeniusEndo hgen φ hφ
  refine ⟨(twistSL φ h hq)⁻¹, ?_, ?_, ?_⟩
  · intro x
    have hψ : twistSL φ h hq • algebraMap F₀ F x = algebraMap F₀ F x := by
      rw [twistSL_smul]
      apply pow_card_injective (k := k) hq
      simp only
      rw [rootTwist_pow, hφ, map_pow]
    conv_lhs => rw [← hψ]
    rw [inv_smul_smul]
  · intro a
    rw [SemilinearAut.baseAut_inv]
    show (basePow (k := k) (K := K) hq).symm.symm a = a ^ Nat.card k
    rw [RingEquiv.symm_symm, basePow_apply]
  · exact apply_eq_inv_smul φ hφi h hq T hT

end Frobenius

end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.FrobeniusSemilinearAction
