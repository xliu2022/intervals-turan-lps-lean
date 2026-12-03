/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
Source: TianyiPeng/fermats-last-theorem@9e5f05a13048588eeef806e16f4cb2161801bc8a,
S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed (Git blob eb0c8ef8...).
-/
module
public import IntervalsTuran.OriginalProof.Section2.RationalFunctionPlaces
public import IntervalsTuran.OriginalProof.Section2.PlaceOrderBasics
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-! # Actual orders of the affine and infinite rational parameters -/
@[expose] public section
noncomputable section
namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve
set_option autoImplicit false
open IsDedekindDomain WithZero Polynomial

theorem le_exp_neg_one_of_lt_one {x : ℤᵐ⁰} (hx : x < 1) : x ≤ exp (-1 : ℤ) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · exact zero_le'
  · rw [← exp_log hx0] at hx ⊢
    rw [show (1 : ℤᵐ⁰) = exp 0 from rfl, exp_lt_exp] at hx
    rw [exp_le_exp]
    omega

namespace Place
variable {K F : Type*} [Field K] [Field F] [Algebra K F] (v : Place K F)
theorem ord_eq_neg_log_of_valuationSubring_eq (w : Valuation F ℤᵐ⁰)
    (hw : w.valuationSubring = v.toValuationSubring) {π : F} (hπ : w π = exp (-1 : ℤ))
    {f : F} (hf : f ≠ 0) : v.ord f = -log (w f) := by
  have hequiv : w.IsEquiv v.adicValuation :=
    v.isEquiv_adicValuation_of_valuationSubring_eq hw
  have hexp_lt : (exp (-1 : ℤ) : ℤᵐ⁰) < 1 := by
    rw [show (1 : ℤᵐ⁰) = exp 0 from rfl]
    exact exp_lt_exp.mpr (by omega)

  obtain ⟨π₀, hπ₀⟩ := IsDiscreteValuationRing.exists_irreducible v.toValuationSubring
  have hadic_π₀ : v.adicValuation (π₀ : F) = exp (-1 : ℤ) := v.adicValuation_coe_irreducible hπ₀

  have hwπ₀ : w (π₀ : F) = exp (-1 : ℤ) := by
    refine le_antisymm (le_exp_neg_one_of_lt_one (hequiv.lt_one_iff_lt_one.mpr ?_)) ?_
    · rw [hadic_π₀]
      exact hexp_lt
    · rw [← hπ]
      refine (hequiv π π₀).mpr ?_
      rw [hadic_π₀]
      refine le_exp_neg_one_of_lt_one (hequiv.lt_one_iff_lt_one.mp ?_)
      rw [hπ]
      exact hexp_lt

  obtain ⟨u, hu⟩ := v.exists_unit_mul_zpow hf hπ₀
  have hwu : w ((u : v.toValuationSubring) : F) = 1 :=
    hequiv.eq_one_iff_eq_one.mpr ((v.adicValuation_coe_eq_one_iff _).mpr u.isUnit)
  set n := v.ord f with hn
  rw [hu, map_mul, map_zpow₀, hwu, hwπ₀, one_mul, log_zpow, log_exp, smul_eq_mul]
  ring

end Place
namespace RationalFunctionField
variable {K : Type*} [Field K]
theorem ord_ofHeightOneSpectrum_eq_neg_log (w : HeightOneSpectrum K[X]) {p : K[X]}
    (hp : p ≠ 0) (hw : w.asIdeal = Ideal.span {p}) {f : RatFunc K} (hf : f ≠ 0) :
    (Place.ofHeightOneSpectrum (K := K) (F := RatFunc K) w).ord f
      = -log (w.valuation (RatFunc K) f) := by
  have hval : w.valuation (RatFunc K) (algebraMap K[X] (RatFunc K) p) = exp (-1 : ℤ) := by
    have h := w.intValuation_singleton hp hw
    rw [← h]
    simpa using w.valuation_of_algebraMap (K := RatFunc K) p
  exact (Place.ofHeightOneSpectrum (K := K) (F := RatFunc K)
    w).ord_eq_neg_log_of_valuationSubring_eq (w.valuation (RatFunc K)) rfl hval hf

theorem ord_ofHeightOneSpectrum_of_span (w : HeightOneSpectrum K[X]) {p : K[X]}
    (hp : p ≠ 0) (hw : w.asIdeal = Ideal.span {p}) :
    (Place.ofHeightOneSpectrum (K := K) (F := RatFunc K) w).ord
      (algebraMap K[X] (RatFunc K) p) = 1 := by
  have hval : w.valuation (RatFunc K) (algebraMap K[X] (RatFunc K) p) = exp (-1 : ℤ) := by
    have h := w.intValuation_singleton hp hw
    rw [← h]
    simpa using w.valuation_of_algebraMap (K := RatFunc K) p
  rw [ord_ofHeightOneSpectrum_eq_neg_log w hp hw (RatFunc.algebraMap_ne_zero hp), hval]
  simp [log_exp]

theorem ord_ofHeightOneSpectrum_eq_zero_of_notMem (w : HeightOneSpectrum K[X]) {q : K[X]}
    (hq : q ≠ 0) (hmem : q ∉ w.asIdeal) :
    (Place.ofHeightOneSpectrum (K := K) (F := RatFunc K) w).ord
      (algebraMap K[X] (RatFunc K) q) = 0 := by
  by_contra h
  exact hmem
    ((Place.ord_ofHeightOneSpectrum_ne_zero_iff (K := K) (F := RatFunc K) w hq).mp h)

section PlaceInftyOrd

variable [DecidableEq (RatFunc K)]

theorem ord_placeInfty {f : RatFunc K} (hf : f ≠ 0) :
    (placeInfty K).ord f = -f.intDegree := by
  have hπ : RatFunc.inftyValuation K (RatFunc.X)⁻¹ = exp (-1 : ℤ) := by
    rw [map_inv₀, RatFunc.inftyValuation.X]
    exact (exp_neg (1 : ℤ)).symm
  rw [(placeInfty K).ord_eq_neg_log_of_valuationSubring_eq (RatFunc.inftyValuation K) rfl hπ
      hf,
    RatFunc.inftyValuation_apply, RatFunc.inftyValuation_of_nonzero K hf, log_exp]

theorem ord_placeInfty_algebraMap {q : K[X]} (hq : q ≠ 0) :
    (placeInfty K).ord (algebraMap K[X] (RatFunc K) q) = -(q.natDegree : ℤ) := by
  rw [ord_placeInfty (RatFunc.algebraMap_ne_zero hq), RatFunc.intDegree_polynomial]

end PlaceInftyOrd

theorem ord_placeOfPoint_X_sub (a : K) :
    (placeOfPoint K a).ord (RatFunc.X - algebraMap K (RatFunc K) a) = 1 := by
  have h := ord_ofHeightOneSpectrum_of_span
    (heightOneSpectrumOfIrreducible K (irreducible_X_sub_C a))
    (X_sub_C_ne_zero a) (heightOneSpectrumOfIrreducible_asIdeal K _)
  simpa only [placeOfPoint, finitePlace, map_sub, RatFunc.algebraMap_X,
    RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C] using h

theorem ord_placeInfty_X [DecidableEq (RatFunc K)] :
    (placeInfty K).ord (RatFunc.X : RatFunc K) = -1 := by
  rw [ord_placeInfty RatFunc.X_ne_zero, RatFunc.intDegree_X]

theorem ord_placeInfty_X_inv [DecidableEq (RatFunc K)] :
    (placeInfty K).ord (RatFunc.X : RatFunc K)⁻¹ = 1 := by
  rw [Place.ord_inv, ord_placeInfty_X, neg_neg]

theorem ord_placeInfty_X_sub [DecidableEq (RatFunc K)] (a : K) :
    (placeInfty K).ord (RatFunc.X - algebraMap K (RatFunc K) a) = -1 := by
  have h := ord_placeInfty_algebraMap (K := K) (X_sub_C_ne_zero a)
  simpa only [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C,
    natDegree_X_sub_C, Nat.cast_one, RatFunc.algebraMap_eq_C] using h

end RationalFunctionField
end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve
