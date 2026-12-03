/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
Source: TianyiPeng/fermats-last-theorem,
9e5f05a13048588eeef806e16f4cb2161801bc8a.
Exact original retained in verification/resume-work/hecke/upstream/.
-/
module

public import IntervalsTuran.OriginalProof.Section2.FrobeniusPicardFixedPoints
public import IntervalsTuran.OriginalProof.Section2.FrobeniusPicardPointPolynomial
public import IntervalsTuran.OriginalProof.Section2.FiniteConstantFieldExtension
public import IntervalsTuran.OriginalProof.Section2.FrobeniusIterates
public import Mathlib.FieldTheory.Extension

/-! # Actual fixed classes of every Frobenius iterate

Every positive constant-field extension is constructed as a true function
field. The finite-field fixed-class descent theorem applies to the actual
iterate, and the point polynomial has value one equal to its fixed-class count.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 6400000
noncomputable section
open IntermediateField

namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve
namespace FrobeniusPicardLevels

open FrobeniusIterates FrobeniusSemilinearAction

section Constants

variable {k K F₀ F : Type*} [Field k] [Finite k] [Field K] [Field F₀] [Field F]
  [Algebra k F₀] [Algebra K F] [Algebra F₀ F]

theorem mem_range_of_pow_eq [IsAlgClosed K] {Q : ℕ} (hQ : 1 < Q) {y : F} (hy : y ^ Q = y) :
    y ∈ (algebraMap K F).range := by
  have hint : IsIntegral K y := by
    refine ⟨Polynomial.X ^ Q - Polynomial.X, ?_, ?_⟩
    · exact (Polynomial.monic_X_pow _).sub_of_left
        (by rw [Polynomial.degree_X_pow, Polynomial.degree_X]; exact_mod_cast hQ)
    · simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_X, hy, sub_self]
  have hdeg : (minpoly K y).degree = 1 :=
    IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible hint)
  exact minpoly.mem_range_of_degree_eq_one K y hdeg

variable (φ : F →ₐ[K] F)
  (hφ : ∀ x : F₀, φ (algebraMap F₀ F x) = algebraMap F₀ F (x ^ Nat.card k))

include hφ in
omit [Field k] [Finite k] [Algebra k F₀] in

theorem pow_apply_algebraMap (m : ℕ) (y : F₀) :
    (φ ^ m) (algebraMap F₀ F y) = algebraMap F₀ F (y ^ Nat.card k ^ m) := by
  induction m with
  | zero => rw [pow_zero, AlgHom.one_apply, pow_zero, pow_one]
  | succ m ih => rw [pow_succ', AlgHom.mul_apply, ih, hφ, ← pow_mul, ← pow_succ]

theorem pow_pow_eq_self {R : Type*} [Monoid R] {a : R} {Q : ℕ} (ha : a ^ Q = a) (j : ℕ) :
    a ^ Q ^ j = a := by
  induction j with
  | zero => rw [pow_zero, pow_one]
  | succ j ih => rw [pow_succ, pow_mul, ih, ha]

end Constants

section Level

universe u₁ u₂ u₃ u₄

variable {k : Type u₁} {K : Type u₂} {F₀ : Type u₃} {F : Type u₄}
  [Field k] [Finite k] [Field K] [IsAlgClosed K] [Field F₀] [Field F]
  [Algebra k F₀] [Algebra K F] [Algebra F₀ F]
  [AlgebraicCurve.IsCurveOver k F₀] [AlgebraicCurve.IsCurveOver K F]
  (hfg₀ : ∃ x : F₀, Transcendental k x ∧ FiniteDimensional k⟮x⟯ F₀)
  (hfg : ∃ x : F, Transcendental K x ∧ FiniteDimensional K⟮x⟯ F)
  (hC : AlgebraicCurve.ConstantsAreBase k F₀)
  (hP₁ : ∃ P : Place k F₀, P.deg = 1)
  (hgen : IntermediateField.adjoin K (Set.range (algebraMap F₀ F)) = ⊤)
  (halg : ∀ a : K, ∃ n : ℕ, 0 < n ∧ a ^ Nat.card k ^ n = a)
  (φ : F →ₐ[K] F) (hφi : φ.toRingHom.IsIntegral)
  (hφ : ∀ x : F₀, φ (algebraMap F₀ F x) = algebraMap F₀ F (x ^ Nat.card k))
  (T : AlgebraicCurve.Pic0 K F →+ AlgebraicCurve.Pic0 K F)
  (hT : ∀ D : AlgebraicCurve.Divisor.degZero (K := K) (F := F),
    T (AlgebraicCurve.Pic0.mk D) =
      AlgebraicCurve.Pic0.mk ⟨AlgebraicCurve.Divisor.pushforwardAlong φ hφi D,
        AlgebraicCurve.Divisor.pushforwardAlong_mem_degZero φ hφi D.2⟩)

omit [IsAlgClosed K] [IsCurveOver K F] in

theorem iterate_mem_degZero (m : ℕ) {D : Divisor K F} (hD : D ∈ Divisor.degZero (K := K) (F := F)) :
    (Divisor.pushforwardAlong φ hφi)^[m] D ∈ Divisor.degZero (K := K) (F := F) := by
  induction m generalizing D with
  | zero => exact hD
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    exact ih (Divisor.pushforwardAlong_mem_degZero φ hφi hD)

include hT in
omit [IsAlgClosed K] [IsCurveOver K F] in

theorem iterate_T_mk (m : ℕ) (D : Divisor K F) (hD : D ∈ Divisor.degZero (K := K) (F := F)) :
    (⇑T)^[m] (Pic0.mk ⟨D, hD⟩) =
      Pic0.mk ⟨(Divisor.pushforwardAlong φ hφi)^[m] D, iterate_mem_degZero φ hφi m hD⟩ := by
  induction m generalizing D with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, hT ⟨D, hD⟩, ih]
    rfl

def Tpow (m : ℕ) : Pic0 K F →+ Pic0 K F := (show AddMonoid.End (Pic0 K F) from T) ^ m

omit [IsAlgClosed K] [IsCurveOver K F] in
theorem coe_Tpow (m : ℕ) : ⇑(Tpow T m) = (⇑T)^[m] :=
  AddMonoid.End.coe_pow _ _ m

include hfg₀ hfg hC hP₁ hgen halg hφ hT in

theorem level_facts (n : ℕ) (hn : 0 < n) :
    (Function.fixedPoints (⇑T)^[n]).Finite ∧
      ∃ Pn : Polynomial ℤ, Pn.Monic ∧
        (∀ r : ℕ, 0 < r →
          (Nat.card (Function.fixedPoints (Place.restrictAlong φ hφi)^[n * r]) : ℂ) =
            ((Nat.card k : ℂ) ^ n) ^ r + 1 -
              (((Pn.map (Int.castRingHom ℂ)).roots.map (fun z => z ^ r)).sum)) ∧
        (Pn.eval 1 : ℤ) = Nat.card (Function.fixedPoints (⇑T)^[n]) := by
  classical

  obtain ⟨p, r, hp, hkp, hq, hr, hFp, hKp⟩ := char_data k K F₀ F
  haveI := Fact.mk hp
  haveI := hkp
  haveI : CharP F₀ p := charP_of_injective_algebraMap (algebraMap k F₀).injective p
  letI : Fintype k := Fintype.ofFinite k
  have hq1 : 1 < Nat.card k := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card

  obtain ⟨k', F', _, _, _, _, _, _, _, _, _, _, _, hfg', hfin, hadj, hC'⟩ :=
    AlgebraicCurve.exists_constantFieldExtension_of_finite_of_exists_transcendental
      k F₀ hfg₀ hC n hn
  have hP₁' := exists_degree_one_place_of_finite_constantExtension hadj hC hP₁
  letI : Fintype k' := Fintype.ofFinite k'
  haveI : Module.Finite k k' := Module.Finite.of_finite
  haveI : CharP F' p := charP_of_injective_algebraMap (algebraMap F₀ F').injective p

  have hcard' : Nat.card k' = Nat.card k ^ n := by
    rw [Module.natCard_eq_pow_finrank (K := k) (V := k'), hfin]
  have hcardp : Nat.card k' = p ^ (r * n) := by rw [hcard', hq, pow_mul]
  have hq1' : 1 < Nat.card k' := by
    rw [hcard']; exact Nat.one_lt_pow hn.ne' hq1
  have hpow' : ∀ a : k', a ^ Nat.card k' = a := fun a => by
    rw [Nat.card_eq_fintype_card]; exact FiniteField.pow_card a

  set S : Finset F' := Finset.univ.image (algebraMap k' F') with hSdef
  have hScoe : (S : Set F') = Set.range (algebraMap k' F') := by
    rw [hSdef, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  have hadjS : Algebra.adjoin F₀ (S : Set F') = ⊤ := by rw [hScoe, hadj]
  have hsplit : ∀ x ∈ S, IsIntegral F₀ x ∧
      ((minpoly F₀ x).map (algebraMap F₀ F)).Splits := by
    intro x hx
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
    have hint₀ : IsIntegral k (algebraMap k' F' a) :=
      (Algebra.IsIntegral.isIntegral (R := k) a).algebraMap
    have hint : IsIntegral F₀ (algebraMap k' F' a) := hint₀.tower_top
    refine ⟨hint, ?_⟩
    have hroot : (algebraMap k' F' a) ^ Nat.card k' = algebraMap k' F' a := by
      rw [← map_pow, hpow']
    have hdvd : minpoly F₀ (algebraMap k' F' a) ∣ Polynomial.X ^ Nat.card k' - Polynomial.X :=
      minpoly.dvd F₀ _ (by
        rw [map_sub, Polynomial.aeval_X_pow, Polynomial.aeval_X, hroot, sub_self])
    have hdvd' := Polynomial.map_dvd (algebraMap F₀ F) hdvd
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X] at hdvd'
    have hsplitK : ((Polynomial.X ^ Nat.card k' - Polynomial.X : Polynomial K).map
        (algebraMap K F)).Splits := (IsAlgClosed.splits _).map _
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X] at hsplitK
    exact hsplitK.of_dvd (FiniteField.X_pow_card_sub_X_ne_zero F hq1') hdvd'
  obtain ⟨ψ₀⟩ := Polynomial.lift_of_splits S hsplit
  let e : F' ≃ₐ[F₀] Algebra.adjoin F₀ (S : Set F') :=
    (Subalgebra.topEquiv (R := F₀) (A := F')).symm.trans (Subalgebra.equivOfEq _ _ hadjS.symm)
  let ψ : F' →ₐ[F₀] F := ψ₀.comp e.toAlgHom
  letI : Algebra F' F := ψ.toRingHom.toAlgebra
  have hψ : ∀ x : F', algebraMap F' F x = ψ x := fun _ => rfl
  have hψ₀ : ∀ y : F₀, ψ (algebraMap F₀ F' y) = algebraMap F₀ F y := fun y => ψ.commutes y

  have hgen' : IntermediateField.adjoin K (Set.range (algebraMap F' F)) = ⊤ := by
    refine eq_top_iff.mpr (hgen ▸ IntermediateField.adjoin.mono K _ _ ?_)
    rintro _ ⟨y, rfl⟩
    exact ⟨algebraMap F₀ F' y, hψ₀ y⟩

  have hφ' : ∀ x : F', (φ ^ n) (algebraMap F' F x) = algebraMap F' F (x ^ Nat.card k') := by
    intro x
    have hx : x ∈ Algebra.adjoin F₀ (Set.range (algebraMap k' F')) := by rw [hadj]; trivial
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      have hfix : (algebraMap k' F' a) ^ Nat.card k' = algebraMap k' F' a := by
        rw [← map_pow, hpow']
      rw [hfix]
      have hyQ : (algebraMap F' F (algebraMap k' F' a)) ^ Nat.card k' =
          algebraMap F' F (algebraMap k' F' a) := by rw [← map_pow, hfix]
      obtain ⟨c, hc⟩ := RingHom.mem_range.mp (mem_range_of_pow_eq (K := K) hq1' hyQ)
      rw [← hc, AlgHom.commutes]
    | algebraMap y =>
      rw [hψ, hψ, ← map_pow, hψ₀, hψ₀, hcard', pow_apply_algebraMap φ hφ]
    | add x y _ _ ihx ihy =>
      rw [map_add, map_add, ihx, ihy, ← map_add, hcardp, add_pow_char_pow]
    | mul x y _ _ ihx ihy =>
      rw [map_mul, map_mul, ihx, ihy, ← map_mul, mul_pow]

  have halg' : ∀ a : K, ∃ m : ℕ, 0 < m ∧ a ^ Nat.card k' ^ m = a := by
    intro a
    obtain ⟨m, hm, ha⟩ := halg a
    refine ⟨m, hm, ?_⟩
    rw [hcard', ← pow_mul, mul_comm, pow_mul]
    exact pow_pow_eq_self ha n

  have hφin : (φ ^ n).toRingHom.IsIntegral := isIntegral_pow hφi n
  have hT' : ∀ D : Divisor.degZero (K := K) (F := F),
      Tpow T n (Pic0.mk D) =
        Pic0.mk ⟨Divisor.pushforwardAlong (φ ^ n) hφin D,
          Divisor.pushforwardAlong_mem_degZero (φ ^ n) hφin D.2⟩ := by
    rintro ⟨D, hD⟩
    rw [coe_Tpow, iterate_T_mk φ hφi T hT n D hD]
    exact congrArg Pic0.mk (Subtype.ext (pushforwardAlong_pow φ hφi n hφin D).symm)

  obtain ⟨hfinT, hcardT⟩ :=
    FrobeniusPicardFixedPoints.fixedPoints_finite_and_natCard
      k' K F' F hfg' hfg hC' hgen' halg' (φ ^ n) hφin hφ' (Tpow T n) hT'
  rw [coe_Tpow] at hfinT hcardT
  refine ⟨hfinT, ?_⟩

  obtain ⟨Pn, hPnm, -, -, hPnfix⟩ :=
    exists_fixedPlacePolynomial
      k' K F' F hfg' hfg hC' hP₁' hgen' (φ ^ n) hφin hφ'
  have hres : Place.restrictAlong (φ ^ n) hφin = (Place.restrictAlong φ hφi)^[n] :=
    restrictAlong_pow φ hφi n hφin

  have hev := eval_one_eq_natCard_pic0
    k' K F' F hfg' hfg hC' hP₁' hgen' (φ ^ n) hφin hφ' Pn hPnm (fun m hm => (hPnfix m hm).2)
  refine ⟨Pn, hPnm, fun m hm => ?_, by rw [hev, hcardT]⟩
  have h := (hPnfix m hm).2
  rw [hres, ← Function.iterate_mul, hcard'] at h
  push_cast at h
  exact h

end Level

end FrobeniusPicardLevels
end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve
