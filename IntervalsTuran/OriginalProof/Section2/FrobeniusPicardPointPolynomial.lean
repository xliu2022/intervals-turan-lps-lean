/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.FrobeniusClosedPointCount
public import IntervalsTuran.OriginalProof.Section2.ClosedPointClassNumber
public import IntervalsTuran.OriginalProof.Section2.FiniteConstantFieldPlaceCount
public import IntervalsTuran.OriginalProof.Section2.ConstantExtensionPrincipal

/-! # Native point polynomials and their class numbers

The actual place-count identity identifies closed-point power sums with
geometric Frobenius fixed places. A rational place survives every finite
constant extension by the proved exact splitting count.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open IntermediateField

namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.FrobeniusPicardLevels

theorem exists_degree_one_place_of_finite_constantExtension
    {k k' F F' : Type*} [Field k] [Finite k] [Field k'] [Finite k'] [Field F] [Field F']
    [Algebra k k'] [Algebra k' F'] [Algebra k F'] [IsScalarTower k k' F']
    [Algebra k F] [Algebra F F'] [IsScalarTower k F F'] [Algebra.IsIntegral F F']
    [IsCurveOver k F] [IsCurveOver k' F']
    (hgen : Algebra.adjoin F (Set.range (algebraMap k' F')) = ⊤)
    (hC : ConstantsAreBase k F) (hP₁ : ∃ P : Place k F, P.deg = 1) :
    ∃ P : Place k' F', P.deg = 1 := by
  classical
  have hconst : ∀ y : F, IsAlgebraic k y → y ∈ (algebraMap k F).range :=
    ConstantExtensionPrincipal.mem_range_of_isAlgebraic hC
  have hcard := card_places_deg_one_eq_sum_divisors_of_finite_constantExtension hgen hconst
  haveI : Module.Finite k k' := Module.Finite.of_finite
  haveI : Finite {v : Place k F | v.deg = 1} :=
    (Place.ConstFieldExtCount.finite_setOf_deg_eq (k := k) (F := F) zero_lt_one).to_subtype
  obtain ⟨v, hv⟩ := hP₁
  haveI : Nonempty {v : Place k F | v.deg = 1} := ⟨⟨v, hv⟩⟩
  have hpos : 0 < Nat.card {w : Place k' F' | w.deg = 1} := by
    rw [hcard]
    calc
      0 < Nat.card {v : Place k F | v.deg = 1} := Nat.card_pos
      _ = 1 * Nat.card {v : Place k F | v.deg = 1} := (one_mul _).symm
      _ ≤ ∑ d ∈ Nat.divisors (Module.finrank k k'),
          d * Nat.card {v : Place k F | v.deg = d} :=
        Finset.single_le_sum (f := fun d => d * Nat.card {v : Place k F | v.deg = d})
          (fun _ _ => Nat.zero_le _) (Nat.mem_divisors.mpr
          ⟨one_dvd _, (Module.finrank_pos (R := k) (M := k')).ne'⟩)
  obtain ⟨⟨w, hw⟩⟩ := (Nat.card_pos_iff.mp hpos).1
  exact ⟨w, hw⟩

section Polynomial

variable (k K F₀ F : Type*) [Field k] [Finite k] [Field K] [IsAlgClosed K]
  [Field F₀] [Field F] [Algebra k F₀] [Algebra K F] [Algebra F₀ F]
  [IsCurveOver k F₀] [IsCurveOver K F]
  (hfg₀ : ∃ x : F₀, Transcendental k x ∧ FiniteDimensional k⟮x⟯ F₀)
  (hfg : ∃ x : F, Transcendental K x ∧ FiniteDimensional K⟮x⟯ F)
  (hC : ConstantsAreBase k F₀) (hP₁ : ∃ P : Place k F₀, P.deg = 1)
  (hgen : IntermediateField.adjoin K (Set.range (algebraMap F₀ F)) = ⊤)
  (φ : F →ₐ[K] F) (hφi : φ.toRingHom.IsIntegral)
  (hφ : ∀ x : F₀, φ (algebraMap F₀ F x) = algebraMap F₀ F (x ^ Nat.card k))

include hfg₀ hfg hC hP₁ hgen hφ

theorem exists_fixedPlacePolynomial :
    ∃ P : Polynomial ℤ, P.Monic ∧ P.natDegree = 2 * genusFF k F₀ ∧
      P.coeff 0 = (Nat.card k : ℤ) ^ genusFF k F₀ ∧
      ∀ n : ℕ, 0 < n →
        (Function.fixedPoints (Place.restrictAlong φ hφi)^[n]).Finite ∧
        (Nat.card (Function.fixedPoints (Place.restrictAlong φ hφi)^[n]) : ℂ) =
          (Nat.card k : ℂ) ^ n + 1 -
            (((P.map (Int.castRingHom ℂ)).roots.map (fun z => z ^ n)).sum) := by
  obtain ⟨v, hv⟩ := hP₁
  have hD₁ : ∃ D : Divisor k F₀, Divisor.degree D = 1 :=
    ⟨Finsupp.single v 1, by simp [hv]⟩
  obtain ⟨P, hPm, hdeg, h0, hcounts⟩ :=
    exists_monic_closedPointCounts_of_exists_transcendental_of_degree_one hfg₀ hC hD₁
  refine ⟨P, hPm, hdeg, h0, fun n hn => ?_⟩
  obtain ⟨hfin, hc⟩ := finite_fixedPoints_restrictAlong_iterate_and_natCard_eq_sum_divisors
    k K F₀ F hfg₀ hfg hgen φ hφi hφ n hn
  exact ⟨hfin, by rw [hc]; exact hcounts n hn⟩

theorem eval_one_eq_natCard_pic0 (P : Polynomial ℤ) (hP : P.Monic)
    (hcounts : ∀ n : ℕ, 0 < n →
      (Nat.card (Function.fixedPoints (Place.restrictAlong φ hφi)^[n]) : ℂ) =
        (Nat.card k : ℂ) ^ n + 1 -
          (((P.map (Int.castRingHom ℂ)).roots.map (fun z => z ^ n)).sum)) :
    P.eval 1 = Nat.card (Pic0 k F₀) := by
  obtain ⟨v, hv⟩ := hP₁
  apply monic_closedPointCounts_eval_one_eq_natCard_pic0 hfg₀ hC
    ⟨Finsupp.single v 1, by simp [hv]⟩ P hP
  intro n hn
  have hc := (finite_fixedPoints_restrictAlong_iterate_and_natCard_eq_sum_divisors
    k K F₀ F hfg₀ hfg hgen φ hφi hφ n hn).2
  rw [← hc]
  exact hcounts n hn

end Polynomial
end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.FrobeniusPicardLevels
