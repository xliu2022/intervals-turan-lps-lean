/-
Complete proof adapted from TianyiPeng/fermats-last-theorem at
9e5f05a13048588eeef806e16f4cb2161801bc8a. Exact source bytes and
Git blob identity are retained in verification/resume-work/arithmetic/upstream.
-/
module

public import IntervalsTuran.OriginalProof.Section2.ModularPolynomialBasic
public import IntervalsTuran.OriginalProof.Section2.LaurentCoefficientInjectivity
public import Mathlib.Tactic

@[expose] public section
namespace ModularCurve
end ModularCurve
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
namespace IntervalsTuran.OriginalProof.Section2.ModularPolynomialEvalExpansion.Source.ModularCurve
end IntervalsTuran.OriginalProof.Section2.ModularPolynomialEvalExpansion.Source.ModularCurve
namespace IntervalsTuran.OriginalProof.Section2.ModularPolynomialEvalExpansion.Source
open _root_.ModularCurve

open _root_.ModularCurve IntermediateField Polynomial

private theorem coeffMap_jqNModC {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ) [NeZero n] :
    coeffMap f (jqNModC R n) = jqNModC S n := by
  unfold jqNModC
  rw [coeffMap_qExpand]
  exact congrArg (qExpand S n) (map_jqModC f)

private theorem coeffMap_eval₂_jqNModC {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (Φ : Polynomial (Polynomial ℤ)) (d e : ℕ) [NeZero d] [NeZero e] :
    coeffMap f (Φ.eval₂ (aeval (R := ℤ) (jqNModC R d)).toRingHom (jqNModC R e))
      = Φ.eval₂ (aeval (R := ℤ) (jqNModC S d)).toRingHom (jqNModC S e) := by
  rw [Polynomial.hom_eval₂, coeffMap_jqNModC]
  congr 1
  refine Polynomial.ringHom_ext' (RingHom.ext_int _ _) ?_
  simp [coeffMap_jqNModC]

private theorem eval₂_rat_of_data {ℓ : ℕ} [NeZero ℓ] (data : ModularPolynomialData ℓ) (d : ℕ) [NeZero d] :
    data.Φ.eval₂ (aeval (R := ℤ) (jqNModC ℚ d)).toRingHom (jqNModC ℚ (d * ℓ)) = 0 := by
  have hcomp : (qExpand ℚ d).comp evalAtJ = (aeval (R := ℤ) (jqNModC ℚ d)).toRingHom := by
    refine Polynomial.ringHom_ext' (RingHom.ext_int _ _) ?_
    simp [evalAtJ]
    rfl
  have := congrArg (qExpand ℚ d) data.eval_eq_zero
  rw [map_zero, Polynomial.hom_eval₂, hcomp, jqN, qExpand_qExpand] at this
  exact this

theorem sourceTheorem {ℓ : ℕ} [NeZero ℓ] (data : ModularCurve.ModularPolynomialData ℓ) (K : Type*) [CommRing K] (d : ℕ) [NeZero d] : data.Φ.eval₂ (Polynomial.aeval (R := ℤ) (ModularCurve.jqNModC K d)).toRingHom (ModularCurve.jqNModC K (d * ℓ)) = 0 := by

  have hZ : data.Φ.eval₂ (aeval (R := ℤ) (jqNModC ℤ d)).toRingHom (jqNModC ℤ (d * ℓ)) = 0 := by
    apply coeffMap_injective_of_injective (f := Int.castRingHom ℚ) Int.cast_injective
    rw [coeffMap_eval₂_jqNModC, map_zero]
    exact eval₂_rat_of_data data d

  have := congrArg (coeffMap (Int.castRingHom K)) hZ
  rwa [coeffMap_eval₂_jqNModC, map_zero] at this

alias _root_.ModularCurve.ModularPolynomialData.eval_jqNModC_mul_eq_zero := sourceTheorem
#print axioms _root_.ModularCurve.ModularPolynomialData.eval_jqNModC_mul_eq_zero

