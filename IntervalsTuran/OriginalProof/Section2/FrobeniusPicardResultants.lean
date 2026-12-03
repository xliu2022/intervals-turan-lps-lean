/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
Source: TianyiPeng/fermats-last-theorem,
9e5f05a13048588eeef806e16f4cb2161801bc8a.
Exact original retained in verification/resume-work/hecke/upstream/.
-/
module

public import IntervalsTuran.OriginalProof.Section2.FrobeniusPicardLevels
public import IntervalsTuran.OriginalProof.Section2.CyclicResultantAlgebra

/-! # The same point polynomial controls every native Frobenius kernel

Fixed Picard counts at each finite constant extension determine the product
of one minus the n-th powers of the original roots. The resulting integer
cyclic resultant gives every primary component of the true operator kernel.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open IntermediateField

namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve

open IntervalsTuran.OriginalProof.Section2.CyclicResultantAlgebra

theorem Pic0.fixedPoints_iterates_eq_resultant_of_fixedPlacePolynomial
    (k K F₀ F : Type*) [Field k] [Finite k] [Field K] [IsAlgClosed K] [Field F₀] [Field F]
    [Algebra k F₀] [Algebra K F] [Algebra F₀ F]
    [IsCurveOver k F₀] [IsCurveOver K F]
    (hfg₀ : ∃ x : F₀, Transcendental k x ∧ FiniteDimensional k⟮x⟯ F₀)
    (hfg : ∃ x : F, Transcendental K x ∧ FiniteDimensional K⟮x⟯ F)
    (hC : ConstantsAreBase k F₀) (hP₁ : ∃ P : Place k F₀, P.deg = 1)
    (hgen : IntermediateField.adjoin K (Set.range (algebraMap F₀ F)) = ⊤)
    (halg : ∀ a : K, ∃ n : ℕ, 0 < n ∧ a ^ Nat.card k ^ n = a)
    (φ : F →ₐ[K] F) (hφi : φ.toRingHom.IsIntegral)
    (hφ : ∀ x : F₀, φ (algebraMap F₀ F x) = algebraMap F₀ F (x ^ Nat.card k))
    (T : Pic0 K F →+ Pic0 K F)
    (hT : ∀ D : Divisor.degZero (K := K) (F := F),
      T (Pic0.mk D) = Pic0.mk ⟨Divisor.pushforwardAlong φ hφi D,
        Divisor.pushforwardAlong_mem_degZero φ hφi D.2⟩)
    (P : Polynomial ℤ) (hPm : P.Monic) (heven : Even P.natDegree)
    (hPfix : ∀ n : ℕ, 0 < n →
      (Nat.card (Function.fixedPoints (Place.restrictAlong φ hφi)^[n]) : ℂ) =
        (Nat.card k : ℂ) ^ n + 1 -
          (((P.map (Int.castRingHom ℂ)).roots.map (fun z => z ^ n)).sum))
    (n : ℕ) (hn : 0 < n) :
    (Function.fixedPoints (⇑T)^[n]).Finite ∧
      (Nat.card (Function.fixedPoints (⇑T)^[n]) : ℂ) =
        (((P.map (Int.castRingHom ℂ)).roots.map (fun z => 1 - z ^ n)).prod) ∧
      ((Polynomial.X ^ n - 1 : Polynomial ℤ).resultant P =
        Nat.card (Function.fixedPoints (⇑T)^[n])) ∧
      ∀ (ℓ : ℕ) [Fact ℓ.Prime],
        Nat.card (AddCommGroup.primaryComponent
          (Polynomial.aeval (R := ℤ) T.toIntLinearMap
            (Polynomial.X ^ n - 1 : Polynomial ℤ)).toAddMonoidHom.ker ℓ) =
          ℓ ^ (((Polynomial.X ^ n - 1 : Polynomial ℤ).resultant P).natAbs.factorization ℓ) := by
  classical
  obtain ⟨hfinT, Pn, hPnm, hPnfix, hPnev⟩ := FrobeniusPicardLevels.level_facts hfg₀ hfg hC hP₁ hgen halg φ hφi hφ T hT n hn
  set Pc := P.map (Int.castRingHom ℂ) with hPc
  set Pnc := Pn.map (Int.castRingHom ℂ) with hPnc

  have hps : ∀ r : ℕ, 0 < r →
      (Pnc.roots.map (· ^ r)).sum = ((Pc.roots.map (· ^ n)).map (· ^ r)).sum := by
    intro r hr
    have h1 := hPnfix r hr
    have h2 := hPfix (n * r) (Nat.mul_pos hn hr)
    rw [Multiset.map_map]
    simp only [Function.comp_def, ← pow_mul]
    rw [← pow_mul] at h1
    have h3 := h1.symm.trans h2
    linear_combination -h3

  have hprod : (Pnc.roots.map (fun z => 1 - z)).prod = (Pc.roots.map (fun z => 1 - z ^ n)).prod := by
    rw [prod_one_sub_eq_of_powerSum_eq _ _ hps, Multiset.map_map]
    rfl

  have hPn1 : ((Pn.eval 1 : ℤ) : ℂ) = (Pnc.roots.map (fun z => 1 - z)).prod := by
    rw [← Polynomial.Splits.eval_eq_prod_roots_of_monic (IsAlgClosed.splits Pnc) (hPnm.map _) 1,
      hPnc, Polynomial.eval_map, Polynomial.eval₂_at_one, eq_intCast]

  have hb : (Nat.card (Function.fixedPoints (⇑T)^[n]) : ℂ) =
      (Pc.roots.map (fun z => 1 - z ^ n)).prod := by
    rw [← hprod, ← hPn1, hPnev, Int.cast_natCast]

  have hc : (Polynomial.X ^ n - 1 : Polynomial ℤ).resultant P =
      Nat.card (Function.fixedPoints (⇑T)^[n]) := by
    have h := resultant_X_pow_sub_one_eq_prod P hPm heven n
    rw [← hb] at h
    exact_mod_cast h
  refine ⟨hfinT, hb, hc, fun ℓ _ => ?_⟩

  haveI : Finite (Function.fixedPoints (⇑T)^[n]) := hfinT.to_subtype
  let e := kerEquivFixedPoints T n
  haveI : Finite ((Polynomial.aeval (R := ℤ) T.toIntLinearMap
      (Polynomial.X ^ n - 1 : Polynomial ℤ)).toAddMonoidHom.ker) := Finite.of_equiv _ e.symm
  rw [natCard_primaryComponent ℓ, Nat.card_congr e, hc, Int.natAbs_natCast]

end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve
