/-
Copyright 2026 Anthropic, PBC. See the TianyiPeriods notices.
Adaptation and integration copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in the file LICENSE.
The derivative comparison adapts the primitive pullback proof retained from
TianyiPeng/fermats-last-theorem at 9e5f05a13048588eeef806e16f4cb2161801bc8a.
The finite permutation and period-integral assembly are proved here.
-/
module

public import IntervalsTuran.OriginalProof.Vendor.TianyiPeriods.PeriodMap

/-!
# Period integrals of finite weight-two Hecke sums

A positive-determinant fractional linear transformation pulls a primitive back
to a primitive of the genuine weight-two slash action. For a finite family of
Hecke representatives, a permutation of the representatives cancels the
basepoint terms and expresses a transformed period as an integral sum of the
original periods. The periods are the original analytic integrals.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.PeriodIntegralHecke

open UpperHalfPlane
open scoped MatrixGroups ModularForm

theorem hasDerivAt_comp_smul {F : ℍ → ℂ} {f : ℍ → ℂ}
    (hF : ∀ τ : ℍ, HasDerivAt (F ∘ ofComplex) (f τ) ↑τ)
    (A : GL (Fin 2) ℝ) (hA : 0 < A.val.det) (τ : ℍ) :
    HasDerivAt (fun z : ℂ => F (A • ofComplex z))
      ((f ∣[(2 : ℤ)] A) τ) ↑τ := by
  have hfun : (fun z : ℂ => F (A • ofComplex z)) =
      (F ∘ ofComplex) ∘ (fun z : ℂ => ((A • ofComplex z : ℍ) : ℂ)) := by
    funext z
    simp only [Function.comp_apply, ofComplex_apply]
  have houter : HasDerivAt (F ∘ ofComplex) (f (A • τ))
      ((fun z : ℂ => ((A • ofComplex z : ℍ) : ℂ)) ↑τ) := by
    simpa only [ofComplex_apply] using hF (A • τ)
  have hcomp := houter.comp (↑τ : ℂ)
    (UpperHalfPlane.hasStrictDerivAt_smul hA τ).hasDerivAt
  rw [← hfun] at hcomp
  refine hcomp.congr_deriv ?_
  simp [ModularForm.slash_apply, UpperHalfPlane.σ, hA, abs_of_pos hA,
    Matrix.GeneralLinearGroup.val_det_apply, div_eq_mul_inv, zpow_neg, mul_assoc]

theorem hasDerivAt_sum_comp_smul {I : Type*} [Fintype I]
    {F : ℍ → ℂ} {f : ℍ → ℂ}
    (hF : ∀ τ : ℍ, HasDerivAt (F ∘ ofComplex) (f τ) ↑τ)
    (A : I → GL (Fin 2) ℝ) (hA : ∀ i, 0 < (A i).val.det) (τ : ℍ) :
    HasDerivAt ((fun z : ℍ => ∑ i, F (A i • z)) ∘ ofComplex)
      (∑ i, ((f ∣[(2 : ℤ)] A i) τ)) ↑τ := by
  exact HasDerivAt.fun_sum (fun i _ => hasDerivAt_comp_smul hF (A i) (hA i) τ)

theorem periodOf_apply_eq_sum
    (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] {I : Type*} [Fintype I]
    (A : I → GL (Fin 2) ℝ) (hA : ∀ i, 0 < (A i).val.det)
    (T : Module.End ℂ (CuspForm Γ 2))
    (hT : ∀ (f : CuspForm Γ 2) (z : ℍ),
      T f z = ∑ i, (((f : ℍ → ℂ) ∣[(2 : ℤ)] A i) z))
    (γ : Γ) (σ : Equiv.Perm I) (δ : I → Γ)
    (hfactor : ∀ i,
      A i * Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℤ)) =
        Matrix.SpecialLinearGroup.mapGL ℝ (δ i : SL(2, ℤ)) * A (σ i))
    (f : CuspForm Γ 2) :
    ModularCurve.periodOf Γ γ (T f) = ∑ i, ModularCurve.periodOf Γ (δ i) f := by
  classical
  obtain ⟨F, hF⟩ := ModularCurve.exists_hasEquivariantPrimitiveOf Γ f
  have hTF (z : ℍ) :
      HasDerivAt ((fun w : ℍ => ∑ i, F (A i • w)) ∘ ofComplex) (T f z) ↑z := by
    rw [hT]
    exact hasDerivAt_sum_comp_smul hF.1 A hA z
  have hact (i : I) : A i • ((γ : SL(2, ℤ)) • UpperHalfPlane.I) =
      (δ i : SL(2, ℤ)) • (A (σ i) • UpperHalfPlane.I) := by
    change A i • (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℤ)) • UpperHalfPlane.I) =
      Matrix.SpecialLinearGroup.mapGL ℝ (δ i : SL(2, ℤ)) •
        (A (σ i) • UpperHalfPlane.I)
    rw [← mul_smul, hfactor, mul_smul]
  have hterm (i : I) :
      F (A i • ((γ : SL(2, ℤ)) • UpperHalfPlane.I)) -
        F (A (σ i) • UpperHalfPlane.I) = ModularCurve.periodOf Γ (δ i) f := by
    rw [hact, ModularCurve.periodOf_apply_eq_sub_of_hasEquivariantPrimitiveOf Γ f hF]
    exact (hF.2.2.1.sub_eq_period (δ i) (A (σ i) • UpperHalfPlane.I)).trans
      (hF.2.2.1.sub_eq_period (δ i) UpperHalfPlane.I).symm
  calc
    ModularCurve.periodOf Γ γ (T f) =
        (∑ i, F (A i • ((γ : SL(2, ℤ)) • UpperHalfPlane.I))) -
          ∑ i, F (A i • UpperHalfPlane.I) :=
      P2MW.S_ModularCurve_periodOf_apply_eq_sub_of_hasEquivariantPrimitiveOf.ModularCurve.PeriodFTCOf.periodAlongOf_eq_sub
        Γ (T f) hTF _ _
    _ = (∑ i, F (A i • ((γ : SL(2, ℤ)) • UpperHalfPlane.I))) -
          ∑ i, F (A (σ i) • UpperHalfPlane.I) := by
      congr 1
      exact (Equiv.sum_comp σ (fun i => F (A i • UpperHalfPlane.I))).symm
    _ = ∑ i, (F (A i • ((γ : SL(2, ℤ)) • UpperHalfPlane.I)) -
          F (A (σ i) • UpperHalfPlane.I)) := by rw [Finset.sum_sub_distrib]
    _ = ∑ i, ModularCurve.periodOf Γ (δ i) f := Finset.sum_congr rfl (fun i _ => hterm i)

/-- The dual action of the finite slash sum takes each genuine period to
an integer sum of genuine periods, with exactly the given right factors. -/
theorem periodOf_comp_eq_sum
    (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] {I : Type*} [Fintype I]
    (A : I → GL (Fin 2) ℝ) (hA : ∀ i, 0 < (A i).val.det)
    (T : Module.End ℂ (CuspForm Γ 2))
    (hT : ∀ (f : CuspForm Γ 2) (z : ℍ),
      T f z = ∑ i, (((f : ℍ → ℂ) ∣[(2 : ℤ)] A i) z))
    (γ : Γ) (σ : Equiv.Perm I) (δ : I → Γ)
    (hfactor : ∀ i,
      A i * Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℤ)) =
        Matrix.SpecialLinearGroup.mapGL ℝ (δ i : SL(2, ℤ)) * A (σ i)) :
    (ModularCurve.periodOf Γ γ) ∘ₗ T = ∑ i, ModularCurve.periodOf Γ (δ i) := by
  ext f
  simpa only [LinearMap.comp_apply, LinearMap.sum_apply] using
    periodOf_apply_eq_sum Γ A hA T hT γ σ δ hfactor f

end IntervalsTuran.OriginalProof.Section2.PeriodIntegralHecke
