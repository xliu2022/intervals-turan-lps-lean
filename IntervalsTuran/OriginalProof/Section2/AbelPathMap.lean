/-
Copyright 2026 Anthropic, PBC. See the TianyiPeriods notices.
Adaptation and integration copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in the file LICENSE.

The finite divisor integral and its covariance adapt the AbelJacobiHGlue
section of TianyiPeng/fermats-last-theorem at
9e5f05a13048588eeef806e16f4cb2161801bc8a. Degree-zero surjectivity and the
general positive-determinant covariance are assembled here.
-/
module

public import IntervalsTuran.OriginalProof.Section2.PeriodPathGeneration
public import IntervalsTuran.OriginalProof.Section2.PeriodIntegralHecke
public import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# The Abel map on finite divisors of upper-half-plane points

The map sums the original path integrals with integer coefficients. Its
restriction to degree-zero divisors is independent of the basepoint and is
surjective onto the original cusp-form dual, hence also onto its quotient by
the original integral period lattice. Positive-determinant fractional linear
changes of variables give the genuine weight-two slash covariance.

These are finite divisors of analytic points. Passage to divisors of places
and descent through principal divisors require the separate algebraic-analytic
dictionary and the two Abel criteria.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.AbelPathMap

open UpperHalfPlane
open scoped MatrixGroups ModularForm

/-- Total coefficient of a finite integer divisor of analytic points. -/
def degree : (ℍ →₀ ℤ) →+ ℤ :=
  Finsupp.liftAddHom fun _ => AddMonoidHom.id ℤ

theorem degree_apply (c : ℍ →₀ ℤ) : degree c = c.sum fun _ n => n := by
  simp only [degree, Finsupp.liftAddHom_apply]
  rfl

@[simp] theorem degree_single (τ : ℍ) (n : ℤ) : degree (Finsupp.single τ n) = n := by
  simp [degree_apply]

/-- Actual finite divisors whose total coefficient is zero. -/
def degreeZero : AddSubgroup (ℍ →₀ ℤ) := degree.ker

@[simp] theorem mem_degreeZero (c : ℍ →₀ ℤ) :
    c ∈ degreeZero ↔ (c.sum fun _ n => n) = 0 := by
  change degree c = 0 ↔ _
  rw [degree_apply]

/-- The divisor consisting of the endpoint minus the starting point. -/
def twoPoint (τ₀ τ₁ : ℍ) : degreeZero :=
  ⟨Finsupp.single τ₁ 1 - Finsupp.single τ₀ 1, by
    change degree (Finsupp.single τ₁ 1 - Finsupp.single τ₀ 1) = 0
    simp⟩

variable (Γ : Subgroup SL(2, ℤ))

/-- The finite integer sum of original integrals from the standard point `I`. -/
def aj : (ℍ →₀ ℤ) →+ Module.Dual ℂ (CuspForm Γ 2) :=
  Finsupp.liftAddHom fun τ => zmultiplesHom _ (ModularCurve.periodAlongOf Γ I τ)

theorem aj_apply (c : ℍ →₀ ℤ) :
    aj Γ c = c.sum fun τ n => n • ModularCurve.periodAlongOf Γ I τ := by
  simp only [aj, Finsupp.liftAddHom_apply]
  rfl

@[simp] theorem aj_single (τ : ℍ) (n : ℤ) :
    aj Γ (Finsupp.single τ n) = n • ModularCurve.periodAlongOf Γ I τ := by
  simp [aj_apply]

theorem aj_mapDomain (g : ℍ → ℍ) (c : ℍ →₀ ℤ) :
    aj Γ (Finsupp.mapDomain g c) =
      c.sum fun τ n => n • ModularCurve.periodAlongOf Γ I (g τ) := by
  classical
  induction c using Finsupp.induction with
  | zero => simp
  | single_add a b f _ _ ih =>
    rw [Finsupp.mapDomain_add, map_add, Finsupp.mapDomain_single, aj_single, ih,
      Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [add_smul]),
      Finsupp.sum_single_index (by simp)]

theorem degree_mapDomain (g : ℍ → ℍ) (c : ℍ →₀ ℤ) :
    degree (Finsupp.mapDomain g c) = degree c := by
  simp only [degree_apply]
  exact Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)

/-- Restriction of the actual path-integral map to degree-zero divisors. -/
def ajDegreeZero : degreeZero →+ Module.Dual ℂ (CuspForm Γ 2) :=
  (aj Γ).comp degreeZero.subtype

theorem ajDegreeZero_apply (c : degreeZero) : ajDegreeZero Γ c = aj Γ c := rfl

/-- The same genuine degree-zero integral, reduced modulo the original periods. -/
def classMap : degreeZero →+
    Module.Dual ℂ (CuspForm Γ 2) ⧸ ModularCurve.periodLatticeOf Γ :=
  (ModularCurve.periodLatticeOf Γ).mkQ.toAddMonoidHom.comp (ajDegreeZero Γ)

theorem classMap_apply (c : degreeZero) :
    classMap Γ c = Submodule.Quotient.mk (aj Γ c) := rfl

variable [Γ.FiniteIndex]

theorem periodAlongOf_eq_sub (τ₀ τ₁ : ℍ) :
    ModularCurve.periodAlongOf Γ τ₀ τ₁ =
      ModularCurve.periodAlongOf Γ I τ₁ - ModularCurve.periodAlongOf Γ I τ₀ := by
  ext f
  simp only [LinearMap.sub_apply, PeriodPathGeneration.periodAlongOf_eq_prim_sub]
  ring

theorem ajDegreeZero_twoPoint (τ₀ τ₁ : ℍ) :
    ajDegreeZero Γ (twoPoint τ₀ τ₁) = ModularCurve.periodAlongOf Γ τ₀ τ₁ := by
  rw [ajDegreeZero_apply, twoPoint]
  simp only [map_sub, aj_single, one_smul]
  exact (periodAlongOf_eq_sub Γ τ₀ τ₁).symm

/-- The basepoint disappears for a divisor of degree zero. -/
theorem sum_periodAlong_eq_aj (c : degreeZero) (τ₀ : ℍ) :
    (c : ℍ →₀ ℤ).sum (fun τ n => n • ModularCurve.periodAlongOf Γ τ₀ τ) = aj Γ c := by
  classical
  rw [aj_apply]
  simp only [Finsupp.sum]
  rw [Finset.sum_congr rfl (fun τ _ => by rw [periodAlongOf_eq_sub Γ τ₀ τ, smul_sub]),
    Finset.sum_sub_distrib, ← Finset.sum_smul]
  have hc : (∑ τ ∈ (c : ℍ →₀ ℤ).support, (c : ℍ →₀ ℤ) τ) = 0 :=
    (mem_degreeZero c).mp c.property
  rw [hc, zero_smul, sub_zero]

/-- Jacobi inversion for actual integrals: finite degree-zero point divisors
map onto the entire complex dual. -/
theorem ajDegreeZero_surjective : Function.Surjective (ajDegreeZero Γ) := by
  apply AddMonoidHom.range_eq_top.mp
  apply top_unique
  rw [← PeriodPathGeneration.addSubgroupClosure_range_periodAlongOf_eq_top Γ]
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨⟨τ₀, τ₁⟩, rfl⟩
  exact ⟨twoPoint τ₀ τ₁, ajDegreeZero_twoPoint Γ τ₀ τ₁⟩

/-- The period quotient is also covered by actual degree-zero point divisors. -/
theorem classMap_surjective : Function.Surjective (classMap Γ) :=
  (Submodule.mkQ_surjective (ModularCurve.periodLatticeOf Γ)).comp
    (ajDegreeZero_surjective Γ)

/-- Change of variables for the original integral and the weight-two slash. -/
theorem periodAlongOf_slash (A : GL (Fin 2) ℝ) (hA : 0 < A.val.det)
    (f f' : CuspForm Γ 2)
    (h : (f' : ℍ → ℂ) = (f : ℍ → ℂ) ∣[(2 : ℤ)] A) (τ₀ τ₁ : ℍ) :
    ModularCurve.periodAlongOf Γ τ₀ τ₁ f' =
      ModularCurve.periodAlongOf Γ (A • τ₀) (A • τ₁) f := by
  obtain ⟨F, hF⟩ := ModularCurve.exists_hasEquivariantPrimitiveOf Γ f
  have hG (τ : ℍ) :
      HasDerivAt ((fun w : ℍ => F (A • w)) ∘ ofComplex) (f' τ) ↑τ := by
    rw [h]
    exact PeriodIntegralHecke.hasDerivAt_comp_smul hF.1 A hA τ
  rw [P2MW.S_ModularCurve_periodOf_apply_eq_sub_of_hasEquivariantPrimitiveOf.ModularCurve.PeriodFTCOf.periodAlongOf_eq_sub
      Γ f' hG,
    P2MW.S_ModularCurve_periodOf_apply_eq_sub_of_hasEquivariantPrimitiveOf.ModularCurve.PeriodFTCOf.periodAlongOf_eq_sub
      Γ f hF.1]

theorem periodAlongOf_smul_sub (A : GL (Fin 2) ℝ) (hA : 0 < A.val.det)
    (f f' : CuspForm Γ 2)
    (h : (f' : ℍ → ℂ) = (f : ℍ → ℂ) ∣[(2 : ℤ)] A) (τ : ℍ) :
    ModularCurve.periodAlongOf Γ I (A • τ) f -
        ModularCurve.periodAlongOf Γ I τ f' =
      ModularCurve.periodAlongOf Γ I (A • I) f := by
  rw [periodAlongOf_slash Γ A hA f f' h I τ, periodAlongOf_eq_sub Γ (A • I) (A • τ),
    LinearMap.sub_apply]
  ring

/-- Genuine slash covariance of the Abel integral of a degree-zero divisor. -/
theorem aj_mapDomain_smul_apply (A : GL (Fin 2) ℝ) (hA : 0 < A.val.det)
    (f f' : CuspForm Γ 2)
    (h : (f' : ℍ → ℂ) = (f : ℍ → ℂ) ∣[(2 : ℤ)] A)
    (c : ℍ →₀ ℤ) (hc : (c.sum fun _ n => n) = 0) :
    aj Γ (Finsupp.mapDomain (fun τ => A • τ) c) f = aj Γ c f' := by
  classical
  have key (τ : ℍ) : ModularCurve.periodAlongOf Γ I (A • τ) f =
      ModularCurve.periodAlongOf Γ I τ f' + ModularCurve.periodAlongOf Γ I (A • I) f := by
    have := periodAlongOf_smul_sub Γ A hA f f' h τ
    rw [sub_eq_iff_eq_add] at this
    rw [this, add_comm]
  rw [aj_mapDomain, aj_apply]
  simp only [Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply]
  rw [Finset.sum_congr rfl (fun τ _ => by rw [key τ, smul_add]), Finset.sum_add_distrib,
    ← Finset.sum_smul]
  have hc' : (∑ τ ∈ c.support, c τ) = 0 := hc
  rw [hc', zero_smul, add_zero]

/-- A finite slash sum has the sum of the pulled-back path integrals.
Only the sum is required to be a cusp form. -/
theorem periodAlongOf_apply_eq_sum {ι : Type*} [Fintype ι]
    (A : ι → GL (Fin 2) ℝ) (hA : ∀ i, 0 < (A i).val.det)
    (T : Module.End ℂ (CuspForm Γ 2))
    (hT : ∀ (f : CuspForm Γ 2) (z : ℍ),
      T f z = ∑ i, (((f : ℍ → ℂ) ∣[(2 : ℤ)] A i) z))
    (τ₀ τ₁ : ℍ) (f : CuspForm Γ 2) :
    ModularCurve.periodAlongOf Γ τ₀ τ₁ (T f) =
      ∑ i, ModularCurve.periodAlongOf Γ (A i • τ₀) (A i • τ₁) f := by
  obtain ⟨F, hF⟩ := ModularCurve.exists_hasEquivariantPrimitiveOf Γ f
  have hTF (τ : ℍ) :
      HasDerivAt ((fun w : ℍ => ∑ i, F (A i • w)) ∘ ofComplex) (T f τ) ↑τ := by
    rw [hT]
    exact PeriodIntegralHecke.hasDerivAt_sum_comp_smul hF.1 A hA τ
  calc
    ModularCurve.periodAlongOf Γ τ₀ τ₁ (T f) =
        (∑ i, F (A i • τ₁)) - ∑ i, F (A i • τ₀) :=
      P2MW.S_ModularCurve_periodOf_apply_eq_sub_of_hasEquivariantPrimitiveOf.ModularCurve.PeriodFTCOf.periodAlongOf_eq_sub
        Γ (T f) hTF τ₀ τ₁
    _ = ∑ i, (F (A i • τ₁) - F (A i • τ₀)) := by rw [Finset.sum_sub_distrib]
    _ = ∑ i, ModularCurve.periodAlongOf Γ (A i • τ₀) (A i • τ₁) f := by
      apply Finset.sum_congr rfl
      intro i _
      exact (P2MW.S_ModularCurve_periodOf_apply_eq_sub_of_hasEquivariantPrimitiveOf.ModularCurve.PeriodFTCOf.periodAlongOf_eq_sub
        Γ f hF.1 (A i • τ₀) (A i • τ₁)).symm

/-- Covariance for an entire Hecke-type finite slash sum. No individual slash
term is assumed to lie in the original cusp space. -/
theorem aj_sum_mapDomain_eq {ι : Type*} [Fintype ι]
    (A : ι → GL (Fin 2) ℝ) (hA : ∀ i, 0 < (A i).val.det)
    (T : Module.End ℂ (CuspForm Γ 2))
    (hT : ∀ (f : CuspForm Γ 2) (z : ℍ),
      T f z = ∑ i, (((f : ℍ → ℂ) ∣[(2 : ℤ)] A i) z))
    (c : ℍ →₀ ℤ) (hc : (c.sum fun _ n => n) = 0) :
    aj Γ (∑ i, Finsupp.mapDomain (fun τ => A i • τ) c) = (aj Γ c) ∘ₗ T := by
  classical
  ext f
  change (aj Γ (∑ i, Finsupp.mapDomain (fun τ => A i • τ) c)) f = aj Γ c (T f)
  have hc' : (∑ τ ∈ c.support, c τ) = 0 := hc
  have hterm (i : ι) :
      aj Γ (Finsupp.mapDomain (fun τ => A i • τ) c) f =
        c.sum (fun τ n => n • ModularCurve.periodAlongOf Γ (A i • I) (A i • τ) f) := by
    rw [aj_mapDomain]
    simp only [Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply]
    have hsum :
        (∑ τ ∈ c.support, c τ • ModularCurve.periodAlongOf Γ (A i • I) (A i • τ) f) =
          ∑ τ ∈ c.support, c τ •
            (ModularCurve.periodAlongOf Γ I (A i • τ) f -
              ModularCurve.periodAlongOf Γ I (A i • I) f) := by
      apply Finset.sum_congr rfl
      intro τ _
      rw [periodAlongOf_eq_sub Γ (A i • I) (A i • τ), LinearMap.sub_apply]
    rw [hsum]
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hc', zero_smul, sub_zero]
  calc
    (aj Γ (∑ i, Finsupp.mapDomain (fun τ => A i • τ) c)) f =
        ∑ i, aj Γ (Finsupp.mapDomain (fun τ => A i • τ) c) f := by
      rw [map_sum, LinearMap.sum_apply]
    _ = ∑ i, c.sum (fun τ n => n • ModularCurve.periodAlongOf Γ (A i • I) (A i • τ) f) :=
      Finset.sum_congr rfl (fun i _ => hterm i)
    _ = c.sum (fun τ n => n • ∑ i, ModularCurve.periodAlongOf Γ (A i • I) (A i • τ) f) := by
      simp only [Finsupp.sum, Finset.smul_sum]
      rw [Finset.sum_comm]
    _ = c.sum (fun τ n => n • ModularCurve.periodAlongOf Γ I τ (T f)) := by
      apply Finset.sum_congr rfl
      intro τ _
      exact congrArg (fun z : ℂ => c τ • z)
        (periodAlongOf_apply_eq_sum Γ A hA T hT I τ f).symm
    _ = aj Γ c (T f) := by
      rw [aj_apply]
      simp only [Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply]

/-- Two representatives of the same modular orbit differ by their genuine
integral period, at every starting point. -/
theorem ajDegreeZero_orbit (γ : Γ) (τ : ℍ) :
    ajDegreeZero Γ (twoPoint τ ((γ : SL(2, ℤ)) • τ)) = ModularCurve.periodOf Γ γ := by
  rw [ajDegreeZero_twoPoint]
  ext f
  obtain ⟨F, hF⟩ := ModularCurve.exists_hasEquivariantPrimitiveOf Γ f
  rw [P2MW.S_ModularCurve_periodOf_apply_eq_sub_of_hasEquivariantPrimitiveOf.ModularCurve.PeriodFTCOf.periodAlongOf_eq_sub
      Γ f hF.1,
    ModularCurve.periodOf_apply_eq_sub_of_hasEquivariantPrimitiveOf Γ f hF]
  exact (hF.2.2.1.sub_eq_period γ τ).trans
    (hF.2.2.1.sub_eq_period γ I).symm

theorem classMap_orbit (γ : Γ) (τ : ℍ) :
    classMap Γ (twoPoint τ ((γ : SL(2, ℤ)) • τ)) = 0 := by
  change Submodule.Quotient.mk
    (ajDegreeZero Γ (twoPoint τ ((γ : SL(2, ℤ)) • τ))) = (0 : _ ⧸ _)
  rw [ajDegreeZero_orbit]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (ModularCurve.periodOf_mem_periodLatticeOf Γ γ)

end IntervalsTuran.OriginalProof.Section2.AbelPathMap
