/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.AnalyticOrbitPicard
public import IntervalsTuran.OriginalProof.Section2.QExpansionAbelNecessity
public import IntervalsTuran.OriginalProof.Section2.QExpansionInteriorPlaceSurjectivity
public import IntervalsTuran.OriginalProof.Section2.PlaceApproximation

/-! # The genuine Picard-to-period Abel map

Strong approximation moves every actual divisor class away from the finite
set of poles of j. Interior coverage lifts that representative to analytic
orbits. The proved principal-divisor Abel theorem then descends the analytic
period map to the actual original Picard quotient. The resulting map is
surjective. Injectivity is the separate converse Abel theorem.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2

open AlgebraicCurve UpperHalfPlane ModularCurve
open scoped MatrixGroups

namespace AlgebraicCurve.Pic0

/-- Strong approximation moves a degree-zero divisor class away from any
prescribed finite set of actual places. -/
theorem exists_representative_away
    {K F : Type*} [Field K] [Field F] [Algebra K F] [HasPrincipalDivisors K F]
    (x : Pic0 K F) (S : Finset (Place K F)) :
    ∃ E : Divisor.degZero (K := K) (F := F), mk E = x ∧ ∀ v ∈ S, (E : Divisor K F) v = 0 := by
  classical
  obtain ⟨D, rfl⟩ := mk_surjective x
  obtain ⟨f, hf, hford⟩ := Place.exists_forall_ord_eq S (fun v => -(D : Divisor K F) v)
  obtain ⟨P, hP, hdegP⟩ := HasPrincipalDivisors.exists_divisor (K := K) f hf
  let P₀ : Divisor.degZero (K := K) (F := F) := ⟨P, hdegP⟩
  have hPzero : mk P₀ = 0 := (mk_eq_zero_iff P₀).2 ⟨f, hf, hP⟩
  refine ⟨D + P₀, by rw [mk_add, hPzero, add_zero], ?_⟩
  intro v hv
  change (D : Divisor K F) v + P v = 0
  rw [hP, hford v hv, add_neg_cancel]

end AlgebraicCurve.Pic0

namespace AnalyticOrbitPicard

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
local notation "ΓH" => CohCarrier.GammaH M H
local notation "CF" => laurentBaseChange ℂ (xHFunctionField M H)
local instance : IsCurveOver ℂ CF := JacobianBaseChange.complex_xHFunctionField_isCurveOver M H
local instance : (CohCarrier.GammaH M H).FiniteIndex := Subgroup.finiteIndex_of_le (Gamma1_le_GammaH M H)

variable (D : ComplexPlaceDictionaryOf (CohCarrier.GammaH M H) (xHFunctionField M H))
include D

/-- Distinct genuine modular orbits give distinct places of the original field. -/
theorem toPlace_injective : Function.Injective (toPlace M H D) := by
  intro x y
  refine Quotient.inductionOn₂ x y ?_
  intro a b h
  exact (AbelNecessityHAssembly.fibre_iff D a b).1 h

/-- The range of the actual point map is exactly the locus where j is regular. -/
theorem mem_range_toPlace_iff (P : Place ℂ CF) :
    P ∈ Set.range (toPlace M H D) ↔ AbelNecessityHAssembly.jH M H ∈ P.toValuationSubring := by
  constructor
  · rintro ⟨x, rfl⟩
    refine Quotient.inductionOn x ?_
    intro τ
    exact AbelNecessityHAssembly.jH_mem_pt D τ
  · intro hP
    obtain ⟨τ, hτ⟩ := ComplexPlaceDictionaryOf.exists_pt_eq_of_mem ΓH
      (translation_mem_GammaH M H) (xHFunctionField M H) rfl D P
      (AbelNecessityHAssembly.jH M H) (AbelNecessityHAssembly.coe_jH M H) hP
    exact ⟨AnalyticOrbitDivisors.point ΓH τ, hτ⟩

/-- Every original Picard class has an interior orbit divisor representative. -/
theorem toPic0_surjective : Function.Surjective (toPic0 M H D) := by
  classical
  intro x
  let j : CF := AbelNecessityHAssembly.jH M H
  have hj0 : j ≠ 0 := by
    intro h
    apply jqModC_ne_zero ℂ
    rw [← AbelNecessityHAssembly.coe_jH M H]
    exact congrArg Subtype.val h
  let S := (finite_setOf_ord_ne_zero_of_hasPrincipalDivisors (K := ℂ) j).toFinset
  obtain ⟨E, hEx, hE⟩ := Pic0.exists_representative_away x S
  have hlift : (E : Divisor ℂ CF) ∈ Set.range (Finsupp.mapDomain (toPlace M H D)) := by
    apply (Finsupp.mem_range_mapDomain_iff (toPlace M H D) (toPlace_injective M H D) (E : Divisor ℂ CF)).2
    intro P hP
    have hnot : j ∉ P.toValuationSubring := by
      simpa only [mem_range_toPlace_iff] using hP
    have hord : P.ord j ≠ 0 := by
      intro he
      exact hnot (P.mem_of_ord_nonneg hj0 he.ge)
    exact hE P (by simpa only [S, Set.Finite.mem_toFinset, Set.mem_setOf_eq] using hord)
  obtain ⟨c, hc⟩ := hlift
  have hcdeg : c ∈ AnalyticOrbitDivisors.degreeZero ΓH := by
    change AnalyticOrbitDivisors.degree ΓH c = 0
    rw [← degree_toDivisor M H D]
    change Divisor.degree (Finsupp.mapDomain (toPlace M H D) c) = 0
    rw [hc]
    exact E.2
  refine ⟨⟨c, hcdeg⟩, ?_⟩
  change Pic0.mk (toDegreeZero M H D ⟨c, hcdeg⟩) = x
  rw [show toDegreeZero M H D ⟨c, hcdeg⟩ = E from Subtype.ext hc, hEx]

/-- The genuine algebraic principal kernel is killed by the original periods. -/
theorem ker_toPic0_le_ker_abel :
    (toPic0 M H D).ker ≤ (AnalyticOrbitDivisors.abel ΓH).ker := by
  intro c hc
  obtain ⟨a, rfl⟩ := AnalyticOrbitDivisors.projectDegreeZero_surjective ΓH c
  have hp := (toPic0_eq_zero_iff M H D (AnalyticOrbitDivisors.projectDegreeZero ΓH a)).1 hc
  change (toDivisor M H D (AnalyticOrbitDivisors.project ΓH a)).IsPrincipal at hp
  rw [toDivisor_project] at hp
  change AnalyticOrbitDivisors.abel ΓH (AnalyticOrbitDivisors.projectDegreeZero ΓH a) = 0
  rw [AnalyticOrbitDivisors.abel_projectDegreeZero, AbelPathMap.classMap_apply,
    Submodule.Quotient.mk_eq_zero, AbelPathMap.aj_apply]
  exact ComplexPlaceDictionaryOf.abelJacobi_mem_periodLatticeOf_gammaH_of_isPrincipal M H D a hp

/-- Abel integration descended to the actual original algebraic Picard group. -/
def toPeriod : Pic0 ℂ CF →+ AnalyticOrbitDivisors.PeriodQuotient ΓH :=
  (toPic0 M H D).liftOfSurjective (toPic0_surjective M H D)
    ⟨AnalyticOrbitDivisors.abel ΓH, ker_toPic0_le_ker_abel M H D⟩

@[simp] theorem toPeriod_toPic0 (c : AnalyticOrbitDivisors.degreeZero ΓH) :
    toPeriod M H D (toPic0 M H D c) = AnalyticOrbitDivisors.abel ΓH c := by
  exact AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ c

/-- The genuine Picard-to-period map reaches every original period class. -/
theorem toPeriod_surjective : Function.Surjective (toPeriod M H D) := by
  intro x
  obtain ⟨c, hc⟩ := AnalyticOrbitDivisors.abel_surjective ΓH x
  exact ⟨toPic0 M H D c, (toPeriod_toPic0 M H D c).trans hc⟩

/-- The same actual Abel map on the original named complex Jacobian carrier. -/
def jhcToPeriod : JHC M H ℂ →+ AnalyticOrbitDivisors.PeriodQuotient ΓH :=
  (toPeriod M H D).comp (JacobianBaseChange.complexPic0EquivJHC M H).symm.toAddMonoidHom

@[simp] theorem jhcToPeriod_toJHC (c : AnalyticOrbitDivisors.degreeZero ΓH) :
    jhcToPeriod M H D (toJHC M H D c) = AnalyticOrbitDivisors.abel ΓH c := by
  simp [jhcToPeriod, toJHC]

theorem jhcToPeriod_surjective : Function.Surjective (jhcToPeriod M H D) :=
  (toPeriod_surjective M H D).comp (JacobianBaseChange.complexPic0EquivJHC M H).symm.surjective

end AnalyticOrbitPicard

end IntervalsTuran.OriginalProof.Section2
