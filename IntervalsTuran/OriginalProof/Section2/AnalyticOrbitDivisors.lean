/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.AbelPathMap

/-!
# Divisors of genuine modular orbits and their period classes

These are finite divisors on the actual quotient of the upper half-plane by
the given modular group. The period integral is independent of the chosen
representative modulo the original integral period lattice. Every degree-zero
orbit divisor has a degree-zero point-divisor lift, and the induced Abel map
onto the period quotient is surjective.

No identification with algebraic places or the Picard group is assumed here.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.AnalyticOrbitDivisors

open UpperHalfPlane
open scoped MatrixGroups

variable (Γ : Subgroup SL(2, ℤ))

abbrev Point := MulAction.orbitRel.Quotient Γ ℍ

def point (τ : ℍ) : Point Γ := Quotient.mk (MulAction.orbitRel Γ ℍ) τ

@[simp] theorem point_smul (γ : Γ) (τ : ℍ) :
    point Γ ((γ : SL(2, ℤ)) • τ) = point Γ τ := by
  exact Quotient.sound ⟨γ, rfl⟩

theorem point_surjective : Function.Surjective (point Γ) := Quotient.mk_surjective

abbrev Divisor := Point Γ →₀ ℤ

def project : (ℍ →₀ ℤ) →+ Divisor Γ := Finsupp.mapDomain.addMonoidHom (point Γ)

@[simp] theorem project_single (τ : ℍ) (n : ℤ) :
    project Γ (Finsupp.single τ n) = Finsupp.single (point Γ τ) n :=
  Finsupp.mapDomain_single

theorem project_surjective : Function.Surjective (project Γ) :=
  Finsupp.mapDomain_surjective (point_surjective Γ)

def degree : Divisor Γ →+ ℤ := Finsupp.liftAddHom fun _ => AddMonoidHom.id ℤ

@[simp] theorem degree_single (x : Point Γ) (n : ℤ) :
    degree Γ (Finsupp.single x n) = n := by simp [degree]

theorem degree_project (c : ℍ →₀ ℤ) : degree Γ (project Γ c) = AbelPathMap.degree c := by
  induction c using Finsupp.induction with
  | zero => simp
  | single_add a b f _ _ ih => simp only [map_add, project_single, degree_single,
      AbelPathMap.degree_single, ih]

def degreeZero : AddSubgroup (Divisor Γ) := (degree Γ).ker

@[simp] theorem mem_degreeZero (D : Divisor Γ) : D ∈ degreeZero Γ ↔ degree Γ D = 0 := Iff.rfl

def projectDegreeZero : AbelPathMap.degreeZero →+ degreeZero Γ :=
  ((project Γ).domRestrict AbelPathMap.degreeZero).codRestrict _ (fun c => by
    change degree Γ (project Γ c) = 0
    rw [degree_project]
    exact c.2)

@[simp] theorem coe_projectDegreeZero (c : AbelPathMap.degreeZero) :
    (projectDegreeZero Γ c : Divisor Γ) = project Γ c := rfl

theorem projectDegreeZero_surjective : Function.Surjective (projectDegreeZero Γ) := by
  intro D
  obtain ⟨c, hc⟩ := project_surjective Γ D
  have hdeg : c ∈ AbelPathMap.degreeZero := by
    change AbelPathMap.degree c = 0
    rw [← degree_project Γ c, hc]
    exact D.2
  exact ⟨⟨c, hdeg⟩, Subtype.ext hc⟩

abbrev PeriodQuotient :=
  Module.Dual ℂ (CuspForm Γ 2) ⧸ ModularCurve.periodLatticeOf Γ

variable [Γ.FiniteIndex]

def pointIntegral (τ : ℍ) : PeriodQuotient Γ :=
  Submodule.Quotient.mk (ModularCurve.periodAlongOf Γ I τ)

theorem pointIntegral_smul (γ : Γ) (τ : ℍ) :
    pointIntegral Γ ((γ : SL(2, ℤ)) • τ) = pointIntegral Γ τ := by
  apply sub_eq_zero.mp
  have h := AbelPathMap.classMap_orbit Γ γ τ
  simpa [AbelPathMap.classMap_apply, AbelPathMap.twoPoint, pointIntegral] using h

def pointPeriod : Point Γ → PeriodQuotient Γ :=
  Quotient.lift (pointIntegral Γ) (by
    intro a b h
    obtain ⟨γ, hγ⟩ := h
    rw [← hγ]
    exact pointIntegral_smul Γ γ b)

@[simp] theorem pointPeriod_point (τ : ℍ) :
    pointPeriod Γ (point Γ τ) = pointIntegral Γ τ := rfl

def periodMap : Divisor Γ →+ PeriodQuotient Γ :=
  Finsupp.liftAddHom fun x => zmultiplesHom _ (pointPeriod Γ x)

@[simp] theorem periodMap_single (x : Point Γ) (n : ℤ) :
    periodMap Γ (Finsupp.single x n) = n • pointPeriod Γ x := by simp [periodMap]

theorem periodMap_project (c : ℍ →₀ ℤ) :
    periodMap Γ (project Γ c) = Submodule.Quotient.mk (AbelPathMap.aj Γ c) := by
  induction c using Finsupp.induction with
  | zero => simp
  | single_add a b f _ _ ih =>
    simp only [map_add, project_single, periodMap_single, pointPeriod_point, ih,
      AbelPathMap.aj_single, pointIntegral]
    rfl

def abel : degreeZero Γ →+ PeriodQuotient Γ :=
  (periodMap Γ).comp (degreeZero Γ).subtype

@[simp] theorem abel_projectDegreeZero (c : AbelPathMap.degreeZero) :
    abel Γ (projectDegreeZero Γ c) = AbelPathMap.classMap Γ c :=
  periodMap_project Γ c

theorem abel_surjective : Function.Surjective (abel Γ) := by
  intro x
  obtain ⟨c, hc⟩ := AbelPathMap.classMap_surjective Γ x
  exact ⟨projectDegreeZero Γ c, (abel_projectDegreeZero Γ c).trans hc⟩

end IntervalsTuran.OriginalProof.Section2.AnalyticOrbitDivisors
