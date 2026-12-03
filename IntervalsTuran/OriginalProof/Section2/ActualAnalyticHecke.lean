/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.AnalyticOrbitDivisors
public import IntervalsTuran.OriginalProof.Section2.ActualPeriodTateComparison

@[expose] public section

/-!
# The actual Hecke correspondence on modular orbit divisors

For a good prime, the determinant-p matrices define a genuine endomorphism of
finite divisors on Γ₀(N)\ℍ. The proven right-coset permutation makes this
definition independent of the point representative. Its degree is p+1 and
its restriction to degree zero intertwines the actual Abel map with the
already constructed Hecke operator on the original period quotient.

This is the analytic orbit-divisor correspondence. Identifying it with the
algebraic place push-pull still requires the algebraic-analytic dictionary.
-/

set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.ActualAnalyticHecke

open UpperHalfPlane AnalyticOrbitDivisors
open scoped MatrixGroups ModularForm

variable (N p : ℕ) [Fact p.Prime] (hNp : p.Coprime N)

local notation "Γ" => CohCarrier.GammaH N ⊤
local notation "R" => HeckePeriodCosets.representative p

/-- The p+1 actual images, with multiplicity retained when orbits coincide. -/
def atPoint (τ : ℍ) : Divisor Γ :=
  ∑ i : Option (Fin p), Finsupp.single (point Γ (R i • τ)) 1

include hNp in
set_option maxHeartbeats 800000 in
/-- The finite sum does not depend on the representative of the modular orbit. -/
theorem atPoint_smul (γ : Γ) (τ : ℍ) :
    atPoint N p ((γ : SL(2, ℤ)) • τ) = atPoint N p τ := by
  obtain ⟨σ, δ, hfactor⟩ := HeckePeriodCosets.exists_right_factors N p hNp γ
  have hact (i : Option (Fin p)) :
      R i • ((γ : SL(2, ℤ)) • τ) = (δ i : SL(2, ℤ)) • (R (σ i) • τ) := by
    exact (mul_smul (R i) (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℤ))) τ).symm.trans
      ((congrArg (fun g : GL (Fin 2) ℝ => g • τ) (hfactor i)).trans
        (mul_smul (Matrix.SpecialLinearGroup.mapGL ℝ (δ i : SL(2, ℤ))) (R (σ i)) τ))
  calc
    atPoint N p ((γ : SL(2, ℤ)) • τ) =
        ∑ i : Option (Fin p), Finsupp.single (point Γ (R (σ i) • τ)) 1 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hact, point_smul]
    _ = atPoint N p τ := by
      unfold atPoint
      exact Equiv.sum_comp σ (fun i => Finsupp.single (point Γ (R i • τ)) (1 : ℤ))

def atOrbit : Point Γ → Divisor Γ :=
  Quotient.lift (atPoint N p) (by
    intro a b h
    obtain ⟨γ, hγ⟩ := h
    rw [← hγ]
    exact atPoint_smul N p hNp γ b)

@[simp] theorem atOrbit_point (τ : ℍ) :
    atOrbit N p hNp (point Γ τ) = atPoint N p τ := rfl

/-- Hecke acting on the free abelian group of genuine modular orbits. -/
def hecke : Divisor Γ →+ Divisor Γ :=
  Finsupp.liftAddHom fun x => zmultiplesHom _ (atOrbit N p hNp x)

@[simp] theorem hecke_single (x : Point Γ) (n : ℤ) :
    hecke N p hNp (Finsupp.single x n) = n • atOrbit N p hNp x := by
  simp [hecke]

@[simp] theorem degree_atPoint (τ : ℍ) :
    degree Γ (atPoint N p τ) = (p + 1 : ℕ) := by
  simp [atPoint, add_comm]

theorem degree_atOrbit (x : Point Γ) :
    degree Γ (atOrbit N p hNp x) = (p + 1 : ℕ) := by
  obtain ⟨τ, rfl⟩ := point_surjective Γ x
  exact degree_atPoint N p τ

/-- The same p+1 matrices acting before taking modular orbits. -/
def rawHecke : (ℍ →₀ ℤ) →+ (ℍ →₀ ℤ) :=
  ∑ i : Option (Fin p), Finsupp.mapDomain.addMonoidHom (fun τ : ℍ => R i • τ)

theorem rawHecke_apply (c : ℍ →₀ ℤ) :
    rawHecke p c = ∑ i : Option (Fin p), Finsupp.mapDomain (fun τ : ℍ => R i • τ) c := by
  rw [rawHecke, AddMonoidHom.finsetSum_apply]
  rfl

theorem hecke_project (c : ℍ →₀ ℤ) :
    hecke N p hNp (project Γ c) = project Γ (rawHecke p c) := by
  induction c using Finsupp.induction with
  | zero => simp
  | single_add a b f _ _ ih =>
    rw [map_add, map_add, map_add, map_add, ih]
    congr 1
    rw [project_single, hecke_single, atOrbit_point, rawHecke_apply, map_sum]
    simp only [Finsupp.mapDomain_single, project_single, atPoint, Finset.smul_sum,
      Finsupp.smul_single, smul_eq_mul, mul_one]

theorem degree_rawHecke (c : ℍ →₀ ℤ) :
    AbelPathMap.degree (rawHecke p c) = (p + 1 : ℕ) • AbelPathMap.degree c := by
  rw [rawHecke_apply, map_sum]
  simp only [AbelPathMap.degree_mapDomain]
  simp

/-- The actual correspondence has degree p+1, with all orbit multiplicities. -/
theorem degree_hecke (D : Divisor Γ) :
    degree Γ (hecke N p hNp D) = (p + 1 : ℕ) • degree Γ D := by
  obtain ⟨c, rfl⟩ := project_surjective Γ D
  rw [hecke_project, degree_project, degree_rawHecke, degree_project]

def heckeDegreeZero : degreeZero Γ →+ degreeZero Γ :=
  ((hecke N p hNp).domRestrict (degreeZero Γ)).codRestrict _ (fun D => by
    change degree Γ (hecke N p hNp D) = 0
    rw [degree_hecke, D.2, smul_zero])

@[simp] theorem coe_heckeDegreeZero (D : degreeZero Γ) :
    (heckeDegreeZero N p hNp D : Divisor Γ) = hecke N p hNp D := rfl

variable [NeZero N]

/-- Actual Abel-Hecke compatibility on degree-zero modular orbit divisors. -/
theorem abel_heckeDegreeZero (D : degreeZero Γ) :
    abel Γ (heckeDegreeZero N p hNp D) =
      ActualPeriodTateComparison.quotientHeckeEnd N p hNp (abel Γ D) := by
  obtain ⟨c, rfl⟩ := projectDegreeZero_surjective Γ D
  change periodMap Γ (hecke N p hNp (project Γ c)) =
    ActualPeriodTateComparison.quotientHeckeEnd N p hNp (periodMap Γ (project Γ c))
  rw [hecke_project, periodMap_project, periodMap_project,
    ActualPeriodTateComparison.quotientHeckeEnd_mk]
  congr 1
  rw [rawHecke_apply]
  exact AbelPathMap.aj_sum_mapDomain_eq Γ R (HeckePeriodCosets.determinant_pos p) _
    (HeckePeriodCosets.heckeTLinH_apply_eq_sum N p hNp) c
    ((AbelPathMap.mem_degreeZero c).mp c.2)

/-- In particular, the kernel of the actual orbit-divisor Abel map is Hecke stable. -/
theorem heckeDegreeZero_mem_abel_ker {D : degreeZero Γ} (hD : D ∈ (abel Γ).ker) :
    heckeDegreeZero N p hNp D ∈ (abel Γ).ker := by
  change abel Γ (heckeDegreeZero N p hNp D) = 0
  rw [abel_heckeDegreeZero, show abel Γ D = 0 from hD, map_zero]

end IntervalsTuran.OriginalProof.Section2.ActualAnalyticHecke
