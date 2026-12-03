/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
-/

module

public import IntervalsTuran.OriginalProof.Section2.QExpansionHeckePointFormula
public import IntervalsTuran.OriginalProof.Section2.ActualAnalyticHecke
public import IntervalsTuran.OriginalProof.Section2.QExpansionPicardAbelMap

@[expose] public section

/-! # Hecke equivariance of the original Picard-to-period map

The literal native point formula identifies the algebraic correspondence with
the actual analytic orbit-divisor operator. The proven surjectivity of orbit
divisors onto Pic0 then descends equivariance to the actual algebraic Abel map.
-/

set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.AnalyticOrbitPicard

open UpperHalfPlane ModularCurve AlgebraicCurve
open scoped MatrixGroups

variable (N : ℕ) [NeZero N] (p : ℕ) [Fact p.Prime] (hNp : p.Coprime N)
variable (D : ComplexPlaceDictionaryOf (CohCarrier.GammaH N ⊤) (xHFunctionField N ⊤))

local notation "Γ" => CohCarrier.GammaH N ⊤
local notation "CF" => laurentBaseChange ℂ (xHFunctionField N ⊤)

local instance : IsCurveOver ℂ CF :=
  JacobianBaseChange.complex_xHFunctionField_isCurveOver N ⊤

include hNp in
theorem divisorHecke_single_eq_toDivisor_atPoint (τ : ℍ) :
    HeckeCorrespondence.divisorHecke ℂ N ⊤ p (Finsupp.single (D.pt τ) 1) =
      toDivisor N ⊤ D (ActualAnalyticHecke.atPoint N p τ) := by
  classical
  rw [ActualAnalyticHecke.atPoint, map_sum, Fintype.sum_option]
  simp only [toDivisor_single, toPlace_point]
  rw [HeckeCorrespondence.divisorHecke_single_pt_top N p hNp D τ,
    ← Fin.sum_univ_eq_sum_range]
  simp only [HeckePeriodCosets.representative,
    ← HeckeNormalization.heckeMatrix_eq_lpsHeckeUpperGL,
    ← HeckeNormalization.heckeDiagMatrix_eq_lpsHeckeUpperGL]
  exact add_comm _ _

/-- The true place correspondence agrees with the true modular-orbit operator
on every finite divisor, retaining coincident-point multiplicities. -/
theorem toDivisor_hecke (c : AnalyticOrbitDivisors.Divisor Γ) :
    toDivisor N ⊤ D (ActualAnalyticHecke.hecke N p hNp c) =
      HeckeCorrespondence.divisorHecke ℂ N ⊤ p (toDivisor N ⊤ D c) := by
  induction c using Finsupp.induction with
  | zero => simp
  | single_add x n c _ _ ih =>
    rw [map_add, map_add, map_add, map_add, ih]
    congr 1
    obtain ⟨τ, rfl⟩ := AnalyticOrbitDivisors.point_surjective Γ x
    rw [ActualAnalyticHecke.hecke_single, ActualAnalyticHecke.atOrbit_point,
      map_zsmul, ← divisorHecke_single_eq_toDivisor_atPoint N p hNp D,
      toDivisor_single, toPlace_point, ← map_zsmul]
    congr 1
    simp

/-- The actual map from orbit divisors to the original Picard group is Hecke
equivariant, with both operators supplied by their original constructions. -/
theorem toPic0_hecke (c : AnalyticOrbitDivisors.degreeZero Γ) :
    toPic0 N ⊤ D (ActualAnalyticHecke.heckeDegreeZero N p hNp c) =
      HeckeCorrespondence.pic0Hecke ℂ N ⊤ p (toPic0 N ⊤ D c) := by
  change Pic0.mk (toDegreeZero N ⊤ D (ActualAnalyticHecke.heckeDegreeZero N p hNp c)) =
    HeckeCorrespondence.pic0Hecke ℂ N ⊤ p (Pic0.mk (toDegreeZero N ⊤ D c))
  rw [HeckeCorrespondence.pic0Hecke_mk]
  congr 1
  apply Subtype.ext
  exact toDivisor_hecke N p hNp D c

/-- Genuine algebraic Abel integration intertwines the actual Hecke action
with the original action on the period quotient. -/
theorem toPeriod_hecke (x : Pic0 ℂ CF) :
    toPeriod N ⊤ D (HeckeCorrespondence.pic0Hecke ℂ N ⊤ p x) =
      ActualPeriodTateComparison.quotientHeckeEnd N p hNp (toPeriod N ⊤ D x) := by
  obtain ⟨c, rfl⟩ := toPic0_surjective N ⊤ D x
  rw [← toPic0_hecke N p hNp D, toPeriod_toPic0, toPeriod_toPic0]
  exact ActualAnalyticHecke.abel_heckeDegreeZero N p hNp c

/-- The same concrete equivariance is respected by the actual Tate functor. -/
theorem toPeriod_tateMap_hecke (r : ℕ) [Fact r.Prime] (x : TateModule r (Pic0 ℂ CF)) :
    TateTorusComparison.tateMap r (toPeriod N ⊤ D)
        (TateTorusComparison.tateMap r (HeckeCorrespondence.pic0Hecke ℂ N ⊤ p) x) =
      TateTorusComparison.tateMap r (ActualPeriodTateComparison.quotientHeckeEnd N p hNp)
        (TateTorusComparison.tateMap r (toPeriod N ⊤ D) x) :=
  TateTorusComparison.tateMap_naturality (p := r) (toPeriod N ⊤ D)
    (HeckeCorrespondence.pic0Hecke ℂ N ⊤ p)
    (ActualPeriodTateComparison.quotientHeckeEnd N p hNp)
    (toPeriod_hecke N p hNp D) x

end IntervalsTuran.OriginalProof.Section2.AnalyticOrbitPicard
