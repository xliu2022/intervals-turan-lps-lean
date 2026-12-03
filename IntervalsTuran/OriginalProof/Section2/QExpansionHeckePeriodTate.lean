/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.QExpansionHeckeOrbitCompatibility

/-! # The genuine Picard-to-period Tate map and its Hecke action

The concrete algebraic Abel map, its proved Hecke equivariance, and the
unconditional period-lattice Tate comparison give a map from the native
Picard Tate module to the original integral periods. This construction does
not assume injectivity of the Abel map or a Jacobian comparison isomorphism.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups TensorProduct

namespace IntervalsTuran.OriginalProof.Section2.AnalyticOrbitPicard

open ModularCurve AlgebraicCurve

variable (N : ℕ) [NeZero N]
variable (D : ComplexPlaceDictionaryOf (CohCarrier.GammaH N ⊤) (xHFunctionField N ⊤))
variable (r : ℕ) [Fact r.Prime]

local notation "Γ" => CohCarrier.GammaH N ⊤
local notation "CF" => laurentBaseChange ℂ (xHFunctionField N ⊤)
local notation "Λ" => ModularCurve.periodLatticeOf Γ

def pic0TateToPeriodLattice : TateModule r (Pic0 ℂ CF) →ₗ[ℤ_[r]] ℤ_[r] ⊗[ℤ] Λ :=
  (ActualPeriodTateComparison.equiv N r).toLinearMap.comp
    (TateTorusComparison.tateMap r (toPeriod N ⊤ D))

theorem pic0TateToPeriodLattice_hecke (p : ℕ) [Fact p.Prime] (hNp : p.Coprime N)
    (x : TateModule r (Pic0 ℂ CF)) :
    pic0TateToPeriodLattice N D r
        (TateTorusComparison.tateMap r (HeckeCorrespondence.pic0Hecke ℂ N ⊤ p) x) =
      (ActualHeckePeriodLattice.heckeEnd N p hNp).baseChange ℤ_[r]
        (pic0TateToPeriodLattice N D r x) := by
  change ActualPeriodTateComparison.equiv N r
      (TateTorusComparison.tateMap r (toPeriod N ⊤ D)
        (TateTorusComparison.tateMap r (HeckeCorrespondence.pic0Hecke ℂ N ⊤ p) x)) = _
  rw [toPeriod_tateMap_hecke N p hNp D]
  exact ActualPeriodTateComparison.equiv_hecke N p hNp r
    (TateTorusComparison.tateMap r (toPeriod N ⊤ D) x)

/-- The canonical dictionary supplies a definite map on the original field. -/
def actualPic0TateToPeriodLattice : TateModule r (Pic0 ℂ CF) →ₗ[ℤ_[r]] ℤ_[r] ⊗[ℤ] Λ :=
  pic0TateToPeriodLattice N (complexPlaceDictionaryH N ⊤) r

theorem actualPic0TateToPeriodLattice_hecke (p : ℕ) [Fact p.Prime] (hNp : p.Coprime N)
    (x : TateModule r (Pic0 ℂ CF)) :
    actualPic0TateToPeriodLattice N r
        (TateTorusComparison.tateMap r (HeckeCorrespondence.pic0Hecke ℂ N ⊤ p) x) =
      (ActualHeckePeriodLattice.heckeEnd N p hNp).baseChange ℤ_[r]
        (actualPic0TateToPeriodLattice N r x) :=
  pic0TateToPeriodLattice_hecke N (complexPlaceDictionaryH N ⊤) r p hNp x

end IntervalsTuran.OriginalProof.Section2.AnalyticOrbitPicard
