/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
-/

module

public import IntervalsTuran.OriginalProof.Section2.QExpansionPicardPeriodTateEquiv
public import IntervalsTuran.OriginalProof.Section2.JacobianHeckeCompatibility

@[expose] public section

/-! # Actual arithmetic Jacobian and period-lattice Tate equivalence

The original JH injects into the original complex Picard group and contains
every complex torsion class. The proven constant-extension Tate equivalence,
the complete Abel theorem, and the original period-lattice comparison yield
an explicit Hecke-equivariant equivalence on the user's arithmetic carrier.
-/

set_option autoImplicit false
noncomputable section
open scoped MatrixGroups TensorProduct

namespace IntervalsTuran.OriginalProof.Section2.AnalyticOrbitPicard

open _root_.ModularCurve AlgebraicCurve

variable (N : ℕ) [NeZero N]
local notation "Λ" => periodLatticeOf (CohCarrier.GammaH N ⊤)
local notation "Qb" => AlgebraicClosure ℚ

/-- The original arithmetic divisor class maps to its actual integral periods. -/
def actualJHToPeriod : JH N ⊤ →+ AnalyticOrbitDivisors.PeriodQuotient (CohCarrier.GammaH N ⊤) :=
  (actualPic0PeriodEquiv N ⊤).toAddMonoidHom.comp (JacobianBaseChange.toComplexPic0 N ⊤)

theorem actualJHToPeriod_injective : Function.Injective (actualJHToPeriod N) :=
  (actualPic0PeriodEquiv N ⊤).injective.comp (JacobianBaseChange.toComplexPic0_injective N ⊤)

variable (r : ℕ) [Fact r.Prime]

/-- A definite linear equivalence, with every comparison input now proved. -/
def actualJHTateToPeriodLatticeEquiv :
    TateModule r (JH N ⊤) ≃ₗ[ℤ_[r]] ℤ_[r] ⊗[ℤ] Λ :=
  (JacobianBaseChange.toComplexPic0_tateEquiv N ⊤ r).trans
    (actualPic0TateToPeriodLatticeEquiv N r)

theorem actualJHTateToPeriodLatticeEquiv_apply (x : TateModule r (JH N ⊤)) :
    actualJHTateToPeriodLatticeEquiv N r x =
      actualPic0TateToPeriodLatticeEquiv N r
        (JacobianBaseChange.toComplexPic0_tateEquiv N ⊤ r x) := rfl

theorem actualJHTateToPeriodLatticeEquiv_hecke (p : ℕ) [Fact p.Prime] (hNp : p.Coprime N)
    (x : TateModule r (JH N ⊤)) :
    actualJHTateToPeriodLatticeEquiv N r
        (TateTorusComparison.tateMap r (HeckeCorrespondence.pic0Hecke Qb N ⊤ p) x) =
      (ActualHeckePeriodLattice.heckeEnd N p hNp).baseChange ℤ_[r]
        (actualJHTateToPeriodLatticeEquiv N r x) := by
  rw [actualJHTateToPeriodLatticeEquiv_apply,
    JacobianBaseChange.toComplexPic0_tateEquiv_hecke,
    actualPic0TateToPeriodLatticeEquiv_hecke]
  rfl

/-- The exact representation form consumed by the original LPS period bridge. -/
theorem actualJHTateToPeriodLatticeEquiv_hecke_rep (p : ℕ) [Fact p.Prime] (hNp : p.Coprime N)
    (x : TateModule r (JH N ⊤)) :
    actualJHTateToPeriodLatticeEquiv N r
        (TateModule.rep r (JH N ⊤) (AddMonoid.End (JH N ⊤))
          (HeckeCorrespondence.pic0Hecke Qb N ⊤ p) x) =
      (ActualHeckePeriodLattice.heckeEnd N p hNp).baseChange ℤ_[r]
        (actualJHTateToPeriodLatticeEquiv N r x) :=
  actualJHTateToPeriodLatticeEquiv_hecke N r p hNp x

end IntervalsTuran.OriginalProof.Section2.AnalyticOrbitPicard
