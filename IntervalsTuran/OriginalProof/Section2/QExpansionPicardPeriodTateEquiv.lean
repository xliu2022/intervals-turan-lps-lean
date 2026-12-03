/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.QExpansionHeckePeriodTate
public import IntervalsTuran.OriginalProof.Section2.QExpansionPicardAbelEquiv

/-! # The original Picard Tate module is the original period lattice

The complete Abel theorem proves bijectivity of the previously constructed
Picard-to-period map. Thus its existing Tate map, with its already proved
Hecke action, is an actual linear equivalence. Every map uses the original
q-expansion Picard quotient and the original integral period lattice.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups TensorProduct

namespace IntervalsTuran.OriginalProof.Section2.AnalyticOrbitPicard

open _root_.ModularCurve AlgebraicCurve

variable (N : ℕ) [NeZero N]
variable (D : ComplexPlaceDictionaryOf (CohCarrier.GammaH N ⊤) (xHFunctionField N ⊤))
variable (r : ℕ) [Fact r.Prime]

local notation "CF" => laurentBaseChange ℂ (xHFunctionField N ⊤)
local notation "Λ" => periodLatticeOf (CohCarrier.GammaH N ⊤)

/-- The completed Abel theorem upgrades the same Tate map to an equivalence. -/
def pic0TateToPeriodLatticeEquiv :
    TateModule r (Pic0 ℂ CF) ≃ₗ[ℤ_[r]] ℤ_[r] ⊗[ℤ] Λ :=
  (TateTorusComparison.tateEquivOfInjective (p := r) (toPeriod N ⊤ D)
    (toPeriod_injective N ⊤ D) (fun y _ => toPeriod_surjective N ⊤ D y)).trans
      (ActualPeriodTateComparison.equiv N r)

@[simp] theorem pic0TateToPeriodLatticeEquiv_apply (x : TateModule r (Pic0 ℂ CF)) :
    pic0TateToPeriodLatticeEquiv N D r x = pic0TateToPeriodLattice N D r x := rfl

theorem pic0TateToPeriodLatticeEquiv_toLinearMap :
    (pic0TateToPeriodLatticeEquiv N D r).toLinearMap =
      pic0TateToPeriodLattice N D r := rfl

theorem pic0TateToPeriodLatticeEquiv_hecke (p : ℕ) [Fact p.Prime] (hNp : p.Coprime N)
    (x : TateModule r (Pic0 ℂ CF)) :
    pic0TateToPeriodLatticeEquiv N D r
        (TateTorusComparison.tateMap r (HeckeCorrespondence.pic0Hecke ℂ N ⊤ p) x) =
      (ActualHeckePeriodLattice.heckeEnd N p hNp).baseChange ℤ_[r]
        (pic0TateToPeriodLatticeEquiv N D r x) :=
  pic0TateToPeriodLattice_hecke N D r p hNp x

/-- Canonical, with the actual place dictionary already supplied. -/
def actualPic0TateToPeriodLatticeEquiv :
    TateModule r (Pic0 ℂ CF) ≃ₗ[ℤ_[r]] ℤ_[r] ⊗[ℤ] Λ :=
  pic0TateToPeriodLatticeEquiv N (complexPlaceDictionaryH N ⊤) r

@[simp] theorem actualPic0TateToPeriodLatticeEquiv_apply (x : TateModule r (Pic0 ℂ CF)) :
    actualPic0TateToPeriodLatticeEquiv N r x = actualPic0TateToPeriodLattice N r x := rfl

theorem actualPic0TateToPeriodLattice_bijective :
    Function.Bijective (actualPic0TateToPeriodLattice N r) :=
  (actualPic0TateToPeriodLatticeEquiv N r).bijective

theorem actualPic0TateToPeriodLatticeEquiv_hecke (p : ℕ) [Fact p.Prime] (hNp : p.Coprime N)
    (x : TateModule r (Pic0 ℂ CF)) :
    actualPic0TateToPeriodLatticeEquiv N r
        (TateTorusComparison.tateMap r (HeckeCorrespondence.pic0Hecke ℂ N ⊤ p) x) =
      (ActualHeckePeriodLattice.heckeEnd N p hNp).baseChange ℤ_[r]
        (actualPic0TateToPeriodLatticeEquiv N r x) :=
  actualPic0TateToPeriodLattice_hecke N r p hNp x

end IntervalsTuran.OriginalProof.Section2.AnalyticOrbitPicard
