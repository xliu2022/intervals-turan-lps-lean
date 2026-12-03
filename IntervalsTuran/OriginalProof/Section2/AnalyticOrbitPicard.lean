/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.AnalyticOrbitDivisors
public import IntervalsTuran.OriginalProof.Section2.QExpansionComplexPlaces
public import IntervalsTuran.OriginalProof.Section2.JacobianCurveModels
public import IntervalsTuran.OriginalProof.Section2.QExpansionPicardModel

/-! # From genuine modular orbit divisors to the original Picard quotient

The actual place dictionary defines a map from the modular quotient to
discrete places of the original q-expansion field. Algebraically closed
constants give residue degree one, so the induced map on finite divisors
preserves degree and sends degree-zero divisors to the genuine Picard group.
Its kernel is expressed using actual principal divisors of that field.

Neither surjectivity onto Pic⁰ nor equality with the period Abel map is
asserted here; these require the remaining algebraic Abel theorem.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.AnalyticOrbitPicard

open UpperHalfPlane ModularCurve AlgebraicCurve
open scoped MatrixGroups

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)

local notation "Γ" => CohCarrier.GammaH M H
local notation "CF" => laurentBaseChange ℂ (xHFunctionField M H)

local instance : IsCurveOver ℂ CF := JacobianBaseChange.complex_xHFunctionField_isCurveOver M H

variable (D : ComplexPlaceDictionaryOf (CohCarrier.GammaH M H) (xHFunctionField M H))

/-- The actual point-place map descends to modular orbits. -/
def toPlace : AnalyticOrbitDivisors.Point Γ → Place ℂ CF :=
  Quotient.lift (s := MulAction.orbitRel Γ ℍ) D.pt (fun a b h =>
    h.elim fun γ hγ => (congrArg D.pt hγ).symm.trans (D.pt_smul γ b))

@[simp] theorem toPlace_point (τ : ℍ) :
    toPlace M H D (AnalyticOrbitDivisors.point Γ τ) = D.pt τ := rfl

/-- Pushforward of actual modular orbit divisors to actual discrete places. -/
def toDivisor : AnalyticOrbitDivisors.Divisor Γ →+ Divisor ℂ CF :=
  Finsupp.mapDomain.addMonoidHom (toPlace M H D)

@[simp] theorem toDivisor_single (x : AnalyticOrbitDivisors.Point Γ) (n : ℤ) :
    toDivisor M H D (Finsupp.single x n) = Finsupp.single (toPlace M H D x) n :=
  Finsupp.mapDomain_single

/-- The divisor map has the correct degree on the original complex curve. -/
theorem degree_toDivisor (c : AnalyticOrbitDivisors.Divisor Γ) :
    Divisor.degree (toDivisor M H D c) = AnalyticOrbitDivisors.degree Γ c := by
  induction c using Finsupp.induction with
  | zero => simp
  | single_add a b f _ _ ih =>
    rw [map_add, map_add, map_add, ih, toDivisor_single, Divisor.degree_single,
      IsCurveOver.deg_eq_one_of_isAlgClosed, Nat.cast_one, mul_one,
      AnalyticOrbitDivisors.degree_single]

theorem toDivisor_project (c : ℍ →₀ ℤ) :
    toDivisor M H D (AnalyticOrbitDivisors.project Γ c) = Finsupp.mapDomain D.pt c := by
  induction c using Finsupp.induction with
  | zero => simp
  | single_add a b f _ _ ih =>
    simp only [map_add, Finsupp.mapDomain_add, AnalyticOrbitDivisors.project_single,
      toDivisor_single, toPlace_point, Finsupp.mapDomain_single, ih]

def toDegreeZero : AnalyticOrbitDivisors.degreeZero Γ →+ Divisor.degZero (K := ℂ) (F := CF) :=
  ((toDivisor M H D).domRestrict (AnalyticOrbitDivisors.degreeZero Γ)).codRestrict _ (fun c => by
    change Divisor.degree (toDivisor M H D c) = 0
    rw [degree_toDivisor]
    exact c.2)

@[simp] theorem coe_toDegreeZero (c : AnalyticOrbitDivisors.degreeZero Γ) :
    (toDegreeZero M H D c : Divisor ℂ CF) = toDivisor M H D c := rfl

/-- The concrete map to the original complex Pic⁰, using the genuine principal quotient. -/
def toPic0 : AnalyticOrbitDivisors.degreeZero Γ →+ Pic0 ℂ CF :=
  Pic0.mkHom.comp (toDegreeZero M H D)

theorem toPic0_eq_zero_iff (c : AnalyticOrbitDivisors.degreeZero Γ) :
    toPic0 M H D c = 0 ↔ (toDivisor M H D c).IsPrincipal :=
  Pic0.mk_eq_zero_iff (K := ℂ) (F := CF) (toDegreeZero M H D c)

/-- The same concrete map into the original named `JHC` carrier. -/
def toJHC : AnalyticOrbitDivisors.degreeZero Γ →+ JHC M H ℂ :=
  (JacobianBaseChange.complexPic0EquivJHC M H).toAddMonoidHom.comp (toPic0 M H D)

theorem toJHC_eq_zero_iff (c : AnalyticOrbitDivisors.degreeZero Γ) :
    toJHC M H D c = 0 ↔ (toDivisor M H D c).IsPrincipal := by
  change JacobianBaseChange.complexPic0EquivJHC M H (toPic0 M H D c) = 0 ↔ _
  rw [map_eq_zero_iff _ (JacobianBaseChange.complexPic0EquivJHC M H).injective,
    toPic0_eq_zero_iff]

end IntervalsTuran.OriginalProof.Section2.AnalyticOrbitPicard
