/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.ActualHeckePeriodLattice
public import IntervalsTuran.OriginalProof.Section2.ActualPeriodLattice
public import IntervalsTuran.OriginalProof.Section2.TateTorusComparison

@[expose] public section

/-!
# The actual period quotient and its Hecke-equivariant Tate comparison

The quotient is the original cusp-form complex dual modulo the original
integer span of genuine periods. Its finite integer basis supplies an actual
Tate comparison, whose inverse sends `1 ⊗ l` to `l / r^n mod Λ` at level `n`.
The proved integral Hecke action induces an endomorphism of this same quotient,
and the comparison intertwines it with the scalar extension of `heckeEnd`.

For a further group, an injective map into this actual quotient whose image
contains all finite-order points gives a comparison as well. These last inputs
are explicit; no identification with a genuine Jacobian is asserted here.
-/

set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.ActualPeriodTateComparison

open Module
open scoped MatrixGroups TensorProduct

/-- The additive quotient of the actual cusp dual by its genuine integer periods. -/
abbrev PeriodQuotient (N : ℕ) :=
  Module.Dual ℂ (CuspForm (CohCarrier.GammaH N ⊤) 2) ⧸
    ModularCurve.periodLatticeOf (CohCarrier.GammaH N ⊤)

variable (N : ℕ) [NeZero N]

local notation "Γ" => CohCarrier.GammaH N ⊤
local notation "V" => Module.Dual ℂ (CuspForm Γ 2)
local notation "Λ" => ModularCurve.periodLatticeOf Γ

/-- The actual integral-period Tate comparison, supplied without geometric inputs. -/
def equiv (r : ℕ) [Fact r.Prime] :
    TateModule r (PeriodQuotient N) ≃ₗ[ℤ_[r]] ℤ_[r] ⊗[ℤ] Λ :=
  (TateTorusComparison.phi2 ℂ r Λ (ActualPeriodLattice.periodLatticeBasis Γ)).symm

/-- The comparison has the expected concrete compatible-sequence normalization. -/
theorem equiv_symm_one_tmul_apply (r : ℕ) [Fact r.Prime] (l : Λ) (n : ℕ) :
    (((equiv N r).symm (1 ⊗ₜ[ℤ] l) : TateModule r (PeriodQuotient N)) :
      ℕ → PeriodQuotient N) n =
        Submodule.Quotient.mk ((((r : ℂ) ^ n)⁻¹) • (l : V)) := by
  change ((TateTorusComparison.phi2 ℂ r Λ (ActualPeriodLattice.periodLatticeBasis Γ)
    (1 ⊗ₜ[ℤ] l) : TateModule r (PeriodQuotient N)) : ℕ → PeriodQuotient N) n = _
  rw [TateTorusComparison.phi2_tmul, one_smul]
  rfl

variable (p : ℕ) [Fact p.Prime] (hNp : p.Coprime N)

local notation "T" => CuspForm.heckeTLinH (M := N) (H := ⊤) 2 (Fact.out : p.Prime)
  (Iff.mp (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)) hNp)

/-- The actual dual Hecke action descends to the actual period quotient. -/
def quotientHeckeEnd : AddMonoid.End (PeriodQuotient N) :=
  TateTorusComparison.quotEnd ℂ Λ (T).dualMap (ActualHeckePeriodLattice.dual_hecke_mem N p hNp)

theorem quotientHeckeEnd_mk (φ : V) :
    quotientHeckeEnd N p hNp (Submodule.Quotient.mk φ) =
      Submodule.Quotient.mk (φ ∘ₗ T) := rfl

/-- Unconditional Hecke equivariance on the original period quotient. -/
theorem equiv_hecke (r : ℕ) [Fact r.Prime] (x : TateModule r (PeriodQuotient N)) :
    equiv N r (TateModule.rep r (PeriodQuotient N) (AddMonoid.End (PeriodQuotient N))
      (quotientHeckeEnd N p hNp) x) =
        (ActualHeckePeriodLattice.heckeEnd N p hNp).baseChange ℤ_[r] (equiv N r x) := by
  apply (TateTorusComparison.phi2 ℂ r Λ (ActualPeriodLattice.periodLatticeBasis Γ)).injective
  change TateTorusComparison.phi2 ℂ r Λ (ActualPeriodLattice.periodLatticeBasis Γ)
      ((TateTorusComparison.phi2 ℂ r Λ (ActualPeriodLattice.periodLatticeBasis Γ)).symm
        (TateModule.rep r (PeriodQuotient N) (AddMonoid.End (PeriodQuotient N))
          (quotientHeckeEnd N p hNp) x)) = _
  rw [LinearEquiv.apply_symm_apply,
    TateTorusComparison.phi2_baseChange ℂ r Λ (ActualPeriodLattice.periodLatticeBasis Γ)
      (T).dualMap (ActualHeckePeriodLattice.dual_hecke_mem N p hNp)
      (ActualHeckePeriodLattice.heckeEnd N p hNp)
      (ActualHeckePeriodLattice.coe_heckeEnd_apply N p hNp)]
  change TateModule.rep r (PeriodQuotient N) (AddMonoid.End (PeriodQuotient N))
      (quotientHeckeEnd N p hNp) x =
    TateTorusComparison.tateMap r (quotientHeckeEnd N p hNp)
      (TateTorusComparison.phi2 ℂ r Λ (ActualPeriodLattice.periodLatticeBasis Γ)
        ((TateTorusComparison.phi2 ℂ r Λ (ActualPeriodLattice.periodLatticeBasis Γ)).symm x))
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- An explicit torsion-covering injection into the same period quotient
supplies the remaining group-to-period Tate comparison. -/
def comparisonOfInjective (r : ℕ) [Fact r.Prime] {M : Type} [AddCommGroup M]
    (u : M →+ PeriodQuotient N) (hu : Function.Injective u)
    (htors : ∀ y, IsOfFinAddOrder y → y ∈ u.range) :
    TateModule r M ≃ₗ[ℤ_[r]] ℤ_[r] ⊗[ℤ] Λ :=
  (TateTorusComparison.tateEquivOfInjective u hu htors).trans (equiv N r)

/-- Pointwise compatibility of the injection supplies the exact Hecke
intertwining required by the existing LPS arithmetic bridge. -/
theorem comparisonOfInjective_hecke (r : ℕ) [Fact r.Prime] {M : Type} [AddCommGroup M]
    (u : M →+ PeriodQuotient N) (hu : Function.Injective u)
    (htors : ∀ y, IsOfFinAddOrder y → y ∈ u.range) (t : AddMonoid.End M)
    (hcomm : ∀ m, u (t m) = quotientHeckeEnd N p hNp (u m)) (x : TateModule r M) :
    comparisonOfInjective N r u hu htors (TateModule.rep r M (AddMonoid.End M) t x) =
      (ActualHeckePeriodLattice.heckeEnd N p hNp).baseChange ℤ_[r]
        (comparisonOfInjective N r u hu htors x) := by
  exact TateTorusComparison.assemble ℂ r Λ (ActualPeriodLattice.periodLatticeBasis Γ)
    (T).dualMap (ActualHeckePeriodLattice.dual_hecke_mem N p hNp)
    (ActualHeckePeriodLattice.heckeEnd N p hNp)
    (ActualHeckePeriodLattice.coe_heckeEnd_apply N p hNp)
    u hu htors t hcomm x (TateModule.rep r M (AddMonoid.End M) t x) (fun _ => rfl)

end IntervalsTuran.OriginalProof.Section2.ActualPeriodTateComparison
