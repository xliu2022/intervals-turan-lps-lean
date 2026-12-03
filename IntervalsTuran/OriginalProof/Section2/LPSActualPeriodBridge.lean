/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import IntervalsTuran.OriginalProof.Section2.CuspHeckeGammaHBridge
public import IntervalsTuran.OriginalProof.Section2.ActualPeriodRank

@[expose] public section

/-!
# The actual period-integral submodule in the LPS spectral bridge

The period submodule is the integer span of genuine weight-two cusp-form
integrals on the original GammaH group. Its finite integer basis and full
real span have been constructed and proved. The caller supplies no lattice,
integer basis, real spanning condition, or finite-dimensionality assumption.

The explicit parabolic-rank upper bound is still needed for real linear
independence. Actual Hecke stability, the equivariant Tate comparison, and
the reduction, quadratic, and purity statements also remain inputs. The
previous proved bridges then construct the common integer polynomial and
finite-free Tate module and give the actual cusp and fixed-137 graph bounds.
-/

set_option autoImplicit false

noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.LPS

open QEC.Coding.TannerLiftedProduct
open scoped MatrixGroups ModularForm UpperHalfPlane TensorProduct

/-- The actual period submodule and its proved integer basis and real span
reduce the geometric lattice input to the indicated parabolic-rank bound,
Hecke stability, and equivariant Tate comparison. -/
theorem cuspHeckeEigenvalueBound_of_actual_period_lattice_and_reduction
    (N p r : ℕ) [NeZero N] [Fact p.Prime] [Fact r.Prime]
    (hNp : p.Coprime N) (hpr : p ≠ r)
    {M A : Type} [AddCommGroup M] [AddCommGroup A]
    (ρ : M →+ A) (f t d : AddMonoid.End M) (g : AddMonoid.End A)
    (hred : ∀ x : M, ρ (f x) = g (ρ x))
    (hker : ∀ (m : ℕ), ¬ p ∣ m → ∀ x : M,
      (m : ℤ) • x = 0 → ρ x = 0 → x = 0)
    (P : Polynomial ℤ) (hP : P.Monic)
    (hkill : ∀ (n : ℕ) (y : A), ((r ^ n : ℕ) : ℤ) • y = 0 →
      (Polynomial.aeval g.toIntLinearMap P) y = 0)
    (hd : ∀ x : M, d x = x)
    (hquad : ∀ x : TateModule r M,
      TateModule.rep r M (AddMonoid.End M) d
          (TateModule.rep r M (AddMonoid.End M) f
            (TateModule.rep r M (AddMonoid.End M) f x)) -
        TateModule.rep r M (AddMonoid.End M) t
          (TateModule.rep r M (AddMonoid.End M) f x) + p • x = 0)
    (hpure : ∀ z : ℂ, (P.map (algebraMap ℤ ℂ)).IsRoot z →
      ‖z‖ = Real.sqrt (p : ℝ))
    (hrank : Module.finrank ℤ
      (ModularCurve.Period.parabolicHoms ℤ (CohCarrier.GammaH N ⊤) ℤ) ≤
        2 * Module.finrank ℂ (CuspForm (CohCarrier.GammaH N ⊤) 2))
    (τ : Module.End ℤ (ModularCurve.periodLatticeOf (CohCarrier.GammaH N ⊤)))
    (hτ : ∀ x : (ModularCurve.periodLatticeOf (CohCarrier.GammaH N ⊤)),
      ((τ x : (ModularCurve.periodLatticeOf (CohCarrier.GammaH N ⊤))) : Module.Dual ℂ (CuspForm (CohCarrier.GammaH N ⊤) 2)) =
        (x : Module.Dual ℂ (CuspForm (CohCarrier.GammaH N ⊤) 2)) ∘ₗ
          CuspForm.heckeTLinH (M := N) (H := ⊤) 2 (Fact.out : p.Prime)
            ((Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).mp hNp))
    (e : TateModule r M ≃ₗ[ℤ_[r]] ℤ_[r] ⊗[ℤ] (ModularCurve.periodLatticeOf (CohCarrier.GammaH N ⊤)))
    (he : ∀ x : TateModule r M,
      e (TateModule.rep r M (AddMonoid.End M) t x) =
        τ.baseChange ℤ_[r] (e x)) :
    CuspHeckeEigenvalueBound N p hNp := by
  exact cuspHeckeEigenvalueBound_of_gammaH_period_lattice_and_reduction
    N p r hNp hpr ρ f t d g hred hker P hP hkill hd hquad hpure
    (ModularCurve.periodLatticeOf (CohCarrier.GammaH N ⊤))
    (ActualPeriodLattice.periodLatticeBasis (CohCarrier.GammaH N ⊤))
    (ActualPeriodRank.linearIndependent_periodLatticeBasis_of_parabolic_rank_le
      (CohCarrier.GammaH N ⊤) hrank)
    (ActualPeriodLattice.span_real_periodLatticeBasis_eq_top (CohCarrier.GammaH N ⊤))
    τ hτ e he

local instance actualPeriodBridgeDegreePrime : Fact (Nat.Prime 137) := ⟨by decide⟩

local instance actualPeriodBridgeThetaLevelNeZero (q : ℕ) [Fact q.Prime] :
    NeZero ((4 * q)^2) := ⟨localCuspLevel_ne_zero q⟩

/-- Actual period integrals reach the fixed-137 LPS graph under the precisely
listed remaining rank, Hecke, Tate, reduction, quadratic, and purity inputs. -/
theorem cayley_spectral_and_generation_of_actual_period_lattice_and_reduction
    (q r : ℕ) [Fact q.Prime] [Fact r.Prime]
    (hq : 137 < q) (hq4 : q % 4 = 1) (D : RootData q) (hpr : 137 ≠ r)
    {M A : Type} [AddCommGroup M] [AddCommGroup A]
    (ρ : M →+ A) (f t d : AddMonoid.End M) (g : AddMonoid.End A)
    (hred : ∀ x : M, ρ (f x) = g (ρ x))
    (hker : ∀ (m : ℕ), ¬ 137 ∣ m → ∀ x : M,
      (m : ℤ) • x = 0 → ρ x = 0 → x = 0)
    (P : Polynomial ℤ) (hP : P.Monic)
    (hkill : ∀ (n : ℕ) (y : A), ((r ^ n : ℕ) : ℤ) • y = 0 →
      (Polynomial.aeval g.toIntLinearMap P) y = 0)
    (hd : ∀ x : M, d x = x)
    (hquad : ∀ x : TateModule r M,
      TateModule.rep r M (AddMonoid.End M) d
          (TateModule.rep r M (AddMonoid.End M) f
            (TateModule.rep r M (AddMonoid.End M) f x)) -
        TateModule.rep r M (AddMonoid.End M) t
          (TateModule.rep r M (AddMonoid.End M) f x) + 137 • x = 0)
    (hpure : ∀ z : ℂ, (P.map (algebraMap ℤ ℂ)).IsRoot z →
      ‖z‖ = Real.sqrt 137)
    (hrank : Module.finrank ℤ
      (ModularCurve.Period.parabolicHoms ℤ (CohCarrier.GammaH ((4*q)^2) ⊤) ℤ) ≤
        2 * Module.finrank ℂ (CuspForm (CohCarrier.GammaH ((4*q)^2) ⊤) 2))
    (τ : Module.End ℤ (ModularCurve.periodLatticeOf (CohCarrier.GammaH ((4*q)^2) ⊤)))
    (hτ : ∀ x : (ModularCurve.periodLatticeOf (CohCarrier.GammaH ((4*q)^2) ⊤)),
      ((τ x : (ModularCurve.periodLatticeOf (CohCarrier.GammaH ((4*q)^2) ⊤))) : Module.Dual ℂ (CuspForm (CohCarrier.GammaH ((4*q)^2) ⊤) 2)) =
        (x : Module.Dual ℂ (CuspForm (CohCarrier.GammaH ((4*q)^2) ⊤) 2)) ∘ₗ
          CuspForm.heckeTLinH (M := (4*q)^2) (H := ⊤) 2 (Fact.out : Nat.Prime 137)
            ((Nat.Prime.coprime_iff_not_dvd (Fact.out : Nat.Prime 137)).mp
              (localCuspLevel_coprime q hq)))
    (e : TateModule r M ≃ₗ[ℤ_[r]] ℤ_[r] ⊗[ℤ] (ModularCurve.periodLatticeOf (CohCarrier.GammaH ((4*q)^2) ⊤)))
    (he : ∀ x : TateModule r M,
      e (TateModule.rep r M (AddMonoid.End M) t x) =
        τ.baseChange ℤ_[r] (e x)) :
    (cayley q hq D).HasZeroSumBound (2 * Real.sqrt 137) ∧
      Subgroup.closure (generators q hq D : Set (PSL2 q)) = ⊤ := by
  have hbound := cuspHeckeEigenvalueBound_of_actual_period_lattice_and_reduction
    ((4*q)^2) 137 r (localCuspLevel_coprime q hq) hpr ρ f t d g hred hker
    P hP hkill hd hquad (by simpa only [Nat.cast_ofNat] using hpure)
    hrank τ hτ e he
  exact ⟨cayley_zeroSumBound_of_heckeEigenvalues q hq hq4 D hbound,
    cayley_generates_of_heckeEigenvalues q hq hq4 D hbound⟩

end IntervalsTuran.OriginalProof.Section2.LPS
