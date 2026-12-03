/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.CuspHeckePolynomialBridge
public import IntervalsTuran.OriginalProof.Section2.HeckeIntegralModel
public import IntervalsTuran.OriginalProof.Section2.HeckeTorsionDescent
public import IntervalsTuran.OriginalProof.Section2.HeckeNormalization

@[expose] public section

/-!
# Integral Tate data and the actual cusp Hecke operator

Integer polynomial data on a finite free coefficient-ring model are
extended to a characteristic-zero field by proved base-change identities.
The actual compatible-sequence Tate implementation further supplies the
annihilation from prime-to-characteristic torsion reduction.

The geometric reduction, purity and characteristic-polynomial comparisons
remain explicit inputs on the same actual operators.
-/

set_option autoImplicit false

namespace IntervalsTuran.OriginalProof.Section2.LPS

open QEC.Coding.TannerLiftedProduct
open scoped MatrixGroups UpperHalfPlane ModularForm

noncomputable section

local instance tateBridgeCuspFiniteDimensional (N : ℕ) [NeZero N] :
    FiniteDimensional ℂ
      (CuspForm (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2) :=
  lpsGamma0CuspFiniteDimensional N 2

/-- Integral finite-free data directly give the sharp bound for the actual
cusp operator. The field realization and all coefficient maps are proved
inside `HeckeIntegralModel`. -/
theorem cuspHeckeEigenvalueBound_of_integral_model
    (N p : ℕ) [NeZero N] [Fact p.Prime] (hNp : p.Coprime N)
    {R K V : Type*} [CommRing R] [Field K] [CharZero K] [Algebra R K]
    [AddCommGroup V] [Module R V] [Module.Free R V] [Module.Finite R V]
    (P Q : Polynomial ℤ) (hP : P.Monic) (hQ : Q.Monic)
    (F T : Module.End R V)
    (hPF : Polynomial.aeval F (P.map (algebraMap ℤ R)) = 0)
    (hquad : F * F - T * F + (p : R) • (1 : Module.End R V) = 0)
    (hTchar : T.charpoly = (Q ^ 2).map (algebraMap ℤ R))
    (hcusp : (lpsCuspHeckeLinearMap N p hNp).charpoly =
      Q.map (algebraMap ℤ ℂ))
    (hpure : ∀ z : ℂ, (P.map (algebraMap ℤ ℂ)).IsRoot z →
      ‖z‖ = Real.sqrt (p : ℝ)) :
    CuspHeckeEigenvalueBound N p hNp := by
  apply cuspHeckeEigenvalueBound_of_charpoly_root_bound N p hNp
    (Q.map (algebraMap ℤ ℚ))
  · simpa only [HeckeIntegralModel.map_int_through_algebra] using hcusp
  · intro z hz
    rw [HeckeIntegralModel.map_int_through_algebra] at hz
    exact HeckeIntegralModel.norm_root_le_of_integral_model (K := K)
      P Q hP hQ p (Fact.out : p.Prime).pos F T hPF hquad hTchar hpure hz

/-- A trivial diamond action removes the diamond term in the pointwise
Tate relation and yields the exact endomorphism identity needed above. -/
theorem tate_quadratic_of_diamond_relation
    (p r : ℕ) [Fact r.Prime] {M : Type} [AddCommGroup M]
    (f t d : AddMonoid.End M) (hd : ∀ x : M, d x = x)
    (hquad : ∀ x : TateModule r M,
      TateModule.rep r M (AddMonoid.End M) d
          (TateModule.rep r M (AddMonoid.End M) f
            (TateModule.rep r M (AddMonoid.End M) f x)) -
        TateModule.rep r M (AddMonoid.End M) t
          (TateModule.rep r M (AddMonoid.End M) f x) + p • x = 0) :
    let F := TateModule.rep r M (AddMonoid.End M) f
    let T := TateModule.rep r M (AddMonoid.End M) t
    F * F - T * F + (p : ℤ_[r]) • (1 : Module.End ℤ_[r] (TateModule r M)) = 0 := by
  have hd' (x : TateModule r M) :
      TateModule.rep r M (AddMonoid.End M) d x = x := by
    apply Subtype.ext
    funext n
    exact hd ((x : ℕ → M) n)
  apply LinearMap.ext
  intro x
  have h := hquad x
  rw [hd'] at h
  simpa only [LinearMap.add_apply, LinearMap.sub_apply, Module.End.mul_apply,
    LinearMap.smul_apply, Module.End.one_apply, LinearMap.zero_apply,
    Nat.cast_smul_eq_nsmul] using h

/-- Actual compatible-sequence Tate data give the actual cusp Hecke bound.
Polynomial annihilation on Tate and scalar extension to the p-adic field
are conclusions of the proof, not additional geometric premises. -/
theorem cuspHeckeEigenvalueBound_of_tate_reduction
    (N p r : ℕ) [NeZero N] [Fact p.Prime] [Fact r.Prime]
    (hNp : p.Coprime N) (hpr : p ≠ r)
    {M A : Type} [AddCommGroup M] [AddCommGroup A]
    [Module.Free ℤ_[r] (TateModule r M)] [Module.Finite ℤ_[r] (TateModule r M)]
    (ρ : M →+ A) (f t d : AddMonoid.End M) (g : AddMonoid.End A)
    (hred : ∀ x : M, ρ (f x) = g (ρ x))
    (hker : ∀ (m : ℕ), ¬ p ∣ m → ∀ x : M,
      (m : ℤ) • x = 0 → ρ x = 0 → x = 0)
    (P Q : Polynomial ℤ) (hP : P.Monic) (hQ : Q.Monic)
    (hkill : ∀ (n : ℕ) (y : A), ((r ^ n : ℕ) : ℤ) • y = 0 →
      (Polynomial.aeval g.toIntLinearMap P) y = 0)
    (hd : ∀ x : M, d x = x)
    (hquad : ∀ x : TateModule r M,
      TateModule.rep r M (AddMonoid.End M) d
          (TateModule.rep r M (AddMonoid.End M) f
            (TateModule.rep r M (AddMonoid.End M) f x)) -
        TateModule.rep r M (AddMonoid.End M) t
          (TateModule.rep r M (AddMonoid.End M) f x) + p • x = 0)
    (hTchar : (TateModule.rep r M (AddMonoid.End M) t).charpoly =
      (Q ^ 2).map (algebraMap ℤ ℤ_[r]))
    (hcusp : (lpsCuspHeckeLinearMap N p hNp).charpoly =
      Q.map (algebraMap ℤ ℂ))
    (hpure : ∀ z : ℂ, (P.map (algebraMap ℤ ℂ)).IsRoot z →
      ‖z‖ = Real.sqrt (p : ℝ)) :
    CuspHeckeEigenvalueBound N p hNp := by
  have hPF := HeckeTorsionDescent.aeval_rep_eq_zero_of_torsion_reduction
    p r (Fact.out : p.Prime) hpr ρ f g hred hker P hkill
  exact cuspHeckeEigenvalueBound_of_integral_model N p hNp (K := ℚ_[r])
    P Q hP hQ (TateModule.rep r M (AddMonoid.End M) f)
    (TateModule.rep r M (AddMonoid.End M) t) hPF
    (tate_quadratic_of_diamond_relation p r f t d hd hquad) hTchar hcusp hpure

local instance tateBridgeDegreePrime : Fact (Nat.Prime 137) := ⟨by decide⟩

local instance tateBridgeThetaLevelNeZero (q : ℕ) [Fact q.Prime] : NeZero ((4 * q)^2) :=
  ⟨localCuspLevel_ne_zero q⟩

/-- The reduction/torsion formulation reaches the existing fixed-137 graph
and its generation theorem with one common actual Tate representation. -/
theorem cayley_spectral_and_generation_of_tate_reduction
    (q r : ℕ) [Fact q.Prime] [Fact r.Prime]
    (hq : 137 < q) (hq4 : q % 4 = 1) (D : RootData q) (hpr : 137 ≠ r)
    {M A : Type} [AddCommGroup M] [AddCommGroup A]
    [Module.Free ℤ_[r] (TateModule r M)] [Module.Finite ℤ_[r] (TateModule r M)]
    (ρ : M →+ A) (f t d : AddMonoid.End M) (g : AddMonoid.End A)
    (hred : ∀ x : M, ρ (f x) = g (ρ x))
    (hker : ∀ (m : ℕ), ¬ 137 ∣ m → ∀ x : M,
      (m : ℤ) • x = 0 → ρ x = 0 → x = 0)
    (P Q : Polynomial ℤ) (hP : P.Monic) (hQ : Q.Monic)
    (hkill : ∀ (n : ℕ) (y : A), ((r ^ n : ℕ) : ℤ) • y = 0 →
      (Polynomial.aeval g.toIntLinearMap P) y = 0)
    (hd : ∀ x : M, d x = x)
    (hquad : ∀ x : TateModule r M,
      TateModule.rep r M (AddMonoid.End M) d
          (TateModule.rep r M (AddMonoid.End M) f
            (TateModule.rep r M (AddMonoid.End M) f x)) -
        TateModule.rep r M (AddMonoid.End M) t
          (TateModule.rep r M (AddMonoid.End M) f x) + 137 • x = 0)
    (hTchar : (TateModule.rep r M (AddMonoid.End M) t).charpoly =
      (Q ^ 2).map (algebraMap ℤ ℤ_[r]))
    (hcusp : (lpsCuspHeckeLinearMap ((4*q)^2) 137
      (localCuspLevel_coprime q hq)).charpoly = Q.map (algebraMap ℤ ℂ))
    (hpure : ∀ z : ℂ, (P.map (algebraMap ℤ ℂ)).IsRoot z →
      ‖z‖ = Real.sqrt 137) :
    (cayley q hq D).HasZeroSumBound (2 * Real.sqrt 137) ∧
      Subgroup.closure (generators q hq D : Set (PSL2 q)) = ⊤ := by
  have hbound := cuspHeckeEigenvalueBound_of_tate_reduction ((4*q)^2) 137 r
    (localCuspLevel_coprime q hq) hpr ρ f t d g hred hker P Q hP hQ hkill hd
    hquad hTchar hcusp (by simpa only [Nat.cast_ofNat] using hpure)
  exact ⟨cayley_zeroSumBound_of_heckeEigenvalues q hq hq4 D hbound,
    cayley_generates_of_heckeEigenvalues q hq hq4 D hbound⟩

end

end IntervalsTuran.OriginalProof.Section2.LPS
