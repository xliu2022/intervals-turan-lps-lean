/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import IntervalsTuran.OriginalProof.Section2.CuspHeckeTateBridge
public import IntervalsTuran.OriginalProof.Section2.HeckeGammaZeroTransport
public import IntervalsTuran.OriginalProof.Section2.HeckePeriodLattice
public import IntervalsTuran.OriginalProof.Vendor.TianyiPeriodPolynomial.CharacteristicPolynomial

@[expose] public section

/-!
# The actual GammaH period lattice gives the Gamma0 Hecke bound

The period lattice, its integer action, and the Tate comparison all stay
on the original GammaH space at the top subgroup. The actual source Hecke
operator has already been proved conjugate to the LPS Gamma0 operator.
Its complex-conjugation-invariant characteristic polynomial and the full
real integer lattice therefore construct the common integer polynomial.

Only that polynomial equality is transported to Gamma0. No second lattice,
transported Tate module, or new comparison equivalence is required. The
same lattice basis and comparison supply finite freeness and the squared
Tate characteristic polynomial, then the existing reduction bridge gives
the actual cusp and graph bounds.

The actual modular-curve period lattice, its full real basis, the original
Tate comparison and pointwise intertwining, and the reduction/purity data
remain explicit geometric inputs. No independent Q or Tate finite/free
hypothesis occurs, and zero-dimensional spaces are included.
-/

set_option autoImplicit false

noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.LPS

open QEC.Coding.TannerLiftedProduct
open scoped MatrixGroups ModularForm UpperHalfPlane TensorProduct

local instance gammaHBridgeCuspFiniteDimensional (N : ℕ) [NeZero N] :
    FiniteDimensional ℂ (CuspForm (CongruenceSubgroup.Gamma0 N) 2) :=
  lpsGamma0CuspFiniteDimensional N 2

/-- Full real period-lattice data on the actual source GammaH cusp space
construct the common polynomial. The proved characteristic-polynomial
identity then gives the genuine Gamma0 cusp bound. -/
theorem cuspHeckeEigenvalueBound_of_gammaH_period_lattice_and_reduction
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
    (Λ : Submodule ℤ (Module.Dual ℂ (CuspForm (CohCarrier.GammaH N ⊤) 2)))
    {n : ℕ} (b : Module.Basis (Fin n) ℤ Λ)
    (hli : LinearIndependent ℝ (fun i =>
      ((b i : Λ) : Module.Dual ℂ (CuspForm (CohCarrier.GammaH N ⊤) 2))))
    (hsp : Submodule.span ℝ (Set.range fun i =>
      ((b i : Λ) : Module.Dual ℂ (CuspForm (CohCarrier.GammaH N ⊤) 2))) = ⊤)
    (τ : Module.End ℤ Λ)
    (hτ : ∀ x : Λ,
      ((τ x : Λ) : Module.Dual ℂ (CuspForm (CohCarrier.GammaH N ⊤) 2)) =
        (x : Module.Dual ℂ (CuspForm (CohCarrier.GammaH N ⊤) 2)) ∘ₗ
          CuspForm.heckeTLinH (M := N) (H := ⊤) 2 (Fact.out : p.Prime)
            ((Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).mp hNp))
    (e : TateModule r M ≃ₗ[ℤ_[r]] ℤ_[r] ⊗[ℤ] Λ)
    (he : ∀ x : TateModule r M,
      e (TateModule.rep r M (AddMonoid.End M) t x) =
        τ.baseChange ℤ_[r] (e x)) :
    CuspHeckeEigenvalueBound N p hNp := by
  let : Module.Finite ℤ Λ := Module.Finite.of_basis b
  let : Module.Free ℤ Λ := Module.Free.of_basis b
  obtain ⟨hfinite, hfree⟩ :=
    HeckePeriodLattice.tate_finite_and_free_of_period_lattice r b e
  let : Module.Finite ℤ_[r] (TateModule r M) := hfinite
  let : Module.Free ℤ_[r] (TateModule r M) := hfree
  obtain ⟨Q, hQ, hQC, hτQ⟩ :=
    Module.End.exists_monic_map_eq_charpoly_and_charpoly_eq_sq_of_span_real_dual_eq_top
      (CuspForm.heckeTLinH (M := N) (H := ⊤) 2 (Fact.out : p.Prime)
            ((Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).mp hNp)) (HeckeGammaZeroTransport.charpoly_heckeTLinH_top_map_conj N p hNp)
      Λ b hli hsp τ hτ
  have hTchar := HeckePeriodLattice.charpoly_tate_eq_map_of_period_lattice r b e
    (TateModule.rep r M (AddMonoid.End M) t) τ he
  rw [hτQ] at hTchar
  exact cuspHeckeEigenvalueBound_of_tate_reduction N p r hNp hpr
    ρ f t d g hred hker P Q hP hQ hkill hd hquad hTchar
    (hQC.trans (HeckeGammaZeroTransport.charpoly_heckeTLinH_top N p hNp)).symm hpure

local instance gammaHBridgeDegreePrime : Fact (Nat.Prime 137) := ⟨by decide⟩

local instance gammaHBridgeThetaLevelNeZero (q : ℕ) [Fact q.Prime] : NeZero ((4 * q)^2) :=
  ⟨localCuspLevel_ne_zero q⟩

/-- The original GammaH lattice and the same Tate comparison reach the
actual fixed-137 graph. No separate lattice transport, common polynomial,
characteristic-polynomial equality or Tate finite/free input is required. -/
theorem cayley_spectral_and_generation_of_gammaH_period_lattice_and_reduction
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
    (Λ : Submodule ℤ
      (Module.Dual ℂ (CuspForm (CohCarrier.GammaH ((4*q)^2) ⊤) 2)))
    {n : ℕ} (b : Module.Basis (Fin n) ℤ Λ)
    (hli : LinearIndependent ℝ (fun i =>
      ((b i : Λ) : Module.Dual ℂ (CuspForm (CohCarrier.GammaH ((4*q)^2) ⊤) 2))))
    (hsp : Submodule.span ℝ (Set.range fun i =>
      ((b i : Λ) : Module.Dual ℂ
        (CuspForm (CohCarrier.GammaH ((4*q)^2) ⊤) 2))) = ⊤)
    (τ : Module.End ℤ Λ)
    (hτ : ∀ x : Λ,
      ((τ x : Λ) : Module.Dual ℂ (CuspForm (CohCarrier.GammaH ((4*q)^2) ⊤) 2)) =
        (x : Module.Dual ℂ (CuspForm (CohCarrier.GammaH ((4*q)^2) ⊤) 2)) ∘ₗ
          CuspForm.heckeTLinH (M := (4*q)^2) (H := ⊤) 2 (Fact.out : Nat.Prime 137)
            ((Nat.Prime.coprime_iff_not_dvd (Fact.out : Nat.Prime 137)).mp
              (localCuspLevel_coprime q hq)))
    (e : TateModule r M ≃ₗ[ℤ_[r]] ℤ_[r] ⊗[ℤ] Λ)
    (he : ∀ x : TateModule r M,
      e (TateModule.rep r M (AddMonoid.End M) t x) =
        τ.baseChange ℤ_[r] (e x)) :
    (cayley q hq D).HasZeroSumBound (2 * Real.sqrt 137) ∧
      Subgroup.closure (generators q hq D : Set (PSL2 q)) = ⊤ := by
  have hbound := cuspHeckeEigenvalueBound_of_gammaH_period_lattice_and_reduction
    ((4*q)^2) 137 r (localCuspLevel_coprime q hq) hpr ρ f t d g hred hker
    P hP hkill hd hquad (by simpa only [Nat.cast_ofNat] using hpure)
    Λ b hli hsp τ hτ e he
  exact ⟨cayley_zeroSumBound_of_heckeEigenvalues q hq hq4 D hbound,
    cayley_generates_of_heckeEigenvalues q hq hq4 D hbound⟩

end IntervalsTuran.OriginalProof.Section2.LPS
