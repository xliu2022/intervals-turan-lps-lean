/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.LPSLocalSpectral
public import IntervalsTuran.OriginalProof.Section2.HeckePureRoots

@[expose] public section

/-!
# Polynomial comparisons for the genuine weight-two cusp Hecke operator

The cusp space and Hecke map in this file are the actual analytic objects
used by the LPS coefficient proof. The geometric comparison remains an
explicit premise. No Frobenius action on the holomorphic cusp space is
postulated, and no embedding of a Tate coefficient field into the complex
numbers is used.
-/

set_option autoImplicit false

namespace IntervalsTuran.OriginalProof.Section2.LPS

open QEC.Coding.TannerLiftedProduct
open scoped MatrixGroups UpperHalfPlane ModularForm

noncomputable section

local instance cuspFiniteDimensional (N : ℕ) [NeZero N] :
    FiniteDimensional ℂ
      (CuspForm (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2) :=
  lpsGamma0CuspFiniteDimensional N 2

/-- A rational model for the characteristic polynomial of the genuine cusp
Hecke operator converts a complex root bound to the precise arithmetic
input used by the LPS spectral argument. -/
theorem cuspHeckeEigenvalueBound_of_charpoly_root_bound (N p : ℕ)
    [NeZero N] [Fact p.Prime] (hNp : p.Coprime N)
    (Q : Polynomial ℚ)
    (hchar : (lpsCuspHeckeLinearMap N p hNp).charpoly =
      Q.map (algebraMap ℚ ℂ))
    (hroot : ∀ z : ℂ, (Q.map (algebraMap ℚ ℂ)).IsRoot z →
      ‖z‖ ≤ 2 * Real.sqrt (p : ℝ)) :
    CuspHeckeEigenvalueBound N p hNp := by
  intro x f hf heig
  have hx : Module.End.HasEigenvalue (lpsCuspHeckeLinearMap N p hNp) (x : ℂ) :=
    Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr heig, hf⟩
  have hxroot := (Module.End.hasEigenvalue_iff_isRoot_charpoly
    (lpsCuspHeckeLinearMap N p hNp) (x : ℂ)).mp hx
  rw [hchar] at hxroot
  simpa only [Complex.norm_real, Real.norm_eq_abs] using hroot (x : ℂ) hxroot

/-- Pure polynomial data on a second coefficient field imply the sharp
bound for the genuine cusp Hecke operator, provided the actual two
characteristic polynomials are identified with `Q` and `Q²`.

This theorem does not construct the Tate realization or either comparison.
Its premises precisely record the remaining arithmetic work. -/
theorem cuspHeckeEigenvalueBound_of_pure_polynomial_comparison (N p : ℕ)
    [NeZero N] [Fact p.Prime] (hNp : p.Coprime N)
    {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (P Q : Polynomial ℚ) (hP : P.Monic) (hQ : Q.Monic)
    (F T : Module.End K V)
    (hPF : Polynomial.aeval F (P.map (algebraMap ℚ K)) = 0)
    (hquad : F * F - T * F + (p : K) • (1 : Module.End K V) = 0)
    (hTchar : T.charpoly = (Q ^ 2).map (algebraMap ℚ K))
    (hcusp : (lpsCuspHeckeLinearMap N p hNp).charpoly = Q.map (algebraMap ℚ ℂ))
    (hpure : ∀ z : ℂ, (P.map (algebraMap ℚ ℂ)).IsRoot z →
      ‖z‖ = Real.sqrt (p : ℝ)) :
    CuspHeckeEigenvalueBound N p hNp := by
  apply cuspHeckeEigenvalueBound_of_charpoly_root_bound N p hNp Q hcusp
  intro z hz
  have hp : 0 < ((p : ℚ) : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hbound := HeckePureRoots.norm_root_le_of_charpoly_sq_of_pure_annihilator
    P Q hP hQ (p : ℚ) hp F T hPF
      (by simpa only [Rat.cast_natCast] using hquad) hTchar
      (by simpa only [Rat.cast_natCast] using hpure) hz
  simpa only [Rat.cast_natCast] using hbound

local instance degreePrime : Fact (Nat.Prime 137) := ⟨by decide⟩

local instance thetaLevelNeZero (q : ℕ) [Fact q.Prime] : NeZero ((4 * q)^2) :=
  ⟨localCuspLevel_ne_zero q⟩

/-- The complete algebraic reduction to the actual fixed-137 graph.
The remaining inputs concern the true cusp characteristic polynomial and
one common-coefficient realization of the Frobenius relations and purity.
No graph spectral bound or generation hypothesis appears as an input. -/
theorem cayley_spectral_and_generation_of_pure_polynomial_comparison
    (q : ℕ) [Fact q.Prime] (hq : 137 < q) (hq4 : q % 4 = 1) (D : RootData q)
    {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (P Q : Polynomial ℚ) (hP : P.Monic) (hQ : Q.Monic)
    (F T : Module.End K V)
    (hPF : Polynomial.aeval F (P.map (algebraMap ℚ K)) = 0)
    (hquad : F * F - T * F + (137 : K) • (1 : Module.End K V) = 0)
    (hTchar : T.charpoly = (Q ^ 2).map (algebraMap ℚ K))
    (hcusp : (lpsCuspHeckeLinearMap ((4*q)^2) 137
      (localCuspLevel_coprime q hq)).charpoly = Q.map (algebraMap ℚ ℂ))
    (hpure : ∀ z : ℂ, (P.map (algebraMap ℚ ℂ)).IsRoot z →
      ‖z‖ = Real.sqrt 137) :
    (cayley q hq D).HasZeroSumBound (2 * Real.sqrt 137) ∧
      Subgroup.closure (generators q hq D : Set (PSL2 q)) = ⊤ := by
  have hbound := cuspHeckeEigenvalueBound_of_pure_polynomial_comparison
    ((4*q)^2) 137 (localCuspLevel_coprime q hq) P Q hP hQ F T
      hPF hquad hTchar hcusp (by simpa only [Nat.cast_ofNat] using hpure)
  exact ⟨cayley_zeroSumBound_of_heckeEigenvalues q hq hq4 D hbound,
    cayley_generates_of_heckeEigenvalues q hq hq4 D hbound⟩

end

end IntervalsTuran.OriginalProof.Section2.LPS
