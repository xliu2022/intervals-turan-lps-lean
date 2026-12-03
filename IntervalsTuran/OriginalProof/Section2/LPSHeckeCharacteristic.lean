/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.LPSCuspHeckeBound
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-!
# Reality of the actual weight-two Hecke characteristic polynomial

The existing Petersson theory gives a real eigenbasis of the genuine cusp
operator. Its characteristic polynomial is therefore the complexification
of a monic real polynomial. This supplies the reality input in the
general-GammaH characteristic-polynomial comparison at H = top.

This result uses no bound on the eigenvalues and makes no assertion that
the coefficients are integral.
-/

@[expose] public section

set_option autoImplicit false

namespace IntervalsTuran.OriginalProof.Section2.LPS

open QEC.Coding.TannerLiftedProduct
open scoped MatrixGroups UpperHalfPlane ModularForm
open Polynomial

noncomputable section

/-- A real eigenbasis supplies a monic real characteristic polynomial,
including when the index type is empty. -/
theorem exists_real_charpoly_of_eigenbasis
    {E I : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    [Fintype I] [DecidableEq I]
    (T : Module.End ℂ E) (b : Module.Basis I ℂ E) (lambda : I → ℝ)
    (hb : ∀ i, T (b i) = (lambda i : ℂ) • b i) :
    ∃ R : Polynomial ℝ, R.Monic ∧ R.map (algebraMap ℝ ℂ) = T.charpoly := by
  classical
  have hmat : LinearMap.toMatrix b b T = Matrix.diagonal (fun i => (lambda i : ℂ)) := by
    ext i j
    simp only [LinearMap.toMatrix_apply, hb, map_smul, Module.Basis.repr_self,
      Finsupp.smul_apply, Finsupp.single_apply, Matrix.diagonal_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst j
      simp
    · simp [hij, Ne.symm hij]
  refine ⟨∏ i, (X - C (lambda i)), ?_, ?_⟩
  · exact monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C (lambda i))
  · rw [← LinearMap.charpoly_toMatrix T b, hmat, Matrix.charpoly_diagonal]
    simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    rfl

local instance realCharpolyCuspFiniteDimensional (N : ℕ) [NeZero N] :
    FiniteDimensional ℂ
      (CuspForm (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2) :=
  lpsGamma0CuspFiniteDimensional N 2

/-- The genuine weight-two cusp Hecke operator has a monic real
characteristic polynomial, by its already-proved real eigenbasis. -/
theorem exists_real_cuspHecke_charpoly
    (N p : ℕ) [NeZero N] [Fact p.Prime] (hNp : p.Coprime N) :
    ∃ R : Polynomial ℝ, R.Monic ∧
      R.map (algebraMap ℝ ℂ) = (lpsCuspHeckeLinearMap N p hNp).charpoly := by
  obtain ⟨b, lambda, hb⟩ := lpsCuspHecke_exists_realEigenBasis N p hNp
  exact exists_real_charpoly_of_eigenbasis _ b lambda hb

/-- Actual characteristic-polynomial reality, with no arithmetic bound or
geometric comparison as a premise. -/
theorem cuspHecke_charpoly_map_conj
    (N p : ℕ) [NeZero N] [Fact p.Prime] (hNp : p.Coprime N) :
    (lpsCuspHeckeLinearMap N p hNp).charpoly.map (starRingEnd ℂ) =
      (lpsCuspHeckeLinearMap N p hNp).charpoly := by
  obtain ⟨R, _, hR⟩ := exists_real_cuspHecke_charpoly N p hNp
  rw [← hR, Polynomial.map_map]
  congr 1
  ext x
  simp

end

end IntervalsTuran.OriginalProof.Section2.LPS
