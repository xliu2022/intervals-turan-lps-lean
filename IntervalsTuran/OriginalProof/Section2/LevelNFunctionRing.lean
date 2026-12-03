/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu

The period-pair and level-N function definitions are selected from
TianyiPeng/fermats-last-theorem at commit
9e5f05a13048588eeef806e16f4cb2161801bc8a, originally copyright Anthropic, PBC.
See external-audit/adapter-v0.14/leveln-function-ring/ for the complete sources,
licenses, declaration identities, and exact adaptation record.
-/
module

public import IntervalsTuran.OriginalProof.Section2.AnalyticJAlgebra
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass

/-!
# The actual level-N Fricke function ring

The generators use the actual lattice with periods tau and one, Mathlib's
Weierstrass function, and the shared modular function `AnalyticJBasic.j`.
Membership, coercion, and polynomial-evaluation statements retain every level,
including zero. The actual j generator is transcendental in this subalgebra.

No domain, holomorphy, fraction-field structure, or geometric dimension bound
is assumed or claimed here.
-/

@[expose] public section

set_option autoImplicit false

open UpperHalfPlane

noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.LevelNFunctionRing

theorem linearIndependent_coe_upperHalfPlane_one (τ : ℍ) :
    LinearIndependent ℝ ![(τ : ℂ), (1 : ℂ)] := by
  rw [LinearIndependent.pair_iff]
  intro a b h
  have him : (a • (τ : ℂ) + b • (1 : ℂ)).im = 0 := by rw [h]; simp
  simp only [Complex.add_im, Complex.smul_im, Complex.one_im, smul_zero, add_zero] at him
  have ha : a = 0 := (mul_eq_zero.mp him).resolve_right (ne_of_gt τ.im_pos)
  subst ha
  simp only [zero_smul, zero_add, smul_eq_zero, one_ne_zero, or_false] at h
  exact ⟨rfl, h⟩

def ofTau (τ : ℍ) : PeriodPair where
  ω₁ := (τ : ℂ)
  ω₂ := 1
  indep := linearIndependent_coe_upperHalfPlane_one τ

@[simp] theorem ofTau_ω₁ (τ : ℍ) : (ofTau τ).ω₁ = (τ : ℂ) := rfl
@[simp] theorem ofTau_ω₂ (τ : ℍ) : (ofTau τ).ω₂ = 1 := rfl

@[simp] theorem ofTau_lattice (τ : ℍ) :
    (ofTau τ).lattice = Submodule.span ℤ {(τ : ℂ), 1} := rfl

def wp (N : ℕ) (v : Fin 2 → ZMod N) (τ : ℍ) : ℂ :=
  ((2 * (Real.pi : ℂ) * Complex.I) ^ 2)⁻¹ *
    PeriodPair.weierstrassP (ofTau τ)
      ((((v 0).val : ℂ) * (τ : ℂ) + ((v 1).val : ℂ)) / (N : ℂ))

def fricke (N : ℕ) (v : Fin 2 → ZMod N) (τ : ℍ) : ℂ :=
  -(ModularForm.E₄ τ * ModularForm.E₆ τ / ModularForm.discriminant τ) / 2592 * wp N v τ

def generators (N : ℕ) : Set (ℍ → ℂ) :=
  insert AnalyticJBasic.j {g : ℍ → ℂ | ∃ v : Fin 2 → ZMod N, v ≠ 0 ∧ g = fricke N v}

def ring (N : ℕ) : Subalgebra ℂ (ℍ → ℂ) :=
  Algebra.adjoin ℂ (generators N)

theorem j_mem_generators (N : ℕ) : AnalyticJBasic.j ∈ generators N :=
  Set.mem_insert _ _

theorem fricke_mem_generators (N : ℕ) {v : Fin 2 → ZMod N} (hv : v ≠ 0) :
    fricke N v ∈ generators N :=
  Set.mem_insert_of_mem _ ⟨v, hv, rfl⟩

theorem j_mem (N : ℕ) : AnalyticJBasic.j ∈ ring N :=
  Algebra.subset_adjoin (j_mem_generators N)

theorem fricke_mem (N : ℕ) {v : Fin 2 → ZMod N} (hv : v ≠ 0) : fricke N v ∈ ring N :=
  Algebra.subset_adjoin (fricke_mem_generators N hv)

def jGen (N : ℕ) : ring N :=
  ⟨AnalyticJBasic.j, j_mem N⟩

@[simp]
theorem coe_jGen (N : ℕ) : ((jGen N : ring N) : ℍ → ℂ) = AnalyticJBasic.j :=
  rfl

theorem transcendental_jGen (N : ℕ) : Transcendental ℂ (jGen N) :=
  AnalyticJAlgebra.transcendental_j_subalgebra (ring N) (j_mem N)

theorem aeval_jGen_injective (N : ℕ) :
    Function.Injective (Polynomial.aeval (jGen N) : Polynomial ℂ →ₐ[ℂ] ring N) :=
  transcendental_iff_injective.mp (transcendental_jGen N)

theorem coe_aeval_jGen (N : ℕ) (P : Polynomial ℂ) (τ : ℍ) :
    ((Polynomial.aeval (jGen N) P : ring N) : ℍ → ℂ) τ =
      P.eval (AnalyticJBasic.j τ) :=
  AnalyticJAlgebra.coe_aeval_j_subalgebra (ring N) (j_mem N) P τ

end IntervalsTuran.OriginalProof.Section2.LevelNFunctionRing
