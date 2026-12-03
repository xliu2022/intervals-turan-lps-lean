/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.LevelNAnalyticFractions
public import Mathlib.RingTheory.Invariant.Basic

/-! # Integral relations over the actual modular invariant

Finite modular symmetry and the proved invariant-ring theorem imply that every
holomorphic level-N function with pole bounds at the cusps is integral over
the actual polynomial ring C[j]. The same functions have an actual Fricke
fraction presentation. These are conclusions, not assumptions on an abstract
function-field model.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.LevelNAnalyticIntegrality

open UpperHalfPlane
open scoped MatrixGroups Manifold ModularForm IntermediateField
open AnalyticJBasic LevelNFunctionAction HolomorphicModularFunctions LevelNAnalyticFractions
open scoped LevelNFunctionField LevelNFunctionAction LevelNFixedField
open scoped LevelNAnalyticFractions.LevelGens

variable {N : ℕ} [NeZero N]

/-- An explicit monic relation obtained from the finite action on the genuine
ring of holomorphic functions. -/
theorem LevelGens.exists_monicRel (D : LevelNAnalyticFractions.LevelGens N) (a : D.ring) :
    ∃ (d : ℕ) (p : Fin d → Polynomial ℂ), ∀ τ : ℍ,
      (a : ℍ → ℂ) τ ^ d +
        ∑ i : Fin d, (p i).eval (j τ) * (a : ℍ → ℂ) τ ^ (i : ℕ) = 0 := by
  let : Algebra (Polynomial ℂ) D.ring := (Polynomial.aeval D.jA).toRingHom.toAlgebra
  have : Algebra.IsInvariant (Polynomial ℂ) D.ring (LevelGrp N) := ⟨by
    intro x hx
    obtain ⟨P, hP⟩ := D.ring_fixed_eq_aeval_j x hx
    exact ⟨P, hP.symm⟩⟩
  obtain ⟨P, hP, hzero⟩ :=
    (Algebra.IsInvariant.isIntegral (Polynomial ℂ) D.ring (LevelGrp N)).1 a
  change Polynomial.aeval a P = 0 at hzero
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ,
    hP.coeff_natDegree, one_smul] at hzero
  refine ⟨P.natDegree, fun i => P.coeff (i : ℕ), fun τ => ?_⟩
  let ev : D.ring →+* ℂ :=
    (Pi.evalRingHom (fun _ : ℍ => ℂ) τ).comp D.ring.val.toRingHom
  have hev (Q : Polynomial ℂ) :
      ev (algebraMap (Polynomial ℂ) D.ring Q) = Q.eval (j τ) :=
    congrFun (D.coe_aeval_jA Q) τ
  have he := congrArg ev hzero
  simp only [Algebra.smul_def, map_add, map_sum, map_mul, map_pow, map_zero, hev] at he
  rw [Fin.sum_univ_eq_sum_range
    (fun k => (P.coeff k).eval (j τ) * (a : ℍ → ℂ) τ ^ k) P.natDegree]
  exact (add_comm _ _).trans he

theorem mdifferentiable_comp_smul {F : ℍ → ℂ}
    (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F) (γ : SL(2, ℤ)) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (F ∘ (γ • ·)) := by
  have h : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (F ∣[(0 : ℤ)] γ) := hF.slash 0 _
  have he : F ∣[(0 : ℤ)] γ = F ∘ (γ • ·) := by
    funext τ
    simp only [ModularForm.SL_slash_apply, neg_zero, zpow_zero, mul_one]
    rfl
  rwa [he] at h

/-- The actual modular orbit adjoined to the already constructed Fricke ring. -/
def orbitFamily (F : ℍ → ℂ) (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F)
    (hpb : ∀ γ : SL(2, ℤ), ∃ m : ℕ,
      IsBoundedAtImInfty ((F ∘ (γ • ·)) * ModularForm.discriminant ^ m))
    (hinv : ∀ γ ∈ CongruenceSubgroup.Gamma N, ∀ τ : ℍ, F (γ • τ) = F τ) :
    LevelNAnalyticFractions.LevelGens N where
  S := LevelNFunctionRing.generators N ∪ Set.range (fun γ : SL(2, ℤ) => F ∘ (γ • ·))
  levelGen_subset := Set.subset_union_left
  poleBounded := by
    rintro f (hf | ⟨γ, rfl⟩)
    · exact LevelNFixedField.generators_poleBounded N f hf
    · refine ⟨mdifferentiable_comp_smul hF γ, ?_⟩
      simpa only [CuspForm.coe_discriminant] using hpb γ
  smul_mem := by
    rintro δ f (hf | ⟨γ, rfl⟩)
    · exact Or.inl (smul_mem_generators δ hf)
    · exact Or.inr ⟨γ * δ⁻¹, by ext τ; simp only [Function.comp_apply, sl_smul_apply, mul_smul]⟩
  invariant := by
    rintro f (hf | ⟨γ, rfl⟩) δ hδ τ
    · exact (LevelNAnalyticFractions.LevelGens.std N).invariant f hf δ hδ τ
    · have h := hinv (γ * δ * γ⁻¹)
        ((CongruenceSubgroup.Gamma_normal N).conj_mem δ hδ γ) (γ • τ)
      simpa only [Function.comp_apply, mul_smul, inv_smul_smul] using h

theorem self_mem_orbitFamily (F : ℍ → ℂ)
    (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F)
    (hpb : ∀ γ : SL(2, ℤ), ∃ m : ℕ,
      IsBoundedAtImInfty ((F ∘ (γ • ·)) * ModularForm.discriminant ^ m))
    (hinv : ∀ γ ∈ CongruenceSubgroup.Gamma N, ∀ τ : ℍ, F (γ • τ) = F τ) :
    F ∈ (orbitFamily (N := N) F hF hpb hinv).S := by
  refine Or.inr ⟨1, ?_⟩
  ext τ
  simp

/-- Holomorphic level-N modular functions with cusp pole bounds are actual
fractions of the fixed Fricke ring. -/
theorem exists_levelRing_frac_of_invariant {F : ℍ → ℂ}
    (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F)
    (hpb : ∀ γ : SL(2, ℤ), ∃ m : ℕ,
      IsBoundedAtImInfty ((F ∘ (γ • ·)) * ModularForm.discriminant ^ m))
    (hinv : ∀ γ ∈ CongruenceSubgroup.Gamma N, ∀ τ : ℍ, F (γ • τ) = F τ) :
    ∃ a b : LevelNFunctionRing.ring N, b ≠ 0 ∧ F * b = a :=
  (orbitFamily F hF hpb hinv).exists_frac (self_mem_orbitFamily F hF hpb hinv)

/-- The monic polynomial relation in the actual analytic j function. -/
theorem exists_monicRel_of_invariant {F : ℍ → ℂ}
    (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F)
    (hpb : ∀ γ : SL(2, ℤ), ∃ m : ℕ,
      IsBoundedAtImInfty ((F ∘ (γ • ·)) * ModularForm.discriminant ^ m))
    (hinv : ∀ γ ∈ CongruenceSubgroup.Gamma N, ∀ τ : ℍ, F (γ • τ) = F τ) :
    ∃ (d : ℕ) (p : Fin d → Polynomial ℂ), ∀ τ : ℍ,
      F τ ^ d + ∑ i : Fin d, (p i).eval (j τ) * F τ ^ (i : ℕ) = 0 :=
  LevelGens.exists_monicRel (orbitFamily F hF hpb hinv)
    ⟨F, Algebra.subset_adjoin (self_mem_orbitFamily F hF hpb hinv)⟩

end IntervalsTuran.OriginalProof.Section2.LevelNAnalyticIntegrality
