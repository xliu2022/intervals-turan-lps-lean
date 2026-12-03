/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Adapted from the fixed upstream even-weight basis proof. Its spanning,
Fourier coefficient, and finite-dimensionality suppliers are actual proved
modules for the original congruence subgroup and complex cusp-form space.
-/
module

public import IntervalsTuran.OriginalProof.Section2.ModularFormFrickeFourier
public import IntervalsTuran.OriginalProof.Section2.ArithmeticModularFiniteDimension

/-! # An actual cyclotomic basis for even-weight Gamma-one cusp forms -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Complex UpperHalfPlane ModularForm CongruenceSubgroup
open scoped Real MatrixGroups ModularForm

namespace IntervalsTuran.OriginalProof.Section2.GammaOneCyclotomicBasis

local notation "jf" => AnalyticJBasic.j
local notation "fricke" => LevelNFunctionRing.fricke
local notation "kN" => FrickeCyclotomicQExpansion.cyclotomicField

variable (N : ℕ)

theorem Gamma_le_Gamma1 : CongruenceSubgroup.Gamma N ≤ Gamma1 N := by
  intro g hg
  rw [Gamma_mem] at hg
  rw [Gamma1_mem]
  exact ⟨hg.1, hg.2.2.2, hg.2.2.1⟩

theorem exists_abm {k : ℤ} (hk : Even k) :
    ∃ a b m : ℕ, k + 4 * (a : ℤ) + 6 * (b : ℤ) = 12 * (m : ℤ) := by
  obtain ⟨r, rfl⟩ := hk
  rcases le_or_gt 0 r with hr | hr
  · refine ⟨r.toNat, r.toNat, r.toNat, ?_⟩
    rw [Int.toNat_of_nonneg hr]; ring
  · refine ⟨2 * (-r).toNat, (-r).toNat, (-r).toNat, ?_⟩
    have h : ((-r).toNat : ℤ) = -r := Int.toNat_of_nonneg (by omega)
    push_cast
    rw [h]; ring

local notation "Γ₁ℝ" M => ((Gamma1 M : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ))

theorem exists_basis_gamma1_qCoeff_mem_adjoin_exp_of_even (N : ℕ) [NeZero N] (k : ℤ) (hk : Even k) :
    ∃ (n : ℕ) (b : Module.Basis (Fin n) ℂ (CuspForm (Γ₁ℝ N) k)),
      ∀ (i : Fin n) (m : ℕ), (qExpansion 1 (b i : ℍ → ℂ)).coeff m ∈ kN N := by
  classical
  obtain ⟨a, b, m, habm⟩ := exists_abm hk

  set S : Set (CuspForm (Γ₁ℝ N) k) := {f : CuspForm (Γ₁ℝ N) k |
      ∃ P Q : MvPolynomial (Option {v : Fin 2 → ZMod N // v ≠ 0}) ℂ,
        (∀ mo, P.coeff mo ∈ kN N) ∧ (∀ mo, Q.coeff mo ∈ kN N) ∧
        MvPolynomial.aeval (fun o : Option {v : Fin 2 → ZMod N // v ≠ 0} =>
          o.elim jf fun v => fricke N v.1) Q ≠ 0 ∧
        ∀ τ : ℍ, f τ * (ModularForm.E₄ τ ^ a * ModularForm.E₆ τ ^ b) *
            MvPolynomial.aeval (fun o : Option {v : Fin 2 → ZMod N // v ≠ 0} =>
              o.elim jf fun v => fricke N v.1) Q τ =
          ModularForm.discriminant τ ^ m *
            MvPolynomial.aeval (fun o : Option {v : Fin 2 → ZMod N // v ≠ 0} =>
              o.elim jf fun v => fricke N v.1) P τ} with hS
  have hspan : Submodule.span ℂ S = ⊤ :=
    CuspFrickeSpan.span_frickeRational_E4_pow_E6_pow_eq_top N
      (Gamma1 N) (Gamma_le_Gamma1 N) k a b m habm

  have hcoef : ∀ f ∈ S, ∀ n : ℕ, (qExpansion 1 (f : ℍ → ℂ)).coeff n ∈ kN N := by
    rintro f ⟨P, Q, hP, hQ, hQ0, hid⟩ n
    exact ModularFormFrickeFourier.main (N := N) LevelNFunctionRing.ofTau (fun _ => ⟨rfl, rfl⟩)
      (LevelNFunctionRing.wp N) (fun _ _ => rfl) (fricke N) (fun _ _ => rfl) jf
      (fun _ => rfl) (kN N) rfl k a b m (f : ModularForm (Γ₁ℝ N) k) P Q hP hQ
      hQ0 hid n

  haveI : FiniteDimensional ℂ (CuspForm (Γ₁ℝ N) k) := CuspForm.finiteDimensional_of_isArithmetic _ k
  obtain ⟨t, ht_sub, ht_span, ht_ind⟩ := exists_linearIndependent ℂ S
  have ht_fin : t.Finite := LinearIndependent.set_finite_of_isNoetherian ht_ind
  letI : Fintype t := ht_fin.fintype
  have htop : ⊤ ≤ Submodule.span ℂ (Set.range ((↑) : t → CuspForm (Γ₁ℝ N) k)) := by
    rw [Subtype.range_coe, ht_span, hspan]
  let B : Module.Basis t ℂ (CuspForm (Γ₁ℝ N) k) := Module.Basis.mk ht_ind htop
  let e : t ≃ Fin (Fintype.card t) := Fintype.equivFin t
  refine ⟨Fintype.card t, B.reindex e, fun i n => ?_⟩
  rw [Module.Basis.reindex_apply, Module.Basis.mk_apply]
  exact hcoef _ (ht_sub (e.symm i).2) n


end IntervalsTuran.OriginalProof.Section2.GammaOneCyclotomicBasis
