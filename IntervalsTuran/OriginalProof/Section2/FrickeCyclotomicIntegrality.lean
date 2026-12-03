/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

The orbit-product proof is adapted from the fixed upstream
TianyiPeng/fermats-last-theorem@9e5f05a13048588eeef806e16f4cb2161801bc8a,
S_WLight_frickeFunction_orbit_package (originally Anthropic, PBC), using
this project's actual Fricke generators and proved Fourier coefficient field.
-/
module

public import IntervalsTuran.OriginalProof.Section2.LevelOneJCoefficientPrinciple
public import IntervalsTuran.OriginalProof.Section2.FrickeIndexAction

/-! # The actual Fricke generators are integral over K[j]

The finite orbit product has coefficients in the actual cyclotomic Fourier
ring and is invariant under SL₂(Z). The proved coefficient principle therefore
expresses every coefficient as a polynomial in j with cyclotomic coefficients.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open UpperHalfPlane ModularForm Polynomial
open scoped Manifold MatrixGroups ModularForm

namespace IntervalsTuran.OriginalProof.Section2.FrickeCyclotomicIntegrality

open AnalyticJBasic LevelNFunctionRing FrickeIndexAction
open FrickeCyclotomicQExpansion ModularPoleCoefficientRing
open scoped FrickeIndexAction

def ringK (K : IntermediateField ℚ ℂ) (N : ℕ) : Subalgebra K (ℍ → ℂ) :=
  Algebra.adjoin K (generators N)

theorem fricke_mem_ringK (K : IntermediateField ℚ ℂ) {N : ℕ}
    {a : Fin 2 → ZMod N} (ha : a ≠ 0) : fricke N a ∈ ringK K N :=
  Algebra.subset_adjoin (fricke_mem_generators N ha)

theorem kPole_of_mem_ringK {K : IntermediateField ℚ ℂ} {N : ℕ} [NeZero N]
    (hK : cyclotomicField N ≤ K) {f : ℍ → ℂ} (hf : f ∈ ringK K N) : KPole K N f := by
  apply kPole_of_mem_adjoin (T := generators N) _ hf
  rintro g (rfl | ⟨a, ha, rfl⟩)
  · exact kPole_actual_j K N
  · exact kPole_actual_fricke K hK ha

theorem fricke_hperm {N : ℕ} [NeZero N] (γ : SL(2, ℤ)) :
    ∃ σ : Equiv.Perm (FrickeIdx N), ∀ i τ, fricke N i.1 (γ • τ) = fricke N (σ i).1 τ :=
  ⟨vecMulPerm N γ, fun i τ => FrickeModularity.fricke_slash i.1 γ τ⟩

lemma coeff_X_sub_C_mul (a : ℂ) (p : Polynomial ℂ) (k : ℕ) :
    ((X - C a) * p).coeff k = (if k = 0 then 0 else p.coeff (k - 1)) - a * p.coeff k := by
  rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
  congr 1
  cases k with
  | zero => simp [Polynomial.mul_coeff_zero]
  | succ k' => simp [Polynomial.coeff_X_mul]

variable {I : Type*} [Fintype I] (h : I → ℍ → ℂ)

def orbitCoeff (k : ℕ) : ℍ → ℂ := fun τ => (∏ i, (X - C (h i τ))).coeff k

theorem orbitCoeff_slash_invariant
    (hperm : ∀ γ : SL(2, ℤ), ∃ σ : Equiv.Perm I, ∀ i τ, h i (γ • τ) = h (σ i) τ)
    (k : ℕ) (γ : SL(2, ℤ)) : orbitCoeff h k ∣[(0 : ℤ)] γ = orbitCoeff h k := by
  obtain ⟨σ, hσ⟩ := hperm γ
  funext τ
  simp only [SL_slash_apply, neg_zero, zpow_zero, mul_one]
  show (∏ i, (X - C (h i (γ • τ)))).coeff k = (∏ i, (X - C (h i τ))).coeff k
  apply congrArg (fun P : Polynomial ℂ => P.coeff k)
  calc ∏ i, (X - C (h i (γ • τ)))
      = ∏ i, (X - C (h (σ i) τ)) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [hσ i τ]
    _ = ∏ i, (X - C (h i τ)) := Equiv.prod_comp σ (fun i' => X - C (h i' τ))

variable {N : ℕ}

lemma orbitCoeffOn_frickeF_mem_levelRingK [NeZero N] (s : Finset (FrickeIdx N)) (k : ℕ) :
    (fun τ : ℍ => (∏ i ∈ s, (X - C (fricke N i.1 τ))).coeff k) ∈ ringK (cyclotomicField N) N := by
  induction s using Finset.cons_induction generalizing k with
  | empty =>
    simp only [Finset.prod_empty, Polynomial.coeff_one]
    cases k with
    | zero => exact one_mem (ringK (cyclotomicField N) N)
    | succ k' => exact zero_mem (ringK (cyclotomicField N) N)
  | cons a s ha ih =>
    cases k with
    | zero =>
      have hrw : (fun τ : ℍ =>
          (∏ i ∈ Finset.cons a s ha, (X - C (fricke N i.1 τ))).coeff 0) =
          -(fricke N a.1 * fun τ : ℍ => (∏ i ∈ s, (X - C (fricke N i.1 τ))).coeff 0) := by
        funext τ
        simp only [Finset.prod_cons, coeff_X_sub_C_mul, ite_true, Pi.neg_apply, Pi.mul_apply]
        ring
      rw [hrw]
      exact neg_mem (mul_mem (fricke_mem_ringK (cyclotomicField N) a.2) (ih 0))
    | succ k' =>
      have hrw : (fun τ : ℍ =>
          (∏ i ∈ Finset.cons a s ha, (X - C (fricke N i.1 τ))).coeff (k' + 1)) =
          ((fun τ : ℍ => (∏ i ∈ s, (X - C (fricke N i.1 τ))).coeff k') -
            fricke N a.1 * fun τ : ℍ =>
              (∏ i ∈ s, (X - C (fricke N i.1 τ))).coeff (k' + 1)) := by
        funext τ
        simp only [Finset.prod_cons, coeff_X_sub_C_mul, ite_eq_right (Nat.succ_ne_zero k'),
          Nat.add_sub_cancel, Pi.sub_apply, Pi.mul_apply]
      rw [hrw]
      exact sub_mem (ih k') (mul_mem (fricke_mem_ringK (cyclotomicField N) a.2) (ih (k' + 1)))

theorem frickeF_integral_over_j_mem_kN (N : ℕ) [NeZero N] :
    ∃ P : ℕ → Polynomial ℂ,
      (∀ k i, (P k).coeff i ∈ cyclotomicField N) ∧
      ∀ (i : FrickeIdx N) (τ : ℍ),
        fricke N i.1 τ ^ Fintype.card (FrickeIdx N) +
          ∑ k ∈ Finset.range (Fintype.card (FrickeIdx N)),
            Polynomial.eval (j τ) (P k) * fricke N i.1 τ ^ k = 0 := by
  have hdesc : ∀ k : ℕ, ∃ P : Polynomial ℂ, (∀ i, P.coeff i ∈ cyclotomicField N) ∧
      orbitCoeff (fun i : FrickeIdx N => fricke N i.1) k =
        fun τ => Polynomial.eval (j τ) P := by
    intro k
    have hmem : orbitCoeff (fun i : FrickeIdx N => fricke N i.1) k ∈ ringK (cyclotomicField N) N := by
      have h1 := orbitCoeffOn_frickeF_mem_levelRingK (N := N) Finset.univ k
      exact h1
    exact LevelOneJCoefficientPrinciple.kPole_invariant_eq_polynomial_j_mem (kPole_of_mem_ringK le_rfl hmem)
      (orbitCoeff_slash_invariant (fun i : FrickeIdx N => fricke N i.1)
        (fun γ => fricke_hperm γ) k)
  choose P hPmem hP using hdesc
  refine ⟨P, hPmem, fun i τ => ?_⟩
  set Q : Polynomial ℂ := ∏ i' : FrickeIdx N, (X - C (fricke N i'.1 τ)) with hQ
  have hQmonic : Q.Monic := monic_prod_of_monic _ _ fun i' _ => monic_X_sub_C _
  have hQdeg : Q.natDegree = Fintype.card (FrickeIdx N) := by
    rw [hQ, natDegree_prod_of_monic _ _ (fun i' _ => monic_X_sub_C _)]
    simp
  have hroot : Polynomial.eval (fricke N i.1 τ) Q = 0 := by
    rw [hQ, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hexp := Polynomial.eval_eq_sum_range' (n := Fintype.card (FrickeIdx N) + 1)
    (by rw [hQdeg]; exact Nat.lt_succ_self _) (fricke N i.1 τ) (p := Q)
  rw [Finset.sum_range_succ] at hexp
  have hlead : Q.coeff (Fintype.card (FrickeIdx N)) = 1 := by
    have h1 := hQmonic.coeff_natDegree
    rwa [hQdeg] at h1
  have hcoeffs : ∀ k, Q.coeff k = Polynomial.eval (j τ) (P k) := by
    intro k
    have h1 := congrFun (hP k) τ
    simpa [orbitCoeff, hQ] using h1
  rw [hroot.symm, hexp, hlead, one_mul, add_comm]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by rw [hcoeffs k]


/-- Every nonzero actual Fricke generator satisfies a monic equation over the
actual cyclotomic polynomial ring in j. -/
theorem exists_monicRel (N : ℕ) [NeZero N] (a : Fin 2 → ZMod N) (ha : a ≠ 0) :
    ∃ (d : ℕ) (p : Fin d → Polynomial ℂ),
      (∀ i n, (p i).coeff n ∈ cyclotomicField N) ∧
      ∀ τ : ℍ, fricke N a τ ^ d +
        ∑ i : Fin d, (p i).eval (j τ) * fricke N a τ ^ (i : ℕ) = 0 := by
  obtain ⟨P, hP, hrel⟩ := frickeF_integral_over_j_mem_kN N
  refine ⟨Fintype.card (FrickeIdx N), fun i => P (i : ℕ), fun i n => hP i n, fun τ => ?_⟩
  rw [Fin.sum_univ_eq_sum_range
    (fun i => (P i).eval (j τ) * fricke N a τ ^ i) (Fintype.card (FrickeIdx N))]
  exact hrel ⟨a, ha⟩ τ

end IntervalsTuran.OriginalProof.Section2.FrickeCyclotomicIntegrality
