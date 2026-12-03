/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.FrickeSeparation
public import IntervalsTuran.OriginalProof.Section2.QExpansionFiniteGeneration

/-! # Cyclotomic coefficients of the actual Fricke generators

The finite coefficient fibers of the explicit Weierstrass series show that
its width-N Fourier coefficients lie in Q(exp(2πi/N)). Multiplying the actual
Fricke generator by the discriminant preserves this coefficient field and
removes its cusp pole. No rational structure of a modular curve is assumed.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.FrickeCyclotomicQExpansion

open UpperHalfPlane ModularForm
open scoped Manifold MatrixGroups
open LevelNFunctionRing FrickeHolomorphy FrickeSeparation
open WeierstrassTorsionHolomorphy WeierstrassTorsionCoefficients WeierstrassTorsionQExpansion
open QExpansionFieldFinite

def cyclotomicField (N : ℕ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {zetaN N}

theorem zetaN_mem (N : ℕ) : zetaN N ∈ cyclotomicField N :=
  IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)

theorem wpMonCoeff_mem (N a₁ a₂ : ℕ) (i : WpIdx) :
    wpMonCoeff N a₁ a₂ i ∈ cyclotomicField N := by
  have hz := zetaN_mem N
  rcases i with u | m | ⟨p, i⟩
  · simp only [wpMonCoeff]
    apply add_mem (div_mem (one_mem _) (natCast_mem _ 12))
    split_ifs
    · exact div_mem (pow_mem hz _) (pow_mem (sub_mem (one_mem _) (pow_mem hz _)) _)
    · exact zero_mem _
  · simp only [wpMonCoeff]
    split_ifs
    · exact zero_mem _
    · exact mul_mem (natCast_mem _ _) (pow_mem hz _)
  · fin_cases i
    · exact mul_mem (natCast_mem _ _) (pow_mem hz _)
    · exact mul_mem (natCast_mem _ _) (pow_mem (inv_mem hz) _)
    · exact mul_mem (neg_mem (natCast_mem _ 2)) (natCast_mem _ _)

theorem wpQCoeff_mem {N a₁ : ℕ} (ha₁ : a₁ < N) (a₂ n : ℕ) :
    wpQCoeff N a₁ a₂ n ∈ cyclotomicField N := by
  have : Fintype (wpMonExp N a₁ ⁻¹' {n}) := (finite_wpMonExp_fiber ha₁ n).fintype
  rw [wpQCoeff, tsum_fintype]
  exact sum_mem fun i _ => wpMonCoeff_mem N a₁ a₂ i

theorem qExpansion_wp_coeff_mem {N : ℕ} [NeZero N] {a : Fin 2 → ZMod N}
    (ha : a ≠ 0) (n : ℕ) : (qExpansion N (wp N a)).coeff n ∈ cyclotomicField N := by
  rw [qExpansion_wp_coeff ha]
  exact wpQCoeff_mem (ZMod.val_lt (a 0)) (a 1).val n

theorem coeff_mul_mem (K : IntermediateField ℚ ℂ) {p q : PowerSeries ℂ}
    (hp : ∀ n, p.coeff n ∈ K) (hq : ∀ n, q.coeff n ∈ K) (n : ℕ) :
    (p * q).coeff n ∈ K := by
  rw [PowerSeries.coeff_mul]
  exact sum_mem fun i _ => mul_mem (hp i.1) (hq i.2)

theorem qExpansion_E4E6_coeff_mem (K : IntermediateField ℚ ℂ) {N : ℕ}
    (hN : N ≠ 0) (n : ℕ) :
    (qExpansion N (⇑ModularForm.E₄ * ⇑ModularForm.E₆ : ℍ → ℂ)).coeff n ∈ K := by
  rw [qExpansion_coeff_width (⇑ModularForm.E₄ * ⇑ModularForm.E₆ : ℍ → ℂ)
    hN (by simpa using periodic_E4E6 1)
    (ModularForm.E₄.holo'.mul ModularForm.E₆.holo')
    ((ModularFormClass.bdd_at_infty ModularForm.E₄).mul
      (ModularFormClass.bdd_at_infty ModularForm.E₆)) n]
  split_ifs
  · rw [ModularForm.qExpansion_mul_coe one_pos one_mem_strictPeriods_SL,
      ← JOneESRat.isIntegralQExp_E4, ← JOneESRat.isIntegralQExp_E6]
    apply coeff_mul_mem
    · intro m
      rw [PowerSeries.coeff_map]
      exact K.intCast_mem _
    · intro m
      rw [PowerSeries.coeff_map]
      exact K.intCast_mem _
  · exact zero_mem _

theorem fricke_mul_discriminant_eq_smul {N : ℕ} (a : Fin 2 → ZMod N) :
    fricke N a * (ModularForm.discriminant : ℍ → ℂ) =
      (-1 / 2592 : ℂ) • ((⇑ModularForm.E₄ * ⇑ModularForm.E₆ : ℍ → ℂ) * wp N a) := by
  funext τ
  simpa only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, CuspForm.coe_discriminant, mul_assoc]
    using fricke_mul_discriminant a τ

theorem periodic_fricke_mul_discriminant {N : ℕ} [NeZero N]
    {a : Fin 2 → ZMod N} (ha : a ≠ 0) :
    Function.Periodic
      ((fricke N a * (ModularForm.discriminant : ℍ → ℂ)) ∘ ofComplex) N := by
  rw [fricke_mul_discriminant_eq_smul]
  have h := (periodic_E4E6 N).mul (periodic_wp ha)
  intro z
  exact congrArg (fun c : ℂ => (-1 / 2592 : ℂ) * c) (h z)

theorem qExpansion_fricke_mul_discriminant_coeff_mem {N : ℕ} [NeZero N]
    {a : Fin 2 → ZMod N} (ha : a ≠ 0) (n : ℕ) :
    (qExpansion N (fricke N a * (ModularForm.discriminant : ℍ → ℂ))).coeff n ∈
      cyclotomicField N := by
  have hE := analyticAt_cuspFunction_E4E6 (NeZero.ne N)
  have hW := analyticAt_cuspFunction_wp ha
  have hEW : AnalyticAt ℂ
      (cuspFunction N ((⇑ModularForm.E₄ * ⇑ModularForm.E₆ : ℍ → ℂ) * wp N a)) 0 := by
    rw [cuspFunction_mul hE.continuousAt hW.continuousAt]
    exact hE.mul hW
  rw [fricke_mul_discriminant_eq_smul, qExpansion_smul hEW,
    qExpansion_mul hE hW, PowerSeries.coeff_smul, smul_eq_mul]
  exact mul_mem (div_mem (neg_mem (one_mem _)) (natCast_mem _ 2592))
    (coeff_mul_mem (cyclotomicField N)
      (qExpansion_E4E6_coeff_mem _ (NeZero.ne N)) (qExpansion_wp_coeff_mem ha) n)

end IntervalsTuran.OriginalProof.Section2.FrickeCyclotomicQExpansion
