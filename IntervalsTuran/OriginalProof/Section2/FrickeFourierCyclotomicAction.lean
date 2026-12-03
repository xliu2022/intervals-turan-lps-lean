/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.FrickeCyclotomicQExpansion

/-! # Cyclotomic action on the actual Fricke Fourier series

The explicit finite coefficient fibers of the actual normalized Weierstrass
series show that sending ζ_N to ζ_N^s sends the second torsion coordinate a₂
to s a₂. Multiplication by E₄ E₆ and the rational normalization then gives
this formula for the actual Fricke generator with its discriminant pole removed.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.FrickeFourierCyclotomicAction

open UpperHalfPlane ModularForm
open scoped Manifold MatrixGroups
open WeierstrassTorsionHolomorphy WeierstrassTorsionCoefficients
open WeierstrassTorsionQExpansion FrickeSeparation FrickeHolomorphy
open FrickeCyclotomicQExpansion LevelNFunctionRing

private def zetaK (N : ℕ) : cyclotomicField N := ⟨zetaN N, zetaN_mem N⟩

private def wpMonCoeffK (N a₁ a₂ : ℕ) : WpIdx → cyclotomicField N
  | Sum.inl _ => 1 / 12 + if a₁ = 0 then zetaK N ^ a₂ / (1 - zetaK N ^ a₂) ^ 2 else 0
  | Sum.inr (Sum.inl m) => if a₁ = 0 then 0 else (m : ℕ) * zetaK N ^ (a₂ * (m : ℕ))
  | Sum.inr (Sum.inr (p, i)) =>
      ![(p.2 : ℕ) * zetaK N ^ (a₂ * (p.2 : ℕ)),
        (p.2 : ℕ) * (zetaK N)⁻¹ ^ (a₂ * (p.2 : ℕ)),
        -2 * (p.2 : ℕ)] i

private theorem coe_wpMonCoeffK (N a₁ a₂ : ℕ) (i : WpIdx) :
    (wpMonCoeffK N a₁ a₂ i : ℂ) = wpMonCoeff N a₁ a₂ i := by
  rcases i with u | m | ⟨p, i⟩
  · simp only [wpMonCoeffK, wpMonCoeff]
    split_ifs <;> rfl
  · simp only [wpMonCoeffK, wpMonCoeff]
    split_ifs <;> rfl
  · fin_cases i <;> rfl

private theorem wpMonCoeff_mod {N : ℕ} [NeZero N] (a₁ a₂ : ℕ) (i : WpIdx) :
    wpMonCoeff N a₁ (a₂ % N) i = wpMonCoeff N a₁ a₂ i := by
  have hz : zetaN N ^ (a₂ % N) = zetaN N ^ a₂ := by
    simpa only [← (isPrimitiveRoot_zetaN (NeZero.ne N)).eq_orderOf] using
      (pow_mod_orderOf (zetaN N) a₂)
  rcases i with u | m | ⟨p, i⟩
  · simp only [wpMonCoeff, hz]
  · simp only [wpMonCoeff, pow_mul, hz]
  · fin_cases i <;> simp only [wpMonCoeff, Matrix.cons_val, Matrix.head_cons,
      Matrix.head_fin_const, pow_mul, inv_pow, hz]

private theorem map_wpMonCoeffK {N : ℕ} [NeZero N] (s : ℕ)
    (φ : cyclotomicField N →+* ℂ)
    (hφ : φ (zetaK N) = zetaN N ^ s) (a₁ a₂ : ℕ) (i : WpIdx) :
    φ (wpMonCoeffK N a₁ a₂ i) = wpMonCoeff N a₁ (s * a₂ % N) i := by
  rw [wpMonCoeff_mod]
  rcases i with u | m | ⟨p, i⟩
  · simp only [wpMonCoeffK, wpMonCoeff]
    split_ifs <;> simp [hφ, pow_mul] <;> exact map_natCast φ 12
  · simp only [wpMonCoeffK, wpMonCoeff]
    split_ifs <;> simp [hφ, pow_mul, Nat.mul_assoc]
  · fin_cases i <;> simp [wpMonCoeffK, wpMonCoeff, hφ, pow_mul, Nat.mul_assoc, inv_pow] <;> exact map_natCast φ 2

/-- Coefficient transport for the exact finite exponent-fiber series. -/
theorem wpQCoeff_sigma {N a₁ : ℕ} [NeZero N] (ha₁ : a₁ < N) (a₂ n s : ℕ)
    (φ : cyclotomicField N →+* ℂ)
    (hφ : φ ⟨zetaN N, zetaN_mem N⟩ = zetaN N ^ s) :
    wpQCoeff N a₁ (s * a₂ % N) n =
      φ ⟨wpQCoeff N a₁ a₂ n, wpQCoeff_mem ha₁ a₂ n⟩ := by
  classical
  letI : Fintype (wpMonExp N a₁ ⁻¹' {n}) := (finite_wpMonExp_fiber ha₁ n).fintype
  have he : (⟨wpQCoeff N a₁ a₂ n, wpQCoeff_mem ha₁ a₂ n⟩ : cyclotomicField N) =
      ∑ i : (wpMonExp N a₁ ⁻¹' {n}), wpMonCoeffK N a₁ a₂ i := by
    apply Subtype.ext
    simp only [AddSubmonoidClass.coe_finsetSum, coe_wpMonCoeffK, wpQCoeff, tsum_fintype]
  rw [he, map_sum, wpQCoeff, tsum_fintype]
  exact Finset.sum_congr rfl fun i _ => (map_wpMonCoeffK s φ hφ a₁ a₂ i).symm

/-- The diagonal cyclotomic action on torsion indices. -/
def ds {N : ℕ} (s : ℕ) (v : Fin 2 → ZMod N) : Fin 2 → ZMod N :=
  ![v 0, (s : ZMod N) * v 1]

theorem ds_ne_zero {N s : ℕ} (hs : s.Coprime N) {v : Fin 2 → ZMod N}
    (hv : v ≠ 0) : ds s v ≠ 0 := by
  intro h
  apply hv
  have h0 : v 0 = 0 := by simpa [ds] using congrFun h 0
  have h1 : (s : ZMod N) * v 1 = 0 := by simpa [ds] using congrFun h 1
  have hu : IsUnit (s : ZMod N) := (ZMod.unitOfCoprime s hs).isUnit
  have h1' : v 1 = 0 := by simpa using hu.mul_left_cancel (h1.trans (mul_zero _).symm)
  funext i
  fin_cases i <;> simp [h0, h1']

theorem qExpansion_wp_sigma {N : ℕ} [NeZero N] {s : ℕ} (hs : s.Coprime N)
    (φ : cyclotomicField N →+* ℂ)
    (hφ : φ ⟨zetaN N, zetaN_mem N⟩ = zetaN N ^ s)
    {a : Fin 2 → ZMod N} (ha : a ≠ 0) (n : ℕ) :
    (qExpansion N (wp N (ds s a))).coeff n =
      φ ⟨(qExpansion N (wp N a)).coeff n, qExpansion_wp_coeff_mem ha n⟩ := by
  have hval : ((s : ZMod N) * a 1).val = s * (a 1).val % N := by
    rw [ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]
  rw [qExpansion_wp_coeff (ds_ne_zero hs ha)]
  simp only [ds, Matrix.cons_val_zero, Matrix.cons_val_one, hval]
  have he := wpQCoeff_sigma (ZMod.val_lt (a 0)) (a 1).val n s φ hφ
  convert he using 1
  congr 1
  apply Subtype.ext
  exact qExpansion_wp_coeff ha n

private theorem map_E4E6_coeff {N : ℕ} [NeZero N]
    (φ : cyclotomicField N →+* ℂ) (n : ℕ) :
    φ ⟨(qExpansion N (⇑ModularForm.E₄ * ⇑ModularForm.E₆ : ℍ → ℂ)).coeff n,
      qExpansion_E4E6_coeff_mem _ (NeZero.ne N) n⟩ =
      (qExpansion N (⇑ModularForm.E₄ * ⇑ModularForm.E₆ : ℍ → ℂ)).coeff n := by
  obtain ⟨q, hq⟩ := (IntermediateField.mem_bot).mp
    (qExpansion_E4E6_coeff_mem (⊥ : IntermediateField ℚ ℂ) (NeZero.ne N) n)
  have he : (⟨(qExpansion N (⇑ModularForm.E₄ * ⇑ModularForm.E₆ : ℍ → ℂ)).coeff n,
      qExpansion_E4E6_coeff_mem _ (NeZero.ne N) n⟩ : cyclotomicField N) = q := by
    apply Subtype.ext
    exact hq.symm
  rw [he, map_ratCast]
  exact hq

/-- The actual Fricke generator obeys the cyclotomic Fourier action. -/
theorem qExpansion_fricke_mul_discriminant_sigma {N : ℕ} [NeZero N]
    {s : ℕ} (hs : s.Coprime N) (φ : cyclotomicField N →+* ℂ)
    (hφ : φ ⟨zetaN N, zetaN_mem N⟩ = zetaN N ^ s)
    {a : Fin 2 → ZMod N} (ha : a ≠ 0) (n : ℕ) (z : cyclotomicField N)
    (hz : (z : ℂ) =
      (qExpansion N (fricke N a * (ModularForm.discriminant : ℍ → ℂ))).coeff n) :
    (qExpansion N (fricke N (ds s a) * (ModularForm.discriminant : ℍ → ℂ))).coeff n =
      φ z := by
  classical
  have hE := analyticAt_cuspFunction_E4E6 (NeZero.ne N)
  have hWa := analyticAt_cuspFunction_wp ha
  have hWd := analyticAt_cuspFunction_wp (ds_ne_zero hs ha)
  have hEa := hE.mul hWa
  have hEd := hE.mul hWd
  rw [← cuspFunction_mul hE.continuousAt hWa.continuousAt] at hEa
  rw [← cuspFunction_mul hE.continuousAt hWd.continuousAt] at hEd
  rw [fricke_mul_discriminant_eq_smul, qExpansion_smul hEa,
    qExpansion_mul hE hWa, PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_mul] at hz
  rw [fricke_mul_discriminant_eq_smul, qExpansion_smul hEd,
    qExpansion_mul hE hWd, PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_mul]
  have hcoe2592 : ((2592 : cyclotomicField N) : ℂ) = (2592 : ℂ) :=
    map_natCast (algebraMap (cyclotomicField N) ℂ) 2592
  have he : z = (-1 / 2592 : cyclotomicField N) *
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
        (⟨(qExpansion N (⇑ModularForm.E₄ * ⇑ModularForm.E₆ : ℍ → ℂ)).coeff ij.1,
          qExpansion_E4E6_coeff_mem _ (NeZero.ne N) ij.1⟩ : cyclotomicField N) *
        ⟨(qExpansion N (wp N a)).coeff ij.2, qExpansion_wp_coeff_mem ha ij.2⟩ := by
    apply Subtype.ext
    simpa only [IntermediateField.coe_mul, IntermediateField.coe_div,
      IntermediateField.coe_neg, IntermediateField.coe_one, hcoe2592,
      AddSubmonoidClass.coe_finsetSum] using hz
  have hφ2592 : φ (2592 : cyclotomicField N) = (2592 : ℂ) := map_natCast φ 2592
  rw [he, map_mul, map_div₀, map_neg, map_one, hφ2592, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro ij hij
  rw [map_mul, map_E4E6_coeff, qExpansion_wp_sigma hs φ hφ ha ij.2]

end IntervalsTuran.OriginalProof.Section2.FrickeFourierCyclotomicAction
