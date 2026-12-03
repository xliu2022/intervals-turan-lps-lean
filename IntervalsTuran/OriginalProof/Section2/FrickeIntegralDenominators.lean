/-
The cyclotomic denominator calculation is adapted from
TianyiPeng/fermats-last-theorem@9e5f05a13048588eeef806e16f4cb2161801bc8a,
Git blob b09676b2a3400f02def84f8a46c408eecb1b657a.
The analytic Fourier identification is reused from the already checked
WeierstrassTorsionQExpansion, so no duplicate analytic-series argument is needed.
-/
module

public import IntervalsTuran.OriginalProof.Section2.FrickeCyclotomicQExpansion
public import Mathlib.Tactic

/-! # An explicit common denominator for actual Fricke Fourier coefficients -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Complex Real UpperHalfPlane ModularForm
open scoped Manifold MatrixGroups
open IntervalsTuran.OriginalProof.Section2

namespace IntervalsTuran.OriginalProof.Section2.FrickeIntegralDenominators
open LevelNFunctionRing FrickeHolomorphy FrickeSeparation
open WeierstrassTorsionHolomorphy WeierstrassTorsionCoefficients WeierstrassTorsionQExpansion
open QExpansionFieldFinite FrickeCyclotomicQExpansion

variable (N : ℕ) [NeZero N]

def zeta : ℂ := zetaN N

def AZ : Subalgebra ℤ ℂ := Algebra.adjoin ℤ {zeta N}

theorem zeta_mem : zeta N ∈ AZ N := Algebra.subset_adjoin (Set.mem_singleton _)

theorem isPrimitiveRoot_zeta : IsPrimitiveRoot (zeta N) N := Complex.isPrimitiveRoot_exp N (NeZero.ne N)

theorem zeta_pow_N : zeta N ^ N = 1 := (isPrimitiveRoot_zeta N).pow_eq_one

theorem zeta_ne_zero : zeta N ≠ 0 := by unfold zeta; exact exp_ne_zero _

theorem norm_zeta : ‖zeta N‖ = 1 := (isPrimitiveRoot_zeta N).norm'_eq_one (NeZero.ne N)

theorem zeta_inv_mem : (zeta N)⁻¹ ∈ AZ N := by
  have hN : 0 < N := NeZero.pos N
  have : (zeta N)⁻¹ = zeta N ^ (N - 1) := by
    rw [eq_comm, ← mul_inv_eq_one₀ (inv_ne_zero (zeta_ne_zero N)), inv_inv, ← pow_succ,
      Nat.sub_add_cancel hN, zeta_pow_N]
  rw [this]; exact pow_mem (zeta_mem N) _

theorem intCast_mem (z : ℤ) : (z : ℂ) ∈ AZ N := by exact_mod_cast (AZ N).algebraMap_mem z

theorem natCast_mem (n : ℕ) : (n : ℂ) ∈ AZ N := by exact_mod_cast intCast_mem N n

theorem exists_mul_one_sub_eq {a : ℕ} (ha : 0 < a) (haN : a < N) :
    ∃ y ∈ AZ N, y * (1 - zeta N ^ a) = N := by
  set x : ℂ := zeta N ^ a with hx
  have hx1 : x ≠ 1 := by
    rw [hx]
    exact (isPrimitiveRoot_zeta N).pow_ne_one_of_pos_of_lt ha.ne' haN
  have hxN : x ^ N = 1 := by rw [hx, ← pow_mul, mul_comm, pow_mul, zeta_pow_N, one_pow]
  have hgeom : ∑ k ∈ Finset.range N, x ^ k = 0 := by
    rw [geom_sum_eq hx1, hxN, sub_self, zero_div]
  refine ⟨∑ k ∈ Finset.range N, ∑ j ∈ Finset.range k, x ^ j, ?_, ?_⟩
  · refine sum_mem fun k _ => sum_mem fun j _ => ?_
    rw [hx, ← pow_mul]; exact pow_mem (zeta_mem N) _
  · calc (∑ k ∈ Finset.range N, ∑ j ∈ Finset.range k, x ^ j) * (1 - x)
        = ∑ k ∈ Finset.range N, (1 - x ^ k) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [mul_comm, mul_neg_geom_sum]
      _ = ∑ k ∈ Finset.range N, (1 : ℂ) - ∑ k ∈ Finset.range N, x ^ k := Finset.sum_sub_distrib _ _
      _ = N := by rw [hgeom, sub_zero]; simp

variable (a₁ a₂ : ℕ)
def c0 : ℂ := 1 / 12 + if a₁ = 0 then zeta N ^ a₂ / (1 - zeta N ^ a₂) ^ 2 else 0

theorem c0_mem (ha₂ : a₂ < N) (h0 : a₁ ≠ 0 ∨ a₂ ≠ 0) : (12 * (N : ℂ) ^ 2) * c0 N a₁ a₂ ∈ AZ N := by
  unfold c0
  split_ifs with h1
  · have ha₂' : 0 < a₂ := by
      rcases h0 with h | h
      · exact absurd h1 h
      · exact Nat.pos_of_ne_zero h
    obtain ⟨y, hy, hyN⟩ := exists_mul_one_sub_eq N ha₂' ha₂
    have hne : (1 - zeta N ^ a₂) ≠ 0 :=
      sub_ne_zero.mpr (Ne.symm ((isPrimitiveRoot_zeta N).pow_ne_one_of_pos_of_lt ha₂'.ne' ha₂))
    have : (12 * (N : ℂ) ^ 2) * (1 / 12 + zeta N ^ a₂ / (1 - zeta N ^ a₂) ^ 2)
        = (N : ℂ) ^ 2 + 12 * zeta N ^ a₂ * y ^ 2 := by
      rw [← hyN]; field_simp
    rw [this]
    exact add_mem (pow_mem (natCast_mem N N) 2)
      (mul_mem (mul_mem (natCast_mem N 12) (pow_mem (zeta_mem N) _)) (pow_mem hy 2))
  · rw [add_zero]
    have : (12 * (N : ℂ) ^ 2) * (1 / 12) = (N : ℂ) ^ 2 := by ring
    rw [this]; exact pow_mem (natCast_mem N N) 2


theorem wpMonCoeff_scaled_mem (ha₂ : a₂ < N) (h0 : a₁ ≠ 0 ∨ a₂ ≠ 0)
    (i : WpIdx) : (12 * (N : ℂ) ^ 2) * wpMonCoeff N a₁ a₂ i ∈ AZ N := by
  have hs : (12 * (N : ℂ) ^ 2) ∈ AZ N :=
    mul_mem (natCast_mem N 12) (pow_mem (natCast_mem N N) 2)
  rcases i with u | m | ⟨p, j⟩
  · exact c0_mem N a₁ a₂ ha₂ h0
  · change (12 * (N : ℂ) ^ 2) *
      (if a₁ = 0 then 0 else ((m : ℕ) : ℂ) * zeta N ^ (a₂ * (m : ℕ))) ∈ AZ N
    split_ifs
    · rw [mul_zero]; exact zero_mem _
    · exact mul_mem hs (mul_mem (natCast_mem N _) (pow_mem (zeta_mem N) _))
  · fin_cases j
    · exact mul_mem hs (mul_mem (natCast_mem N _) (pow_mem (zeta_mem N) _))
    · exact mul_mem hs (mul_mem (natCast_mem N _) (pow_mem (zeta_inv_mem N) _))
    · exact mul_mem hs (mul_mem (neg_mem (natCast_mem N 2)) (natCast_mem N _))

theorem wpQCoeff_scaled_mem (ha₁ : a₁ < N) (ha₂ : a₂ < N)
    (h0 : a₁ ≠ 0 ∨ a₂ ≠ 0) (n : ℕ) :
    (12 * (N : ℂ) ^ 2) * wpQCoeff N a₁ a₂ n ∈ AZ N := by
  letI : Fintype (wpMonExp N a₁ ⁻¹' {n}) := (finite_wpMonExp_fiber ha₁ n).fintype
  rw [wpQCoeff, tsum_fintype, Finset.mul_sum]
  exact sum_mem fun i _ => wpMonCoeff_scaled_mem N a₁ a₂ ha₂ h0 i

theorem qExpansion_wp_scaled_mem {a : Fin 2 → ZMod N} (ha : a ≠ 0) (n : ℕ) :
    (12 * (N : ℂ) ^ 2) * (qExpansion N (wp N a)).coeff n ∈ AZ N := by
  rw [qExpansion_wp_coeff ha]
  apply wpQCoeff_scaled_mem N _ _ (ZMod.val_lt _) (ZMod.val_lt _)
  by_contra h
  push Not at h
  apply ha
  funext i
  fin_cases i
  · exact (ZMod.val_eq_zero (a 0)).mp h.1
  · exact (ZMod.val_eq_zero (a 1)).mp h.2

theorem qExpansion_E4E6_coeff_mem_AZ (n : ℕ) :
    (qExpansion N (⇑E₄ * ⇑E₆ : ℍ → ℂ)).coeff n ∈ AZ N := by
  rw [qExpansion_coeff_width (⇑E₄ * ⇑E₆ : ℍ → ℂ)
    (NeZero.ne N) (by simpa using periodic_E4E6 1)
    (E₄.holo'.mul E₆.holo')
    ((ModularFormClass.bdd_at_infty E₄).mul (ModularFormClass.bdd_at_infty E₆)) n]
  split_ifs
  · rw [ModularForm.qExpansion_mul_coe one_pos one_mem_strictPeriods_SL,
      ← JOneESRat.isIntegralQExp_E4, ← JOneESRat.isIntegralQExp_E6, ← map_mul,
      PowerSeries.coeff_map]
    exact intCast_mem N _
  · exact zero_mem _

theorem qExpansion_fricke_scaled_mem {a : Fin 2 → ZMod N} (ha : a ≠ 0) (n : ℕ) :
    ((2592 * 12 * N ^ 2 : ℕ) : ℂ) *
        (qExpansion N (fricke N a * (ModularForm.discriminant : ℍ → ℂ))).coeff n ∈ AZ N := by
  have hE := analyticAt_cuspFunction_E4E6 (NeZero.ne N)
  have hW := analyticAt_cuspFunction_wp ha
  have hEW : AnalyticAt ℂ
      (cuspFunction N ((⇑E₄ * ⇑E₆ : ℍ → ℂ) * wp N a)) 0 := by
    rw [cuspFunction_mul hE.continuousAt hW.continuousAt]
    exact hE.mul hW
  rw [fricke_mul_discriminant_eq_smul, qExpansion_smul hEW,
    qExpansion_mul hE hW, PowerSeries.coeff_smul, PowerSeries.coeff_mul, smul_eq_mul]
  have hc :
      ((2592 * 12 * N ^ 2 : ℕ) : ℂ) *
        ((-1 / 2592) * ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
          (qExpansion N (⇑E₄ * ⇑E₆ : ℍ → ℂ)).coeff ij.1 *
            (qExpansion N (wp N a)).coeff ij.2) =
        ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
          -((qExpansion N (⇑E₄ * ⇑E₆ : ℍ → ℂ)).coeff ij.1 *
            ((12 * (N : ℂ) ^ 2) * (qExpansion N (wp N a)).coeff ij.2)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ij _ => ?_
    push_cast
    ring
  rw [hc]
  exact sum_mem fun ij _ => neg_mem (mul_mem
    (qExpansion_E4E6_coeff_mem_AZ N ij.1) (qExpansion_wp_scaled_mem N ha ij.2))

theorem exists_common_denominator {a : Fin 2 → ZMod N} (ha : a ≠ 0) :
    ∃ D : ℕ, D ≠ 0 ∧ ∀ n : ℕ,
      (D : ℂ) * (qExpansion N (fricke N a * (ModularForm.discriminant : ℍ → ℂ))).coeff n ∈
        Algebra.adjoin ℤ ({zetaN N} : Set ℂ) := by
  refine ⟨2592 * 12 * N ^ 2,
    mul_ne_zero (by norm_num) (pow_ne_zero 2 (NeZero.ne N)), ?_⟩
  exact qExpansion_fricke_scaled_mem N ha

end IntervalsTuran.OriginalProof.Section2.FrickeIntegralDenominators

