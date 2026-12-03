/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
Source: TianyiPeng/fermats-last-theorem,
9e5f05a13048588eeef806e16f4cb2161801bc8a.
Exact original retained in verification/resume-work/arithmetic/upstream/.
-/

module

public import IntervalsTuran.OriginalProof.Section2.ComplexPowerSumGrowth
public import IntervalsTuran.OriginalProof.Section2.BombieriClosedPointUpper
public import IntervalsTuran.OriginalProof.Section2.BombieriClosedPointLower
public import IntervalsTuran.OriginalProof.Section2.FiniteFieldZetaPolynomial

@[expose] public section

/-! # Purity of the actual closed-point zeta polynomial

The proved upper and lower estimates bound every root by the square root of
the constant-field cardinality. The exact constant coefficient forces equality
for every root. All counts are on the native discrete places.
-/

set_option autoImplicit false
noncomputable section
open scoped IntermediateField
open IntervalsTuran.OriginalProof.Section2.ComplexPowerSumGrowth

namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve

theorem norm_eq_sqrt_of_monic_closedPointCounts
    (k F : Type*) [Field k] [Finite k] [Field F] [Algebra k F]
    (hfg : ∃ x : F, Transcendental k x ∧ FiniteDimensional k⟮x⟯ F)
    (hC : ConstantsAreBase k F)
    (P : Polynomial ℤ) (hP : P.Monic) (hdeg : P.natDegree = 2 * genusFF k F)
    (h0 : P.coeff 0 = (Nat.card k : ℤ) ^ genusFF k F)
    (hcount : ∀ n : ℕ, 0 < n →
      ((∑ d ∈ Nat.divisors n,
          d * Nat.card {v : Place k F | v.deg = d} : ℕ) : ℂ) =
        (Nat.card k : ℂ) ^ n + 1 -
          (((P.map (Int.castRingHom ℂ)).roots.map (fun z => z ^ n)).sum)) :
    ∀ z ∈ (P.map (Int.castRingHom ℂ)).roots, ‖z‖ = Real.sqrt (Nat.card k : ℝ) := by
  classical
  have hup := sum_divisors_mul_card_places_lt_of_even_of_exists_transcendental k F hfg hC
  obtain ⟨m, hm, c, hlow⟩ :=
    exists_sub_le_sum_divisors_mul_card_places_of_exists_transcendental k F hfg hC

  set q : ℕ := Nat.card k with hq_def
  set g₀ : ℕ := AlgebraicCurve.genusFF k F with hg₀
  set g : ℕ := AlgebraicCurve.genusFF k F with hg
  set B : ℕ → ℕ := fun r =>
    ∑ d ∈ Nat.divisors r, d * Nat.card {v : AlgebraicCurve.Place k F | v.deg = d} with hB_def
  set Pc : Polynomial ℂ := P.map (Int.castRingHom ℂ) with hPc
  set Rt : Multiset ℂ := Pc.roots with hRt
  have hq1 : 1 < q := Finite.one_lt_card
  set R : ℝ := Real.sqrt (q : ℝ) with hR_def
  have hRpos : 0 < R := Real.sqrt_pos.mpr (by exact_mod_cast (zero_lt_one.trans hq1))

  set α : Rt.ToType → ℂ := fun x => x.1 with hα
  have hsumα : ∀ f : ℂ → ℂ, ∑ x, f (α x) = (Rt.map f).sum := by
    intro f
    rw [Finset.sum_eq_multiset_sum]
    conv_rhs => rw [← Multiset.map_univ_coe Rt]
    rw [Multiset.map_map]
    rfl

  have hS : ∀ r : ℕ, 1 ≤ r → ((B r : ℕ) : ℂ) = (q : ℂ) ^ r + 1 - ∑ x, α x ^ r := by
    intro r hr
    rw [hsumα (fun z => z ^ r)]
    exact hcount r hr

  set r₀ : ℕ := (g₀ + 1) ^ 4 with hr₀_def
  have hr₀ : (g₀ + 1) ^ 4 < q ^ r₀ := Nat.lt_pow_self hq1
  set Ms : ℕ := 2 * m * r₀ with hM_def
  have hr₀pos : 0 < r₀ := by positivity
  have hMpos : 0 < Ms := by positivity
  set C : ℝ := max (2 * (g₀ : ℝ) + 1) c with hC_def
  have key : ∀ N : ℕ, 1 ≤ N → ‖∑ x, (α x ^ Ms) ^ N‖ ≤ C * (R ^ Ms) ^ N := by
    intro N hN
    have hr0 : 0 < Ms * N := Nat.mul_pos hMpos hN
    have hreven : Even (Ms * N) := ⟨m * r₀ * N, by rw [hM_def]; ring⟩
    have hmr : m ∣ Ms * N := ⟨2 * r₀ * N, by rw [hM_def]; ring⟩
    have hr₀r : r₀ ≤ Ms * N := by
      calc r₀ = 1 * 1 * r₀ * 1 := by ring
        _ ≤ 2 * m * r₀ * N := by gcongr <;> omega
    have hqr : (g₀ + 1) ^ 4 < q ^ (Ms * N) :=
      hr₀.trans_le (Nat.pow_le_pow_right hq1.le hr₀r)
    have h1 : ((B (Ms * N) : ℕ) : ℝ) < (q : ℝ) ^ (Ms * N) + 1 + (2 * (g₀ : ℝ) + 1) * R ^ (Ms * N) :=
      hup (Ms * N) hreven hqr
    have h2 : (q : ℝ) ^ (Ms * N) + 1 - c * R ^ (Ms * N) ≤ ((B (Ms * N) : ℕ) : ℝ) :=
      hlow (Ms * N) hr0 hmr
    have h3 : ((B (Ms * N) : ℕ) : ℂ) = (q : ℂ) ^ (Ms * N) + 1 - ∑ x, α x ^ (Ms * N) :=
      hS (Ms * N) (Nat.one_le_of_lt hr0)
    have hsum : ∑ x, (α x ^ Ms) ^ N = (q : ℂ) ^ (Ms * N) + 1 - ((B (Ms * N) : ℕ) : ℂ) := by
      simp_rw [← pow_mul]
      rw [h3]
      ring
    have hcast : (q : ℂ) ^ (Ms * N) + 1 - ((B (Ms * N) : ℕ) : ℂ) =
        (((q : ℝ) ^ (Ms * N) + 1 - ((B (Ms * N) : ℕ) : ℝ) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hsum, hcast, Complex.norm_real, Real.norm_eq_abs, ← pow_mul, abs_le]
    have hRr : 0 ≤ R ^ (Ms * N) := pow_nonneg hRpos.le _
    have hC1 : (2 * (g₀ : ℝ) + 1) * R ^ (Ms * N) ≤ C * R ^ (Ms * N) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hRr
    have hC2 : c * R ^ (Ms * N) ≤ C * R ^ (Ms * N) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hRr
    constructor <;> linarith

  have hle : ∀ x, ‖α x‖ ≤ R := by
    intro x
    have := norm_le_of_norm_sum_pow_le (fun x => α x ^ Ms) (pow_pos hRpos Ms) C key x
    rw [norm_pow] at this
    exact le_of_pow_le_pow_left₀ hMpos.ne' hRpos.le this

  have hPcm : Pc.Monic := hP.map _
  have hcardRt : Fintype.card Rt.ToType = 2 * g := by
    rw [Multiset.card_coe, hRt, IsAlgClosed.card_roots_eq_natDegree, hPc, hP.natDegree_map, hdeg]
  have hprodC : ∏ x, α x = Rt.prod := by
    rw [Finset.prod_eq_multiset_prod]
    conv_rhs => rw [← Multiset.map_univ_coe Rt]
  have hPcdeg : Pc.natDegree = 2 * g := by rw [hPc, hP.natDegree_map, hdeg]
  have hcoeff : Pc.coeff 0 = Rt.prod := by
    rw [(IsAlgClosed.splits Pc).coeff_zero_eq_prod_roots_of_monic hPcm, hPcdeg,
      Even.neg_one_pow ⟨g, by ring⟩, one_mul]
  have hcoeff' : Pc.coeff 0 = ((q : ℂ)) ^ g := by
    rw [hPc, Polynomial.coeff_map, h0]
    simp [hg₀]
  have hprod : ∏ x, ‖α x‖ = R ^ Fintype.card Rt.ToType := by
    rw [← norm_prod, hprodC, ← hcoeff, hcoeff', norm_pow, hcardRt, pow_mul, hR_def,
      Real.sq_sqrt (by positivity)]
    simp

  intro z hz
  have heq := eq_of_prod_eq_pow (fun x => ‖α x‖) hRpos (fun x => norm_nonneg _) hle hprod
  obtain ⟨x, hx⟩ : ∃ x : Rt.ToType, α x = z := by
    have : z ∈ (Finset.univ.val.map fun x : Rt.ToType => x.1) := by
      rw [Multiset.map_univ_coe]; exact hz
    obtain ⟨x, -, hx⟩ := Multiset.mem_map.mp this
    exact ⟨x, hx⟩
  rw [← hx]
  exact heq x

/-- Existence and purity of the monic reciprocal zeta polynomial, including its
exact native closed-point formula. -/
theorem exists_monic_closedPointCounts_and_pure_of_exists_transcendental_of_degree_one
    {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hfg : ∃ x : F, Transcendental k x ∧ FiniteDimensional k⟮x⟯ F)
    (hC : ConstantsAreBase k F)
    (hD₁ : ∃ D : Divisor k F, Divisor.degree D = 1) :
    ∃ P : Polynomial ℤ, P.Monic ∧ P.natDegree = 2 * genusFF k F ∧
      P.coeff 0 = (Nat.card k : ℤ) ^ genusFF k F ∧
      (∀ r : ℕ, 0 < r →
        ((∑ d ∈ Nat.divisors r,
            d * Nat.card {v : Place k F | v.deg = d} : ℕ) : ℂ) =
          (Nat.card k : ℂ) ^ r + 1 -
            (((P.map (Int.castRingHom ℂ)).roots.map (fun z => z ^ r)).sum)) ∧
      (∀ z ∈ (P.map (Int.castRingHom ℂ)).roots,
        ‖z‖ = Real.sqrt (Nat.card k : ℝ)) := by
  obtain ⟨P, hP, hdeg, h0, hcount⟩ :=
    exists_monic_closedPointCounts_of_exists_transcendental_of_degree_one hfg hC hD₁
  exact ⟨P, hP, hdeg, h0, hcount,
    norm_eq_sqrt_of_monic_closedPointCounts k F hfg hC P hP hdeg h0 hcount⟩

end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve
