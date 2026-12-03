/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in the file LICENSE.
Source: TianyiPeng/fermats-last-theorem,
9e5f05a13048588eeef806e16f4cb2161801bc8a.
Exact source retained under verification/jacobian-work/source/upstream/.
-/
module

public import IntervalsTuran.OriginalProof.Section2.QExpansionFunctionField
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
public import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.QExpansionFieldFinite

namespace JOneESLevelOne

open ModularForm UpperHalfPlane EisensteinSeries
open scoped MatrixGroups

noncomputable abbrev q4 : PowerSeries ℂ := qExpansion 1 (E₄ : ℍ → ℂ)
noncomputable abbrev q6 : PowerSeries ℂ := qExpansion 1 (E₆ : ℍ → ℂ)

noncomputable def monomialSpan (m : ℕ) : Submodule ℂ (PowerSeries ℂ) :=
  Submodule.span ℂ (Set.range fun b : Fin (m + 1) => q4 ^ (3 * (m - b)) * q6 ^ (2 * (b : ℕ)))

theorem monomial_mem (m : ℕ) (b : ℕ) (hb : b ≤ m) :
    q4 ^ (3 * (m - b)) * q6 ^ (2 * b) ∈ monomialSpan m :=
  Submodule.subset_span ⟨⟨b, Nat.lt_succ_of_le hb⟩, rfl⟩

theorem q4_coeff_zero : PowerSeries.coeff 0 q4 = 1 :=
  E_qExpansion_coeff_zero (by norm_num) (by decide)

theorem q6_coeff_zero : PowerSeries.coeff 0 q6 = 1 :=
  E_qExpansion_coeff_zero (by norm_num) (by decide)

theorem qExpansion_discriminant :
    qExpansion 1 (CuspForm.discriminant : ℍ → ℂ) = (1728 : ℂ)⁻¹ • (q4 ^ 3 - q6 ^ 2) := by

  let A : ModularForm 𝒮ℒ 12 := (E₄.pow 3).mcast (by norm_num)
  let B : ModularForm 𝒮ℒ 12 := (E₆.pow 2).mcast (by norm_num)
  have hfun : (CuspForm.discriminant : ℍ → ℂ) = ⇑((1728 : ℂ)⁻¹ • (A - B)) := by
    funext z
    rw [CuspForm.coe_discriminant, discriminant_eq_E₄_cube_sub_E₆_sq]
    rw [smul_apply, sub_apply]
    simp only [A, B, coe_mcast, coe_pow, Pi.pow_apply, smul_eq_mul]
    ring
  rw [hfun, FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
    FunLike.coe_sub, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL]
  simp only [A, B, ModularForm.qExpansion_mcast,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]

theorem qExpansion_mem_monomialSpan (m : ℕ) :
    ∀ (k : ℤ) (_hk : k = 12 * (m : ℤ)) (h : ModularForm 𝒮ℒ k), qExpansion 1 (h : ℍ → ℂ) ∈ monomialSpan m := by
  induction m with
  | zero =>
    intro k hk h
    simp only [Nat.cast_zero, mul_zero] at hk
    subst hk
    obtain ⟨c, hc⟩ := ModularFormClass.levelOne_weight_zero_const h
    have hh : h = c • (1 : ModularForm 𝒮ℒ 0) := by
      ext z
      rw [hc, smul_apply]
      simp
    rw [hh, FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
      ModularForm.qExpansion_one]
    refine Submodule.smul_mem _ _ ?_
    have := monomial_mem 0 0 le_rfl
    simpa using this
  | succ m ih =>
    intro k hk h

    set a₀ : ℂ := PowerSeries.coeff 0 (qExpansion 1 (h : ℍ → ℂ)) with ha₀
    let P : ModularForm 𝒮ℒ k := (E₄.pow (3 * (m + 1))).mcast (by rw [hk]; push_cast; ring)
    have hP : qExpansion 1 (P : ℍ → ℂ) = q4 ^ (3 * (m + 1)) := by
      simp only [P, ModularForm.qExpansion_mcast,
        ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
    let g : ModularForm 𝒮ℒ k := h - a₀ • P
    have hg : qExpansion 1 (g : ℍ → ℂ) = qExpansion 1 (h : ℍ → ℂ) - a₀ • q4 ^ (3 * (m + 1)) := by
      simp only [g]
      rw [FunLike.coe_sub, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL, FunLike.coe_smul,
        ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL, hP]
    have hg0 : PowerSeries.coeff 0 (qExpansion 1 (g : ℍ → ℂ)) = 0 := by
      have h4 : PowerSeries.coeff 0 (q4 ^ (3 * (m + 1))) = 1 := by
        rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow,
          ← PowerSeries.coeff_zero_eq_constantCoeff_apply, q4_coeff_zero, one_pow]
      rw [hg, map_sub, map_smul, h4, smul_eq_mul, mul_one, ha₀, sub_self]

    have hΔ := ModularForm.qExpansion_eq_qExpansion_discriminant_mul g hg0
    rw [← CuspForm.coe_discriminant] at hΔ
    have hk' : k - 12 = 12 * (m : ℤ) := by rw [hk]; push_cast; ring
    have hIH := ih (k - 12) hk' (CuspForm.discriminantEquiv (g.toCuspForm hg0))

    have hh : qExpansion 1 (h : ℍ → ℂ) =
        a₀ • q4 ^ (3 * (m + 1)) + (1728 : ℂ)⁻¹ • (q4 ^ 3 - q6 ^ 2) *
          qExpansion 1 (CuspForm.discriminantEquiv (g.toCuspForm hg0) : ℍ → ℂ) := by
      rw [← qExpansion_discriminant, ← hΔ, hg]; abel
    rw [hh]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) ?_
    · have := monomial_mem (m + 1) 0 (Nat.zero_le _)
      simpa using this
    ·
      rw [smul_mul_assoc]
      refine Submodule.smul_mem _ _ ?_
      refine Submodule.span_induction (p := fun x _ => (q4 ^ 3 - q6 ^ 2) * x ∈ monomialSpan (m + 1))
        ?_ ?_ ?_ ?_ hIH
      · rintro _ ⟨b, rfl⟩
        have hb : (b : ℕ) ≤ m := Nat.lt_succ_iff.mp b.2
        rw [sub_mul]
        refine Submodule.sub_mem _ ?_ ?_
        · have := monomial_mem (m + 1) b (hb.trans (Nat.le_succ m))
          rw [show 3 * (m + 1 - (b : ℕ)) = 3 + 3 * (m - b) by omega, pow_add, mul_assoc] at this
          exact this
        · have := monomial_mem (m + 1) (b + 1) (Nat.succ_le_succ hb)
          rw [show 3 * (m + 1 - ((b : ℕ) + 1)) = 3 * (m - b) by omega,
            show 2 * ((b : ℕ) + 1) = 2 * b + 2 by ring, pow_add] at this
          rw [show q6 ^ 2 * (q4 ^ (3 * (m - ↑b)) * q6 ^ (2 * ↑b)) =
            q4 ^ (3 * (m - ↑b)) * (q6 ^ (2 * ↑b) * q6 ^ 2) by ring]
          exact this
      · simp
      · intro x y _ _ hx hy
        rw [mul_add]
        exact Submodule.add_mem _ hx hy
      · intro c x _ hx
        rw [mul_smul_comm]
        exact Submodule.smul_mem _ _ hx

end JOneESLevelOne

end IntervalsTuran.OriginalProof.Section2.QExpansionFieldFinite
