/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
The Weierstrass scaling proof is adapted from the fixed upstream source;
the lattice criterion uses the actual proved invariant uniqueness theorem.
-/
module

public import IntervalsTuran.OriginalProof.Section2.AnalyticJOrbitSeparation

@[expose] public section
set_option autoImplicit false
noncomputable section

theorem PeriodPair.weierstrassP_scale (L : PeriodPair) (α : ℂˣ) (z : ℂ) :
    (L.scale α).weierstrassP ((α : ℂ) * z) = ((α : ℂ) ^ 2)⁻¹ * L.weierstrassP z := by
  rw [PeriodPair.weierstrassP, PeriodPair.weierstrassP,
    ← (L.scale α).latticeEquivProd.symm.toEquiv.tsum_eq,
    ← L.latticeEquivProd.symm.toEquiv.tsum_eq, ← tsum_mul_left]
  congr 1 with p
  simp only [LinearEquiv.coe_toEquiv, PeriodPair.latticeEquiv_symm_apply, PeriodPair.scale_ω₁, PeriodPair.scale_ω₂]
  rw [show (α : ℂ) * z - ((p.1 : ℂ) * (α * L.ω₁) + p.2 * (α * L.ω₂)) =
      α * (z - (p.1 * L.ω₁ + p.2 * L.ω₂)) by ring,
    show ((p.1 : ℂ) * (α * L.ω₁) + p.2 * (α * L.ω₂)) = α * (p.1 * L.ω₁ + p.2 * L.ω₂) by ring,
    mul_pow, mul_pow, one_div, one_div, one_div, one_div, mul_inv, mul_inv, mul_sub]

open ModularCurve.JSeparatesOrbits in
theorem PeriodPair.scale_lattice_eq_of_pow_four_eq_one_or_g2_eq_zero (L : PeriodPair) (α : ℂˣ)
    (h₂ : (α : ℂ) ^ 4 = 1 ∨ L.g₂ = 0) (h₃ : (α : ℂ) ^ 6 = 1 ∨ L.g₃ = 0) :
    (L.scale α).lattice = L.lattice := by
  apply PeriodPair.lattice_eq_of_g2_eq_of_g3_eq
  · rw [g₂_scale]
    rcases h₂ with h | h
    · rw [h, inv_one, one_mul]
    · rw [h, mul_zero]
  · rw [g₃_scale]
    rcases h₃ with h | h
    · rw [h, inv_one, one_mul]
    · rw [h, mul_zero]
