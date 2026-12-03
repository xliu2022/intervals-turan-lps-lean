/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.

Adapted from TianyiPeng/fermats-last-theorem, commit
9e5f05a13048588eeef806e16f4cb2161801bc8a,
P2M/Sol/S_ModularCurve_qExpansion_discriminant_eq_map_X_mul_dedekindEtaUnit.lean. The complete analytic and coefficient proof is retained;
exact source hashes are recorded in j-laurent-supplier-manifest.json.
-/
module

public import IntervalsTuran.OriginalProof.Section2.ModularJLaurentSeries
public import IntervalsTuran.OriginalProof.Section2.ModularDiscriminantProduct

@[expose] public section

set_option autoImplicit false

noncomputable section

open UpperHalfPlane Complex Filter Topology
open scoped MatrixGroups PowerSeries.WithPiTopology

local notation "𝕢" => Function.Periodic.qParam

namespace ModularCurve

private lemma coeff_mul_factor_eq' {R : Type*} [CommRing R] {m n : ℕ} (hmn : m < n + 1)
    (Q : PowerSeries R) :
    PowerSeries.coeff m (Q * ((1 : PowerSeries R) - PowerSeries.X ^ (n + 1)) ^ 24) =
      PowerSeries.coeff m Q := by
  obtain ⟨S, hS⟩ : PowerSeries.X ^ (n + 1) ∣
      ((1 : PowerSeries R) - PowerSeries.X ^ (n + 1)) ^ 24 - 1 := by
    have h := sub_dvd_pow_sub_pow ((1 : PowerSeries R) - PowerSeries.X ^ (n + 1)) 1 24
    rw [one_pow, sub_sub_cancel_left] at h
    exact neg_dvd.mp h
  replace hS : ((1 : PowerSeries R) - PowerSeries.X ^ (n + 1)) ^ 24 =
      1 + PowerSeries.X ^ (n + 1) * S := by
    rw [← hS]; ring
  rw [hS, mul_add, mul_one, map_add, ← mul_assoc, mul_comm Q, mul_assoc,
    PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le.mpr hmn), add_zero]

private lemma coeff_trunc_eq_coeff_tprod (R : Type*) [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [T2Space R] (m : ℕ) {N : ℕ} (hN : m < N) :
    PowerSeries.coeff m (∏ n ∈ Finset.range N, ((1 : PowerSeries R) - PowerSeries.X ^ (n + 1)) ^ 24) =
      PowerSeries.coeff m (∏' n : ℕ, ((1 : PowerSeries R) - PowerSeries.X ^ (n + 1)) ^ 24) := by
  have hmul : Multipliable fun n : ℕ => ((1 : PowerSeries R) - PowerSeries.X ^ (n + 1)) ^ 24 :=
    (PowerSeries.WithPiTopology.multipliable_one_sub_X_pow R).pow 24
  have hlim : Tendsto (fun N => PowerSeries.coeff m
      (∏ n ∈ Finset.range N, ((1 : PowerSeries R) - PowerSeries.X ^ (n + 1)) ^ 24)) atTop
      (𝓝 (PowerSeries.coeff m (∏' n : ℕ, ((1 : PowerSeries R) - PowerSeries.X ^ (n + 1)) ^ 24))) :=
    ((PowerSeries.WithPiTopology.continuous_coeff R m).tendsto _).comp hmul.hasProd.tendsto_prod_nat
  have hconst : ∀ N', N ≤ N' →
      PowerSeries.coeff m (∏ n ∈ Finset.range N', ((1 : PowerSeries R) - PowerSeries.X ^ (n + 1)) ^ 24) =
      PowerSeries.coeff m (∏ n ∈ Finset.range N, ((1 : PowerSeries R) - PowerSeries.X ^ (n + 1)) ^ 24) := by
    intro N' hle
    induction N', hle using Nat.le_induction with
    | base => rfl
    | succ N' hle ih => rw [Finset.prod_range_succ, coeff_mul_factor_eq' (by omega), ih]
  have hev : (fun N' => PowerSeries.coeff m
      (∏ n ∈ Finset.range N', ((1 : PowerSeries R) - PowerSeries.X ^ (n + 1)) ^ 24)) =ᶠ[atTop]
      fun _ => PowerSeries.coeff m
        (∏ n ∈ Finset.range N, ((1 : PowerSeries R) - PowerSeries.X ^ (n + 1)) ^ 24) :=
    eventually_atTop.mpr ⟨N, hconst⟩
  exact tendsto_nhds_unique tendsto_const_nhds (hlim.congr' hev)

private lemma tprod_eq_map_dedekindEtaUnit :
    (∏' n : ℕ, ((1 : PowerSeries ℂ) - PowerSeries.X ^ (n + 1)) ^ 24) =
      dedekindEtaUnit.map (Int.castRingHom ℂ) := by
  ext m
  rw [dedekindEtaUnit, etaProd,
    ← ((PowerSeries.WithPiTopology.multipliable_one_sub_X_pow ℤ).tprod_pow 24),
    PowerSeries.coeff_map, ← coeff_trunc_eq_coeff_tprod ℂ m (Nat.lt_succ_self m),
    ← coeff_trunc_eq_coeff_tprod ℤ m (Nat.lt_succ_self m), ← PowerSeries.coeff_map,
    map_prod (PowerSeries.map (Int.castRingHom ℂ))]
  simp

end ModularCurve

open ModularCurve in
theorem ModularCurve.qExpansion_discriminant_eq_map_X_mul_dedekindEtaUnit : UpperHalfPlane.qExpansion 1 ModularForm.discriminant = PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.X * ModularCurve.dedekindEtaUnit) := by
  rw [qExpansion_discriminant_eq_X_mul_tprod, map_mul, PowerSeries.map_X,
    tprod_eq_map_dedekindEtaUnit]
end
