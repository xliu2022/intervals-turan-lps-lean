/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
-/
module
public import IntervalsTuran.OriginalProof.Section2.AlgebraicallyClosedNativeRiemannRoch
public import IntervalsTuran.OriginalProof.Section2.PoleDivisorDegree

/-! # Eventual dimension of the actual pole-divisor spaces

The parameter's pole divisor has positive degree. For sufficiently large
multiples, subtracting it from the native canonical divisor has negative
degree, so the already-proved native Riemann--Roch formula is exact.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 30000
noncomputable section
open KaehlerDifferential IntermediateField
namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve

theorem exists_ell_nsmul_eq_of_isAlgClosed_of_transcendental
    {K F : Type*} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (x : F) (hx : Transcendental K x) [FiniteDimensional K⟮x⟯ F]
    (D : Divisor K F) (hD : ∀ v : Place K F, D v = max 0 (-v.ord x)) :
    ell (0 : Divisor K F) = 1 ∧
    ∃ M : ℕ, 1 ≤ M ∧ ∀ N, M ≤ N →
      (ell (N • D) : ℤ) = N * Divisor.degree D + 1 - genusFF K F := by
  classical
  haveI : IsCurveOver K F := isCurveOver_of_perfectField_of_transcendental hx inferInstance
  haveI : Nonempty (Place K F) := exists_place_of_perfectField_of_transcendental hx inferInstance
  haveI : FiniteDimensional K (LSpace (0 : Divisor K F)) := finiteDimensional_lSpace _
  haveI : HasCanonicalDivisor (K := K) (F := F) := PerfectDifferentialSupport.hasCanonicalDivisor hx
  haveI : ∀ v : Place K F, v.DCoordGenerates := PerfectLocalDifferentials.dCoordGenerates hx
  have hell0 : ell (0 : Divisor K F) = 1 :=
    ell_zero_eq_one_of_constantsAreBase constantsAreBase_of_nonempty
  have hdegD : 1 ≤ Divisor.degree D := by
    have hrank := Divisor.finrank_adjoin_le_degree_of_eq_max_neg_ord x hx D hD
    have hpos : 0 < Module.finrank K⟮x⟯ F := Module.finrank_pos
    omega
  obtain ⟨v⟩ := (inferInstance : Nonempty (Place K F))
  have hω : KaehlerDifferential.D K F v.uniformizer ≠ 0 :=
    PerfectLocalDifferentials.D_ne_zero_of_ord_one hx v _ v.ord_uniformizer
  obtain ⟨hcan, hRR⟩ := native_degree_and_riemannRoch_of_isAlgClosed ⟨x, hx, inferInstance⟩
  refine ⟨hell0, 2 * genusFF K F + 1, by omega, ?_⟩
  intro N hN
  have hdegN : Divisor.degree (N • D) = (N : ℤ) * Divisor.degree D := by
    rw [map_nsmul, nsmul_eq_mul]
  have hN' : (2 : ℤ) * genusFF K F + 1 ≤ (N : ℤ) := by exact_mod_cast hN
  have hneg : Divisor.degree (canonicalDivisorOf hω - N • D) < 0 := by
    rw [map_sub, hcan hω, hdegN]
    nlinarith [Int.natCast_nonneg N]
  have hzero : ell (canonicalDivisorOf hω - N • D) = 0 := by
    rw [ell, lSpace_eq_bot_of_degree_neg hneg]
    simp
  have h := hRR hω (N • D)
  rw [hzero, Nat.cast_zero, sub_zero, hdegN] at h
  exact h

end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve

#print axioms IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.exists_ell_nsmul_eq_of_isAlgClosed_of_transcendental
