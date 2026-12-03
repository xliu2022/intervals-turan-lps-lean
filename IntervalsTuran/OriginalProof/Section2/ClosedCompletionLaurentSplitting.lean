/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
Adapted from S_AlgebraicCurve_tateAgreement at
9e5f05a13048588eeef806e16f4cb2161801bc8a (Git blob 0cdb5dfb...).
-/
module
public import IntervalsTuran.OriginalProof.Section2.ClosedCompletionCoefficients

/-! # Laurent principal parts split the integral lattice

Over algebraically closed constants every completed element has a unique finite
negative Laurent part. Its constant coefficients give a concrete complementary
subspace, whose shift by the uniformizer has the native residue as constant term.
-/
@[expose] public section
noncomputable section
namespace IntervalsTuran.OriginalProof.Section2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option linter.unusedSectionVars false

open AlgebraicCurve AlgebraicCurve.Place LinearMap Submodule
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsLocalRing
open ModularCurve.KwF4gRRTate

namespace ModularCurve.ClosedCompletion
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  [IsAlgClosed K] [HasCanonicalLocalResidueKStar K L] (u : Place K L) [u.FiniteResidue]

section CohenPhi


def principalPartMap : (ℕ →₀ u.ResidueField) →ₗ[K] u.adicCompletion :=
  Finsupp.lsum K fun j =>
    lmulK u ((uniformizerHat u)⁻¹ ^ (j + 1)) ∘ₗ (coefficientSection u).toLinearMap

theorem principalPartMap_apply (δ : ℕ →₀ u.ResidueField) :
    principalPartMap u δ = δ.sum fun j c => (uniformizerHat u)⁻¹ ^ (j + 1) * coefficientSection u c := by
  rw [principalPartMap, Finsupp.coe_lsum]; rfl

theorem principalPartMap_single (j : ℕ) (c : u.ResidueField) :
    principalPartMap u (Finsupp.single j c)
      = (uniformizerHat u)⁻¹ ^ (j + 1) * coefficientSection u c := by
  rw [principalPartMap_apply, Finsupp.sum_single_index]
  rw [_root_.map_zero, mul_zero]

def principalPartSpace : Submodule K u.adicCompletion := LinearMap.range (principalPartMap u)

theorem monomial_mem_principalPartSpace (j : ℕ) (c : u.ResidueField) :
    (uniformizerHat u)⁻¹ ^ (j + 1) * coefficientSection u c ∈ principalPartSpace u :=
  ⟨Finsupp.single j c, principalPartMap_single u j c⟩

end CohenPhi

section LocResComplPhi


theorem locResCompl_principalPartMap (δ : ℕ →₀ u.ResidueField) :
    kwHgfV352_localResidueCompletion u (principalPartMap u δ) = δ 0 := by
  rw [show kwHgfV352_localResidueCompletion u (principalPartMap u δ)
      = localResidueCompletionₗ u (principalPartMap u δ) from rfl,
    principalPartMap_apply, map_finsuppSum]
  refine (Finsupp.sum_eq_single 0 (fun j _ hj0 => ?_) (fun _ => ?_)).trans ?_
  · show kwHgfV352_localResidueCompletion u _ = 0
    rw [localResidueCompletion_mul_coefficientSection u,
      locResCompl_uniformizerHat_inv_pow_succ u (Nat.one_le_iff_ne_zero.mpr hj0), zero_mul]
  · show kwHgfV352_localResidueCompletion u _ = 0
    rw [_root_.map_zero, mul_zero]
    exact _root_.map_zero (localResidueCompletionₗ u)
  · show kwHgfV352_localResidueCompletion u _ = _
    rw [zero_add, pow_one, localResidueCompletion_mul_coefficientSection u,
      locResCompl_uniformizerHat_inv u, one_mul]

end LocResComplPhi

section ShiftCore


theorem uniformizerHat_mul_principalPartMap (δ : ℕ →₀ u.ResidueField) :
    uniformizerHat u * principalPartMap u δ
      = δ.sum fun j c => (uniformizerHat u)⁻¹ ^ j * coefficientSection u c := by
  rw [principalPartMap_apply, Finsupp.mul_sum]
  refine Finsupp.sum_congr fun j _ => ?_
  rw [pow_succ', ← mul_assoc, ← mul_assoc,
    mul_inv_cancel₀ (uniformizerHat_ne_zero u), one_mul]

theorem uniformizerHat_mul_principalPartMap_sub_mem (δ : ℕ →₀ u.ResidueField) :
    uniformizerHat u * principalPartMap u δ - coefficientSection u (δ 0) ∈ principalPartSpace u := by
  rw [uniformizerHat_mul_principalPartMap u δ, Finsupp.sum,
    show coefficientSection u (δ 0)
        = (uniformizerHat u)⁻¹ ^ 0 * coefficientSection u (δ 0) by rw [pow_zero, one_mul]]

  have hterm : ∀ j ∈ δ.support, j ≠ 0 →
      (uniformizerHat u)⁻¹ ^ j * coefficientSection u (δ j) ∈ principalPartSpace u := fun j _ hj0 => by
    obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
    exact monomial_mem_principalPartSpace u j' (δ (j' + 1))
  rcases em ((0 : ℕ) ∈ δ.support) with h0 | h0
  · rw [← Finset.sum_erase_add _ _ h0, add_sub_cancel_right]
    exact sum_mem fun j hj => hterm j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)
  · rw [Finsupp.notMem_support_iff.mp h0, _root_.map_zero, mul_zero, sub_zero]
    exact sum_mem fun j hj => hterm j hj fun hj0 => h0 (hj0 ▸ hj)

end ShiftCore

section Disjoint

theorem uniformizerHat_pow_mul_principalPartMap_sub_top (δ : ℕ →₀ u.ResidueField)
    (hδ : δ.support.Nonempty) :
    let J := δ.support.max' hδ
    (uniformizerHat u) ^ (J + 1) * principalPartMap u δ - coefficientSection u (δ J)
      = ∑ j ∈ δ.support.erase J,
          (uniformizerHat u) ^ (J - j) * coefficientSection u (δ j) := by
  intro J
  have hJmem : J ∈ δ.support := δ.support.max'_mem hδ
  rw [principalPartMap_apply, Finsupp.mul_sum, Finsupp.sum,
    ← Finset.sum_erase_add _ _ hJmem,
    show (uniformizerHat u) ^ (J + 1) * ((uniformizerHat u)⁻¹ ^ (J + 1)
            * coefficientSection u (δ J))
        = coefficientSection u (δ J) by
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ (uniformizerHat_ne_zero u), one_pow, one_mul],
    add_sub_cancel_right]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjJ : j < J := lt_of_le_of_ne
    (δ.support.le_max' j (Finset.mem_of_mem_erase hj)) (Finset.ne_of_mem_erase hj)
  rw [← mul_assoc]
  congr 1

  rw [show J + 1 = (J - j) + (j + 1) by omega, pow_add, mul_assoc,
    ← mul_pow, mul_inv_cancel₀ (uniformizerHat_ne_zero u), one_pow, mul_one]

theorem principalPartMap_mem_integers_iff_zero (δ : ℕ →₀ u.ResidueField) :
    principalPartMap u δ ∈ u.adicCompletionIntegers → δ = 0 := by
  intro hmem
  by_contra hδ0
  have hδne : δ.support.Nonempty := Finsupp.support_nonempty_iff.mpr hδ0
  set J := δ.support.max' hδne with hJ
  have hδJ : δ J ≠ 0 := Finsupp.mem_support_iff.mp (δ.support.max'_mem hδne)

  have hi : Valued.v ((uniformizerHat u) ^ (J + 1) * principalPartMap u δ)
      ≤ WithZero.exp (-1 : ℤ) := by
    rw [map_mul, map_pow, valued_algebraMap_uniformizer u, ← WithZero.exp_nsmul]
    calc WithZero.exp ((J + 1) • (-1 : ℤ)) * Valued.v (principalPartMap u δ)
        ≤ WithZero.exp ((J + 1) • (-1 : ℤ)) * 1 := mul_le_mul_right hmem _
      _ = WithZero.exp (-((J : ℤ) + 1)) := by rw [mul_one]; congr 1; ring
      _ ≤ WithZero.exp (-1 : ℤ) := WithZero.exp_le_exp.mpr (by omega)

  have hii : Valued.v
      ((uniformizerHat u) ^ (J + 1) * principalPartMap u δ - coefficientSection u (δ J))
      ≤ WithZero.exp (-1 : ℤ) := by
    rw [uniformizerHat_pow_mul_principalPartMap_sub_top u δ hδne]
    refine Finset.sum_induction _ (fun x => Valued.v x ≤ WithZero.exp (-1 : ℤ))
      (fun a b ha hb => (Valued.v.map_add a b).trans (max_le ha hb))
      ?_ fun j hj => ?_
    · show Valued.v (0 : u.adicCompletion) ≤ _
      rw [_root_.map_zero]; exact WithZero.zero_le _
    · have hjJ : j < J := lt_of_le_of_ne
        (δ.support.le_max' j (Finset.mem_of_mem_erase hj)) (Finset.ne_of_mem_erase hj)
      show Valued.v (_ * _) ≤ _
      rw [map_mul, map_pow, valued_algebraMap_uniformizer u, ← WithZero.exp_nsmul]
      calc WithZero.exp ((J - j) • (-1 : ℤ)) * Valued.v (coefficientSection u (δ j))
          ≤ WithZero.exp ((J - j) • (-1 : ℤ)) * 1 :=
            mul_le_mul_right (coefficientSection_mem_integers u _) _
        _ = WithZero.exp (-((J - j : ℕ) : ℤ)) := by rw [mul_one]; congr 1; ring
        _ ≤ WithZero.exp (-1 : ℤ) := WithZero.exp_le_exp.mpr (by omega)

  have hiii : Valued.v (coefficientSection u (δ J)) ≤ WithZero.exp (-1 : ℤ) := by
    have hdecomp : coefficientSection u (δ J)
        = (uniformizerHat u) ^ (J + 1) * principalPartMap u δ
          - ((uniformizerHat u) ^ (J + 1) * principalPartMap u δ - coefficientSection u (δ J)) := by ring
    rw [hdecomp, sub_eq_add_neg]
    exact (Valued.v.map_add _ _).trans (max_le hi (by rwa [Valuation.map_neg]))

  rw [valued_coefficientSection_of_ne_zero u hδJ] at hiii
  exact absurd hiii (not_le.mpr (by
    rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.mpr (by norm_num)))

theorem disjoint_adicIntegersKSubmod_principalPartSpace :
    _root_.Disjoint (adicIntegersKSubmod u) (principalPartSpace u) := by
  rw [Submodule.disjoint_def]
  rintro x hxO ⟨δ, rfl⟩
  rw [principalPartMap_mem_integers_iff_zero u δ hxO, _root_.map_zero]


end Disjoint

section Codisjoint

theorem mem_sup_of_uniformizerHat_pow_mul_mem_integers (M : ℕ) :
    ∀ x : u.adicCompletion, (uniformizerHat u) ^ M * x ∈ u.adicCompletionIntegers →
      x ∈ adicIntegersKSubmod u ⊔ principalPartSpace u := by
  induction M with
  | zero => intro x hx; rw [pow_zero, one_mul] at hx; exact Submodule.mem_sup_left hx
  | succ M IH =>
    intro x hx
    obtain ⟨c, hc⟩ := exists_residue_peel u ⟨_, hx⟩

    have hne := uniformizerHat_ne_zero u
    have hstep : (uniformizerHat u) ^ M * (x
        - (uniformizerHat u)⁻¹ ^ (M + 1) * coefficientSection u c)
        ∈ u.adicCompletionIntegers := by
      have heq : (uniformizerHat u) ^ M * (x
            - (uniformizerHat u)⁻¹ ^ (M + 1) * coefficientSection u c)
          = (uniformizerHat u)⁻¹ * ((uniformizerHat u)^(M+1)*x - coefficientSection u c) := by
        rw [mul_sub, mul_sub,
          show (uniformizerHat u)⁻¹ * ((uniformizerHat u)^(M+1) * x)
              = (uniformizerHat u)^M * x by
            rw [← mul_assoc, pow_succ', ← mul_assoc, inv_mul_cancel₀ hne, one_mul],
          show (uniformizerHat u)^M * ((uniformizerHat u)⁻¹^(M+1) * coefficientSection u c)
              = (uniformizerHat u)⁻¹ * coefficientSection u c by
            rw [← mul_assoc, pow_succ, ← mul_assoc, ← mul_pow,
              mul_inv_cancel₀ hne, one_pow, one_mul]]
      rw [heq]; exact hc
    have hx' := IH _ hstep
    have hb : (uniformizerHat u)⁻¹ ^ (M + 1) * coefficientSection u c ∈ principalPartSpace u :=
      monomial_mem_principalPartSpace u M c
    have hx_eq : x = (x - (uniformizerHat u)⁻¹ ^ (M + 1) * coefficientSection u c)
        + (uniformizerHat u)⁻¹ ^ (M + 1) * coefficientSection u c := by ring
    rw [hx_eq]
    exact add_mem hx' (Submodule.mem_sup_right hb)

theorem codisjoint_adicIntegersKSubmod_principalPartSpace :
    Codisjoint (adicIntegersKSubmod u) (principalPartSpace u) := by
  rw [codisjoint_iff, eq_top_iff]
  intro x _
  obtain ⟨M, hM⟩ := kwF4gRRTate_clearPole u
    ⟨uniformizerHat u, uniformizerHat_mem_integers u⟩ (irreducible_uniformizerHat u) x
  exact mem_sup_of_uniformizerHat_pow_mul_mem_integers u M x hM

end Codisjoint

theorem isCompl_integral_principalParts :
    IsCompl (adicIntegersKSubmod u) (principalPartSpace u) :=
  ⟨disjoint_adicIntegersKSubmod_principalPartSpace u,
    codisjoint_adicIntegersKSubmod_principalPartSpace u⟩

end ModularCurve.ClosedCompletion
end IntervalsTuran.OriginalProof.Section2
