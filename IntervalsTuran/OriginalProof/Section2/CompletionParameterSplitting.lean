/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
Generalization of the finite Laurent splitting proved in
ClosedCompletionLaurentSplitting, retaining its complete algebraic proof.
-/
module
public import IntervalsTuran.OriginalProof.Section2.ClosedCompletionCoefficients

/-! # Finite Laurent principal parts for any local parameter

A completed element of valuation minus one generates the maximal ideal. The
constant coefficient section gives a direct sum decomposition into integral
and finite negative Laurent parts for every such parameter, in all characteristics.
-/
@[expose] public section
noncomputable section
namespace IntervalsTuran.OriginalProof.Section2
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option linter.unusedSectionVars false
open AlgebraicCurve AlgebraicCurve.Place LinearMap Submodule
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsLocalRing WithZero
open ModularCurve.KwF4gRRTate ModularCurve.ClosedCompletion

namespace ModularCurve.CompletionParameters
variable {K L : Type*} [Field K] [Field L] [Algebra K L]

structure Parameter (u : Place K L) where
  val : u.adicCompletion
  valuation_eq : Valued.v val = WithZero.exp (-1 : ℤ)

namespace Parameter
variable {u : Place K L} (T : Parameter u)

theorem ne_zero : T.val ≠ 0 := by
  intro h
  have hh := T.valuation_eq
  rw [h, _root_.map_zero] at hh
  exact WithZero.exp_ne_zero hh.symm

theorem mem_integers : T.val ∈ u.adicCompletionIntegers := by
  show Valued.v T.val ≤ 1
  rw [T.valuation_eq, ← WithZero.exp_zero]
  exact WithZero.exp_le_exp.mpr (by norm_num)

theorem irreducible : Irreducible (⟨T.val, T.mem_integers⟩ : u.adicCompletionIntegers) := by
  refine (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr
    (adicCompletion.maximalIdeal_eq_span_uniformizer L u.heightOneSpectrum ?_)
  rw [T.valuation_eq, WithZero.exp_eq_coe_ofAdd]

end Parameter

def parameterOfOrdOne (u : Place K L) (t : L) (ht : u.ord t = 1) : Parameter u where
  val := algebraMap L u.adicCompletion t
  valuation_eq := by
    have ht0 : t ≠ 0 := by intro h; rw [h, u.ord_zero] at ht; omega
    rw [kwHgfV352_valued_algebraMap_adicCompletion]
    change u.adicValuation t = _
    rw [show u.adicValuation t = WithZero.exp (-(u.ord t)) from by
      rw [Place.ord, neg_neg, WithZero.exp_log (u.adicValuation_ne_zero ht0)], ht]

variable [IsAlgClosed K] (u : Place K L) [u.FiniteResidue] (T : Parameter u)

theorem parameter_residue_peel (y : u.adicCompletionIntegers) :
    ∃ c : u.ResidueField, T.val⁻¹ * ((y : u.adicCompletion) - coefficientSection u c)
      ∈ u.adicCompletionIntegers := by
  obtain ⟨c, hc⟩ := ClosedCompletion.exists_residue_peel u y
  refine ⟨c, ?_⟩
  have hunit : T.val⁻¹ * uniformizerHat u ∈ u.adicCompletionIntegers := by
    show Valued.v (T.val⁻¹ * uniformizerHat u) ≤ 1
    rw [map_mul, map_inv₀, T.valuation_eq, valued_algebraMap_uniformizer u,
      inv_mul_cancel₀ WithZero.exp_ne_zero]
  have heq : T.val⁻¹ * ((y : u.adicCompletion) - coefficientSection u c) =
      (T.val⁻¹ * uniformizerHat u) *
        ((uniformizerHat u)⁻¹ * ((y : u.adicCompletion) - coefficientSection u c)) := by
    rw [mul_assoc, ← mul_assoc (uniformizerHat u),
      mul_inv_cancel₀ (uniformizerHat_ne_zero u), one_mul]
  rw [heq]
  exact mul_mem hunit hc

section CohenPhi


def principalPartMap : (ℕ →₀ u.ResidueField) →ₗ[K] u.adicCompletion :=
  Finsupp.lsum K fun j =>
    lmulK u ((T.val)⁻¹ ^ (j + 1)) ∘ₗ (coefficientSection u).toLinearMap

theorem principalPartMap_apply (δ : ℕ →₀ u.ResidueField) :
    principalPartMap u T δ = δ.sum fun j c => (T.val)⁻¹ ^ (j + 1) * coefficientSection u c := by
  rw [principalPartMap, Finsupp.coe_lsum]; rfl

theorem principalPartMap_single (j : ℕ) (c : u.ResidueField) :
    principalPartMap u T (Finsupp.single j c)
      = (T.val)⁻¹ ^ (j + 1) * coefficientSection u c := by
  rw [principalPartMap_apply, Finsupp.sum_single_index]
  rw [_root_.map_zero, mul_zero]

def principalPartSpace : Submodule K u.adicCompletion := LinearMap.range (principalPartMap u T)

theorem monomial_mem_principalPartSpace (j : ℕ) (c : u.ResidueField) :
    (T.val)⁻¹ ^ (j + 1) * coefficientSection u c ∈ principalPartSpace u T :=
  ⟨Finsupp.single j c, principalPartMap_single u T j c⟩

end CohenPhi

section ShiftCore


theorem uniformizerHat_mul_principalPartMap (δ : ℕ →₀ u.ResidueField) :
    T.val * principalPartMap u T δ
      = δ.sum fun j c => (T.val)⁻¹ ^ j * coefficientSection u c := by
  rw [principalPartMap_apply, Finsupp.mul_sum]
  refine Finsupp.sum_congr fun j _ => ?_
  rw [pow_succ', ← mul_assoc, ← mul_assoc,
    mul_inv_cancel₀ (T.ne_zero), one_mul]

theorem uniformizerHat_mul_principalPartMap_sub_mem (δ : ℕ →₀ u.ResidueField) :
    T.val * principalPartMap u T δ - coefficientSection u (δ 0) ∈ principalPartSpace u T := by
  rw [uniformizerHat_mul_principalPartMap u T δ, Finsupp.sum,
    show coefficientSection u (δ 0)
        = (T.val)⁻¹ ^ 0 * coefficientSection u (δ 0) by rw [pow_zero, one_mul]]

  have hterm : ∀ j ∈ δ.support, j ≠ 0 →
      (T.val)⁻¹ ^ j * coefficientSection u (δ j) ∈ principalPartSpace u T := fun j _ hj0 => by
    obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
    exact monomial_mem_principalPartSpace u T j' (δ (j' + 1))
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
    (T.val) ^ (J + 1) * principalPartMap u T δ - coefficientSection u (δ J)
      = ∑ j ∈ δ.support.erase J,
          (T.val) ^ (J - j) * coefficientSection u (δ j) := by
  intro J
  have hJmem : J ∈ δ.support := δ.support.max'_mem hδ
  rw [principalPartMap_apply, Finsupp.mul_sum, Finsupp.sum,
    ← Finset.sum_erase_add _ _ hJmem,
    show (T.val) ^ (J + 1) * ((T.val)⁻¹ ^ (J + 1)
            * coefficientSection u (δ J))
        = coefficientSection u (δ J) by
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ (T.ne_zero), one_pow, one_mul],
    add_sub_cancel_right]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjJ : j < J := lt_of_le_of_ne
    (δ.support.le_max' j (Finset.mem_of_mem_erase hj)) (Finset.ne_of_mem_erase hj)
  rw [← mul_assoc]
  congr 1

  rw [show J + 1 = (J - j) + (j + 1) by omega, pow_add, mul_assoc,
    ← mul_pow, mul_inv_cancel₀ (T.ne_zero), one_pow, mul_one]

theorem principalPartMap_mem_integers_iff_zero (δ : ℕ →₀ u.ResidueField) :
    principalPartMap u T δ ∈ u.adicCompletionIntegers → δ = 0 := by
  intro hmem
  by_contra hδ0
  have hδne : δ.support.Nonempty := Finsupp.support_nonempty_iff.mpr hδ0
  set J := δ.support.max' hδne with hJ
  have hδJ : δ J ≠ 0 := Finsupp.mem_support_iff.mp (δ.support.max'_mem hδne)

  have hi : Valued.v ((T.val) ^ (J + 1) * principalPartMap u T δ)
      ≤ WithZero.exp (-1 : ℤ) := by
    rw [map_mul, map_pow, T.valuation_eq, ← WithZero.exp_nsmul]
    calc WithZero.exp ((J + 1) • (-1 : ℤ)) * Valued.v (principalPartMap u T δ)
        ≤ WithZero.exp ((J + 1) • (-1 : ℤ)) * 1 := mul_le_mul_right hmem _
      _ = WithZero.exp (-((J : ℤ) + 1)) := by rw [mul_one]; congr 1; ring
      _ ≤ WithZero.exp (-1 : ℤ) := WithZero.exp_le_exp.mpr (by omega)

  have hii : Valued.v
      ((T.val) ^ (J + 1) * principalPartMap u T δ - coefficientSection u (δ J))
      ≤ WithZero.exp (-1 : ℤ) := by
    rw [uniformizerHat_pow_mul_principalPartMap_sub_top u T δ hδne]
    refine Finset.sum_induction _ (fun x => Valued.v x ≤ WithZero.exp (-1 : ℤ))
      (fun a b ha hb => (Valued.v.map_add a b).trans (max_le ha hb))
      ?_ fun j hj => ?_
    · show Valued.v (0 : u.adicCompletion) ≤ _
      rw [_root_.map_zero]; exact WithZero.zero_le _
    · have hjJ : j < J := lt_of_le_of_ne
        (δ.support.le_max' j (Finset.mem_of_mem_erase hj)) (Finset.ne_of_mem_erase hj)
      show Valued.v (_ * _) ≤ _
      rw [map_mul, map_pow, T.valuation_eq, ← WithZero.exp_nsmul]
      calc WithZero.exp ((J - j) • (-1 : ℤ)) * Valued.v (coefficientSection u (δ j))
          ≤ WithZero.exp ((J - j) • (-1 : ℤ)) * 1 :=
            mul_le_mul_right (coefficientSection_mem_integers u _) _
        _ = WithZero.exp (-((J - j : ℕ) : ℤ)) := by rw [mul_one]; congr 1; ring
        _ ≤ WithZero.exp (-1 : ℤ) := WithZero.exp_le_exp.mpr (by omega)

  have hiii : Valued.v (coefficientSection u (δ J)) ≤ WithZero.exp (-1 : ℤ) := by
    have hdecomp : coefficientSection u (δ J)
        = (T.val) ^ (J + 1) * principalPartMap u T δ
          - ((T.val) ^ (J + 1) * principalPartMap u T δ - coefficientSection u (δ J)) := by ring
    rw [hdecomp, sub_eq_add_neg]
    exact (Valued.v.map_add _ _).trans (max_le hi (by rwa [Valuation.map_neg]))

  rw [valued_coefficientSection_of_ne_zero u hδJ] at hiii
  exact absurd hiii (not_le.mpr (by
    rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.mpr (by norm_num)))

theorem disjoint_adicIntegersKSubmod_principalPartSpace :
    _root_.Disjoint (adicIntegersKSubmod u) (principalPartSpace u T) := by
  rw [Submodule.disjoint_def]
  rintro x hxO ⟨δ, rfl⟩
  rw [principalPartMap_mem_integers_iff_zero u T δ hxO, _root_.map_zero]


end Disjoint

section Codisjoint

theorem mem_sup_of_uniformizerHat_pow_mul_mem_integers (M : ℕ) :
    ∀ x : u.adicCompletion, (T.val) ^ M * x ∈ u.adicCompletionIntegers →
      x ∈ adicIntegersKSubmod u ⊔ principalPartSpace u T := by
  induction M with
  | zero => intro x hx; rw [pow_zero, one_mul] at hx; exact Submodule.mem_sup_left hx
  | succ M IH =>
    intro x hx
    obtain ⟨c, hc⟩ := parameter_residue_peel u T ⟨_, hx⟩

    have hne := T.ne_zero
    have hstep : (T.val) ^ M * (x
        - (T.val)⁻¹ ^ (M + 1) * coefficientSection u c)
        ∈ u.adicCompletionIntegers := by
      have heq : (T.val) ^ M * (x
            - (T.val)⁻¹ ^ (M + 1) * coefficientSection u c)
          = (T.val)⁻¹ * ((T.val)^(M+1)*x - coefficientSection u c) := by
        rw [mul_sub, mul_sub,
          show (T.val)⁻¹ * ((T.val)^(M+1) * x)
              = (T.val)^M * x by
            rw [← mul_assoc, pow_succ', ← mul_assoc, inv_mul_cancel₀ hne, one_mul],
          show (T.val)^M * ((T.val)⁻¹^(M+1) * coefficientSection u c)
              = (T.val)⁻¹ * coefficientSection u c by
            rw [← mul_assoc, pow_succ, ← mul_assoc, ← mul_pow,
              mul_inv_cancel₀ hne, one_pow, one_mul]]
      rw [heq]; exact hc
    have hx' := IH _ hstep
    have hb : (T.val)⁻¹ ^ (M + 1) * coefficientSection u c ∈ principalPartSpace u T :=
      monomial_mem_principalPartSpace u T M c
    have hx_eq : x = (x - (T.val)⁻¹ ^ (M + 1) * coefficientSection u c)
        + (T.val)⁻¹ ^ (M + 1) * coefficientSection u c := by ring
    rw [hx_eq]
    exact add_mem hx' (Submodule.mem_sup_right hb)

theorem codisjoint_adicIntegersKSubmod_principalPartSpace :
    Codisjoint (adicIntegersKSubmod u) (principalPartSpace u T) := by
  rw [codisjoint_iff, eq_top_iff]
  intro x _
  obtain ⟨M, hM⟩ := kwF4gRRTate_clearPole u
    ⟨T.val, T.mem_integers⟩ (T.irreducible) x
  exact mem_sup_of_uniformizerHat_pow_mul_mem_integers u T M x hM

end Codisjoint

theorem isCompl_integral_principalParts :
    IsCompl (adicIntegersKSubmod u) (principalPartSpace u T) :=
  ⟨disjoint_adicIntegersKSubmod_principalPartSpace u T,
    codisjoint_adicIntegersKSubmod_principalPartSpace u T⟩

end ModularCurve.CompletionParameters
end IntervalsTuran.OriginalProof.Section2
