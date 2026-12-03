/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.

The coefficient-action and fibre argument adapts the pinned supplier
S_ModularCurve_qExpFrobeniusInputsModL_and_finrankAlong_of_transcendental
at TianyiPeng/fermats-last-theorem, commit
9e5f05a13048588eeef806e16f4cb2161801bc8a.
Exact original retained in verification/resume-work/hecke/upstream/.
-/
module

public import IntervalsTuran.OriginalProof.Section2.QExpansionFrobeniusDegree
public import IntervalsTuran.OriginalProof.Section2.AlgebraicCurveFrobeniusPlaces

/-! # Genuine geometric inputs for q-expansion Frobenius

The native place restriction is the action of coefficient Frobenius, so its
fibres are actual singletons. The exact ramification p and determinant norm
give the fundamental degree identity and divisor norm formula. These inputs
are proved from finite transcendental generation of the specified field.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open HahnSeries
open scoped MatrixGroups Pointwise

namespace ModularCurve.QExpWeilTorsion

open IntervalsTuran.OriginalProof.Section2.AlgebraicCurve

variable (K : Type*) [Field K] (Γ : Subgroup SL(2, ℤ))

def coeffSemilinearAut (σ : K ≃+* K) : SemilinearAut K (qExpFunctionFieldC K Γ) :=
  ⟨(coeffAut K Γ σ, σ), fun a => by
    apply Subtype.ext
    change coeffMap σ.toRingHom (algebraMap K (LaurentSeries K) a) =
      algebraMap K (LaurentSeries K) (σ a)
    exact coeffMap_algebraMap' σ.toRingHom a⟩

@[simp] theorem coeffSemilinearAut_smul (σ : K ≃+* K) (x : qExpFunctionFieldC K Γ) :
    coeffSemilinearAut K Γ σ • x = coeffAut K Γ σ x := rfl

theorem coeffSemilinearAut_inv_smul (σ : K ≃+* K) (x : qExpFunctionFieldC K Γ) :
    (coeffSemilinearAut K Γ σ)⁻¹ • x = coeffAut K Γ σ.symm x := rfl

variable [PerfectField K] (p : ℕ) [Fact p.Prime] [CharP K p]

theorem qExpFrobeniusPlaceModL_eq_smul (w : Place K (qExpFunctionFieldC K Γ)) :
    qExpFrobeniusPlaceModL K Γ p w =
      coeffSemilinearAut K Γ (frobeniusEquiv K p) • w := by
  apply Place.ext
  ext x
  rw [mem_qExpFrobeniusPlaceModL_iff, SemilinearAut.smul_toValuationSubring,
    ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem,
    coeffSemilinearAut_inv_smul, qExpFrobenius_eq_pow_coeffAut_symm]
  exact valuationSubring_pow_mem_iff _ (Fact.out : p.Prime).ne_zero _

theorem restrictAlong_qExpFrobeniusModL_eq_smul
    (w : Place K (qExpFunctionFieldC K Γ)) :
    w.restrictAlong (qExpFrobeniusModL K Γ p) (qExpFrobeniusModL_isIntegral K Γ p) =
      coeffSemilinearAut K Γ (frobeniusEquiv K p) • w :=
  qExpFrobeniusPlaceModL_eq_smul K Γ p w

theorem qExpFrobeniusPlaceModL_bijective :
    Function.Bijective (qExpFrobeniusPlaceModL K Γ p) := by
  have heq : qExpFrobeniusPlaceModL K Γ p =
      fun w => coeffSemilinearAut K Γ (frobeniusEquiv K p) • w :=
    funext (qExpFrobeniusPlaceModL_eq_smul K Γ p)
  rw [heq]
  exact MulAction.bijective _

theorem ramificationIndexAlong_qExpFrobeniusModL
    (w : Place K (qExpFunctionFieldC K Γ)) :
    Place.ramificationIndexAlong (qExpFrobeniusModL K Γ p) w = p :=
  (isFrobeniusEndo_qExpFrobeniusModL K Γ p).ramificationIndexAlong_eq
    (Fact.out : p.Prime).ne_zero w

theorem fiberAlong_qExpFrobeniusModL [HasPrincipalDivisors K (qExpFunctionFieldC K Γ)]
    (v : Place K (qExpFunctionFieldC K Γ)) :
    Place.fiberAlong (qExpFrobeniusModL K Γ p) (qExpFrobeniusModL_isIntegral K Γ p) v =
      {(coeffSemilinearAut K Γ (frobeniusEquiv K p))⁻¹ • v} := by
  classical
  ext w
  rw [Place.mem_fiberAlong, Finset.mem_singleton, restrictAlong_qExpFrobeniusModL_eq_smul,
    smul_eq_iff_eq_inv_smul]

theorem qExpFrobeniusModL_map_norm
    (hfg : ∃ x : qExpFunctionFieldC K Γ, Transcendental K x ∧
      FiniteDimensional (IntermediateField.adjoin K ({x} : Set (qExpFunctionFieldC K Γ)))
        (qExpFunctionFieldC K Γ))
    (f : qExpFunctionFieldC K Γ) :
    qExpFrobeniusModL K Γ p
      (@Algebra.norm (qExpFunctionFieldC K Γ) (qExpFunctionFieldC K Γ) _ _
        (algebraAlong (qExpFrobeniusModL K Γ p)) f) = f ^ p := by
  have : CharP (qExpFunctionFieldC K Γ) p :=
    charP_of_injective_algebraMap (algebraMap K (qExpFunctionFieldC K Γ)).injective p
  exact (isFrobeniusEndo_qExpFrobeniusModL K Γ p).map_norm
    (finrankAlong_qExpFrobeniusModL K Γ p hfg) f

section AlgebraicallyClosed

variable [IsAlgClosed K] [IsCurveOver K (qExpFunctionFieldC K Γ)]

omit [PerfectField K] in
theorem inertiaDegAlong_qExpFrobeniusModL
    (w : Place K (qExpFunctionFieldC K Γ)) :
    Place.inertiaDegAlong (qExpFrobeniusModL K Γ p)
      (qExpFrobeniusModL_isIntegral K Γ p) w = 1 := by
  let := algebraAlong (qExpFrobeniusModL K Γ p)
  have := isScalarTower_along (qExpFrobeniusModL K Γ p)
  have := isIntegral_along (qExpFrobeniusModL K Γ p) (qExpFrobeniusModL_isIntegral K Γ p)
  have h := Place.deg_restrict_mul_inertiaDeg (F := qExpFunctionFieldC K Γ) w
  rw [IsCurveOver.deg_eq_one_of_isAlgClosed, IsCurveOver.deg_eq_one_of_isAlgClosed,
    one_mul] at h
  exact h

variable (hfg : ∃ x : qExpFunctionFieldC K Γ, Transcendental K x ∧
  FiniteDimensional (IntermediateField.adjoin K ({x} : Set (qExpFunctionFieldC K Γ)))
    (qExpFunctionFieldC K Γ))

include hfg in
theorem fundamentalIdentityAlong_qExpFrobeniusModL :
    FundamentalIdentityAlong K (qExpFrobeniusModL K Γ p)
      (qExpFrobeniusModL_isIntegral K Γ p) := by
  let := algebraAlong (qExpFrobeniusModL K Γ p)
  have := isScalarTower_along (qExpFrobeniusModL K Γ p)
  have := isIntegral_along (qExpFrobeniusModL K Γ p) (qExpFrobeniusModL_isIntegral K Γ p)
  refine ⟨fun v => ?_⟩
  change ∑ w ∈ Place.fiberAlong (qExpFrobeniusModL K Γ p)
      (qExpFrobeniusModL_isIntegral K Γ p) v,
      (Place.ramificationIndexAlong (qExpFrobeniusModL K Γ p) w : ℤ) * (w.deg : ℤ) =
    (finrankAlong K (qExpFrobeniusModL K Γ p) : ℤ) * (v.deg : ℤ)
  rw [fiberAlong_qExpFrobeniusModL, Finset.sum_singleton,
    ramificationIndexAlong_qExpFrobeniusModL, IsCurveOver.deg_eq_one_of_isAlgClosed,
    IsCurveOver.deg_eq_one_of_isAlgClosed, finrankAlong_qExpFrobeniusModL K Γ p hfg]

theorem normFormulaAlong_qExpFrobeniusModL :
    NormFormulaAlong K (qExpFrobeniusModL K Γ p)
      (finiteAlong_qExpFrobeniusModL K Γ p hfg) := by
  classical
  let := algebraAlong (qExpFrobeniusModL K Γ p)
  have := isScalarTower_along (qExpFrobeniusModL K Γ p)
  have := isIntegral_along (qExpFrobeniusModL K Γ p) (qExpFrobeniusModL_isIntegral K Γ p)
  intro f hf D hD v
  set w₀ : Place K (qExpFunctionFieldC K Γ) :=
    (coeffSemilinearAut K Γ (frobeniusEquiv K p))⁻¹ • v with hw₀
  have hres : ∀ w : Place K (qExpFunctionFieldC K Γ),
      w.restrict (qExpFunctionFieldC K Γ) = v ↔ w = w₀ := fun w => by
    change w.restrictAlong (qExpFrobeniusModL K Γ p)
      (qExpFrobeniusModL_isIntegral K Γ p) = v ↔ _
    rw [restrictAlong_qExpFrobeniusModL_eq_smul, smul_eq_iff_eq_inv_smul]
  have hLHS : Divisor.pushforward (qExpFunctionFieldC K Γ) D v = w₀.ord f := by
    rw [Divisor.pushforward_apply]
    have hterm : ∀ w ∈ D.support,
        (if w.restrict (qExpFunctionFieldC K Γ) = v then
          D w * (w.inertiaDeg (qExpFunctionFieldC K Γ) : ℤ) else 0) =
        (if w₀ = w then D w else 0) := fun w _ => by
      have hf1 : w.inertiaDeg (qExpFunctionFieldC K Γ) = 1 :=
        inertiaDegAlong_qExpFrobeniusModL K Γ p w
      simp only [hres w, hf1, Nat.cast_one, mul_one, eq_comm]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
    split_ifs with hmem
    · exact hD w₀
    · rw [Finsupp.mem_support_iff, not_not] at hmem
      rw [← hD w₀, hmem]
  have hw₀res : w₀.restrictAlong (qExpFrobeniusModL K Γ p)
      (qExpFrobeniusModL_isIntegral K Γ p) = v := by
    rw [restrictAlong_qExpFrobeniusModL_eq_smul, hw₀, smul_inv_smul]
  have hRHS : (p : ℤ) * v.ord (Algebra.norm (qExpFunctionFieldC K Γ) f) =
      p * w₀.ord f := by
    have h := Place.ord_restrictAlong (qExpFrobeniusModL K Γ p)
      (qExpFrobeniusModL_isIntegral K Γ p) w₀ (Algebra.norm (qExpFunctionFieldC K Γ) f)
    rw [hw₀res, ramificationIndexAlong_qExpFrobeniusModL,
      qExpFrobeniusModL_map_norm K Γ p hfg, ← zpow_natCast, Place.ord_zpow] at h
    exact h.symm
  rw [hLHS]
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  exact (mul_left_cancel₀ hp0 hRHS).symm

end AlgebraicallyClosed
end ModularCurve.QExpWeilTorsion
