/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

The argument follows the final order comparison in the fixed supplier
S_ModularCurve_ord_sub_algebraMap_le_one_laurentBaseChange_qExpFunctionFieldC_of_ne_zero_of_ne_1728,
TianyiPeng/fermats-last-theorem, 9e5f05a13048588eeef806e16f4cb2161801bc8a.
Its duplicated place and analytic constructions are replaced by their proved
public counterparts. The statement below holds for every finite-index group.
-/
module

public import IntervalsTuran.OriginalProof.Section2.QExpansionInteriorPlaceSurjectivity
public import IntervalsTuran.OriginalProof.Section2.AnalyticJLocalOrder

/-! # Ordinary j fibers in the original q-expansion field

Every actual place has order at most one on j-a when a is neither 0 nor 1728.
The finite-j place coverage theorem reduces this to the analytic local order;
the positive normalization factor then bounds the normalized discrete order.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open UpperHalfPlane Filter
open scoped MatrixGroups Topology Manifold
open IntervalsTuran.OriginalProof.Section2
open AnalyticJBasic AnalyticJLocalOrder

namespace ModularCurve.OrdinaryJFibers
open ComplexPlaceDictionaryOfExistence

variable {Γ : Subgroup SL(2, ℤ)} [hT : Fact (ModularGroup.T ∈ Γ)]

theorem realize_jqModC (τ : ℍ) : realizeOf Γ (jqModC ℂ) τ = j τ := by
  rw [InteriorPlaceSurjectivity.realizeOf_jqModC]
  rfl

theorem mu_sub_eq_order (y : CF Γ) (hy : (y : LaurentSeries ℂ) = jqModC ℂ)
    (a : ℂ) (τ : ℍ) :
    mu τ (y - algebraMap ℂ (CF Γ) a) =
      meromorphicOrderAt (fun z : ℂ => j (ofComplex z) - a) (τ : ℂ) := by
  have heq : ((y - algebraMap ℂ (CF Γ) a : CF Γ) : LaurentSeries ℂ) =
      (y : LaurentSeries ℂ) + algebraMap ℂ (LaurentSeries ℂ) (-a) := by
    rw [map_neg, ← sub_eq_add_neg]
    rfl
  apply meromorphicOrderAt_congr
  filter_upwards [realize_add_eventuallyEq (pres y) (Pres.const Γ (-a)) τ,
    realize_const_eventuallyEq (Γ := Γ) (-a) τ] with z hz hc
  rw [heq, hz]
  simp only [Pi.add_apply, hc, hy, realize_jqModC, sub_eq_add_neg]

theorem ord_sub_le_one [Γ.FiniteIndex]
    (D : ComplexPlaceDictionaryOf Γ (qExpFunctionFieldC ℚ Γ))
    (y : CF Γ) (hy : (y : LaurentSeries ℂ) = jqModC ℂ)
    (a : ℂ) (ha₀ : a ≠ 0) (ha₁₇₂₈ : a ≠ 1728)
    (P : AlgebraicCurve.Place ℂ (CF Γ)) :
    P.ord (y - algebraMap ℂ (CF Γ) a) ≤ 1 := by
  by_contra hgt
  push Not at hgt
  let u : CF Γ := y - algebraMap ℂ (CF Γ) a
  change 1 < P.ord u at hgt
  have htr :=
    (transcendental_and_finiteDimensional_adjoin_laurentBaseChange_qExpFunctionFieldC_of_coe_eq_jqModC
      ℂ Γ hT.out y hy).1
  have hu0 : u ≠ 0 := by
    intro h
    apply htr
    have he : y = algebraMap ℂ (CF Γ) a := sub_eq_zero.mp h
    rw [he]
    exact isAlgebraic_algebraMap a
  have huP : u ∈ P.toValuationSubring := P.mem_of_ord_nonneg hu0 (by omega)
  have hyP : y ∈ P.toValuationSubring := by
    have he : y = u + algebraMap ℂ (CF Γ) a := by dsimp [u]; ring
    rw [he]
    exact P.toValuationSubring.add_mem _ _ huP (P.algebraMap_mem' a)
  obtain ⟨τ, hτ⟩ := D.exists_pt_eq_of_mem Γ hT.out (qExpFunctionFieldC ℚ Γ) rfl P y hy hyP
  subst P
  have hmu := D.meromorphicOrderAt_realizeOf τ u hu0
  change mu τ u = _ at hmu
  have he : (1 : ℤ) ≤ D.ramification τ := by exact_mod_cast D.ramification_pos τ
  have hmu' := mu_sub_eq_order y hy a τ
  change mu τ u = _ at hmu'
  have hpos : 0 < mu τ u := by
    rw [hmu, ← WithTop.coe_zero, WithTop.coe_lt_coe]
    have hord : (1 : ℤ) < (D.pt τ).ord u := hgt
    positivity
  have hja : j τ = a := by
    have hanal : AnalyticAt ℂ (fun z : ℂ => j (ofComplex z) - a) (τ : ℂ) :=
      (analyticAt_j τ).sub analyticAt_const
    rw [hmu'] at hpos
    have htend := (tendsto_zero_iff_meromorphicOrderAt_pos hanal.meromorphicAt).mpr hpos
    have hlim := tendsto_nhds_unique
      (hanal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) htend
    rw [ofComplex_apply] at hlim
    exact sub_eq_zero.mp hlim
  have h4 : ModularForm.E₄ τ ≠ 0 := by
    intro h
    apply ha₀
    rw [← hja, j, h, zero_pow (by decide : 3 ≠ 0), zero_div]
  have h6 : ModularForm.E₆ τ ≠ 0 := by
    intro h
    exact ha₁₇₂₈ (hja.symm.trans (j_eq_of_E6_eq_zero h))
  have hone : mu τ u = ((1 : ℤ) : WithTop ℤ) := by
    rw [hmu', ← hja, meromorphicOrderAt_j_sub]
    simp [jMultiplicity, h4, h6]
  rw [hmu, WithTop.coe_eq_coe] at hone
  have hle : (D.pt τ).ord u ≤ (D.ramification τ : ℤ) * (D.pt τ).ord u :=
    le_mul_of_one_le_left (by omega) he
  omega

end ModularCurve.OrdinaryJFibers

/-- Ordinary j values have no ramification in the actual q-expansion field.
The analytic dictionary is constructed internally. -/
theorem ModularCurve.ord_sub_algebraMap_le_one_laurentBaseChange_qExpFunctionFieldC_of_finiteIndex
    (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (hT : ModularGroup.T ∈ Γ)
    (y : laurentBaseChange ℂ (qExpFunctionFieldC ℚ Γ))
    (hy : (y : LaurentSeries ℂ) = jqModC ℂ)
    (a : ℂ) (ha₀ : a ≠ 0) (ha₁₇₂₈ : a ≠ 1728)
    (P : AlgebraicCurve.Place ℂ (laurentBaseChange ℂ (qExpFunctionFieldC ℚ Γ))) :
    P.ord (y - algebraMap ℂ (laurentBaseChange ℂ (qExpFunctionFieldC ℚ Γ)) a) ≤ 1 := by
  letI : Fact (ModularGroup.T ∈ Γ) := ⟨hT⟩
  let D := (exists_complexPlaceDictionaryOf Γ hT (qExpFunctionFieldC ℚ Γ) rfl).some
  exact OrdinaryJFibers.ord_sub_le_one D y hy a ha₀ ha₁₇₂₈ P

end
