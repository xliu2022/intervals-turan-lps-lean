/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

The finite-generation and real-span arguments adapt parts of the proof of
ModularCurve.exists_basis_periodLatticeOf_linearIndependent_real_span_eq_top_of_isCongruenceSubgroup
in TianyiPeng/fermats-last-theorem, commit
9e5f05a13048588eeef806e16f4cb2161801bc8a. See the TianyiPeriods notices.
-/
module

public import IntervalsTuran.OriginalProof.Section2.ActualPeriodSpace
public import Mathlib.Analysis.RCLike.Extend
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Finite generation and real spanning of the actual period submodule

Every period below is the genuine integral of a weight-two cusp form along
a segment in the upper half-plane. Additivity follows from the constructed
normalized primitive. Finite generation follows from the actual finite-index
subgroup, and real spanning follows from actual real-period nondegeneracy.

The final real linear independence still requires a rank upper bound.
Finite generation and real spanning alone do not establish that bound.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.ActualPeriodLattice

open Module
open scoped MatrixGroups

variable (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]

local notation "V" => CuspForm Γ 2
local notation "D" => Module.Dual ℂ (CuspForm Γ 2)
local notation "Λ" => ModularCurve.periodLatticeOf Γ

local instance actualCuspFiniteDimensional : FiniteDimensional ℂ V :=
  ActualPeriodSpace.cuspFiniteDimensional Γ

/-- Actual period integrals form an additive homomorphism with values in
the complex dual of the actual cusp space. -/
def periodFunctionalHom : Additive Γ →+ D :=
  AddMonoidHom.mk' (fun x => ModularCurve.periodOf Γ (Additive.toMul x)) (by
    intro x y
    apply LinearMap.ext
    intro f
    show ModularCurve.periodOf Γ (Additive.toMul x * Additive.toMul y) f =
      ModularCurve.periodOf Γ (Additive.toMul x) f +
        ModularCurve.periodOf Γ (Additive.toMul y) f
    rw [← ModularCurve.periodMapOf_apply_eq_periodOf,
      ← ModularCurve.periodMapOf_apply_eq_periodOf,
      ← ModularCurve.periodMapOf_apply_eq_periodOf, ofMul_mul, map_add])

@[simp] theorem periodFunctionalHom_apply (γ : Γ) :
    periodFunctionalHom Γ (Additive.ofMul γ) = ModularCurve.periodOf Γ γ := rfl

/-- The actual period submodule is finitely generated over the integers. -/
theorem periodLattice_finite : Module.Finite ℤ Λ := by
  classical
  obtain ⟨S, hS, hSfin⟩ := Group.fg_iff.mp (inferInstance : Group.FG Γ)
  apply Module.Finite.iff_fg.mpr
  refine Submodule.fg_def.mpr
    ⟨(fun s : Γ => ModularCurve.periodOf Γ s) '' S, hSfin.image _, ?_⟩
  apply le_antisymm
  · exact Submodule.span_mono (Set.image_subset_range _ _)
  · unfold ModularCurve.periodLatticeOf
    rw [Submodule.span_le]
    rintro _ ⟨γ, rfl⟩
    have hγ : γ ∈ Subgroup.closure S := by rw [hS]; exact Subgroup.mem_top _
    induction hγ using Subgroup.closure_induction with
    | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
    | one =>
      rw [← periodFunctionalHom_apply]
      change periodFunctionalHom Γ 0 ∈ _
      rw [map_zero]
      exact Submodule.zero_mem _
    | mul y z _ _ hy hz =>
      rw [← periodFunctionalHom_apply] at hy hz ⊢
      change periodFunctionalHom Γ (Additive.ofMul y + Additive.ofMul z) ∈ _
      rw [map_add]
      exact Submodule.add_mem _ hy hz
    | inv y _ hy =>
      rw [← periodFunctionalHom_apply] at hy ⊢
      change periodFunctionalHom Γ (-Additive.ofMul y) ∈ _
      rw [map_neg]
      exact Submodule.neg_mem _ hy

/-- Finite generation and torsion freeness of the actual period submodule
give an integer free module, with no supplied lattice basis. -/
theorem periodLattice_free : Module.Free ℤ Λ := by
  let : Module.Finite ℤ Λ := periodLattice_finite Γ
  let : IsAddTorsionFree D := IsAddTorsionFree.of_isTorsionFree ℂ D
  exact Module.free_of_finite_type_torsion_free'

/-- A finite integer basis of the actual period submodule. -/
def periodLatticeBasis : Basis (Fin (Module.finrank ℤ Λ)) ℤ Λ := by
  let : Module.Finite ℤ Λ := periodLattice_finite Γ
  let : Module.Free ℤ Λ := periodLattice_free Γ
  exact Module.finBasis ℤ Λ

/-- The real span of the genuine periods is the entire complex dual,
viewed as a real vector space. -/
theorem span_real_periods_eq_top :
    Submodule.span ℝ (Set.range (ModularCurve.periodOf Γ)) = (⊤ : Submodule ℝ D) := by
  by_contra hne
  obtain ⟨g, hg0, hUg⟩ :=
    Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
  let G : Module.Dual ℂ D := Module.Dual.extendRCLike (𝕜 := ℂ) g
  obtain ⟨v, hv⟩ := (Module.evalEquiv ℂ V).surjective G
  have hGv : ∀ φ : D, G φ = φ v := fun φ => by
    rw [← hv, Module.evalEquiv_apply, Module.Dual.eval_apply]
  have hgre : ∀ φ : D, g φ = (φ v).re := fun φ => by
    rw [← hGv]
    exact (Module.Dual.re_extendRCLike_apply (𝕜 := ℂ) g φ).symm
  have hv0 : v = 0 := by
    refine ModularCurve.eq_zero_of_forall_re_periodOf_eq_zero Γ v fun γ => ?_
    rw [← hgre]
    have := hUg (Submodule.subset_span ⟨γ, rfl⟩)
    simpa using this
  apply hg0
  ext φ
  rw [hgre, hv0, map_zero]
  simp

/-- The constructed integer basis has full real span. Real linear
independence is stated separately, with its precise remaining rank input. -/
theorem span_real_periodLatticeBasis_eq_top :
    Submodule.span ℝ (Set.range fun i => ((periodLatticeBasis Γ i : Λ) : D)) = ⊤ := by
  let w : Fin (Module.finrank ℤ Λ) → D := fun i => ((periodLatticeBasis Γ i : Λ) : D)
  have hΛw : Submodule.span ℤ (Set.range w) = Λ := by
    have h := congrArg (Submodule.map (ModularCurve.periodLatticeOf Γ).subtype) (periodLatticeBasis Γ).span_eq
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp] at h
    exact h
  have hΛ_le : ∀ y ∈ Λ, y ∈ Submodule.span ℝ (Set.range w) := by
    intro y hy
    rw [← hΛw] at hy
    exact Submodule.span_le_restrictScalars ℤ ℝ _ hy
  rw [eq_top_iff, ← span_real_periods_eq_top Γ, Submodule.span_le]
  rintro _ ⟨γ, rfl⟩
  exact hΛ_le _ (ModularCurve.periodOf_mem_periodLatticeOf Γ γ)

/-- The only additional input needed to make the constructed integer
basis a real basis is the indicated rank upper bound. -/
theorem linearIndependent_periodLatticeBasis_of_rank_le
    (hrank : Module.finrank ℤ Λ ≤ 2 * Module.finrank ℂ V) :
    LinearIndependent ℝ (fun i => ((periodLatticeBasis Γ i : Λ) : D)) := by
  have hspan := span_real_periodLatticeBasis_eq_top Γ
  have hDfin : Module.finrank ℝ D = 2 * Module.finrank ℂ V := by
    rw [← Module.finrank_mul_finrank ℝ ℂ D, Complex.finrank_real_complex,
      Subspace.dual_finrank_eq]
  have hcard : Fintype.card (Fin (Module.finrank ℤ Λ)) = Module.finrank ℝ D := by
    refine le_antisymm (by simpa only [Fintype.card_fin, hDfin] using hrank) ?_
    have h1 := finrank_range_le_card (R := ℝ)
      (fun i => ((periodLatticeBasis Γ i : Λ) : D))
    rw [Set.finrank, hspan, finrank_top] at h1
    exact h1
  exact linearIndependent_of_top_le_span_of_card_eq_finrank hspan.ge hcard

end IntervalsTuran.OriginalProof.Section2.ActualPeriodLattice
