/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu

The coordinate argument adapts the proof of
ModularCurve.exists_basis_periodLatticeOf_linearIndependent_real_span_eq_top_of_isCongruenceSubgroup
in TianyiPeng/fermats-last-theorem, commit
9e5f05a13048588eeef806e16f4cb2161801bc8a. See the TianyiPeriods notices.
-/
module

public import IntervalsTuran.OriginalProof.Section2.ActualPeriodLattice
public import IntervalsTuran.OriginalProof.Section2.ActualPeriodSpace
public import IntervalsTuran.OriginalProof.Vendor.TianyiPeriods.ParabolicPeriods

/-!
# The actual period lattice has rank at most the parabolic-hom rank

The actual period homomorphism surjects onto its integer span. Pulling back
the integer basis coordinates gives real parabolic homomorphisms: vanishing
on parabolic elements follows from the proved actual period-map theorem.
Surjectivity supplies evaluation points proving these coordinate functions
linearly independent. The integral parabolic basis then compares ranks.

The final real linear independence of the lattice basis still requires an
explicit upper bound on the parabolic-hom rank. No Eichler--Shimura dimension
bound is assumed silently or inferred from real spanning alone.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.ActualPeriodRank

open Module ActualPeriodLattice
open scoped MatrixGroups

variable (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]

local notation "D" => Module.Dual ℂ (CuspForm Γ 2)
local notation "Λ" => ModularCurve.periodLatticeOf Γ

/-- The actual period homomorphism with codomain its integer period span. -/
def periodLatticeHom : Additive Γ →+ Λ :=
  (periodFunctionalHom Γ).codRestrict Λ (fun x => by
    change ModularCurve.periodOf Γ (Additive.toMul x) ∈ Λ
    exact ModularCurve.periodOf_mem_periodLatticeOf Γ _)

@[simp] theorem coe_periodLatticeHom_apply (x : Additive Γ) :
    (periodLatticeHom Γ x : D) = periodFunctionalHom Γ x := rfl

/-- Integer sums of actual periods are still values of the group homomorphism. -/
theorem periodLatticeHom_surjective : Function.Surjective (periodLatticeHom Γ) := by
  rintro ⟨y, hy⟩
  have hsurj : ∀ y ∈ Λ, ∃ x, periodFunctionalHom Γ x = y := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨γ, rfl⟩ := hy
      exact ⟨Additive.ofMul γ, periodFunctionalHom_apply Γ γ⟩
    | zero => exact ⟨0, map_zero (periodFunctionalHom Γ)⟩
    | add y z _ _ hy hz =>
      obtain ⟨a, rfl⟩ := hy
      obtain ⟨c, rfl⟩ := hz
      exact ⟨a + c, map_add (periodFunctionalHom Γ) a c⟩
    | smul m y _ hy =>
      obtain ⟨a, rfl⟩ := hy
      exact ⟨m • a, map_zsmul (periodFunctionalHom Γ) m a⟩
  obtain ⟨x, hx⟩ := hsurj y hy
  exact ⟨x, Subtype.ext hx⟩

/-- The lattice-valued actual period homomorphism kills parabolic elements. -/
theorem periodLatticeHom_eq_zero_of_trace_sq_eq_four (γ : Γ)
    (hγ : ((γ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace ^ 2 = 4) :
    periodLatticeHom Γ (Additive.ofMul γ) = 0 := by
  apply Subtype.ext
  apply LinearMap.ext
  intro f
  change ModularCurve.periodOf Γ γ f = 0
  rw [← ModularCurve.periodMapOf_apply_eq_periodOf]
  exact ModularCurve.periodMapOf_mem_parabolicHoms Γ f γ hγ

/-- The actual integer period rank is bounded by the actual integer
parabolic-hom rank, without an Eichler--Shimura dimension hypothesis. -/
theorem periodLattice_rank_le_parabolic_rank :
    Module.finrank ℤ Λ ≤ Module.finrank ℤ (ModularCurve.Period.parabolicHoms ℤ Γ ℤ) := by
  classical
  let b := periodLatticeBasis Γ
  let ψ₀ : Fin (Module.finrank ℤ Λ) → (Additive Γ →+ ℝ) := fun i =>
    (Int.castAddHom ℝ).comp ((b.coord i).toAddMonoidHom.comp (periodLatticeHom Γ))
  have hψ₀ : ∀ i x, ψ₀ i x = ((b.coord i (periodLatticeHom Γ x) : ℤ) : ℝ) :=
    fun i x => rfl
  have hψpar : ∀ i, ModularCurve.Period.IsParabolicHom Γ (ψ₀ i) := by
    intro i γ hγ
    rw [hψ₀, periodLatticeHom_eq_zero_of_trace_sq_eq_four Γ γ hγ,
      map_zero, Int.cast_zero]
  let ψ : Fin (Module.finrank ℤ Λ) → ModularCurve.Period.parabolicHoms ℝ Γ ℝ :=
    fun i => ⟨ψ₀ i, hψpar i⟩
  have hψli : LinearIndependent ℝ ψ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hc' : ∀ x : Additive Γ,
        ∑ i, c i * ((b.coord i (periodLatticeHom Γ x) : ℤ) : ℝ) = 0 := by
      intro x
      have := congrArg (fun χ : ModularCurve.Period.parabolicHoms ℝ Γ ℝ =>
        ((χ : Additive Γ →+ ℝ) x)) hc
      simpa [ψ, hψ₀, Submodule.coe_sum, AddMonoidHom.finsetSum_apply] using this
    obtain ⟨x, hx⟩ := periodLatticeHom_surjective Γ (b j)
    have := hc' x
    rw [hx] at this
    simpa [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply] using this
  let : FiniteDimensional ℝ (ModularCurve.Period.parabolicHoms ℝ Γ ℝ) :=
    ActualPeriodSpace.parabolicFiniteDimensional Γ
  calc
    Module.finrank ℤ Λ ≤ Module.finrank ℝ (ModularCurve.Period.parabolicHoms ℝ Γ ℝ) := by
      simpa only [Fintype.card_fin] using hψli.fintype_card_le_finrank
    _ = Module.finrank ℤ (ModularCurve.Period.parabolicHoms ℤ Γ ℤ) :=
      ActualPeriodSpace.finrank_parabolic_real_eq_int Γ

/-- The explicit parabolic-rank upper bound makes the constructed actual
integer period basis linearly independent over the reals. Cusp finite
dimensionality is supplied internally from the actual period map. -/
theorem linearIndependent_periodLatticeBasis_of_parabolic_rank_le
    (hrank : Module.finrank ℤ (ModularCurve.Period.parabolicHoms ℤ Γ ℤ) ≤
      2 * Module.finrank ℂ (CuspForm Γ 2)) :
    LinearIndependent ℝ (fun i => ((periodLatticeBasis Γ i : Λ) : D)) := by
  let : FiniteDimensional ℂ (CuspForm Γ 2) := ActualPeriodSpace.cuspFiniteDimensional Γ
  exact linearIndependent_periodLatticeBasis_of_rank_le Γ
    ((periodLattice_rank_le_parabolic_rank Γ).trans hrank)

end IntervalsTuran.OriginalProof.Section2.ActualPeriodRank
