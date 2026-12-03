/-
Copyright 2026 Anthropic, PBC. Apache-2.0.
Source P2M/Sol/S_TwoChartCech_isClosed_setOf_le_finrank_ker_baseChange.lean at 9e5f05a13048588eeef806e16f4cb2161801bc8a.
-/
module
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_TwoChartCech
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_CoherentBaseChangeFamily
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_TwoChartCech_exists_fibreH0Family
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_CoherentBaseChange_FibreH0Family_isClosed_setOf_le_h0
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.P2M.Util

@[expose] public section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
p2m_native_aliases

namespace P2MW.S_TwoChartCech_isClosed_setOf_le_finrank_ker_baseChange

universe u

open CategoryTheory AlgebraicGeometry TensorProduct

theorem solution
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    {C0 C1 : Type u} [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
    [Module.Flat R C0] [Module.Flat R C1] (d : C0 →ₗ[R] C1)
    [Module.Finite R (LinearMap.ker d)] [Module.Finite R (C1 ⧸ LinearMap.range d)]
    {T : Scheme.{u}} (f : T ⟶ Spec (.of R)) (n : ℕ) :
    IsClosed {x : T | n ≤ Module.finrank (f.base x).asIdeal.ResidueField
      (LinearMap.ker (d.baseChange (f.base x).asIdeal.ResidueField))} := by
  obtain ⟨F, hF⟩ := TwoChartCech.exists_fibreH0Family d f
  have : {x : T | n ≤ Module.finrank (f.base x).asIdeal.ResidueField
      (LinearMap.ker (d.baseChange (f.base x).asIdeal.ResidueField))} = {x : T | n ≤ F.h0 x} := by
    ext x; simp only [Set.mem_setOf_eq, hF x]
  rw [this]
  exact F.isClosed_setOf_le_h0 n
