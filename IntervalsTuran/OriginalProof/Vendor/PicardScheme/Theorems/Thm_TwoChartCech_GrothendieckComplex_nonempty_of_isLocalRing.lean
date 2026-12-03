/-
Copyright 2026 Anthropic, PBC. Apache-2.0.
Source Theorems/Thm_TwoChartCech_GrothendieckComplex_nonempty_of_isLocalRing.lean at 9e5f05a13048588eeef806e16f4cb2161801bc8a.
-/
module
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_TwoChartCech
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Noetherian.Basic
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.P2M.Util
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.P2M.Sol.S_TwoChartCech_GrothendieckComplex_nonempty_of_isLocalRing

@[expose] public section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
p2m_native_aliases

universe u

open scoped TensorProduct

theorem TwoChartCech.GrothendieckComplex.nonempty_of_isLocalRing {R : Type u} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] {C0 C1 : Type u} [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
    [Module.Flat R C0] [Module.Flat R C1] (d : C0 →ₗ[R] C1)
    [Module.Finite R (LinearMap.ker d)] [Module.Finite R (C1 ⧸ LinearMap.range d)] :
    Nonempty (TwoChartCech.GrothendieckComplex d) := by p2m_exact_reverting @_root_.P2MW.S_TwoChartCech_GrothendieckComplex_nonempty_of_isLocalRing.solution
