/-
Copyright 2026 Anthropic, PBC. Apache-2.0.
Source Theorems/Thm_CoherentBaseChange_FibreH0Family_isClosed_setOf_le_h0.lean at 9e5f05a13048588eeef806e16f4cb2161801bc8a.
-/
module
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_CoherentBaseChangeFamily
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.P2M.Util
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.P2M.Sol.S_CoherentBaseChange_FibreH0Family_isClosed_setOf_le_h0

@[expose] public section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
p2m_native_aliases

universe u

open AlgebraicGeometry CoherentBaseChange

theorem CoherentBaseChange.FibreH0Family.isClosed_setOf_le_h0 {T : Scheme.{u}}
    (F : FibreH0Family T) (n : ℕ) :
    IsClosed {t : T | n ≤ F.h0 t} := by p2m_exact_reverting @_root_.P2MW.S_CoherentBaseChange_FibreH0Family_isClosed_setOf_le_h0.solution
