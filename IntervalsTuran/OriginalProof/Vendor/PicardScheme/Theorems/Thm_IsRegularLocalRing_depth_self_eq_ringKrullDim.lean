/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
Pinned source: Theorems/Thm_IsRegularLocalRing_depth_self_eq_ringKrullDim.lean
TianyiPeng/fermats-last-theorem@9e5f05a13048588eeef806e16f4cb2161801bc8a.
Mathematical body initially retained verbatim; import paths and visibility adapted.
-/
module
public import Mathlib.Tactic
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_Patching_SystemTypes
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.P2M.Util
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.P2M.Sol.S_IsRegularLocalRing_depth_self_eq_ringKrullDim

@[expose] public section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 60000


set_option autoImplicit false

open IsLocalRing RingTheory

theorem IsRegularLocalRing.depth_self_eq_ringKrullDim
    (R : Type*) [CommRing R] [IsNoetherianRing R] [IsRegularLocalRing R] :
    (Module.depth R R : WithBot ℕ∞) = ringKrullDim R := by p2m_exact_reverting @_root_.P2MW.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.solution


#print axioms IsRegularLocalRing.depth_self_eq_ringKrullDim
