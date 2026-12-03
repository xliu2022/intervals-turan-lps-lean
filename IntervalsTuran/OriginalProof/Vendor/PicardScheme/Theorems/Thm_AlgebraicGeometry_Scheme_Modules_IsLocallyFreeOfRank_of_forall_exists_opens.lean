/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
Pinned source: Theorems/Thm_AlgebraicGeometry_Scheme_Modules_IsLocallyFreeOfRank_of_forall_exists_opens.lean
TianyiPeng/fermats-last-theorem@9e5f05a13048588eeef806e16f4cb2161801bc8a.
Mathematical body initially retained verbatim; import paths and visibility adapted.
-/
module
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_ModulesLocallyFreeOfRank
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.P2M.Util
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.P2M.Sol.S_AlgebraicGeometry_Scheme_Modules_IsLocallyFreeOfRank_of_forall_exists_opens

@[expose] public section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 60000
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option linter.overlappingInstances false


universe u

open CategoryTheory AlgebraicGeometry

theorem AlgebraicGeometry.Scheme.Modules.IsLocallyFreeOfRank.of_forall_exists_opens
    {X : Scheme.{u}} {n : ℕ} {M : X.Modules}
    (h : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      Scheme.Modules.IsLocallyFreeOfRank n ((Scheme.Modules.pullback U.ι).obj M)) :
    Scheme.Modules.IsLocallyFreeOfRank n M := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicGeometry_Scheme_Modules_IsLocallyFreeOfRank_of_forall_exists_opens.solution
