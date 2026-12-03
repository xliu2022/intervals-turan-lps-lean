/-
Copyright 2026 Anthropic, PBC. Apache-2.0.
Source Theorems/Thm_AlgebraicGeometry_RelEffCartierDiv_isSheaf_functor.lean at 9e5f05a13048588eeef806e16f4cb2161801bc8a.
-/
module
public import Mathlib.AlgebraicGeometry.Sites.BigZariski
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_RelEffCartierDivFunctor
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.P2M.Util
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.P2M.Sol.S_AlgebraicGeometry_RelEffCartierDiv_isSheaf_functor

@[expose] public section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
p2m_native_aliases

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.RelEffCartierDiv.isSheaf_functor
    {𝒞 S : Scheme.{u}} (f : 𝒞 ⟶ S) (r : ℕ) :
    Presieve.IsSheaf Scheme.zariskiTopology (RelEffCartierDiv.functor f r) := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicGeometry_RelEffCartierDiv_isSheaf_functor.solution
