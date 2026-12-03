/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
Pinned source: P2M/Sol/S_AlgebraicGeometry_RelEffCartierDiv_isUniversal_empty.lean
TianyiPeng/fermats-last-theorem@9e5f05a13048588eeef806e16f4cb2161801bc8a.
Mathematical body initially retained verbatim; import paths and visibility adapted.
-/
module
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_RelEffCartierDivSum
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_RelEffCartierDivFunctor
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.P2M.Util

@[expose] public section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 60000
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option linter.overlappingInstances false

namespace P2MW.S_AlgebraicGeometry_RelEffCartierDiv_isUniversal_empty

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry P2MW.S_AlgebraicGeometry_RelEffCartierDiv_isUniversal_empty.AlgebraicGeometry"

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme Scheme.IdealSheafData.comap_top Scheme.IdealSheafData RelEffCartierDiv.empty RelEffCartierDiv.empty_I RelEffCartierDiv"
namespace RelEffCartierDiv
p2m_export "AlgebraicGeometry.RelEffCartierDiv" "empty empty_I I_eq_top_of_degree_zero ext I IsUniversal"
p2m_open "AlgebraicGeometry.RelEffCartierDiv AlgebraicGeometry"

theorem isUniversal_empty_aux {𝒞 S : Scheme.{u}} (f : 𝒞 ⟶ S) :
    (RelEffCartierDiv.empty f (𝟙 S)).IsUniversal := by
  intro T g D
  refine ⟨⟨g, Category.comp_id g⟩, ?_, ?_⟩
  · change (RelEffCartierDiv.empty f (𝟙 S)).I.comap _ = D.I
    rw [RelEffCartierDiv.empty_I, Scheme.IdealSheafData.comap_top, D.I_eq_top_of_degree_zero]
  · rintro ⟨ψ, hψ⟩ -
    exact Subtype.ext ((Category.comp_id ψ).symm.trans hψ)

end AlgebraicGeometry.RelEffCartierDiv

theorem solution {𝒞 S : Scheme.{u}} (f : 𝒞 ⟶ S) :
    (RelEffCartierDiv.empty f (𝟙 S)).IsUniversal :=
  AlgebraicGeometry.RelEffCartierDiv.isUniversal_empty_aux f


#print axioms P2MW.S_AlgebraicGeometry_RelEffCartierDiv_isUniversal_empty.solution
