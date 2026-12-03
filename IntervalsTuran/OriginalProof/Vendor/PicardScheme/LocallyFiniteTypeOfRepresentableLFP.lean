/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
Pinned source: P2M/Sol/S_AlgebraicGeometry_RelPicard_locallyOfFiniteType_of_representsRelSubPic_algEquivZeroCut_of_finiteMapData.lean
TianyiPeng/fermats-last-theorem@9e5f05a13048588eeef806e16f4cb2161801bc8a.
Mathematical body initially retained verbatim; import paths and visibility adapted.
-/
module

public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_AffineLimit
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicGeometry_AffineLimit_locallyOfFiniteType_of_forall_exists_fg_factor

@[expose] public section

universe u
open CategoryTheory

namespace AlgebraicGeometry.AffineLimit

theorem exists_fg_factor_of_representableBy {R : Type u} [CommRing R] {X : Scheme.{u}} (ξ : X ⟶ Spec (CommRingCat.of R))
    (G : (Over (Spec (CommRingCat.of R)))ᵒᵖ ⥤ Type (u + 1)) (e : G.RepresentableBy (Over.mk ξ)) (hG : IsLFPSurj G)
    (A : Type u) [CommRing A] [Algebra R A] (φ : Spec (CommRingCat.of A) ⟶ X)
    (hφ : φ ≫ ξ = Spec.map (CommRingCat.ofHom (algebraMap R A))) :
    ∃ (A₀ : Subalgebra R A) (_ : A₀.FG) (φ₀ : Spec (CommRingCat.of ↥A₀) ⟶ X),
      φ₀ ≫ ξ = Spec.map (CommRingCat.ofHom (algebraMap R ↥A₀)) ∧
      Spec.map (CommRingCat.ofHom A₀.val.toRingHom) ≫ φ₀ = φ := by
  let g : specOver R A ⟶ Over.mk ξ := Over.homMk φ hφ
  obtain ⟨A₀, hA₀, x₀, hx₀⟩ := hG A (e.homEquiv g)
  let g₀ : specOver R ↥A₀ ⟶ Over.mk ξ := e.homEquiv.symm x₀
  refine ⟨A₀, hA₀, g₀.left, Over.w g₀, ?_⟩
  have hg : specOverOfSubalgebra R A₀ ≫ g₀ = g :=
    e.homEquiv.injective (by rw [e.homEquiv_comp, Equiv.apply_symm_apply, hx₀])
  exact congrArg (fun k => k.left) hg

/-- A representative of a presheaf whose elements are defined over finitely
generated subalgebras is locally of finite type over its affine base. -/
theorem locallyOfFiniteType_of_representableBy_isLFPSurj {R : Type u} [CommRing R]
    {X : Scheme.{u}} (ξ : X ⟶ Spec (CommRingCat.of R))
    (G : (Over (Spec (CommRingCat.of R)))ᵒᵖ ⥤ Type (u + 1))
    (e : G.RepresentableBy (Over.mk ξ)) (hG : IsLFPSurj G) : LocallyOfFiniteType ξ :=
  locallyOfFiniteType_of_forall_exists_fg_factor ξ (exists_fg_factor_of_representableBy ξ G e hG)

end AlgebraicGeometry.AffineLimit
