/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Adapted from the ordinary and symmetric positive-coefficient line bundle results in P2M/Sol at commit 9e5f05a13048588eeef806e16f4cb2161801bc8a. Apache-2.0, see LICENSE.
-/
module
public import Mathlib
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_JacJ1Iface
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_RelativeGroupLaw
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_NeronModelEndomorphismExtension
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_RelativeGroupLawEndDegree
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_SheafOfModules_Monoidal
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_ModulesTensorPow
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_RelativePicardFunctor
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_OModulePresheafEulerChar
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_OModulePresheafOfModules
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_ModulesProjPresentation
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_FiniteBySections_exists_polynomial_coeff_pos_forall_eulerChar_tensorPow_eq
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicGeometry_SmoothOfRelativeDimension_topologicalKrullDim_le
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicGeometry_SmoothOfRelativeDimension_le_topologicalKrullDim
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_GoodReductionJacobian_AbelianSchemePropertyBundle_isIntegral_of_field
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.P2M.Util
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_GoodReductionJacobian_RelativeGroupLawKernel
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_ModulesPullbackMonoidal
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_ProjSpace
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsInvertible_tensor
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_ProjPresentation_exists_baseChange_of_isPullback
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_FiniteBySections_tensor
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.AbelianFiniteBySectionsOfCurvePicard

@[expose] public section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian"

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace IntervalsTuran.OriginalProof.Vendor.PicardScheme.AbelianPositivity

section Inv

variable {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
  (G : RelativeGroupLaw R f)

theorem inv_natural {T T' : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (t' : T' ⟶ Spec (CommRingCat.of R)) (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') (x : SchemeHomOver t f) :
    GoodReductionJacobian.schemeHomOverComp ψ hψ (G.inv t x) =
      G.inv t' (GoodReductionJacobian.schemeHomOverComp ψ hψ x) := by
  letI := G.pointGroup t'
  have h : G.mul t' (GoodReductionJacobian.schemeHomOverComp ψ hψ (G.inv t x))
      (GoodReductionJacobian.schemeHomOverComp ψ hψ x) = G.one t' := by
    rw [← G.mul_natural, G.inv_mul_cancel, G.one_natural]
  change (GoodReductionJacobian.schemeHomOverComp ψ hψ (G.inv t x)) *
      (GoodReductionJacobian.schemeHomOverComp ψ hψ x) = 1 at h
  exact eq_inv_of_mul_eq_one_left h

theorem inv_inv_apply {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x : SchemeHomOver t f) :
    G.inv t (G.inv t x) = x := by
  letI := G.pointGroup t
  exact inv_inv x

abbrev invMor : A ⟶ A := (G.inv f RelativeGroupLaw.idPoint).1

theorem invMor_over : invMor G ≫ f = f := (G.inv f RelativeGroupLaw.idPoint).2

theorem invMor_comp_invMor : invMor G ≫ invMor G = 𝟙 A := by
  have h1 : (GoodReductionJacobian.schemeHomOverComp (invMor G) (invMor_over G)
      (G.inv f RelativeGroupLaw.idPoint)).1 = invMor G ≫ invMor G := rfl
  have h2 : GoodReductionJacobian.schemeHomOverComp (invMor G) (invMor_over G)
      (RelativeGroupLaw.idPoint : SchemeHomOver f f) = G.inv f RelativeGroupLaw.idPoint := by
    apply Subtype.ext
    change invMor G ≫ 𝟙 A = invMor G
    exact Category.comp_id _
  rw [← h1, inv_natural, h2, inv_inv_apply]

scoped instance isIso_invMor : IsIso (invMor G) :=
  ⟨⟨invMor G, invMor_comp_invMor G, invMor_comp_invMor G⟩⟩

end Inv

section Square

variable {K : Type u} [Field K] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of K)}
  (G : RelativeGroupLaw K f)

theorem isPullback_invMor :
    IsPullback (invMor G) f f (Spec.map (CommRingCat.ofHom (algebraMap K K))) := by
  have hid : Spec.map (CommRingCat.ofHom (algebraMap K K)) = 𝟙 _ := by
    rw [Algebra.algebraMap_self, CommRingCat.ofHom_id]
    exact Spec.map_id _
  rw [hid]
  exact IsPullback.of_horiz_isIso ⟨by rw [invMor_over, Category.comp_id]⟩

end Square

section Skel

variable {C : Type*} [Category C] [MonoidalCategory C]

theorem cls_tensor (X Y : C) : toSkeleton (X ⊗ Y) = toSkeleton X * toSkeleton Y :=
  Skeleton.toSkeleton_tensorObj X Y

omit [MonoidalCategory C] in
theorem cls_congr {X Y : C} (e : X ≅ Y) : toSkeleton X = toSkeleton Y :=
  toSkeleton_eq_toSkeleton_iff.mpr ⟨e⟩

end Skel

section Symm

variable {A : Scheme.{u}} (e : A ⟶ A) (he : e ≫ e = 𝟙 A)

theorem cls_pullback_tensor (X Y : A.Modules) :
    toSkeleton ((Scheme.Modules.pullback e).obj (X ⊗ Y)) =
      toSkeleton ((Scheme.Modules.pullback e).obj X) * toSkeleton ((Scheme.Modules.pullback e).obj Y) := by
  rw [cls_congr (Scheme.Modules.pullbackTensorObjIso e X Y), cls_tensor]

include he in

theorem nonempty_pullback_pullback_iso (X : A.Modules) :
    Nonempty ((Scheme.Modules.pullback e).obj ((Scheme.Modules.pullback e).obj X) ≅ X) :=
  ⟨(Scheme.Modules.pullbackComp e e).app X ≪≫ (Scheme.Modules.pullbackCongr he).app X ≪≫
    (Scheme.Modules.pullbackId A).app X⟩

include he in

theorem nonempty_pullback_symm_iso (𝓛₀ : A.Modules) :
    Nonempty ((Scheme.Modules.pullback e).obj (𝓛₀ ⊗ (Scheme.Modules.pullback e).obj 𝓛₀) ≅
      𝓛₀ ⊗ (Scheme.Modules.pullback e).obj 𝓛₀) := by
  obtain ⟨i⟩ := nonempty_pullback_pullback_iso e he 𝓛₀
  apply toSkeleton_eq_toSkeleton_iff.mp
  rw [cls_pullback_tensor, cls_congr i, cls_tensor, mul_comm]

end Symm

theorem exists_symmetric_positive_euler_polynomial_of_curvePicard
    (K : Type u) [Field K] [IsAlgClosed K] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of K))
    (hPic : ThreeSlice.CurvePicardRepresentability K) (L : RelativeGroupLaw K f) (hA : AbelianSchemePropertyBundle K f) (g : ℕ) [SmoothOfRelativeDimension g f]
    (𝒦 : A.OrderedAffineCover) :
    ∃ 𝓛 : A.Modules, Scheme.Modules.IsInvertible 𝓛 ∧
      Nonempty ((Scheme.Modules.pullback (L.inv f RelativeGroupLaw.idPoint).1).obj 𝓛 ≅ 𝓛) ∧
      ∃ q : Polynomial ℚ, 0 < q.coeff g ∧
        ∀ m : ℕ, ((OModulePresheaf.ofModules f (𝓛.tensorPow m)).eulerChar 𝒦 : ℚ) = q.eval (m : ℚ) := by

  haveI : IsIntegral A := hA.isIntegral_of_field
  have hdim : topologicalKrullDim A = g :=
    le_antisymm (SmoothOfRelativeDimension.topologicalKrullDim_le f g)
      (SmoothOfRelativeDimension.le_topologicalKrullDim f g)

  obtain ⟨𝓛₀, h𝓛₀, N, 𝔓, hfin⟩ := AbelianProjectivity.exists_isInvertible_finiteBySections_of_curvePicard K f hPic hA

  obtain ⟨𝔓', -, -, hsq⟩ :=
    Scheme.Modules.ProjPresentation.exists_baseChange_of_isPullback (isPullback_invMor L) 𝔓
  have hfin' : IsFinite 𝔓'.toProj :=
    MorphismProperty.of_isPullback (P := @IsFinite) hsq hfin
  have hfs' : ((Scheme.Modules.pullback (invMor L)).obj 𝓛₀).FiniteBySections f := ⟨N, 𝔓', hfin'⟩

  refine ⟨𝓛₀ ⊗ (Scheme.Modules.pullback (invMor L)).obj 𝓛₀,
    h𝓛₀.tensor (h𝓛₀.pullback (invMor L)), nonempty_pullback_symm_iso (invMor L) (invMor_comp_invMor L) 𝓛₀, ?_⟩

  exact Scheme.Modules.FiniteBySections.exists_polynomial_coeff_pos_forall_eulerChar_tensorPow_eq f g hdim _
    (h𝓛₀.tensor (h𝓛₀.pullback (invMor L))) (Scheme.Modules.FiniteBySections.tensor ⟨N, 𝔓, hfin⟩ hfs') 𝒦


theorem exists_positive_euler_polynomial_of_curvePicard
    (K : Type u) [Field K] [IsAlgClosed K] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of K))
    (hPic : ThreeSlice.CurvePicardRepresentability K) (hA : AbelianSchemePropertyBundle K f) (g : ℕ) [SmoothOfRelativeDimension g f]
    (𝒦 : A.OrderedAffineCover) :
    ∃ 𝓛 : A.Modules, Scheme.Modules.IsInvertible 𝓛 ∧ ∃ q : Polynomial ℚ, 0 < q.coeff g ∧
      ∀ m : ℕ, ((OModulePresheaf.ofModules f (𝓛.tensorPow m)).eulerChar 𝒦 : ℚ) = q.eval (m : ℚ) := by

  haveI : IsIntegral A := hA.isIntegral_of_field

  have hdim : topologicalKrullDim A = g :=
    le_antisymm (SmoothOfRelativeDimension.topologicalKrullDim_le f g)
      (SmoothOfRelativeDimension.le_topologicalKrullDim f g)

  obtain ⟨𝓛, h𝓛, hfs⟩ := AbelianProjectivity.exists_isInvertible_finiteBySections_of_curvePicard K f hPic hA

  obtain ⟨q, hq, h⟩ :=
    Scheme.Modules.FiniteBySections.exists_polynomial_coeff_pos_forall_eulerChar_tensorPow_eq f g hdim 𝓛 h𝓛 hfs 𝒦
  exact ⟨𝓛, h𝓛, q, hq, h⟩

end IntervalsTuran.OriginalProof.Vendor.PicardScheme.AbelianPositivity

#print axioms IntervalsTuran.OriginalProof.Vendor.PicardScheme.AbelianPositivity.exists_positive_euler_polynomial_of_curvePicard
#print axioms IntervalsTuran.OriginalProof.Vendor.PicardScheme.AbelianPositivity.exists_symmetric_positive_euler_polynomial_of_curvePicard
