/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Adapted from P2M/Sol/S_AlgebraicGeometry_Scheme_Modules_forall_nonempty_pullback_translate_tensor_iso.lean at 9e5f05a13048588eeef806e16f4cb2161801bc8a. Apache-2.0, see LICENSE.
-/
module
public import Mathlib
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_SheafOfModules_Monoidal
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_RelativePicardFunctor
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_ModulesPullbackMonoidal
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsInvertible_nonempty_iso_tensorUnit_of_field
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.P2M.Util
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.CurvePicardGeometricCube
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicGeometry_isIntegral_of_smooth_of_geometricallyConnected

@[expose] public section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry CategoryTheory.CartesianMonoidalCategory"

open scoped CategoryTheory.MonObj

noncomputable section

namespace IntervalsTuran.OriginalProof.Vendor.PicardScheme.TranslateSquare

section Skel

variable {C : Type*} [Category C] [MonoidalCategory C]

theorem cls_tensor (A B : C) : toSkeleton (A ⊗ B) = toSkeleton A * toSkeleton B :=
  Skeleton.toSkeleton_tensorObj A B

theorem cls_unit : toSkeleton (𝟙_ C) = (1 : Skeleton C) := Skeleton.one_eq.symm

theorem cls_congr {A B : C} (e : A ≅ B) : toSkeleton A = toSkeleton B :=
  toSkeleton_eq_toSkeleton_iff.mpr ⟨e⟩

theorem cls_of_nonempty {A B : C} (e : Nonempty (A ≅ B)) : toSkeleton A = toSkeleton B :=
  toSkeleton_eq_toSkeleton_iff.mpr e

end Skel

section Pull

variable {S T V : Scheme.{u}}

noncomputable abbrev pcls (φ : S ⟶ T) (A : T.Modules) : Skeleton S.Modules :=
  toSkeleton ((Scheme.Modules.pullback φ).obj A)

theorem pcls_tensor (φ : S ⟶ T) (A B : T.Modules) :
    pcls φ (A ⊗ B) = pcls φ A * pcls φ B := by
  rw [pcls, cls_congr (Scheme.Modules.pullbackTensorObjIso φ A B), cls_tensor]

theorem pcls_unit (φ : S ⟶ T) : pcls φ (𝟙_ T.Modules) = 1 := by
  rw [pcls, cls_congr (Scheme.Modules.pullbackTensorUnitObjIso φ), cls_unit]

theorem pcls_comp (φ : S ⟶ T) (ψ : T ⟶ V) (A : V.Modules) :
    pcls φ ((Scheme.Modules.pullback ψ).obj A) = pcls (φ ≫ ψ) A :=
  cls_congr ((Scheme.Modules.pullbackComp φ ψ).app A)

theorem pcls_id (A : T.Modules) : pcls (𝟙 T) A = toSkeleton A :=
  cls_congr ((Scheme.Modules.pullbackId T).app A)

theorem pcls_congr_hom {φ ψ : S ⟶ T} (h : φ = ψ) (A : T.Modules) : pcls φ A = pcls ψ A := by
  subst h; rfl

theorem pcls_congr_obj (φ : S ⟶ T) {A B : T.Modules} (h : toSkeleton A = toSkeleton B) :
    pcls φ A = pcls φ B :=
  cls_congr ((Scheme.Modules.pullback φ).mapIso (Skeleton.isoOfEq h))

theorem pcls_eq_one_of_cls_eq_one (φ : S ⟶ T) {A : T.Modules} (h : toSkeleton A = 1) :
    pcls φ A = 1 := by
  rw [pcls_congr_obj φ (h.trans cls_unit.symm), pcls_unit]

end Pull

section Main

variable (k : Type u) [Field k] [IsAlgClosed k] {X : Scheme.{u}} (t : X ⟶ Spec (CommRingCat.of k))
    [GrpObj (Over.mk t)] [IsCommMonObj (Over.mk t)] (L : X.Modules)

noncomputable abbrev Λ {T : Over (Spec (CommRingCat.of k))} (g : T ⟶ Over.mk t) : Skeleton T.left.Modules :=
  pcls g.left L

theorem Λ_const (hL : Scheme.Modules.IsInvertible L) (T : Over (Spec (CommRingCat.of k)))
    (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ Over.mk t) :
    Λ k t L (toUnit T ≫ x) = 1 := by
  rw [Λ, Over.comp_left, ← pcls_comp]
  apply pcls_eq_one_of_cls_eq_one
  have htriv := Scheme.Modules.IsInvertible.nonempty_iso_tensorUnit_of_field k
    ((Scheme.Modules.pullback x.left).obj L) (hL.pullback _)
  exact (cls_of_nonempty htriv).trans cls_unit

theorem Λ_id : Λ k t L (𝟙 (Over.mk t)) = toSkeleton L := by
  rw [Λ, Over.id_left]
  exact pcls_id L

theorem translate_tensor_iso_of_curvePicard (hPic : ThreeSlice.CurvePicardRepresentability k) (hsm : Smooth t) (hpr : IsProper t) (hgc : GeometricallyConnected t)
    (hL : Scheme.Modules.IsInvertible L)
    (x y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t) :
    Nonempty (
      (Scheme.Modules.pullback (𝟙 (Over.mk t) * (CartesianMonoidalCategory.toUnit (Over.mk t) ≫ x)).left).obj L ⊗
      (Scheme.Modules.pullback (𝟙 (Over.mk t) * (CartesianMonoidalCategory.toUnit (Over.mk t) ≫ y)).left).obj L ≅
      (Scheme.Modules.pullback (𝟙 (Over.mk t) * (CartesianMonoidalCategory.toUnit (Over.mk t) ≫ (x * y))).left).obj L ⊗
      L) := by
  apply toSkeleton_eq_toSkeleton_iff.mp
  let identitySection : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ Over.mk t := 1
  letI : IsIntegral X := isIntegral_of_smooth_of_geometricallyConnected k t hsm hgc
    identitySection.left (Over.w identitySection)
  letI : IsProper t := hpr
  have hcube := ThreeSlice.nonempty_pullback_mul_mul_tensor_iso_of_curvePicard k hPic t L hL
    (𝟙 (Over.mk t)) (toUnit (Over.mk t) ≫ x) (toUnit (Over.mk t) ≫ y)
  have e := cls_of_nonempty hcube
  simp only [cls_tensor] at e
  change Λ k t L _ * (Λ k t L _ * (Λ k t L _ * Λ k t L _)) = Λ k t L _ * (Λ k t L _ * Λ k t L _) at e
  rw [Λ_id, Λ_const k t L hL, Λ_const k t L hL, ← MonObj.comp_mul, Λ_const k t L hL, mul_one, mul_one, mul_one,
    mul_assoc (𝟙 (Over.mk t)), ← MonObj.comp_mul] at e
  rw [cls_tensor, cls_tensor]
  exact e.symm

end Main

end IntervalsTuran.OriginalProof.Vendor.PicardScheme.TranslateSquare

end

#print axioms IntervalsTuran.OriginalProof.Vendor.PicardScheme.TranslateSquare.translate_tensor_iso_of_curvePicard
