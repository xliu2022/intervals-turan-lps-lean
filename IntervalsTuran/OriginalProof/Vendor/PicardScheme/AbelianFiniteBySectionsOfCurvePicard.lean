/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Adapted from P2M/Sol/S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_isInvertible_finiteBySections.lean at 9e5f05a13048588eeef806e16f4cb2161801bc8a. Apache-2.0, see LICENSE.
-/
module
public import Mathlib
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_JacJ1Iface
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_RelativeGroupLaw
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_RelativePicardFunctor
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_ModulesProjPresentation
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_RelativeGroupLawGrpObj
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_SheafOfModules_Monoidal
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_ModulesTensorPow
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_ModulesSectionsTensor
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_ModulesSectionZeroScheme
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_exists_isInvertible_hom_ne_zero_finite_setOf_stabilizer
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_ProjPresentation_isFinite_toProj_of_finite_setOf_forall_pullbackSection_eq_zero_iff
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_exists_isFrameOn_tensorPow_three_of_forall_nonempty_pullback_tensor_iso
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_exists_projPresentation_of_iSup_eq_top
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsInvertible_tensor
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_GoodReductionJacobian_AbelianSchemePropertyBundle_isIntegral_of_field
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_GoodReductionJacobian_AbelianSchemePropertyBundle_geometricallyIntegral
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.P2M.Util
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.TranslateSquareOfCurvePicard

@[expose] public section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian"

open scoped CategoryTheory.MonObj

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace IntervalsTuran.OriginalProof.Vendor.PicardScheme.AbelianProjectivity

theorem isInvertible_tensorPow {X : Scheme.{u}} {𝓛 : X.Modules} (h𝓛 : Scheme.Modules.IsInvertible 𝓛) :
    ∀ n : ℕ, Scheme.Modules.IsInvertible (𝓛.tensorPow n)
  | 0 => Scheme.Modules.isInvertible_unit X
  | n + 1 => (isInvertible_tensorPow h𝓛 n).tensor h𝓛

theorem geometricallyConnected_of_geometricallyIntegral {X Y : Scheme.{u}} (f : X ⟶ Y) [GeometricallyIntegral f] :
    GeometricallyConnected f := by
  have h : geometrically (IrreducibleSpace ·) f := by
    rw [← GeometricallyIrreducible.eq_geometrically]; infer_instance
  refine ⟨fun K _ y Z fst snd hp => ?_⟩
  haveI : IrreducibleSpace Z := h y fst snd hp
  infer_instance

theorem exists_isInvertible_finiteBySections_of_curvePicard (K : Type u) [Field K] [IsAlgClosed K] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of K))
    (hPic : ThreeSlice.CurvePicardRepresentability K) (hA : AbelianSchemePropertyBundle K f) :
    ∃ 𝓛 : A.Modules, Scheme.Modules.IsInvertible 𝓛 ∧ 𝓛.FiniteBySections f := by
  haveI : IsProper f := hA.proper
  haveI : IsIntegral A := hA.isIntegral_of_field
  haveI : GeometricallyIntegral f := hA.geometricallyIntegral
  obtain ⟨G⟩ := hA.hasGroupLaw
  letI : GrpObj (Over.mk f) := G.grpObjOverMk
  haveI : IsProper (Over.mk f : Over (Spec (CommRingCat.of K))).hom := ‹IsProper f›
  haveI : GeometricallyIntegral (Over.mk f : Over (Spec (CommRingCat.of K))).hom := ‹GeometricallyIntegral f›
  haveI : IsCommMonObj (Over.mk f) := isCommMonObj_of_isProper_of_geometricallyIntegral (Over.mk f)
  have hgc : GeometricallyConnected f := geometricallyConnected_of_geometricallyIntegral f

  obtain ⟨L, hL, θ, hθ, hfin⟩ :=
    Scheme.Modules.exists_isInvertible_hom_ne_zero_finite_setOf_stabilizer K f hA.smooth

  have hsq := fun x y =>
    TranslateSquare.translate_tensor_iso_of_curvePicard K f L hPic hA.smooth hA.proper hgc hL x y

  obtain ⟨N, σ, U, hU, hframe⟩ :=
    Scheme.Modules.exists_isFrameOn_tensorPow_three_of_forall_nonempty_pullback_tensor_iso K f L hL hsq θ hθ
  obtain ⟨𝔓, -, -⟩ := Scheme.Modules.exists_projPresentation_of_iSup_eq_top f (L.tensorPow 3) N σ U hU
    (fun i V hV => hframe i le_top hV)

  have hF : IsFinite 𝔓.toProj :=
    Scheme.Modules.ProjPresentation.isFinite_toProj_of_finite_setOf_forall_pullbackSection_eq_zero_iff K f L hL hsq θ
      hfin 𝔓
  exact ⟨L.tensorPow 3, isInvertible_tensorPow hL 3, N, 𝔓, hF⟩

end IntervalsTuran.OriginalProof.Vendor.PicardScheme.AbelianProjectivity

#print axioms IntervalsTuran.OriginalProof.Vendor.PicardScheme.AbelianProjectivity.exists_isInvertible_finiteBySections_of_curvePicard
