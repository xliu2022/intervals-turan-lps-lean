/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
Pinned source: P2M/Sol/S_AlgebraicGeometry_Scheme_IdealSheafData_IsInvertible_nonempty_mul_invModule_iso_tensor.lean
TianyiPeng/fermats-last-theorem@9e5f05a13048588eeef806e16f4cb2161801bc8a.
-/
module
public import Mathlib.Tactic
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_IdealSheafModule
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_RelativePicardFunctor
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicCurve_RelCartier
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_PresheafOfModules_InternalHom
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_PresheafOfModules_isMonoidal_inverseImage_W_toPresheaf
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_SheafOfModules_Monoidal
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicGeometry_Scheme_IdealSheafData_IsInvertible_isInvertible_module
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicGeometry_Scheme_IdealSheafData_IsInvertible_nonempty_mul_module_iso_tensor
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsInvertible_tensor
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsInvertible_dual
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsInvertible_dual_tensor
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.P2M.Util

@[expose] public section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
p2m_native_aliases

namespace P2MW.S_AlgebraicGeometry_Scheme_IdealSheafData_IsInvertible_nonempty_mul_invModule_iso_tensor

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.MonoidalCategory"
namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme Scheme.Modules Scheme.IdealSheafData Scheme.Modules.dual Scheme.Modules.IsInvertible Scheme.IdealSheafData.IsInvertible Scheme.Modules.IsInvertible.dual Scheme.Modules.IsInvertible.dual_tensor"
namespace Scheme
p2m_export "AlgebraicGeometry.Scheme" "Modules IdealSheafData Modules.dual Modules.IsInvertible IdealSheafData.IsInvertible Modules.IsInvertible.dual Modules.IsInvertible.dual_tensor"
namespace Modules
p2m_export "AlgebraicGeometry.Scheme.Modules" "tensor dual IsInvertible IsInvertible.tensor IsInvertible.dual IsInvertible.dual_tensor"
namespace InverseUnique
p2m_open "AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme AlgebraicGeometry"

p2m_open "CategoryTheory CategoryTheory.MonoidalCategory"

noncomputable def inverseUnique {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
    {L M M' : C} (e : L ⊗ M ≅ 𝟙_ C) (e' : L ⊗ M' ≅ 𝟙_ C) : M ≅ M' :=
  (λ_ M).symm ≪≫ (e'.symm ⊗ᵢ Iso.refl M) ≪≫ (β_ L M' ⊗ᵢ Iso.refl M) ≪≫ α_ M' L M ≪≫
    (Iso.refl M' ⊗ᵢ e) ≪≫ ρ_ M'

end AlgebraicGeometry.Scheme.Modules.InverseUnique

open _root_.AlgebraicGeometry _root_.P2MW.S_AlgebraicGeometry_Scheme_IdealSheafData_IsInvertible_nonempty_mul_invModule_iso_tensor.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme.Modules _root_.P2MW.S_AlgebraicGeometry_Scheme_IdealSheafData_IsInvertible_nonempty_mul_invModule_iso_tensor.AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.Modules.InverseUnique AlgebraicGeometry.Scheme.IdealSheafData in

theorem solution {X : AlgebraicGeometry.Scheme.{u}} {I J : X.IdealSheafData}
    (hI : I.IsInvertible) (hJ : J.IsInvertible) :
    Nonempty ((I * J).invModule ≅ I.invModule ⊗ J.invModule) := by

  obtain ⟨e⟩ := IsInvertible.nonempty_mul_module_iso_tensor hI hJ
  have hA : Scheme.Modules.IsInvertible (I * J).module := IsInvertible.isInvertible_module (hI.mul hJ)
  have hB : Scheme.Modules.IsInvertible (I.module ⊗ J.module) :=
    (IsInvertible.isInvertible_module hI).tensor (IsInvertible.isInvertible_module hJ)
  obtain ⟨eA⟩ := (Scheme.Modules.IsInvertible.dual hA).2
  obtain ⟨eB⟩ := (Scheme.Modules.IsInvertible.dual hB).2

  have eB' : (I * J).module ⊗ Scheme.Modules.dual (I.module ⊗ J.module) ≅ 𝟙_ X.Modules :=
    (e ⊗ᵢ Iso.refl _) ≪≫ eB
  obtain ⟨e11⟩ := Scheme.Modules.IsInvertible.dual_tensor (IsInvertible.isInvertible_module hI)
    (IsInvertible.isInvertible_module hJ)
  exact ⟨inverseUnique eA eB' ≪≫ e11⟩
