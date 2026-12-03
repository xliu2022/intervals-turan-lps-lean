/-
Copyright (c) 2026 Xizhi Liu. Released under Apache 2.0, see LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.CurvePicardGeometricCube
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicGeometry_RelPicard_exists_representsRelSubPic_algEquivZeroCut_of_isAlgClosed

@[expose] public section
set_option autoImplicit false

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry AlgebraicGeometry.RelPicard
open scoped CategoryTheory.MonObj

universe u

namespace IntervalsTuran.OriginalProof.Vendor.PicardScheme.ThreeSlice

variable (k : Type u) [Field k] [IsAlgClosed k]

/-- The proper component representing degree-zero relative line bundles on smooth proper
pointed curves supplies the Picard input to the three-slice argument. -/
theorem curvePicardRepresentability : CurvePicardRepresentability k := by
  intro C _ _ _ p
  obtain ⟨D, hRep, _, hProper, _⟩ :=
    RelPicard.exists_representsRelSubPic_algEquivZeroCut_of_isAlgClosed k C.hom ⟨p.left, Over.w p⟩
  exact ⟨D, hRep, hProper⟩

/-- The geometric theorem of the cube on a proper integral commutative group scheme
over an algebraically closed field. -/
theorem nonempty_pullback_mul_mul_tensor_iso
    {X : Scheme.{u}} (t : X ⟶ Spec (CommRingCat.of k))
    [GrpObj (Over.mk t)] [IsCommMonObj (Over.mk t)] [IsProper t] [IsIntegral X]
    (L : X.Modules) (hL : Scheme.Modules.IsInvertible L)
    {Y : Over (Spec (CommRingCat.of k))} (f g h : Y ⟶ Over.mk t) :
    Nonempty (
      (Scheme.Modules.pullback (f * g * h).left).obj L ⊗ (Scheme.Modules.pullback f.left).obj L ⊗
        (Scheme.Modules.pullback g.left).obj L ⊗ (Scheme.Modules.pullback h.left).obj L ≅
      (Scheme.Modules.pullback (f * g).left).obj L ⊗ (Scheme.Modules.pullback (f * h).left).obj L ⊗
        (Scheme.Modules.pullback (g * h).left).obj L) :=
  nonempty_pullback_mul_mul_tensor_iso_of_curvePicard k (curvePicardRepresentability k) t L hL f g h

end IntervalsTuran.OriginalProof.Vendor.PicardScheme.ThreeSlice

#print axioms IntervalsTuran.OriginalProof.Vendor.PicardScheme.ThreeSlice.curvePicardRepresentability
#print axioms IntervalsTuran.OriginalProof.Vendor.PicardScheme.ThreeSlice.nonempty_pullback_mul_mul_tensor_iso
