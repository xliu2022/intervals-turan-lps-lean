/-
Copyright (c) 2026 Xizhi Liu. Released under Apache 2.0, see LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.ThreeSliceRigidityAssembly
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicGeometry_RelPicard_RigidifiedLineBundle_nonempty_iso_unit_of_forall_pullbackAlong_point

@[expose] public section
set_option autoImplicit false

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry AlgebraicGeometry.RelPicard
open scoped CategoryTheory.MonObj

universe u

namespace IntervalsTuran.OriginalProof.Vendor.PicardScheme.ThreeSlice

variable (k : Type u) [Field k] [IsAlgClosed k]

/-- Rigidified line bundles over a reduced finite-type parameter scheme are trivial
when all of the fibers over base-field points are trivial. -/
theorem fiberwiseTriviality : RigidifiedFiberwiseTriviality k := by
  intro Y c _ _ ε T t _ _ M hM
  exact RigidifiedLineBundle.nonempty_iso_unit_of_forall_pullbackAlong_point k c ε t M hM

/-- The geometric theorem of the cube assuming the proper Picard representation for
smooth proper pointed curves over the chosen field. -/
theorem nonempty_pullback_mul_mul_tensor_iso_of_curvePicard
    (hPic : CurvePicardRepresentability k) {X : Scheme.{u}} (t : X ⟶ Spec (CommRingCat.of k))
    [GrpObj (Over.mk t)] [IsCommMonObj (Over.mk t)] [IsProper t] [IsIntegral X]
    (L : X.Modules) (hL : Scheme.Modules.IsInvertible L)
    {Y : Over (Spec (CommRingCat.of k))} (f g h : Y ⟶ Over.mk t) :
    Nonempty (
      (Scheme.Modules.pullback (f * g * h).left).obj L ⊗ (Scheme.Modules.pullback f.left).obj L ⊗
        (Scheme.Modules.pullback g.left).obj L ⊗ (Scheme.Modules.pullback h.left).obj L ≅
      (Scheme.Modules.pullback (f * g).left).obj L ⊗ (Scheme.Modules.pullback (f * h).left).obj L ⊗
        (Scheme.Modules.pullback (g * h).left).obj L) :=
  GeometricCube.nonempty_pullback_mul_mul_tensor_iso_of_threeSliceRigidity k t L
    (group_threeSliceRigidity_of_picard_and_fiberwise_triviality k t hPic (fiberwiseTriviality k))
    hL f g h

end IntervalsTuran.OriginalProof.Vendor.PicardScheme.ThreeSlice

#print axioms IntervalsTuran.OriginalProof.Vendor.PicardScheme.ThreeSlice.fiberwiseTriviality
#print axioms IntervalsTuran.OriginalProof.Vendor.PicardScheme.ThreeSlice.nonempty_pullback_mul_mul_tensor_iso_of_curvePicard
