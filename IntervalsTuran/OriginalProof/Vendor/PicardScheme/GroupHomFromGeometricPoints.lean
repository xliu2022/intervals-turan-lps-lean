/-
On a smooth proper group over an algebraically closed field, a morphism is a
homomorphism if it preserves multiplication on geometric points.  We test the
two maps on the fibre product, and then pull back along any pair of points.
-/
module
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.KernelResultantCalculus
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicGeometry_isReduced_of_smooth_of_field

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open P2MW.S_AlgebraicCurve_Pic0_exists_monic_natCard_ker_aeval_eq_resultant_map_of_pushforwardAlong_frobenius.P2mDfrsepQ
universe u
namespace IntervalsTuran.OriginalProof.PicardFrobenius

variable {K : Type u} [Field K] [IsAlgClosed K] {J : Scheme.{u}}
    {f : J ⟶ Spec (CommRingCat.of K)}
local notation "B" => Spec (CommRingCat.of K)
local infixl:80 " ⊚ " => NeronModelInfra.schemeHomOverComp

private theorem precomp_mul (L : RelativeGroupLaw K f)
    {X T : Scheme.{u}} {b : X ⟶ B} {t : T ⟶ B}
    (w : SchemeHomOver t b) (a c : SchemeHomOver b f) :
    w ⊚ (L.mul b a c) = L.mul t (w ⊚ a) (w ⊚ c) := by
  exact L.mul_natural b t w.1 w.2 a c

/-- Relative maps out of a reduced finite type source are determined by
their values on rational points over an algebraically closed field. -/
private theorem ext_on_points {X : Scheme.{u}} {b : X ⟶ B}
    [LocallyOfFiniteType b] [IsReduced X] [IsSeparated f] [LocallyOfFiniteType f]
    (a c : SchemeHomOver b f)
    (h : ∀ w : SchemeHomOver (𝟙 B) b, w ⊚ a = w ⊚ c) : a = c := by
  haveI : LocallyOfFiniteType (a.1 ≫ f) := by rw [a.2]; infer_instance
  apply Subtype.ext
  refine AlgebraicGeometry.ext_of_apply_eq f Set.univ isOpen_univ.isLocallyClosed dense_univ ?_ (a.2.trans c.2.symm)
  intro x _ hx
  let w : SchemeHomOver (𝟙 B) b := ⟨pointOfClosedPoint b x hx, pointOfClosedPoint_comp b x hx⟩
  have e : w.1 ≫ a.1 = w.1 ≫ c.1 := congrArg Subtype.val (h w)
  have e' := congrArg (fun g : B ⟶ J => g (IsLocalRing.closedPoint K)) e
  simpa [w] using e'

/-- The multiplication identity extends from rational points to points
valued in every scheme, even nonreduced test schemes. -/
theorem isHom_of_mul_on_points (L : RelativeGroupLaw K f) [Smooth f] [IsProper f]
    (π : SchemeHomOver f f)
    (h : ∀ a c : SchemeHomOver (𝟙 B) f,
      (L.mul (𝟙 B) a c) ⊚ π = L.mul (𝟙 B) (a ⊚ π) (c ⊚ π)) :
    IsHom L π := by
  let b : pullback f f ⟶ B := pullback.fst f f ≫ f
  let a : SchemeHomOver b f := ⟨pullback.fst f f, rfl⟩
  let c : SchemeHomOver b f := ⟨pullback.snd f f, pullback.condition.symm⟩
  haveI : Smooth b := by dsimp [b]; infer_instance
  haveI : IsReduced (pullback f f) := AlgebraicGeometry.isReduced_of_smooth_of_field b
  have hmul : (L.mul b a c) ⊚ π = L.mul b (a ⊚ π) (c ⊚ π) := by
    apply ext_on_points
    intro w
    rw [← NeronModelInfra.schemeHomOverComp_assoc, precomp_mul, h, precomp_mul]
    simp only [NeronModelInfra.schemeHomOverComp_assoc]
  intro T t x y
  let w : SchemeHomOver t b := ⟨pullback.lift x.1 y.1 (x.2.trans y.2.symm),
    by dsimp [b]; simp [x.2]⟩
  have hx : w ⊚ a = x := Subtype.ext (pullback.lift_fst _ _ _)
  have hy : w ⊚ c = y := Subtype.ext (pullback.lift_snd _ _ _)
  have e := congrArg (fun z => w ⊚ z) hmul
  rw [← NeronModelInfra.schemeHomOverComp_assoc, precomp_mul, hx, hy, precomp_mul,
    ← NeronModelInfra.schemeHomOverComp_assoc, ← NeronModelInfra.schemeHomOverComp_assoc, hx, hy] at e
  exact e

end IntervalsTuran.OriginalProof.PicardFrobenius
end
#print axioms IntervalsTuran.OriginalProof.PicardFrobenius.isHom_of_mul_on_points
