/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Adapted from P2M/Sol/S_AlgebraicGeometry_Scheme_Modules_nonempty_iso_tensorUnit_of_pullback_three_slices.lean
at commit 9e5f05a13048588eeef806e16f4cb2161801bc8a. Apache-2.0, see LICENSE.
-/
module
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.CurveThreeSliceRigidity
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.GeometricCubeSlices
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicGeometry_mem_of_isProper_of_forall_smoothProperCurve_mem

@[expose] public section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 60000
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false

universe u

noncomputable section

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry.RelPicard NeronModelInfra GoodReductionJacobian"

namespace IntervalsTuran.OriginalProof.Vendor.PicardScheme.ThreeSlice

section Triv

variable {S T V : Scheme.{u}}

def Triv (φ : S ⟶ T) (A : T.Modules) : Prop :=
  Nonempty ((Scheme.Modules.pullback φ).obj A ≅ 𝟙_ _)

theorem triv_congr {φ ψ : S ⟶ T} (h : φ = ψ) (A : T.Modules) : Triv φ A ↔ Triv ψ A := by
  subst h; exact Iff.rfl

theorem triv_comp_iff (φ : S ⟶ T) (ψ : T ⟶ V) (A : V.Modules) :
    Triv (φ ≫ ψ) A ↔ Triv φ ((Scheme.Modules.pullback ψ).obj A) :=
  ⟨fun h => ⟨(Scheme.Modules.pullbackComp φ ψ).app A ≪≫ h.some⟩,
    fun h => ⟨((Scheme.Modules.pullbackComp φ ψ).app A).symm ≪≫ h.some⟩⟩

theorem Triv.of_iso_unit (φ : S ⟶ T) {A : T.Modules} (e : A ≅ 𝟙_ _) : Triv φ A :=
  ⟨(Scheme.Modules.pullback φ).mapIso e ≪≫ Scheme.Modules.pullbackUnitIso φ⟩

theorem Triv.comp (φ : S ⟶ T) {ψ : T ⟶ V} {A : V.Modules} (h : Triv ψ A) : Triv (φ ≫ ψ) A :=
  (triv_comp_iff φ ψ A).mpr (Triv.of_iso_unit φ h.some)

theorem triv_id_iff (A : T.Modules) : Triv (𝟙 T) A ↔ Nonempty (A ≅ 𝟙_ _) :=
  ⟨fun h => ⟨((Scheme.Modules.pullbackId T).app A).symm ≪≫ h.some⟩,
    fun h => ⟨(Scheme.Modules.pullbackId T).app A ≪≫ h.some⟩⟩

end Triv

section Slices

variable {k : Type u} [Field k]

local notation "Sk" => Spec (CommRingCat.of k)

abbrev slice₁ (X W : Over Sk) (x : 𝟙_ (Over Sk) ⟶ X) : W ⟶ X ⊗ W := lift (toUnit W ≫ x) (𝟙 W)

abbrev slice₂ (V Y W : Over Sk) (y : 𝟙_ (Over Sk) ⟶ Y) : V ⊗ W ⟶ V ⊗ Y ⊗ W :=
  lift (fst V W) (lift (toUnit (V ⊗ W) ≫ y) (snd V W))

abbrev slice₃ (V W Z : Over Sk) (z : 𝟙_ (Over Sk) ⟶ Z) : V ⊗ W ⟶ V ⊗ W ⊗ Z :=
  lift (fst V W) (lift (snd V W) (toUnit (V ⊗ W) ≫ z))

abbrev swap (X Y Z : Over Sk) : Y ⊗ (X ⊗ Z) ⟶ X ⊗ (Y ⊗ Z) :=
  lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _))

theorem swap_swap (X Y Z : Over Sk) : swap Y X Z ≫ swap X Y Z = 𝟙 _ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · apply CartesianMonoidalCategory.hom_ext <;> simp

theorem slice₁_swap (X Y Z : Over Sk) (y : 𝟙_ (Over Sk) ⟶ Y) :
    slice₁ Y (X ⊗ Z) y ≫ swap X Y Z = slice₂ X Y Z y := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · apply CartesianMonoidalCategory.hom_ext <;> simp

theorem slice₁_whiskerRight {C X : Over Sk} (W : Over Sk) (ψ : C ⟶ X) (p : 𝟙_ (Over Sk) ⟶ C) :
    slice₁ C W p ≫ (ψ ▷ W) = slice₁ X W (p ≫ ψ) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp

theorem slice₂_whiskerRight {C X : Over Sk} (Y Z : Over Sk) (ψ : C ⟶ X) (y : 𝟙_ (Over Sk) ⟶ Y) :
    slice₂ C Y Z y ≫ (ψ ▷ (Y ⊗ Z)) = (ψ ▷ Z) ≫ slice₂ X Y Z y := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · apply CartesianMonoidalCategory.hom_ext <;> simp

theorem slice₃_whiskerRight {C X : Over Sk} (Y Z : Over Sk) (ψ : C ⟶ X) (z : 𝟙_ (Over Sk) ⟶ Z) :
    slice₃ C Y Z z ≫ (ψ ▷ (Y ⊗ Z)) = (ψ ▷ Y) ≫ slice₃ X Y Z z := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · apply CartesianMonoidalCategory.hom_ext <;> simp

theorem whiskerLeft_swap (X Y Z : Over Sk) (τ : 𝟙_ (Over Sk) ⟶ X ⊗ Z) :
    (Y ◁ τ) ≫ swap X Y Z = (Y ◁ (τ ≫ snd X Z)) ≫ slice₁ X (Y ⊗ Z) (τ ≫ fst X Z) := by
  have hs : snd Y (𝟙_ (Over Sk)) = toUnit _ := toUnit_unique _ _
  apply CartesianMonoidalCategory.hom_ext
  · simp [hs]
  · apply CartesianMonoidalCategory.hom_ext <;> simp

theorem slice₁_left (X W : Over Sk) (x : 𝟙_ (Over Sk) ⟶ X) :
    (slice₁ X W x).left = rigSection X.hom W.hom ⟨x.left, Over.w x⟩ := rfl

theorem whiskerLeft_left (Y : Over Sk) {T W : Over Sk} (τ : T ⟶ W) :
    (Y ◁ τ).left = baseChangeSnd Y.hom (⟨τ.left, Over.w τ⟩ : SchemeHomOver T.hom W.hom) := rfl

end Slices

section Main

variable (k : Type u) [Field k] [IsAlgClosed k]

local notation "Sk" => Spec (CommRingCat.of k)

/-- The actual relative Picard representation for each smooth proper pointed curve used in curve testing. -/
def CurvePicardRepresentability : Prop :=
  ∀ (C : Over Sk) [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom] [IsIntegral C.left]
    (p : 𝟙_ (Over Sk) ⟶ C), ∃ D : RelativePic0Designation k C.hom,
    Nonempty (RepresentsRelSubPic C.hom ⟨p.left, Over.w p⟩ (algEquivZeroCut _ _) D) ∧ IsProper D.toBase

/-- The see-saw implication on rigidified line bundles over reduced finite-type test schemes. -/
def RigidifiedFiberwiseTriviality : Prop :=
  ∀ {Y : Scheme.{u}} (c : Y ⟶ Sk) [IsProper c] [IsIntegral Y] (ε : SchemeHomOver (𝟙 Sk) c)
    {T : Scheme.{u}} (t : T ⟶ Sk) [LocallyOfFiniteType t] [IsReduced T]
    (M : RigidifiedLineBundle c ε t),
    (∀ τ : SchemeHomOver (𝟙 Sk) t, Nonempty ((M.pullbackAlong τ).L ≅
      SheafOfModules.unit (Limits.pullback c (𝟙 Sk)).ringCatSheaf)) →
    Nonempty (M.L ≅ SheafOfModules.unit (Limits.pullback c t).ringCatSheaf)

variable (X Y Z : Over (Spec (CommRingCat.of k)))
  [IsProper X.hom] [IsIntegral X.left] [IsProper Y.hom] [IsIntegral Y.left]
  [IsSeparated Z.hom] [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsIntegral Z.left]
  (x₀ : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X) (y₀ : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ Y)
  (z₀ : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ Z)
  (L : (X ⊗ Y ⊗ Z).left.Modules) (hL : Scheme.Modules.IsInvertible L)
  (h₁ : Triv (slice₁ X (Y ⊗ Z) x₀).left L) (h₂ : Triv (slice₂ X Y Z y₀).left L)
  (h₃ : Triv (slice₃ X Y Z z₀).left L)

include hL h₁ h₂ h₃ in
omit [IsSeparated Z.hom] [QuasiCompact Z.hom] in

theorem stepA (hPic : CurvePicardRepresentability k) (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X) : Triv (slice₁ X (Y ⊗ Z) x).left L := by

  let S : Set (Sk ⟶ X.left) := {x' | ∀ hx' : x' ≫ X.hom = 𝟙 _,
    Triv (rigSection X.hom (Y ⊗ Z).hom ⟨x', hx'⟩) L}
  have h0 : x₀.left ∈ S := fun _ => h₁
  suffices hx : x.left ∈ S from hx (Over.w x)
  refine mem_of_isProper_of_forall_smoothProperCurve_mem X.hom S x₀.left (Over.w x₀) h0 ?_ x.left (Over.w x)
  intro C c _ _ _ ψ hψ p q hp hq hpS hqX

  let C' : Over Sk := Over.mk c
  let ψ' : C' ⟶ X := Over.homMk ψ hψ
  let p' : 𝟙_ (Over Sk) ⟶ C' := Over.homMk p hp
  let q' : 𝟙_ (Over Sk) ⟶ C' := Over.homMk q hq
  let Φ : C' ⊗ Y ⊗ Z ⟶ X ⊗ Y ⊗ Z := ψ' ▷ (Y ⊗ Z)
  let L' : (C' ⊗ Y ⊗ Z).left.Modules := (Scheme.Modules.pullback Φ.left).obj L
  haveI : IsProper C'.hom := ‹IsProper c›
  haveI : SmoothOfRelativeDimension 1 C'.hom := ‹SmoothOfRelativeDimension 1 c›
  haveI : IsIntegral C'.left := ‹IsIntegral C›

  have h₁' : Triv (slice₁ C' (Y ⊗ Z) p').left L' := by
    show Triv _ ((Scheme.Modules.pullback Φ.left).obj L)
    rw [← triv_comp_iff, ← Over.comp_left, slice₁_whiskerRight]
    exact hpS (Over.w (p' ≫ ψ'))
  have h₂' : Triv (slice₂ C' Y Z y₀).left L' := by
    show Triv _ ((Scheme.Modules.pullback Φ.left).obj L)
    rw [← triv_comp_iff, ← Over.comp_left, slice₂_whiskerRight, Over.comp_left]
    exact Triv.comp _ h₂
  have h₃' : Triv (slice₃ C' Y Z z₀).left L' := by
    show Triv _ ((Scheme.Modules.pullback Φ.left).obj L)
    rw [← triv_comp_iff, ← Over.comp_left, slice₃_whiskerRight, Over.comp_left]
    exact Triv.comp _ h₃

  obtain ⟨D, ⟨hrep⟩, hproper⟩ := hPic C' p'
  letI : IsProper D.toBase := hproper
  have key := CurveThreeSlice.trivial_of_three_slices_of_proper_picard_representation
    k C' Y Z p' y₀ z₀ L' (hL.pullback _) h₁' h₂' h₃' D hrep

  have e : rigSection X.hom (Y ⊗ Z).hom ⟨q ≫ ψ, hqX⟩ = (slice₁ C' (Y ⊗ Z) q').left ≫ Φ.left := by
    rw [← Over.comp_left, slice₁_whiskerRight]; rfl
  rw [triv_congr e]
  exact (triv_comp_iff _ _ _).mpr (Triv.of_iso_unit _ key.some)

include hL h₁ h₂ h₃ in
omit [IsSeparated Z.hom] [QuasiCompact Z.hom] in

theorem trivial_of_picard_and_fiberwise_triviality (hPic : CurvePicardRepresentability k)
    (hSee : RigidifiedFiberwiseTriviality k) : Nonempty (L ≅ 𝟙_ _) := by

  let σ : Y ⊗ (X ⊗ Z) ⟶ X ⊗ (Y ⊗ Z) := swap X Y Z
  let Lt : (Limits.pullback Y.hom (X ⊗ Z).hom).Modules := (Scheme.Modules.pullback σ.left).obj L
  let ε : SchemeHomOver (𝟙 Sk) Y.hom := ⟨y₀.left, Over.w y₀⟩

  have hrig : Nonempty ((Scheme.Modules.pullback (rigSection Y.hom (X ⊗ Z).hom ε)).obj Lt ≅
      SheafOfModules.unit (X ⊗ Z).left.ringCatSheaf) := by
    have e : rigSection Y.hom (X ⊗ Z).hom ε ≫ σ.left = (slice₂ X Y Z y₀).left := by
      change (slice₁ Y (X ⊗ Z) y₀ ≫ σ).left = _
      rw [slice₁_swap]
    exact (triv_comp_iff _ _ _).mp ((triv_congr e L).mpr h₂)
  let M : RigidifiedLineBundle Y.hom ε (X ⊗ Z).hom := ⟨Lt, hL.pullback _, hrig⟩

  haveI : LocallyOfFiniteType (X ⊗ Z).hom := by
    change LocallyOfFiniteType (pullback.fst X.hom Z.hom ≫ X.hom); infer_instance
  haveI : IsReduced (X ⊗ Z).left := by
    have : GeometricallyIntegral X.hom := geometricallyIntegral_of_isAlgClosed X.hom
    have : IsLocallyNoetherian Z.left := LocallyOfFiniteType.isLocallyNoetherian Z.hom
    have : LocallyOfFinitePresentation X.hom := inferInstance
    change IsReduced (Limits.pullback X.hom Z.hom); infer_instance

  have hM : ∀ τ : SchemeHomOver (𝟙 Sk) (X ⊗ Z).hom, Nonempty ((M.pullbackAlong τ).L ≅
      SheafOfModules.unit (Limits.pullback Y.hom (𝟙 Sk)).ringCatSheaf) := by
    intro τ
    let τ' : 𝟙_ (Over Sk) ⟶ X ⊗ Z := Over.homMk τ.1 τ.2
    have hA := stepA k X Y Z x₀ y₀ z₀ L hL h₁ h₂ h₃ hPic (τ' ≫ fst X Z)
    have e : baseChangeSnd Y.hom τ ≫ σ.left =
        (Y ◁ (τ' ≫ snd X Z)).left ≫ (slice₁ X (Y ⊗ Z) (τ' ≫ fst X Z)).left := by
      change ((Y ◁ τ') ≫ σ).left = ((Y ◁ (τ' ≫ snd X Z)) ≫ slice₁ X (Y ⊗ Z) (τ' ≫ fst X Z)).left
      rw [whiskerLeft_swap]
    change Triv (baseChangeSnd Y.hom τ) ((Scheme.Modules.pullback σ.left).obj L)
    refine (triv_comp_iff _ _ _).mp ?_
    rw [triv_congr e]
    exact Triv.comp _ hA

  have hsee := hSee Y.hom ε (X ⊗ Z).hom M hM

  have hT : Triv ((swap Y X Z).left ≫ σ.left) L :=
    (triv_comp_iff _ _ _).mpr (Triv.of_iso_unit _ hsee.some)
  have hσ : (swap Y X Z).left ≫ σ.left = 𝟙 _ := by
    change (swap Y X Z ≫ swap X Y Z).left = _
    rw [swap_swap]; rfl
  rw [triv_congr hσ] at hT
  exact (triv_id_iff L).mp hT

end Main

open scoped CategoryTheory.MonObj

/-- On an integral proper group scheme the two inputs imply the rigidity required by the geometric cube. -/
theorem group_threeSliceRigidity_of_picard_and_fiberwise_triviality
    (k : Type u) [Field k] [IsAlgClosed k] {X : Scheme.{u}} (t : X ⟶ Spec (CommRingCat.of k))
    [GrpObj (Over.mk t)] [IsCommMonObj (Over.mk t)] [IsProper t] [IsIntegral X]
    (hPic : CurvePicardRepresentability k) (hSee : RigidifiedFiberwiseTriviality k) :
    GeometricCube.ThreeSliceRigidity k t := by
  intro B hB h₁ h₂ h₃
  let A := Over.mk t
  letI : IsProper A.hom := ‹IsProper t›
  letI : IsIntegral A.left := ‹IsIntegral X›
  let e : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ A := 1
  exact trivial_of_picard_and_fiberwise_triviality k A A A e e e B hB h₁ h₂ h₃ hPic hSee

end IntervalsTuran.OriginalProof.Vendor.PicardScheme.ThreeSlice

end

#print axioms IntervalsTuran.OriginalProof.Vendor.PicardScheme.ThreeSlice.trivial_of_picard_and_fiberwise_triviality
#print axioms IntervalsTuran.OriginalProof.Vendor.PicardScheme.ThreeSlice.group_threeSliceRigidity_of_picard_and_fiberwise_triviality
