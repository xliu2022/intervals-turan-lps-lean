/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
Pinned source: P2M/Sol/S_AlgebraicGeometry_RelPicard_isSheaf_relSubPicPresheaf_algEquivZeroCut_zariski_of_bijective_sections.lean
TianyiPeng/fermats-last-theorem@9e5f05a13048588eeef806e16f4cb2161801bc8a.
Mathematical body initially retained verbatim; import paths and visibility adapted.
-/
module
public import Mathlib.AlgebraicGeometry.Sites.BigZariski
public import Mathlib.AlgebraicGeometry.Sites.Small
public import Mathlib.Tactic
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_NeronModelPropertyBundleCarrier
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_RelativePicardFunctor
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_RepresentsRelSubPic
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_RelPicardAlgEquivZeroCut
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_RelSubPicPresheaf
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_TwoAffineOpenCover
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicGeometry_RelPicard_RigidifiedLineBundle_exists_gluing_openCover_of_bijective_sections
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicGeometry_RelPicard_RigidifiedLineBundle_nonempty_iso_of_pullbackAlong_openCover_of_bijective_sections
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicGeometry_RelPicard_RigidifiedLineBundle_fibrewiseAlgEquivZero_of_pullbackAlong_openCover
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.P2M.Util

@[expose] public section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 60000
set_option backward.isDefEq.respectTransparency false

namespace P2MW.S_AlgebraicGeometry_RelPicard_isSheaf_relSubPicPresheaf_algEquivZeroCut_zariski_of_bijective_sections

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.RelPicard NeronModelInfra Opposite

private theorem sheafFor_openCover
    (R : Type u) [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (hH0 : ∀ (A : Type u) [CommRing A] [Algebra R A],
      letI := Scheme.TwoAffineOpenCover.algebraOfHom
        (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R A)) ⊤
      Function.Bijective (algebraMap A Γ(Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R A), ⊤)))
    (Y : Over (Spec (CommRingCat.of R)))
    (𝒰 : Y.left.Cover (Scheme.precoverage @IsOpenImmersion)) [𝒰.Over (Spec (CommRingCat.of R))] :
    Presieve.IsSheafFor (relSubPicPresheaf c ε (algEquivZeroCut c ε)) 𝒰.toPresieveOver := by
  classical
  rw [Scheme.Cover.toPresieveOver, Presieve.isSheafFor_arrows_iff]
  intro x hx

  let u : ∀ i : 𝒰.I₀, 𝒰.X i ⟶ Spec (CommRingCat.of R) := fun i =>
    ((𝒰.X i).asOver (Spec (CommRingCat.of R))).hom
  let f : ∀ i, SchemeHomOver (u i) Y.hom := fun i =>
    ⟨((𝒰.f i).asOver (Spec (CommRingCat.of R))).left, Over.w ((𝒰.f i).asOver (Spec (CommRingCat.of R)))⟩
  haveI hfo : ∀ i, IsOpenImmersion (f i).1 := fun i => 𝒰.map_prop i
  have hf : ∀ y : Y.left, ∃ i, y ∈ Set.range (f i).1.base := fun y => by
    obtain ⟨i, z, hz⟩ := 𝒰.exists_eq y
    exact ⟨i, z, hz⟩

  let M : ∀ i, RigidifiedLineBundle c ε (u i) := fun i => (x i).1.out
  have hM : ∀ i, Quotient.mk _ (M i) = (x i).1 := fun i => Quotient.out_eq _
  have hMP : ∀ i, FibrewiseAlgEquivZero (M i) := fun i => by
    have h : (algEquivZeroCut c ε).onClasses _ (x i).1 := (x i).2
    rw [← hM i] at h
    exact h

  have hcompat : ∀ (i j : 𝒰.I₀) (Z : Scheme.{u}) (z : Z ⟶ Spec (CommRingCat.of R))
      (p₁ : SchemeHomOver z (u i)) (p₂ : SchemeHomOver z (u j)),
      p₁.1 ≫ (f i).1 = p₂.1 ≫ (f j).1 → Nonempty (((M i).pullbackAlong p₁).L ≅ ((M j).pullbackAlong p₂).L) := by
    intro i j Z z p₁ p₂ hp
    let P₁ : Over.mk z ⟶ (𝒰.X i).asOver (Spec (CommRingCat.of R)) := Over.homMk p₁.1 p₁.2
    let P₂ : Over.mk z ⟶ (𝒰.X j).asOver (Spec (CommRingCat.of R)) := Over.homMk p₂.1 p₂.2
    have hP : P₁ ≫ (𝒰.f i).asOver (Spec (CommRingCat.of R)) = P₂ ≫ (𝒰.f j).asOver (Spec (CommRingCat.of R)) := by
      ext
      exact hp
    have h := congrArg Subtype.val (hx i j (Over.mk z) P₁ P₂ hP)
    rw [relSubPicPresheaf_map_coe, relSubPicPresheaf_map_coe] at h
    change RigidifiedLineBundle.classesMap p₁ (x i).1 = RigidifiedLineBundle.classesMap p₂ (x j).1 at h
    rw [← hM i, ← hM j] at h
    exact Quotient.exact h

  obtain ⟨N, hN⟩ :=
    AlgebraicGeometry.RelPicard.RigidifiedLineBundle.exists_gluing_openCover_of_bijective_sections
      R c ε hH0 Y.hom u f hf M hcompat

  have hNP : FibrewiseAlgEquivZero N :=
    AlgebraicGeometry.RelPicard.RigidifiedLineBundle.fibrewiseAlgEquivZero_of_pullbackAlong_openCover
      R c ε Y.hom u f hf N (fun i =>
        (algEquivZeroCut c ε).congr _ (M i) (N.pullbackAlong (f i)) ⟨(hN i).some.symm⟩ (hMP i))

  have hmap : ∀ (i : 𝒰.I₀) (y : (relSubPicPresheaf c ε (algEquivZeroCut c ε)).obj (op Y))
      (N' : RigidifiedLineBundle c ε Y.hom), y.1 = Quotient.mk _ N' →
      ((relSubPicPresheaf c ε (algEquivZeroCut c ε)).map
        ((𝒰.f i).asOver (Spec (CommRingCat.of R))).op y).1 = Quotient.mk _ (N'.pullbackAlong (f i)) := by
    intro i y N' hy
    rw [relSubPicPresheaf_map_coe, hy]
    rfl
  let y₀ : (relSubPicPresheaf c ε (algEquivZeroCut c ε)).obj (op Y) :=
    ⟨Quotient.mk _ N, (SubPicCondition.onClasses_mk (algEquivZeroCut c ε) Y.hom N).2 hNP⟩
  refine ⟨y₀, ?_, ?_⟩
  ·
    intro i
    apply Subtype.ext
    rw [← hM i]
    exact (hmap i y₀ N rfl).trans (Quotient.sound (hN i))
  ·
    intro y hy
    apply Subtype.ext
    obtain ⟨N', hN'⟩ := Quotient.exists_rep y.1
    have hiso : ∀ i, Nonempty ((N'.pullbackAlong (f i)).L ≅ (N.pullbackAlong (f i)).L) := fun i => by
      have h₁ : (Quotient.mk _ (N'.pullbackAlong (f i)) : RigidifiedLineBundle.Classes c ε (u i)) =
          Quotient.mk _ (M i) :=
        (hmap i y N' hN'.symm).symm.trans ((congrArg Subtype.val (hy i)).trans (hM i).symm)
      exact ⟨(Quotient.exact h₁).some ≪≫ (hN i).some.symm⟩
    rw [← hN']
    exact Quotient.sound
      (AlgebraicGeometry.RelPicard.RigidifiedLineBundle.nonempty_iso_of_pullbackAlong_openCover_of_bijective_sections
        R c ε hH0 Y.hom u f hf N' N hiso)

theorem solution
    (R : Type u) [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (hH0 : ∀ (A : Type u) [CommRing A] [Algebra R A],
      letI := Scheme.TwoAffineOpenCover.algebraOfHom
        (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R A)) ⊤
      Function.Bijective (algebraMap A Γ(Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R A), ⊤))) :
    Presieve.IsSheaf (Scheme.zariskiTopology.over (Spec (CommRingCat.of R)))
      (relSubPicPresheaf c ε (algEquivZeroCut c ε)) := by
  let B := Spec (CommRingCat.of R)
  let J := Scheme.zariskiTopology.over B
  let P := relSubPicPresheaf c ε (algEquivZeroCut c ε)
  have separated (Y : Over B) (S : Sieve Y) (hS : S ∈ J Y) :
      Presieve.IsSeparatedFor P S.arrows := by
    obtain ⟨𝒰, h𝒰, hle⟩ := (Scheme.mem_overGrothendieckTopology @IsOpenImmersion Y S).1 hS
    intro x t₁ t₂ ht₁ ht₂
    exact (sheafFor_openCover R c ε hH0 Y 𝒰).isSeparatedFor (x.restrict hle) t₁ t₂
      (Presieve.isAmalgamation_restrict hle x t₁ ht₁)
      (Presieve.isAmalgamation_restrict hle x t₂ ht₂)
  intro Y S hS
  obtain ⟨𝒰, h𝒰, hle⟩ := (Scheme.mem_overGrothendieckTopology @IsOpenImmersion Y S).1 hS
  let T := Sieve.generate 𝒰.toPresieveOver
  have hT : T ∈ J Y :=
    (Scheme.mem_overGrothendieckTopology @IsOpenImmersion Y T).2 ⟨𝒰, h𝒰, Sieve.le_generate _⟩
  apply Presieve.isSheafFor_subsieve_aux P (S := T)
  · exact (Sieve.generate_le_iff _ S).mpr hle
  · exact (Presieve.isSheafFor_iff_generate _).1 (sheafFor_openCover R c ε hH0 Y 𝒰)
  · intro W f _
    exact separated W _ (J.pullback_stable f hT)
