/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
Pinned source: P2M/Sol/S_AlgebraicGeometry_RelPicard_RigidifiedLineBundle_exists_gluing_openCover_of_bijective_sections.lean
TianyiPeng/fermats-last-theorem@9e5f05a13048588eeef806e16f4cb2161801bc8a.
Mathematical body initially retained verbatim; import paths and visibility adapted.
-/
module
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_RigidifiedBaseChangePullbacks
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_RigidifiedLineBundleOfInvertible
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicGeometry_RelPicard_RigidifiedLineBundle_exists_iso_map_pullback_rigSection_comp_eq
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicGeometry_RelPicard_RigidifiedLineBundle_subsingleton_iso_map_pullback_rigSection_comp_eq

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 20000
namespace P2MW.S_AlgebraicGeometry_RelPicard_RigidifiedLineBundle_exists_gluing_openCover_of_bijective_sections
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open NeronModelInfra AlgebraicGeometry.RelPicard

noncomputable section
namespace ExZar

open NeronModelInfra AlgebraicGeometry.RelPicard CategoryTheory.Pseudofunctor CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat

variable {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
  (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)

theorem isInvertible_of_iso {X : Scheme.{u}} {L L' : X.Modules} (e : L ≅ L')
    (h : Scheme.Modules.IsInvertible L') : Scheme.Modules.IsInvertible L := by
  refine ⟨fun x => ?_⟩
  obtain ⟨U, hx, ⟨eU⟩⟩ := h.1 x
  exact ⟨U, hx, ⟨(Scheme.Modules.pullback U.ι).mapIso e ≪≫ eU⟩⟩

theorem isInvertible_of_openCover {Y : Scheme.{u}} {ι : Type u} {V : ι → Scheme.{u}} (g : ∀ i, V i ⟶ Y)
    [∀ i, IsOpenImmersion (g i)] (hg : ∀ y : Y, ∃ i, y ∈ Set.range (g i).base) (L : Y.Modules)
    (h : ∀ i, Scheme.Modules.IsInvertible ((Scheme.Modules.pullback (g i)).obj L)) : Scheme.Modules.IsInvertible L := by
  refine ⟨fun y => ?_⟩
  obtain ⟨i, x, hx⟩ := hg y
  obtain ⟨U, hxU, ⟨eU⟩⟩ := (h i).1 x
  refine ⟨(g i) ''ᵁ U, ⟨x, hxU, hx⟩, ⟨?_⟩⟩
  have fac : ((g i) ''ᵁ U).ι = ((g i).isoImage U).inv ≫ U.ι ≫ g i := ((g i).isoImage_inv_ι U).symm
  exact (Scheme.Modules.pullbackCongr fac).app L ≪≫
    ((Scheme.Modules.pullbackComp ((g i).isoImage U).inv (U.ι ≫ g i)).app L).symm ≪≫
    (Scheme.Modules.pullback ((g i).isoImage U).inv).mapIso (((Scheme.Modules.pullbackComp U.ι (g i)).app L).symm ≪≫ eU) ≪≫
    Scheme.Modules.pullbackUnitIso ((g i).isoImage U).inv

section Cover
variable {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
  {ι : Type u} {U : ι → Scheme.{u}} (u : ∀ i, U i ⟶ Spec (CommRingCat.of R))
  (f : ∀ i, SchemeHomOver (u i) t)

scoped instance isOpenImmersion_baseChangeSnd [∀ i, IsOpenImmersion (f i).1] (i : ι) :
    IsOpenImmersion (baseChangeSnd c (f i)) :=
  MorphismProperty.of_isPullback (isPullback_baseChangeSnd_snd c (f i)).flip inferInstance

lemma exists_mem_range_baseChangeSnd (hf : ∀ x : T, ∃ i, x ∈ Set.range (f i).1.base)
    (y : (Limits.pullback c t : Scheme.{u})) : ∃ i, y ∈ Set.range (baseChangeSnd c (f i)).base := by
  obtain ⟨i, x, hx⟩ := hf ((pullback.snd c t).base y)
  refine ⟨i, ?_⟩
  obtain ⟨z, hz₁, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := pullback.snd c t) (g := (f i).1) y x hx.symm
  refine ⟨(isPullback_baseChangeSnd_snd c (f i)).isoPullback.inv.base z, ?_⟩
  have e := Scheme.Hom.comp_apply (isPullback_baseChangeSnd_snd c (f i)).isoPullback.inv (baseChangeSnd c (f i)) z
  rw [IsPullback.isoPullback_inv_fst] at e
  exact e.symm.trans hz₁

def coverBC [∀ i, IsOpenImmersion (f i).1] (hf : ∀ x : T, ∃ i, x ∈ Set.range (f i).1.base) :
    (Limits.pullback c t).OpenCover :=
  Scheme.Cover.mkOfCovers (P := @IsOpenImmersion) ι (fun i => Limits.pullback c (u i))
    (fun i => baseChangeSnd c (f i))
    (fun y => by
      obtain ⟨i, w, hw⟩ := exists_mem_range_baseChangeSnd c t u f hf y
      exact ⟨i, w, hw⟩)

end Cover
p2m_reactivate "P2MW.S_AlgebraicGeometry_RelPicard_RigidifiedLineBundle_exists_gluing_openCover_of_bijective_sections.ExZar"

section Theta
variable {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)}
  {ι : Type u} {U : ι → Scheme.{u}} {u : ∀ i, U i ⟶ Spec (CommRingCat.of R)}
  (f : ∀ i, SchemeHomOver (u i) t) (M : ∀ i, RigidifiedLineBundle c ε (u i))

abbrev EE (T : Scheme.{u}) : T.Modules := SheafOfModules.unit T.ringCatSheaf

def β (i : ι) :
    (Scheme.Modules.pullback (rigSection c (u i) ε)).obj (M i).L ≅ (Scheme.Modules.pullback (f i).1).obj (EE T) :=
  (M i).rigidified.some ≪≫ (Scheme.Modules.pullbackUnitIso (f i).1).symm

def Θ (i : ι) {Z : Scheme.{u}} (z : Z ⟶ Spec (CommRingCat.of R))
    (g₁ : Limits.pullback c z ⟶ Limits.pullback c (u i)) (ζ₁ : Z ⟶ U i)
    (S₁ : rigSection c z ε ≫ g₁ = ζ₁ ≫ rigSection c (u i) ε) (ζT : Z ⟶ T) (h₁ : ζ₁ ≫ (f i).1 = ζT) :
    (Scheme.Modules.pullback (rigSection c z ε)).obj ((Scheme.Modules.pullback g₁).obj (M i).L) ≅ (Scheme.Modules.pullback ζT).obj (EE T) :=
  (sqIso S₁).app (M i).L ≪≫ (Scheme.Modules.pullback ζ₁).mapIso (β c ε f M i) ≪≫ (τ ζ₁ (f i).1 ζT h₁).app (EE T)

end Theta
p2m_reactivate "P2MW.S_AlgebraicGeometry_RelPicard_RigidifiedLineBundle_exists_gluing_openCover_of_bijective_sections.ExZar"

section Rigidity
variable {Z : Scheme.{u}} (z : Z ⟶ Spec (CommRingCat.of R))

theorem iso_eq_of_map_rigSection_eq
    (hH0 : ∀ (A : Type u) [CommRing A] [Algebra R A],
      letI := Scheme.TwoAffineOpenCover.algebraOfHom
        (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R A)) ⊤
      Function.Bijective (algebraMap A Γ(Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R A), ⊤)))
    {L₁ L₂ : (Limits.pullback c z).Modules}
    (h₁ : Scheme.Modules.IsInvertible L₁) (h₂ : Scheme.Modules.IsInvertible L₂)
    (r₂ : Nonempty ((Scheme.Modules.pullback (rigSection c z ε)).obj L₂ ≅ SheafOfModules.unit Z.ringCatSheaf))
    (φ ψ : L₁ ≅ L₂)
    (h : (Scheme.Modules.pullback (rigSection c z ε)).map φ.hom = (Scheme.Modules.pullback (rigSection c z ε)).map ψ.hom) :
    φ = ψ := by
  let α' := r₂.some
  let α := (Scheme.Modules.pullback (rigSection c z ε)).mapIso φ ≪≫ α'
  let M₁ : RigidifiedLineBundle c ε z := ⟨L₁, h₁, ⟨α⟩⟩
  let M₂ : RigidifiedLineBundle c ε z := ⟨L₂, h₂, ⟨α'⟩⟩
  have hs := AlgebraicGeometry.RelPicard.RigidifiedLineBundle.subsingleton_iso_map_pullback_rigSection_comp_eq
    R c ε hH0 z M₁ M₂ α α'
  have hφ : (Scheme.Modules.pullback (rigSection c z ε)).mapIso φ ≪≫ α' = α := rfl
  have hψ : (Scheme.Modules.pullback (rigSection c z ε)).mapIso ψ ≪≫ α' = α := by
    have e : (Scheme.Modules.pullback (rigSection c z ε)).mapIso ψ = (Scheme.Modules.pullback (rigSection c z ε)).mapIso φ :=
      Iso.ext h.symm
    rw [e]
  exact congrArg Subtype.val (hs.elim ⟨φ, hφ⟩ ⟨ψ, hψ⟩)

theorem hom_eq_of_map_rigSection_eq
    (hH0 : ∀ (A : Type u) [CommRing A] [Algebra R A],
      letI := Scheme.TwoAffineOpenCover.algebraOfHom
        (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R A)) ⊤
      Function.Bijective (algebraMap A Γ(Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R A), ⊤)))
    {L₁ L₂ : (Limits.pullback c z).Modules}
    (h₁ : Scheme.Modules.IsInvertible L₁) (h₂ : Scheme.Modules.IsInvertible L₂)
    (r₂ : Nonempty ((Scheme.Modules.pullback (rigSection c z ε)).obj L₂ ≅ SheafOfModules.unit Z.ringCatSheaf))
    (φ ψ : L₁ ⟶ L₂) (hφ : IsIso φ) (hψ : IsIso ψ)
    (h : (Scheme.Modules.pullback (rigSection c z ε)).map φ = (Scheme.Modules.pullback (rigSection c z ε)).map ψ) :
    φ = ψ :=
  congrArg Iso.hom (iso_eq_of_map_rigSection_eq c ε z hH0 h₁ h₂ r₂ (asIso φ) (asIso ψ) h)

theorem exists_iso_map_rigSection_eq {L₁ L₂ : (Limits.pullback c z).Modules}
    (h₁ : Scheme.Modules.IsInvertible L₁) (h₂ : Scheme.Modules.IsInvertible L₂) {W : Z.Modules}
    (θ₁ : (Scheme.Modules.pullback (rigSection c z ε)).obj L₁ ≅ W) (θ₂ : (Scheme.Modules.pullback (rigSection c z ε)).obj L₂ ≅ W)
    (ω : W ≅ SheafOfModules.unit Z.ringCatSheaf) (e : Nonempty (L₁ ≅ L₂)) :
    ∃ Φ : L₁ ≅ L₂, (Scheme.Modules.pullback (rigSection c z ε)).map Φ.hom = θ₁.hom ≫ θ₂.inv := by
  let M₁ : RigidifiedLineBundle c ε z := ⟨L₁, h₁, ⟨θ₁ ≪≫ ω⟩⟩
  let M₂ : RigidifiedLineBundle c ε z := ⟨L₂, h₂, ⟨θ₂ ≪≫ ω⟩⟩
  obtain ⟨Φ, hΦ⟩ :=
    AlgebraicGeometry.RelPicard.RigidifiedLineBundle.exists_iso_map_pullback_rigSection_comp_eq
      R c ε z M₁ M₂ (θ₁ ≪≫ ω) (θ₂ ≪≫ ω) e.some
  refine ⟨Φ, ?_⟩
  have h := congrArg Iso.hom hΦ
  change (Scheme.Modules.pullback (rigSection c z ε)).map Φ.hom ≫ θ₂.hom ≫ ω.hom =
    θ₁.hom ≫ ω.hom at h
  apply (Iso.eq_comp_inv θ₂).2
  apply (Iso.cancel_iso_hom_right _ _ ω).1
  exact (Category.assoc ((Scheme.Modules.pullback (rigSection c z ε)).map Φ.hom) θ₂.hom ω.hom).trans h

end Rigidity
p2m_reactivate "P2MW.S_AlgebraicGeometry_RelPicard_RigidifiedLineBundle_exists_gluing_openCover_of_bijective_sections.ExZar"

end ExZar
end
end P2MW.S_AlgebraicGeometry_RelPicard_RigidifiedLineBundle_exists_gluing_openCover_of_bijective_sections
#print axioms P2MW.S_AlgebraicGeometry_RelPicard_RigidifiedLineBundle_exists_gluing_openCover_of_bijective_sections.ExZar.exists_iso_map_rigSection_eq
