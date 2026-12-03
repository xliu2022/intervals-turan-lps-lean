/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
Pinned source: P2M/Sol/S_AlgebraicGeometry_RelPicard_RigidifiedLineBundle_exists_gluing_openCover_of_bijective_sections.lean
TianyiPeng/fermats-last-theorem@9e5f05a13048588eeef806e16f4cb2161801bc8a.
Mathematical body initially retained verbatim; import paths and visibility adapted.
-/
module
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_RigidifiedIsomorphismRigidity
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_isStackFor_openCover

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

section Datum
variable {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)}
  {ι : Type u} {U : ι → Scheme.{u}} {u : ∀ i, U i ⟶ Spec (CommRingCat.of R)}
  (f : ∀ i, SchemeHomOver (u i) t) (M : ∀ i, RigidifiedLineBundle c ε (u i))
  (hM : ∀ (i j : ι) (Z : Scheme.{u}) (z : Z ⟶ Spec (CommRingCat.of R))
    (p₁ : SchemeHomOver z (u i)) (p₂ : SchemeHomOver z (u j)),
    p₁.1 ≫ (f i).1 = p₂.1 ≫ (f j).1 → Nonempty (((M i).pullbackAlong p₁).L ≅ ((M j).pullbackAlong p₂).L))

def fF (i : ι) : Limits.pullback c (u i) ⟶ Limits.pullback c t := baseChangeSnd c (f i)

def sqF (i j : ι) : ChosenPullback (fF c f i) (fF c f j) := chosenPullback c (f i) (f j)

def sq₃F (i j k : ι) : ChosenPullback₃ (sqF c f i j) (sqF c f j k) (sqF c f i k) := chosenPullback₃ c (f i) (f j) (f k)

abbrev wT (i j : ι) : Limits.pullback (f i).1 (f j).1 ⟶ T := (pr₁ (f i) (f j)).1 ≫ (f i).1

lemma pr₂_comp_eq_wT (i j : ι) : (pr₂ (f i) (f j)).1 ≫ (f j).1 = wT f i j := pullback.condition.symm

abbrev Θ₁ (i j : ι) :=
  Θ c ε f M i (strMap₁₂ (f i) (f j)) (baseChangeSnd c (pr₁ (f i) (f j))) (pr₁ (f i) (f j)).1
    (rigSection_baseChangeSnd c ε _) (wT f i j) rfl

abbrev Θ₂ (i j : ι) :=
  Θ c ε f M j (strMap₁₂ (f i) (f j)) (baseChangeSnd c (pr₂ (f i) (f j))) (pr₂ (f i) (f j)).1
    (rigSection_baseChangeSnd c ε _) (wT f i j) (pr₂_comp_eq_wT f i j)

include hM in
theorem exists_homIso (i j : ι) :
    ∃ Φ : (Scheme.Modules.pullback (baseChangeSnd c (pr₁ (f i) (f j)))).obj (M i).L ≅
        (Scheme.Modules.pullback (baseChangeSnd c (pr₂ (f i) (f j)))).obj (M j).L,
      (Scheme.Modules.pullback (rigSection c (strMap₁₂ (f i) (f j)) ε)).map Φ.hom =
        (Θ₁ c ε f M i j).hom ≫ (Θ₂ c ε f M i j).inv :=
  exists_iso_map_rigSection_eq c ε _ ((M i).isInvertible.pullback _) ((M j).isInvertible.pullback _)
    (Θ₁ c ε f M i j) (Θ₂ c ε f M i j) (Scheme.Modules.pullbackUnitIso (wT f i j))
    (hM i j _ _ (pr₁ (f i) (f j)) (pr₂ (f i) (f j)) pullback.condition)

include hM in

def homIso (i j : ι) :
    (Scheme.Modules.pullback (baseChangeSnd c (pr₁ (f i) (f j)))).obj (M i).L ≅
      (Scheme.Modules.pullback (baseChangeSnd c (pr₂ (f i) (f j)))).obj (M j).L :=
  (exists_homIso c ε f M hM i j).choose

theorem map_homIso (i j : ι) :
    (Scheme.Modules.pullback (rigSection c (strMap₁₂ (f i) (f j)) ε)).map (homIso c ε f M hM i j).hom =
      (Θ₁ c ε f M i j).hom ≫ (Θ₂ c ε f M i j).inv :=
  (exists_homIso c ε f M hM i j).choose_spec

section Half
variable (k : ι) {W Z : Scheme.{u}} {w : W ⟶ Spec (CommRingCat.of R)} {z : Z ⟶ Spec (CommRingCat.of R)}
    (π : SchemeHomOver w (u k)) (wT' : W ⟶ T) (hw : π.1 ≫ (f k).1 = wT')
    (ζ : SchemeHomOver z w) (g : Limits.pullback c z ⟶ Limits.pullback c (u k))
    (hg : baseChangeSnd c ζ ≫ baseChangeSnd c π = g)
    (ζ₁ : Z ⟶ U k) (hζ₁ : ζ.1 ≫ π.1 = ζ₁) (S₁ : rigSection c z ε ≫ g = ζ₁ ≫ rigSection c (u k) ε)
    (ζT : Z ⟶ T) (h₁ : ζ₁ ≫ (f k).1 = ζT) (hT : ζ.1 ≫ wT' = ζT)

include hg hζ₁ S₁ in

theorem half_A :
    (Scheme.Modules.pullback (rigSection c z ε)).map ((τ (baseChangeSnd c ζ) (baseChangeSnd c π) g hg).inv.app (M k).L) ≫
      (sqIso (rigSection_baseChangeSnd c ε ζ)).hom.app ((Scheme.Modules.pullback (baseChangeSnd c π)).obj (M k).L) ≫
      (Scheme.Modules.pullback ζ.1).map ((sqIso (rigSection_baseChangeSnd c ε π)).hom.app (M k).L) =
    (sqIso S₁).hom.app (M k).L ≫
      (τ ζ.1 π.1 ζ₁ hζ₁).inv.app ((Scheme.Modules.pullback (rigSection c (u k) ε)).obj (M k).L) :=
  (Iso.inv_comp_eq ((Scheme.Modules.pullback (rigSection c z ε)).mapIso
      ((τ (baseChangeSnd c ζ) (baseChangeSnd c π) g hg).app (M k).L))).mpr
    (((Iso.eq_comp_inv ((τ ζ.1 π.1 ζ₁ hζ₁).app ((Scheme.Modules.pullback (rigSection c (u k) ε)).obj (M k).L))).mpr
      ((Category.assoc _ _ _).trans
        (route (baseChangeSnd c ζ) (baseChangeSnd c π) g hg (rigSection c z ε) (rigSection c w ε)
          (rigSection c (u k) ε) ζ.1 π.1 ζ₁ hζ₁ (rigSection_baseChangeSnd c ε ζ) (rigSection_baseChangeSnd c ε π)
          S₁ (M k).L))).trans (Category.assoc _ _ _))

include hζ₁ in

theorem half_B :
    (τ ζ.1 π.1 ζ₁ hζ₁).inv.app ((Scheme.Modules.pullback (rigSection c (u k) ε)).obj (M k).L) ≫
      (Scheme.Modules.pullback ζ.1).map ((Scheme.Modules.pullback π.1).map (β c ε f M k).hom) =
    (Scheme.Modules.pullback ζ₁).map (β c ε f M k).hom ≫
      (τ ζ.1 π.1 ζ₁ hζ₁).inv.app ((Scheme.Modules.pullback (f k).1).obj (EE T)) :=
  ((τ ζ.1 π.1 ζ₁ hζ₁).inv.naturality (β c ε f M k).hom).symm

include hζ₁ hw h₁ hT in

theorem half_C :
    (τ ζ.1 π.1 ζ₁ hζ₁).inv.app ((Scheme.Modules.pullback (f k).1).obj (EE T)) ≫
      (Scheme.Modules.pullback ζ.1).map ((τ π.1 (f k).1 wT' hw).hom.app (EE T)) =
    (τ ζ₁ (f k).1 ζT h₁).hom.app (EE T) ≫ (τ ζ.1 wT' ζT hT).inv.app (EE T) :=
  (Iso.inv_comp_eq ((τ ζ.1 π.1 ζ₁ hζ₁).app ((Scheme.Modules.pullback (f k).1).obj (EE T)))).mpr
    (((Iso.eq_comp_inv ((τ ζ.1 wT' ζT hT).app (EE T))).mpr
      (τ_paste_app ζ.1 π.1 (f k).1 ζ₁ wT' ζT hζ₁ hw h₁ (EE T)).symm).trans (Category.assoc _ _ _))

include hζ₁ in

theorem half :
    (Scheme.Modules.pullback (rigSection c z ε)).map ((τ (baseChangeSnd c ζ) (baseChangeSnd c π) g hg).inv.app (M k).L) ≫
      (sqIso (rigSection_baseChangeSnd c ε ζ)).hom.app ((Scheme.Modules.pullback (baseChangeSnd c π)).obj (M k).L) ≫
      (Scheme.Modules.pullback ζ.1).map (Θ c ε f M k w (baseChangeSnd c π) π.1 (rigSection_baseChangeSnd c ε π) wT' hw).hom =
    (Θ c ε f M k z g ζ₁ S₁ ζT h₁).hom ≫ (τ ζ.1 wT' ζT hT).inv.app (EE T) := by
  have HA := half_A c ε M k π ζ g hg ζ₁ hζ₁ S₁
  have HB := half_B c ε f M k π ζ ζ₁ hζ₁
  have HC := half_C f k π wT' hw ζ ζ₁ hζ₁ ζT h₁ hT
  simp only [Θ, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Functor.map_comp]
  dsimp only [Functor.comp_obj] at HA HB HC ⊢
  simp only [Category.assoc]
  refine ((reassoc_of% HA) _).trans ?_
  refine (congrArg (fun x => (sqIso S₁).hom.app (M k).L ≫ x) ((reassoc_of% HB) _)).trans ?_
  exact congrArg (fun x => (sqIso S₁).hom.app (M k).L ≫ (Scheme.Modules.pullback ζ₁).map (β c ε f M k).hom ≫ x) HC

include hζ₁ in

theorem half' :
    (Scheme.Modules.pullback (rigSection c z ε)).map ((τ (baseChangeSnd c ζ) (baseChangeSnd c π) g hg).inv.app (M k).L) ≫
      (sqIso (rigSection_baseChangeSnd c ε ζ)).hom.app ((Scheme.Modules.pullback (baseChangeSnd c π)).obj (M k).L) ≫
      (Scheme.Modules.pullback ζ.1).map (Θ c ε f M k w (baseChangeSnd c π) π.1 (rigSection_baseChangeSnd c ε π) wT' hw).hom =
    (Θ c ε f M k z g ζ₁ S₁ ζT h₁).hom ≫ (τ ζ.1 wT' ζT hT).inv.app (EE T) := by
  have HA := half_A c ε M k π ζ g hg ζ₁ hζ₁ S₁
  have HB := half_B c ε f M k π ζ ζ₁ hζ₁
  have HC := half_C f k π wT' hw ζ ζ₁ hζ₁ ζT h₁ hT
  simp only [Θ, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Functor.map_comp]
  dsimp only [Functor.comp_obj] at HA HB HC ⊢
  simp only [Category.assoc, reassoc_of% HA, reassoc_of% HB, HC]

include hζ₁ in

theorem half_inv :
    (Scheme.Modules.pullback ζ.1).map (Θ c ε f M k w (baseChangeSnd c π) π.1 (rigSection_baseChangeSnd c ε π) wT' hw).inv ≫
      (sqIso (rigSection_baseChangeSnd c ε ζ)).inv.app ((Scheme.Modules.pullback (baseChangeSnd c π)).obj (M k).L) ≫
      (Scheme.Modules.pullback (rigSection c z ε)).map ((τ (baseChangeSnd c ζ) (baseChangeSnd c π) g hg).hom.app (M k).L) =
    (τ ζ.1 wT' ζT hT).hom.app (EE T) ≫ (Θ c ε f M k z g ζ₁ S₁ ζT h₁).inv := by
  have H : ((Scheme.Modules.pullback (rigSection c z ε)).mapIso ((τ (baseChangeSnd c ζ) (baseChangeSnd c π) g hg).app (M k).L)).symm ≪≫
      (sqIso (rigSection_baseChangeSnd c ε ζ)).app ((Scheme.Modules.pullback (baseChangeSnd c π)).obj (M k).L) ≪≫
      (Scheme.Modules.pullback ζ.1).mapIso (Θ c ε f M k w (baseChangeSnd c π) π.1 (rigSection_baseChangeSnd c ε π) wT' hw) =
      Θ c ε f M k z g ζ₁ S₁ ζT h₁ ≪≫ ((τ ζ.1 wT' ζT hT).app (EE T)).symm :=
    Iso.ext (half c ε f M k π wT' hw ζ g hg ζ₁ hζ₁ S₁ ζT h₁ hT)
  have H' := congrArg Iso.inv H
  simp only [Iso.trans_inv, Iso.symm_inv, Iso.app_hom, Iso.app_inv, Functor.mapIso_hom, Functor.mapIso_inv,
    Category.assoc] at H'
  exact H'

end Half
p2m_reactivate "P2MW.S_AlgebraicGeometry_RelPicard_RigidifiedLineBundle_exists_gluing_openCover_of_bijective_sections.ExZar"

theorem key (i j : ι) {Z : Scheme.{u}} {z : Z ⟶ Spec (CommRingCat.of R)}
    (ζ : SchemeHomOver z (strMap₁₂ (f i) (f j)))
    (g : Limits.pullback c z ⟶ Limits.pullback c (strMap₁₂ (f i) (f j))) (hg : g = baseChangeSnd c ζ)
    (g₁ : Limits.pullback c z ⟶ Limits.pullback c (u i)) (g₂ : Limits.pullback c z ⟶ Limits.pullback c (u j))
    (hg₁ : g ≫ baseChangeSnd c (pr₁ (f i) (f j)) = g₁) (hg₂ : g ≫ baseChangeSnd c (pr₂ (f i) (f j)) = g₂)
    (ζ₁ : Z ⟶ U i) (ζ₂ : Z ⟶ U j) (hζ₁ : ζ.1 ≫ (pr₁ (f i) (f j)).1 = ζ₁) (hζ₂ : ζ.1 ≫ (pr₂ (f i) (f j)).1 = ζ₂)
    (S₁ : rigSection c z ε ≫ g₁ = ζ₁ ≫ rigSection c (u i) ε) (S₂ : rigSection c z ε ≫ g₂ = ζ₂ ≫ rigSection c (u j) ε)
    (ζT : Z ⟶ T) (h₁ : ζ₁ ≫ (f i).1 = ζT) (h₂ : ζ₂ ≫ (f j).1 = ζT) :
    (Scheme.Modules.pullback (rigSection c z ε)).map
      (pullHomIso (homIso c ε f M hM i j) g g₁ g₂ hg₁ hg₂).hom =
      (Θ c ε f M i z g₁ ζ₁ S₁ ζT h₁).hom ≫ (Θ c ε f M j z g₂ ζ₂ S₂ ζT h₂).inv := by
  subst hg
  have hT : ζ.1 ≫ wT f i j = ζT := by
    show ζ.1 ≫ (pr₁ (f i) (f j)).1 ≫ (f i).1 = ζT
    rw [← Category.assoc, hζ₁, h₁]
  have Hi := half c ε f M i (pr₁ (f i) (f j)) (wT f i j) rfl ζ g₁ hg₁ ζ₁ hζ₁ S₁ ζT h₁ hT
  have Hj := half_inv c ε f M j (pr₂ (f i) (f j)) (wT f i j) (pr₂_comp_eq_wT f i j) ζ g₂ hg₂ ζ₂ hζ₂ S₂ ζT h₂ hT

  have HN : (Scheme.Modules.pullback (rigSection c z ε)).map
        ((Scheme.Modules.pullback (baseChangeSnd c ζ)).map (homIso c ε f M hM i j).hom) =
      (sqIso (rigSection_baseChangeSnd c ε ζ)).hom.app ((Scheme.Modules.pullback (baseChangeSnd c (pr₁ (f i) (f j)))).obj (M i).L) ≫
        (Scheme.Modules.pullback ζ.1).map ((Scheme.Modules.pullback (rigSection c (strMap₁₂ (f i) (f j)) ε)).map
          (homIso c ε f M hM i j).hom) ≫
        (sqIso (rigSection_baseChangeSnd c ε ζ)).inv.app ((Scheme.Modules.pullback (baseChangeSnd c (pr₂ (f i) (f j)))).obj (M j).L) :=
    ((Iso.eq_comp_inv ((sqIso (rigSection_baseChangeSnd c ε ζ)).app
        ((Scheme.Modules.pullback (baseChangeSnd c (pr₂ (f i) (f j)))).obj (M j).L))).mpr
      ((sqIso (rigSection_baseChangeSnd c ε ζ)).hom.naturality (homIso c ε f M hM i j).hom)).trans
      (Category.assoc _ _ _)
  rw [pullHomIso_hom', Functor.map_comp, Functor.map_comp]
  dsimp only [Functor.comp_obj] at Hi Hj HN ⊢
  rw [HN, map_homIso, Functor.map_comp]
  simp only [Category.assoc]
  refine ((reassoc_of% Hi) _).trans ?_
  refine (congrArg (fun x => (Θ c ε f M i z g₁ ζ₁ S₁ ζT h₁).hom ≫ (τ ζ.1 (wT f i j) ζT hT).inv.app (EE T) ≫ x)
    Hj).trans ?_
  exact congrArg (fun x => (Θ c ε f M i z g₁ ζ₁ S₁ ζT h₁).hom ≫ x)
    (Iso.inv_hom_id_app_assoc (τ ζ.1 (wT f i j) ζT hT) (EE T) (Θ c ε f M j z g₂ ζ₂ S₂ ζT h₂).inv)

def δ (i : ι) : SchemeHomOver (u i) (strMap₁₂ (f i) (f i)) :=
  ⟨pullback.lift (𝟙 _) (𝟙 _) rfl, by rw [pullback.lift_fst_assoc, Category.id_comp]⟩

lemma δ_pr₁ (i : ι) : baseChangeSnd c (δ f i) ≫ baseChangeSnd c (pr₁ (f i) (f i)) = 𝟙 _ := by
  rw [baseChangeSnd_comp]
  have e : postComp (pr₁ (f i) (f i)) (δ f i) = ⟨𝟙 _, Category.id_comp _⟩ := Subtype.ext (pullback.lift_fst _ _ _)
  rw [e]
  exact baseChangeSnd_id c (u i)

lemma δ_pr₂ (i : ι) : baseChangeSnd c (δ f i) ≫ baseChangeSnd c (pr₂ (f i) (f i)) = 𝟙 _ := by
  rw [baseChangeSnd_comp]
  have e : postComp (pr₂ (f i) (f i)) (δ f i) = ⟨𝟙 _, Category.id_comp _⟩ := Subtype.ext (pullback.lift_snd _ _ _)
  rw [e]
  exact baseChangeSnd_id c (u i)

lemma nonempty_rigidification (i : ι) {Z : Scheme.{u}} (z : Z ⟶ Spec (CommRingCat.of R))
    (g₁ : Limits.pullback c z ⟶ Limits.pullback c (u i)) (ζ₁ : Z ⟶ U i)
    (S₁ : rigSection c z ε ≫ g₁ = ζ₁ ≫ rigSection c (u i) ε) (ζT : Z ⟶ T) (h₁ : ζ₁ ≫ (f i).1 = ζT) :
    Nonempty ((Scheme.Modules.pullback (rigSection c z ε)).obj ((Scheme.Modules.pullback g₁).obj (M i).L) ≅
      SheafOfModules.unit Z.ringCatSheaf) :=
  ⟨Θ c ε f M i z g₁ ζ₁ S₁ ζT h₁ ≪≫ Scheme.Modules.pullbackUnitIso ζT⟩

theorem pullHomIso_self (hH0 : ∀ (A : Type u) [CommRing A] [Algebra R A],
      letI := Scheme.TwoAffineOpenCover.algebraOfHom
        (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R A)) ⊤
      Function.Bijective (algebraMap A Γ(Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R A), ⊤))) (i : ι) :
    pullHomIso (homIso c ε f M hM i i) (baseChangeSnd c (δ f i)) (𝟙 _) (𝟙 _) (δ_pr₁ c f i) (δ_pr₂ c f i) =
      Iso.refl _ := by
  have S : rigSection c (u i) ε ≫ 𝟙 _ = 𝟙 _ ≫ rigSection c (u i) ε := by simp
  have K := key c ε f M hM i i (δ f i) _ rfl (𝟙 _) (𝟙 _) (δ_pr₁ c f i) (δ_pr₂ c f i) (𝟙 _) (𝟙 _)
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) S S (f i).1 (Category.id_comp _) (Category.id_comp _)
  exact iso_eq_of_map_rigSection_eq c ε (u i) hH0 ((M i).isInvertible.pullback _) ((M i).isInvertible.pullback _)
    (nonempty_rigidification c ε f M i (u i) (𝟙 _) (𝟙 _) S (f i).1 (Category.id_comp _)) _ _ (by
      rw [K]
      simp)

section comp
variable (i j k : ι)

abbrev ζT3 : Limits.pullback (pr₂ (f i) (f j)).1 (pr₁ (f j) (f k)).1 ⟶ T :=
  (ρ₁₂ (f i) (f j) (f k)).1 ≫ wT f i j

abbrev χ₁ : Limits.pullback (pr₂ (f i) (f j)).1 (pr₁ (f j) (f k)).1 ⟶ U i :=
  (ρ₁₂ (f i) (f j) (f k)).1 ≫ (pr₁ (f i) (f j)).1
abbrev χ₂ : Limits.pullback (pr₂ (f i) (f j)).1 (pr₁ (f j) (f k)).1 ⟶ U j :=
  (ρ₁₂ (f i) (f j) (f k)).1 ≫ (pr₂ (f i) (f j)).1
abbrev χ₃ : Limits.pullback (pr₂ (f i) (f j)).1 (pr₁ (f j) (f k)).1 ⟶ U k :=
  (ρ₂₃ (f i) (f j) (f k)).1 ≫ (pr₂ (f j) (f k)).1

lemma hχ₁ : χ₁ f i j k ≫ (f i).1 = ζT3 f i j k := Category.assoc _ _ _
lemma hχ₂ : χ₂ f i j k ≫ (f j).1 = ζT3 f i j k := by
  show ((ρ₁₂ (f i) (f j) (f k)).1 ≫ (pr₂ (f i) (f j)).1) ≫ (f j).1 =
    (ρ₁₂ (f i) (f j) (f k)).1 ≫ (pr₁ (f i) (f j)).1 ≫ (f i).1
  rw [Category.assoc, pr₂_comp_eq_wT]
lemma hχ₃ : χ₃ f i j k ≫ (f k).1 = ζT3 f i j k := by
  show ((ρ₂₃ (f i) (f j) (f k)).1 ≫ (pr₂ (f j) (f k)).1) ≫ (f k).1 =
    (ρ₁₂ (f i) (f j) (f k)).1 ≫ (pr₁ (f i) (f j)).1 ≫ (f i).1
  rw [Category.assoc, pr₂_comp_eq_wT]
  show (ρ₂₃ (f i) (f j) (f k)).1 ≫ (pr₁ (f j) (f k)).1 ≫ (f j).1 = _
  rw [← Category.assoc, show (ρ₂₃ (f i) (f j) (f k)).1 ≫ (pr₁ (f j) (f k)).1 =
      (ρ₁₂ (f i) (f j) (f k)).1 ≫ (pr₂ (f i) (f j)).1 from pullback.condition.symm, Category.assoc,
    pr₂_comp_eq_wT]

lemma S₁' : rigSection c _ ε ≫ (sq₃F c f i j k).p₁ = χ₁ f i j k ≫ rigSection c (u i) ε :=
  rigSection_baseChangeSnd c ε _
lemma S₂' : rigSection c _ ε ≫ (sq₃F c f i j k).p₂ = χ₂ f i j k ≫ rigSection c (u j) ε :=
  rigSection_baseChangeSnd c ε _
lemma S₃' : rigSection c _ ε ≫ (sq₃F c f i j k).p₃ = χ₃ f i j k ≫ rigSection c (u k) ε :=
  rigSection_baseChangeSnd c ε _

set_option maxHeartbeats 300000 in

theorem pullHomIso_comp (hH0 : ∀ (A : Type u) [CommRing A] [Algebra R A],
      letI := Scheme.TwoAffineOpenCover.algebraOfHom
        (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R A)) ⊤
      Function.Bijective (algebraMap A Γ(Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R A), ⊤))) :
    pullHomIso (Y' := Limits.pullback c (strMap₁₂ (pr₂ (f i) (f j)) (pr₁ (f j) (f k)))) (homIso c ε f M hM i j) (sq₃F c f i j k).p₁₂ (sq₃F c f i j k).p₁ (sq₃F c f i j k).p₂
        (sq₃F c f i j k).p₁₂_p₁ (sq₃F c f i j k).p₁₂_p₂ ≪≫
      pullHomIso (Y' := Limits.pullback c (strMap₁₂ (pr₂ (f i) (f j)) (pr₁ (f j) (f k)))) (homIso c ε f M hM j k) (sq₃F c f i j k).p₂₃ (sq₃F c f i j k).p₂ (sq₃F c f i j k).p₃
        (sq₃F c f i j k).p₂₃_p₂ (sq₃F c f i j k).p₂₃_p₃ =
      pullHomIso (Y' := Limits.pullback c (strMap₁₂ (pr₂ (f i) (f j)) (pr₁ (f j) (f k)))) (homIso c ε f M hM i k) (sq₃F c f i j k).p₁₃ (sq₃F c f i j k).p₁ (sq₃F c f i j k).p₃
        (sq₃F c f i j k).p₁₃_p₁ (sq₃F c f i j k).p₁₃_p₃ := by
  have K₁₂ := key c ε f M hM i j (ρ₁₂ (f i) (f j) (f k)) (sq₃F c f i j k).p₁₂ rfl (sq₃F c f i j k).p₁ (sq₃F c f i j k).p₂
    (sq₃F c f i j k).p₁₂_p₁ (sq₃F c f i j k).p₁₂_p₂ (χ₁ f i j k) (χ₂ f i j k) rfl rfl (S₁' c ε f i j k) (S₂' c ε f i j k)
    (ζT3 f i j k) (hχ₁ f i j k) (hχ₂ f i j k)
  have K₂₃ := key c ε f M hM j k (ρ₂₃ (f i) (f j) (f k)) (sq₃F c f i j k).p₂₃ rfl (sq₃F c f i j k).p₂ (sq₃F c f i j k).p₃
    (sq₃F c f i j k).p₂₃_p₂ (sq₃F c f i j k).p₂₃_p₃ (χ₂ f i j k) (χ₃ f i j k) pullback.condition.symm rfl
    (S₂' c ε f i j k) (S₃' c ε f i j k) (ζT3 f i j k) (hχ₂ f i j k) (hχ₃ f i j k)
  have K₁₃ := key c ε f M hM i k (ρ₁₃ (f i) (f j) (f k)) (sq₃F c f i j k).p₁₃ rfl (sq₃F c f i j k).p₁ (sq₃F c f i j k).p₃
    (sq₃F c f i j k).p₁₃_p₁ (sq₃F c f i j k).p₁₃_p₃ (χ₁ f i j k) (χ₃ f i j k) (pullback.lift_fst _ _ _)
    (pullback.lift_snd _ _ _) (S₁' c ε f i j k) (S₃' c ε f i j k) (ζT3 f i j k) (hχ₁ f i j k) (hχ₃ f i j k)
  exact iso_eq_of_map_rigSection_eq c ε _ hH0 ((M i).isInvertible.pullback _) ((M k).isInvertible.pullback _)
    (nonempty_rigidification c ε f M k _ (sq₃F c f i j k).p₃ (χ₃ f i j k) (S₃' c ε f i j k) (ζT3 f i j k) (hχ₃ f i j k))
    _ _ (by
      rw [Iso.trans_hom, Functor.map_comp, K₁₂, K₂₃, K₁₃]
      exact (Category.assoc _ _ _).trans (congrArg
        (fun x => (Θ c ε f M i _ (sq₃F c f i j k).p₁ (χ₁ f i j k) (S₁' c ε f i j k) (ζT3 f i j k) (hχ₁ f i j k)).hom ≫ x)
        ((Θ c ε f M j _ (sq₃F c f i j k).p₂ (χ₂ f i j k) (S₂' c ε f i j k) (ζT3 f i j k) (hχ₂ f i j k)).inv_hom_id_assoc
          (Θ c ε f M k _ (sq₃F c f i j k).p₃ (χ₃ f i j k) (S₃' c ε f i j k) (ζT3 f i j k) (hχ₃ f i j k)).inv)))

end comp
p2m_reactivate "P2MW.S_AlgebraicGeometry_RelPicard_RigidifiedLineBundle_exists_gluing_openCover_of_bijective_sections.ExZar"

set_option maxHeartbeats 300000 in
include hM in
theorem main (hH0 : ∀ (A : Type u) [CommRing A] [Algebra R A],
      letI := Scheme.TwoAffineOpenCover.algebraOfHom
        (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R A)) ⊤
      Function.Bijective (algebraMap A Γ(Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R A), ⊤))) [∀ i, IsOpenImmersion (f i).1]
    (hf : ∀ x : T, ∃ i, x ∈ Set.range (f i).1.base) :
    ∃ N : RigidifiedLineBundle c ε t, ∀ i, Nonempty ((N.pullbackAlong (f i)).L ≅ (M i).L) := by
  have hS := AlgebraicGeometry.Scheme.Modules.isStackFor_openCover (Limits.pullback c t) (coverBC c t u f hf)
  rw [Pseudofunctor.isStackFor_ofArrows_iff] at hS
  haveI : (MOD.toDescentData (fF c f)).IsEquivalence := hS
  obtain ⟨L, eL⟩ := exists_iso_of_plainDescent (fF c f) (sqF c f) (sq₃F c f) (fun i => (M i).L)
    (fun i j => homIso c ε f M hM i j) (fun i => baseChangeSnd c (δ f i)) (δ_pr₁ c f) (δ_pr₂ c f)
    (fun i _ _ => pullHomIso_self c ε f M hM hH0 i) (fun i j k _ _ _ _ _ _ => pullHomIso_comp c ε f M hM i j k hH0)
  have eᵢ : ∀ i, (Scheme.Modules.pullback (baseChangeSnd c (f i))).obj L ≅ (M i).L := fun i => (eL i).some
  have hL : Scheme.Modules.IsInvertible L :=
    isInvertible_of_openCover (fun i => baseChangeSnd c (f i)) (exists_mem_range_baseChangeSnd c t u f hf) L
      (fun i => isInvertible_of_iso (eᵢ i) (M i).isInvertible)
  refine ⟨RigidifiedLineBundle.ofInvertible (ε := ε) L hL, fun i => ?_⟩
  obtain ⟨a⟩ := RigidifiedLineBundle.nonempty_ofInvertible_pullbackAlong_iso (ε := ε) (f i) hL
  obtain ⟨b⟩ := RigidifiedLineBundle.nonempty_ofInvertible_iso_of_iso (ε := ε) (hL.pullback _) (M i).isInvertible (eᵢ i)
  obtain ⟨d⟩ := RigidifiedLineBundle.nonempty_ofInvertible_iso_of_rigidified (M i)
  exact ⟨a ≪≫ b ≪≫ d⟩

end Datum
p2m_reactivate "P2MW.S_AlgebraicGeometry_RelPicard_RigidifiedLineBundle_exists_gluing_openCover_of_bijective_sections.ExZar"

end ExZar
p2m_reactivate "P2MW.S_AlgebraicGeometry_RelPicard_RigidifiedLineBundle_exists_gluing_openCover_of_bijective_sections.ExZar"
end
p2m_reactivate "P2MW.S_AlgebraicGeometry_RelPicard_RigidifiedLineBundle_exists_gluing_openCover_of_bijective_sections.ExZar"

open NeronModelInfra AlgebraicGeometry.RelPicard in
theorem solution
    (R : Type u) [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (hH0 : ∀ (A : Type u) [CommRing A] [Algebra R A],
      letI := Scheme.TwoAffineOpenCover.algebraOfHom
        (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R A)) ⊤
      Function.Bijective (algebraMap A Γ(Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R A), ⊤)))
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    {ι : Type u} {U : ι → Scheme.{u}} (u : ∀ i, U i ⟶ Spec (CommRingCat.of R))
    (f : ∀ i, SchemeHomOver (u i) t) [∀ i, IsOpenImmersion (f i).1]
    (hf : ∀ x : T, ∃ i, x ∈ Set.range (f i).1.base)
    (M : ∀ i, RigidifiedLineBundle c ε (u i))
    (hM : ∀ (i j : ι) (Z : Scheme.{u}) (z : Z ⟶ Spec (CommRingCat.of R))
      (p₁ : SchemeHomOver z (u i)) (p₂ : SchemeHomOver z (u j)),
      p₁.1 ≫ (f i).1 = p₂.1 ≫ (f j).1 → Nonempty (((M i).pullbackAlong p₁).L ≅ ((M j).pullbackAlong p₂).L)) :
    ∃ N : RigidifiedLineBundle c ε t, ∀ i, Nonempty ((N.pullbackAlong (f i)).L ≅ (M i).L) :=
  ExZar.main c ε f M hM hH0 hf

#print axioms P2MW.S_AlgebraicGeometry_RelPicard_RigidifiedLineBundle_exists_gluing_openCover_of_bijective_sections.solution
