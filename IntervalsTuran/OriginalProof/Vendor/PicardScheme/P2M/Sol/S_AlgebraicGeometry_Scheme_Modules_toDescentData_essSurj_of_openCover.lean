/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
Actual object descent proof split at declaration boundaries for bounded kernel checks.
Pinned source: TianyiPeng/fermats-last-theorem@9e5f05a13048588eeef806e16f4cb2161801bc8a,
P2M/Sol/S_AlgebraicGeometry_Scheme_Modules_toDescentData_essSurj_of_openCover.lean.
-/
module
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_ModuleDescentRestrictionComparison

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 20000
namespace P2MW.S_AlgebraicGeometry_Scheme_Modules_toDescentData_essSurj_of_openCover
universe v v' u
p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry P2MW.S_AlgebraicGeometry_Scheme_Modules_toDescentData_essSurj_of_openCover.AlgebraicGeometry Opposite TopologicalSpace"
namespace AlgebraicGeometry.Scheme.Modules.ObjGlue
p2m_open "AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme AlgebraicGeometry"

section Opens
variable {Y : Scheme.{u}} {ι : Type u} (U : ι → Y.Opens)
variable (D : (MOD.{u}).DescentData (incl U))

noncomputable def restrictGluedHom (k : ι) : (glued U D).restrict (incl U k) ⟶ Dobj U D k :=
  (restrictFunctor (incl U k)).map (proj U D k) ≫ (restrictAdjunction (incl U k)).counit.app (Dobj U D k)

theorem restrictGluedHom_app (k : ι) (V : ((U k : Y.Opens) : Scheme.{u}).Opens)
    (s : compatible U D ((incl U k) ''ᵁ V)) :
    (restrictGluedHom U D k).app V (show Γ((glued U D).restrict (incl U k), V) from s) =
      (Dobj U D k).presheaf.map (eqToHom ((incl U k).preimage_image_eq V).symm).op (s.1 k) := by
  have h := restrictAdjunction_counit_app_app (incl U k) (Dobj U D k) V
  rw [restrictGluedHom, Hom.comp_app]
  erw [h]
  rfl

theorem restrictGluedHom_app_injective (k : ι) (V : ((U k : Y.Opens) : Scheme.{u}).Opens) :
    Function.Injective ((restrictGluedHom U D k).app V) := by
  intro s s' h
  change compatible U D ((incl U k) ''ᵁ V) at s s'
  rw [restrictGluedHom_app, restrictGluedHom_app] at h
  have hinj : Function.Injective ((Dobj U D k).presheaf.map (eqToHom ((incl U k).preimage_image_eq V).symm).op) := by
    intro x y hxy
    simpa using congrArg ((Dobj U D k).presheaf.map (eqToHom ((incl U k).preimage_image_eq V)).op) hxy
  exact compatible_ext_of_le U D ((incl U k).image_le_opensRange V |>.trans (by simp)) (hinj h)

theorem preimage_incl_inf_self (i : ι) (W : Y.Opens) : (U i).ι ⁻¹ᵁ (W ⊓ U i) = (U i).ι ⁻¹ᵁ W := by
  show (U i).ι ⁻¹ᵁ W ⊓ (U i).ι ⁻¹ᵁ (U i) = _
  rw [Scheme.Opens.ι_preimage_self, inf_top_eq]

theorem restrictGluedHom_app_surjective (k : ι) (V : ((U k : Y.Opens) : Scheme.{u}).Opens) :
    Function.Surjective ((restrictGluedHom U D k).app V) := by
  intro y
  have hW : (incl U k) ''ᵁ V ≤ U k := ((incl U k).image_le_opensRange V).trans (by simp)

  let t : Γ(P U D k, (incl U k) ''ᵁ V) :=
    (Dobj U D k).presheaf.map (eqToHom ((incl U k).preimage_image_eq V)).op y

  let s : ∀ i, Γ(P U D i, (incl U k) ''ᵁ V) := fun i =>
    (Dobj U D i).presheaf.map (homOfLE (preimage_incl_inf_self U i _).symm.le).op
      (T U D k i (U k ⊓ U i) inf_le_left inf_le_right ((incl U k) ''ᵁ V ⊓ U i) (inf_le_inf_right (U i) hW)
        ((Dobj U D k).presheaf.map (homOfLE ((U k).ι.preimage_mono inf_le_left)).op t))

  have step : ∀ (i : ι) (V' : Y.Opens) (hV'W : V' ≤ (incl U k) ''ᵁ V) (hV'i : V' ≤ U i),
      (Dobj U D i).presheaf.map (homOfLE ((U i).ι.preimage_mono hV'W)).op (s i) =
        T U D k i V' (hV'W.trans hW) hV'i V' le_rfl
          ((Dobj U D k).presheaf.map (homOfLE ((U k).ι.preimage_mono hV'W)).op t) := by
    intro i V' hV'W hV'i
    have hle : V' ≤ (incl U k) ''ᵁ V ⊓ U i := le_inf hV'W hV'i
    refine (map_map _ _ _ _).trans ?_
    refine (presheaf_map_congr _ _ (homOfLE ((U i).ι.preimage_mono hle)) _).trans ?_
    refine (T_res U D k i (U k ⊓ U i) inf_le_left inf_le_right (inf_le_inf_right (U i) hW) hle _).symm.trans ?_
    refine (congrArg (T U D k i (U k ⊓ U i) inf_le_left inf_le_right _ (hle.trans (inf_le_inf_right (U i) hW)))
      ((map_map _ _ _ _).trans (presheaf_map_congr _ _ (homOfLE ((U k).ι.preimage_mono hV'W)) _))).trans ?_
    exact T_indep U D k i _ _ _ _ _ _
  have mem : s ∈ compatible U D ((incl U k) ''ᵁ V) := by
    intro i j
    apply compat_of_T
    rw [step i _ inf_le_left (inf_le_right.trans inf_le_left), step j _ inf_le_left (inf_le_right.trans inf_le_right),
      T_indep, T_comp]
  refine ⟨⟨s, mem⟩, ?_⟩
  rw [restrictGluedHom_app]
  have hk : s k = t :=
    (congrArg ((Dobj U D k).presheaf.map (homOfLE (preimage_incl_inf_self U k _).symm.le).op)
      (T_self U D k (U k ⊓ U k) inf_le_left ((incl U k) ''ᵁ V ⊓ U k) (inf_le_inf_right (U k) hW) _)).trans
      (map_map_self _ _ _ _)
  exact (congrArg ((Dobj U D k).presheaf.map (eqToHom ((incl U k).preimage_image_eq V).symm).op) hk).trans
    (map_map_self _ _ _ _)

theorem isIso_restrictGluedHom (k : ι) : IsIso (restrictGluedHom U D k) := by
  refine Hom.isIso_iff_isIso_app.mpr fun V => ?_
  haveI : IsIso ((CategoryTheory.forget Ab).map ((restrictGluedHom U D k).app V)) :=
    (isIso_iff_bijective _).mpr ⟨restrictGluedHom_app_injective U D k V, restrictGluedHom_app_surjective U D k V⟩
  exact isIso_of_reflects_iso _ (CategoryTheory.forget Ab)

noncomputable def gluedIso (k : ι) : (pullback (incl U k)).obj (glued U D) ≅ Dobj U D k :=
  ((restrictFunctorIsoPullback (incl U k)).app (glued U D)).symm ≪≫
    @asIso _ _ _ _ (restrictGluedHom U D k) (isIso_restrictGluedHom U D k)

theorem image_mono' {X X' : Scheme.{u}} (f : X ⟶ X') [IsOpenImmersion f] {A B : X.Opens} (h : A ≤ B) :
    f ''ᵁ A ≤ f ''ᵁ B := fun _ ⟨z, hz, e⟩ => ⟨z, h hz, e⟩

theorem cs_le (i j : ι) (V : ((U i ⊓ U j : Y.Opens) : Scheme.{u}).Opens) :
    (p₁ U i j) ''ᵁ V ≤ (U i).ι ⁻¹ᵁ ((U i ⊓ U j).ι ''ᵁ V) :=
  (image_mono' (p₁ U i j) (((U i ⊓ U j).ι.preimage_image_eq V).symm.le)).trans (α_le U i j _)

theorem cs_le' (i j : ι) (V : ((U i ⊓ U j : Y.Opens) : Scheme.{u}).Opens) :
    (p₂ U i j) ''ᵁ V ≤ (U j).ι ⁻¹ᵁ ((U i ⊓ U j).ι ''ᵁ V) :=
  (image_mono' (p₂ U i j) (((U i ⊓ U j).ι.preimage_image_eq V).symm.le)).trans (β_le U i j _)

set_option maxHeartbeats 300000 in

theorem comm_sections (i j : ι) :
    castComp (p₁ U i j) (incl U i) (U i ⊓ U j).ι (Y.homOfLE_ι inf_le_left) (glued U D) ≫
        (restrictFunctor (p₁ U i j)).map (restrictGluedHom U D i) ≫ (ρ U D i j).hom =
      castComp (p₂ U i j) (incl U j) (U i ⊓ U j).ι (Y.homOfLE_ι inf_le_right) (glued U D) ≫
        (restrictFunctor (p₂ U i j)).map (restrictGluedHom U D j) := by
  apply Scheme.Modules.hom_ext; intro V
  apply AddCommGrpCat.ext; intro s
  change compatible U D ((U i ⊓ U j).ι ''ᵁ V) at s
  simp only [Hom.comp_app, ConcreteCategory.comp_apply]
  have E₁ : (incl U i) ''ᵁ ((p₁ U i j) ''ᵁ V) = (U i ⊓ U j).ι ''ᵁ V :=
    image_comp_of_eq (p₁ U i j) (incl U i) ((U i ⊓ U j).ι) (Y.homOfLE_ι inf_le_left) V
  have E₂ : (incl U j) ''ᵁ ((p₂ U i j) ''ᵁ V) = (U i ⊓ U j).ι ''ᵁ V :=
    image_comp_of_eq (p₂ U i j) (incl U j) ((U i ⊓ U j).ι) (Y.homOfLE_ι inf_le_right) V
  have k1 := castComp_app (p₁ U i j) (incl U i) (U i ⊓ U j).ι (Y.homOfLE_ι inf_le_left) (glued U D) V s
  have k2 := castComp_app (p₂ U i j) (incl U j) (U i ⊓ U j).ι (Y.homOfLE_ι inf_le_right) (glued U D) V s
  change (ρ U D i j).hom.app V ((restrictGluedHom U D i).app ((p₁ U i j) ''ᵁ V)
      ((castComp (p₁ U i j) (incl U i) (U i ⊓ U j).ι (Y.homOfLE_ι inf_le_left) (glued U D)).app V s)) =
    (restrictGluedHom U D j).app ((p₂ U i j) ''ᵁ V)
      ((castComp (p₂ U i j) (incl U j) (U i ⊓ U j).ι (Y.homOfLE_ι inf_le_right) (glued U D)).app V s)
  erw [k1, k2]
  have r1 := restrictGluedHom_app U D i ((p₁ U i j) ''ᵁ V)
    (show compatible U D ((incl U i) ''ᵁ ((p₁ U i j) ''ᵁ V)) from (glued U D).presheaf.map (eqToHom E₁).op s)
  have r2 := restrictGluedHom_app U D j ((p₂ U i j) ''ᵁ V)
    (show compatible U D ((incl U j) ''ᵁ ((p₂ U i j) ''ᵁ V)) from (glued U D).presheaf.map (eqToHom E₂).op s)
  erw [r1, r2]

  have g1 : (show compatible U D ((incl U i) ''ᵁ ((p₁ U i j) ''ᵁ V)) from (glued U D).presheaf.map (eqToHom E₁).op s).1 i =
      (Dobj U D i).presheaf.map ((Opens.map (incl U i).base).map (eqToHom E₁)).op (s.1 i) := rfl
  have g2 : (show compatible U D ((incl U j) ''ᵁ ((p₂ U i j) ''ᵁ V)) from (glued U D).presheaf.map (eqToHom E₂).op s).1 j =
      (Dobj U D j).presheaf.map ((Opens.map (incl U j).base).map (eqToHom E₂)).op (s.1 j) := rfl
  erw [g1, g2]
  erw [map_map (Dobj U D i), map_map (Dobj U D j)]
  erw [presheaf_map_congr (Dobj U D i) _ (homOfLE (cs_le U i j V)) (s.1 i),
    presheaf_map_congr (Dobj U D j) _ (homOfLE (cs_le' U i j V)) (s.1 j)]

  have hc := s.2 i j
  rw [α_app, β_app] at hc
  have nat := app_presheaf_map (ρ U D i j).hom (eqToHom (((U i ⊓ U j).ι.preimage_image_eq V).symm))
    ((Dobj U D i).presheaf.map (homOfLE (α_le U i j _)).op (s.1 i))
  rw [restrict_map, restrict_map] at nat
  erw [hc] at nat
  erw [presheaf_map_congr (Dobj U D i) (homOfLE (cs_le U i j V))
    ((Hom.opensFunctor (p₁ U i j)).map (eqToHom (((U i ⊓ U j).ι.preimage_image_eq V).symm)) ≫
      homOfLE (α_le U i j _)) (s.1 i)]
  erw [← map_map (Dobj U D i) (homOfLE (α_le U i j ((U i ⊓ U j).ι ''ᵁ V)))
    ((Hom.opensFunctor (p₁ U i j)).map (eqToHom (((U i ⊓ U j).ι.preimage_image_eq V).symm))) (s.1 i)]
  erw [nat]
  exact (map_map _ _ _ _).trans (presheaf_map_congr _ _ _ _)

theorem pseudo_map_map {X X' : Scheme.{u}} (f : X ⟶ X') {M N : MOD.obj (.mk (op X'))} (ψ : M ⟶ N) :
    (MOD.map f.op.toLoc).toFunctor.map ψ = (pullback f).map ψ := rfl

theorem pullback_map_eq {X X' : Scheme.{u}} (f : X ⟶ X') [IsOpenImmersion f] {M N : X'.Modules} (ψ : M ⟶ N) :
    (pullback f).map ψ = (restrictFunctorIsoPullback f).inv.app M ≫ (restrictFunctor f).map ψ ≫
      (restrictFunctorIsoPullback f).hom.app N := by
  rw [← Category.assoc, ← (restrictFunctorIsoPullback f).inv.naturality ψ, Category.assoc,
    Iso.inv_hom_id_app, Category.comp_id]

theorem dictM {X₀ X₁ X₂ : Scheme.{u}} (e : X₀ ⟶ X₁) (a : X₁ ⟶ X₂) (a' : X₀ ⟶ X₂) [IsOpenImmersion e]
    [IsOpenImmersion a] [IsOpenImmersion a'] (w : e ≫ a = a') (M : X₂.Modules) :
    (restrictFunctorIsoPullback a').hom.app M ≫
      ((Scheme.Modules.pullbackCongr w.symm).hom.app M ≫ (Scheme.Modules.pullbackComp e a).inv.app M) ≫
      (restrictFunctorIsoPullback e).inv.app ((pullback a).obj M) ≫
      (restrictFunctor e).map ((restrictFunctorIsoPullback a).inv.app M) = castComp e a a' w M := by
  rw [← HomZar.Mdl_mapComp'_hom_app e a M a' w]
  exact Φ_eq_congr_comp e a a' w M

set_option maxHeartbeats 300000 in

theorem commZ₀_formal {X₀ X₁ X₂ S : Scheme.{u}} (p₁ : X₀ ⟶ X₁) (p₂ : X₀ ⟶ X₂) (ι₁ : X₁ ⟶ S) (ι₂ : X₂ ⟶ S)
    (q₀ : X₀ ⟶ S) [IsOpenImmersion p₁] [IsOpenImmersion p₂] [IsOpenImmersion ι₁] [IsOpenImmersion ι₂]
    [IsOpenImmersion q₀] (w₁ : p₁ ≫ ι₁ = q₀) (w₂ : p₂ ≫ ι₂ = q₀) (G : S.Modules) (M₁ : X₁.Modules)
    (M₂ : X₂.Modules) (r₁ : (restrictFunctor ι₁).obj G ⟶ M₁) (r₂ : (restrictFunctor ι₂).obj G ⟶ M₂)
    (ρ₀ : (restrictFunctor p₁).obj M₁ ⟶ (restrictFunctor p₂).obj M₂)
    (φ₀ : (pullback p₁).obj M₁ ⟶ (pullback p₂).obj M₂)
    (hφ₀ : (restrictFunctorIsoPullback p₁).hom.app M₁ ≫ φ₀ ≫ (restrictFunctorIsoPullback p₂).inv.app M₂ = ρ₀)
    (cs : castComp p₁ ι₁ q₀ w₁ G ≫ (restrictFunctor p₁).map r₁ ≫ ρ₀ =
      castComp p₂ ι₂ q₀ w₂ G ≫ (restrictFunctor p₂).map r₂) :
    (pullback p₁).map ((restrictFunctorIsoPullback ι₁).inv.app G ≫ r₁) ≫ φ₀ =
      (((Scheme.Modules.pullbackComp p₁ ι₁).hom.app G ≫ (Scheme.Modules.pullbackCongr w₁).hom.app G) ≫
        (Scheme.Modules.pullbackCongr w₂.symm).hom.app G ≫ (Scheme.Modules.pullbackComp p₂ ι₂).inv.app G) ≫
      (pullback p₂).map ((restrictFunctorIsoPullback ι₂).inv.app G ≫ r₂) := by
  rw [← hφ₀, ← dictM p₁ ι₁ q₀ w₁ G, ← dictM p₂ ι₂ q₀ w₂ G] at cs
  have c0 : (Scheme.Modules.pullbackComp p₁ ι₁).inv.app G ≫ (Scheme.Modules.pullbackComp p₁ ι₁).hom.app G = 𝟙 _ :=
    Iso.inv_hom_id_app _ _
  refine (cancel_epi ((restrictFunctorIsoPullback q₀).hom.app G ≫
      ((Scheme.Modules.pullbackCongr w₁.symm).hom.app G ≫ (Scheme.Modules.pullbackComp p₁ ι₁).inv.app G))).mp ?_
  refine (cancel_mono ((restrictFunctorIsoPullback p₂).inv.app M₂)).mp ?_
  simp only [Functor.comp_obj, Functor.map_comp, pullback_map_eq,
    Category.assoc, Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_app, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app,
    Category.comp_id, Scheme.Modules.pullbackCongr, eqToIso.hom, eqToHom_app, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, reassoc_of% c0] at cs ⊢
  exact cs

theorem gluedIso_hom (k : ι) : (gluedIso U D k).hom =
    (restrictFunctorIsoPullback (incl U k)).inv.app (glued U D) ≫ restrictGluedHom U D k := rfl

theorem commZ₀ (i j : ι) :
    (MOD.map (p₁ U i j).op.toLoc).toFunctor.map (gluedIso U D i).hom ≫
        D.hom (U i ⊓ U j).ι (p₁ U i j) (p₂ U i j) (Y.homOfLE_ι inf_le_left) (Y.homOfLE_ι inf_le_right) =
      ((MOD.toDescentData (incl U)).obj (glued U D)).hom (U i ⊓ U j).ι (p₁ U i j) (p₂ U i j)
          (Y.homOfLE_ι inf_le_left) (Y.homOfLE_ι inf_le_right) ≫
        (MOD.map (p₂ U i j).op.toLoc).toFunctor.map (gluedIso U D j).hom := by
  rw [ofObj_hom_eq U (glued U D) (U i ⊓ U j).ι (p₁ U i j) (p₂ U i j) (Y.homOfLE_ι inf_le_left) (Y.homOfLE_ι inf_le_right)]
  erw [pseudo_map_map (p₁ U i j) (gluedIso U D i).hom, pseudo_map_map (p₂ U i j) (gluedIso U D j).hom,
    gluedIso_hom, gluedIso_hom]
  generalize hφ : (D.hom (U i ⊓ U j).ι (p₁ U i j) (p₂ U i j) (Y.homOfLE_ι inf_le_left) (Y.homOfLE_ι inf_le_right) :
      (pullback (p₁ U i j)).obj (Dobj U D i) ⟶ (pullback (p₂ U i j)).obj (Dobj U D j)) = φ₀
  have hφ₀ : (restrictFunctorIsoPullback (p₁ U i j)).hom.app (Dobj U D i) ≫ φ₀ ≫
      (restrictFunctorIsoPullback (p₂ U i j)).inv.app (Dobj U D j) = (ρ U D i j).hom := by
    rw [← hφ]; exact (τ_hom_eq U D i j _ _ _).symm
  exact commZ₀_formal (p₁ U i j) (p₂ U i j) (incl U i) (incl U j) (U i ⊓ U j).ι (Y.homOfLE_ι inf_le_left)
    (Y.homOfLE_ι inf_le_right) (glued U D) (Dobj U D i) (Dobj U D j) (restrictGluedHom U D i) (restrictGluedHom U D j)
    (ρ U D i j).hom φ₀ hφ₀ (comm_sections U D i j)

theorem gluedIso_comm ⦃Z : Scheme.{u}⦄ (q : Z ⟶ Y) ⦃i j : ι⦄ (f₁ : Z ⟶ (U i : Scheme.{u})) (f₂ : Z ⟶ (U j : Scheme.{u}))
    (h₁ : f₁ ≫ incl U i = q) (h₂ : f₂ ≫ incl U j = q) :
    (MOD.map f₁.op.toLoc).toFunctor.map (gluedIso U D i).hom ≫ D.hom q f₁ f₂ h₁ h₂ =
      ((MOD.toDescentData (incl U)).obj (glued U D)).hom q f₁ f₂ h₁ h₂ ≫
        (MOD.map f₂.op.toLoc).toFunctor.map (gluedIso U D j).hom := by

  have H : Set.range q.base ⊆ Set.range (U i ⊓ U j).ι.base := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [← h₁, ← Scheme.Opens.range_ι (U i)]
      exact ⟨f₁.base z, by first | rfl | simp⟩
    · rw [← h₂, ← Scheme.Opens.range_ι (U j)]
      exact ⟨f₂.base z, by first | rfl | simp⟩
  let φ := IsOpenImmersion.lift (U i ⊓ U j).ι q H
  have hφ : φ ≫ (U i ⊓ U j).ι = q := IsOpenImmersion.lift_fac _ _ _
  have hφ₁ : φ ≫ p₁ U i j = f₁ := by
    rw [← cancel_mono (U i).ι, Category.assoc, Scheme.homOfLE_ι, hφ]; exact h₁.symm
  have hφ₂ : φ ≫ p₂ U i j = f₂ := by
    rw [← cancel_mono (U j).ι, Category.assoc, Scheme.homOfLE_ι, hφ]; exact h₂.symm
  rw [← D_pullHom U D φ (U i ⊓ U j).ι q hφ (p₁ U i j) (p₂ U i j) (Y.homOfLE_ι inf_le_left) (Y.homOfLE_ι inf_le_right)
      f₁ f₂ hφ₁ hφ₂ h₁ h₂,
    ← ofObj_pullHom U (glued U D) φ (U i ⊓ U j).ι q hφ (p₁ U i j) (p₂ U i j) (Y.homOfLE_ι inf_le_left)
      (Y.homOfLE_ι inf_le_right) f₁ f₂ hφ₁ hφ₂ h₁ h₂,
    P2MW.S_AlgebraicGeometry_Scheme_Modules_toDescentData_essSurj_of_openCover.CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.map_map_eq_pullHom (F := MOD) (p₁ U i j) (gluedIso U D i).hom φ f₁ hφ₁]
  erw [P2MW.S_AlgebraicGeometry_Scheme_Modules_toDescentData_essSurj_of_openCover.CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.map_map_eq_pullHom (F := MOD) (p₂ U i j) (gluedIso U D j).hom φ f₂ hφ₂]
  erw [← P2MW.S_AlgebraicGeometry_Scheme_Modules_toDescentData_essSurj_of_openCover.CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.pullHom_comp', ← P2MW.S_AlgebraicGeometry_Scheme_Modules_toDescentData_essSurj_of_openCover.CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.pullHom_comp',
    commZ₀ U D i j]

noncomputable def isoDescentData : (MOD.toDescentData (incl U)).obj (glued U D) ≅ D :=
  Pseudofunctor.DescentData.isoMk (fun k => gluedIso U D k) (fun Z q i j f₁ f₂ h₁ h₂ => gluedIso_comm U D q f₁ f₂ h₁ h₂)

theorem essSurj_incl : (MOD.toDescentData (incl U)).EssSurj :=
  ⟨fun D => ⟨glued U D, ⟨isoDescentData U D⟩⟩⟩

end Opens

theorem toDescentData_essSurj_of_openCover'
    {Y : Scheme.{u}} {ι : Type v} {V : ι → Scheme.{u}} (g : ∀ i, V i ⟶ Y) [∀ i, IsOpenImmersion (g i)]
    (hg : ∀ y : Y, ∃ i, y ∈ Set.range (g i).base) :
    (MOD.toDescentData g).EssSurj :=
  (essSurj_iff_of_sieve_eq g (fun O : Ranges g => O.1.ι) (sieve_ofArrows_eq_opensRange g)).mpr
    (essSurj_incl (fun O : Ranges g => O.1))

end AlgebraicGeometry.Scheme.Modules.ObjGlue

open _root_.AlgebraicGeometry.Scheme.Modules _root_.P2MW.S_AlgebraicGeometry_Scheme_Modules_toDescentData_essSurj_of_openCover.AlgebraicGeometry.Scheme.Modules in
theorem solution
    {Y : Scheme.{u}} {ι : Type v} {V : ι → Scheme.{u}} (g : ∀ i, V i ⟶ Y) [∀ i, IsOpenImmersion (g i)]
    (hg : ∀ y : Y, ∃ i, y ∈ Set.range (g i).base) :
    (((Scheme.Modules.pseudofunctor.{u}).comp Bicategory.Adj.forget₁).toDescentData g).EssSurj :=
  ObjGlue.toDescentData_essSurj_of_openCover' g hg

#print axioms P2MW.S_AlgebraicGeometry_Scheme_Modules_toDescentData_essSurj_of_openCover.solution
