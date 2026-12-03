/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
Actual object descent proof split at declaration boundaries for bounded kernel checks.
Pinned source: TianyiPeng/fermats-last-theorem@9e5f05a13048588eeef806e16f4cb2161801bc8a,
P2M/Sol/S_AlgebraicGeometry_Scheme_Modules_toDescentData_essSurj_of_openCover.lean.
-/
module
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_ModuleDescentRestrictionMaps

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 20000
namespace P2MW.S_AlgebraicGeometry_Scheme_Modules_toDescentData_essSurj_of_openCover
universe v v' u
p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry P2MW.S_AlgebraicGeometry_Scheme_Modules_toDescentData_essSurj_of_openCover.AlgebraicGeometry Opposite TopologicalSpace"
namespace AlgebraicGeometry.Scheme.Modules.ObjGlue
p2m_open "AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme AlgebraicGeometry"

section Opens
variable {Y : Scheme.{u}} {ι : Type u} (U : ι → Y.Opens)
variable (D : (MOD.{u}).DescentData (incl U))

noncomputable def Φ {X₀ X₁ X₂ : Scheme.{u}} (e : X₀ ⟶ X₁) (a : X₁ ⟶ X₂) (a' : X₀ ⟶ X₂) [IsOpenImmersion e]
    [IsOpenImmersion a] [IsOpenImmersion a'] (w : e ≫ a = a') (M : X₂.Modules) :
    (restrictFunctor a').obj M ⟶ (restrictFunctor e).obj ((restrictFunctor a).obj M) :=
  (restrictFunctorIsoPullback a').hom.app M ≫
    (MOD.mapComp' a.op.toLoc e.op.toLoc a'.op.toLoc (by rw [← w]; rfl)).hom.toNatTrans.app M ≫
    (restrictFunctorIsoPullback e).inv.app ((pullback a).obj M) ≫
    (restrictFunctor e).map ((restrictFunctorIsoPullback a).inv.app M)

theorem Φ_eq_congr_comp {X₀ X₁ X₂ : Scheme.{u}} (e : X₀ ⟶ X₁) (a : X₁ ⟶ X₂) (a' : X₀ ⟶ X₂) [IsOpenImmersion e]
    [IsOpenImmersion a] [IsOpenImmersion a'] (w : e ≫ a = a') (M : X₂.Modules) :
    Φ e a a' w M = (restrictFunctorCongr w.symm).hom.app M ≫ (restrictFunctorComp e a).hom.app M := by
  subst w
  have hc : (restrictFunctorCongr (rfl : e ≫ a = e ≫ a)).hom.app M = 𝟙 _ := by
    apply Scheme.Modules.hom_ext; intro V
    erw [restrictFunctorCongr_hom_app_app]
    simp
    rfl
  rw [hc, Category.id_comp, Φ]
  erw [HomZar.restrictFunctorIsoPullback_comp_hom_app e a M, mapComp'_hom_app_eq e a M (e ≫ a) rfl]
  simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app, Category.id_comp,
    Category.assoc]
  have c1 : (restrictFunctorIsoPullback e).hom.app ((pullback a).obj M) ≫
      (restrictFunctorIsoPullback e).inv.app ((pullback a).obj M) = 𝟙 _ := Iso.hom_inv_id_app _ _
  have c2 : (restrictFunctor e).map ((restrictFunctorIsoPullback a).hom.app M) ≫
      (restrictFunctor e).map ((restrictFunctorIsoPullback a).inv.app M) = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id]
  have c0 : (pullbackComp e a).hom.app M ≫ (pullbackComp e a).inv.app M = 𝟙 _ := Iso.hom_inv_id_app _ _
  erw [reassoc_of% c0, reassoc_of% c1, c2]
  erw [Category.comp_id]

theorem image_comp_of_eq {X₀ X₁ X₂ : Scheme.{u}} (e : X₀ ⟶ X₁) (a : X₁ ⟶ X₂) (a' : X₀ ⟶ X₂) [IsOpenImmersion e]
    [IsOpenImmersion a] [IsOpenImmersion a'] (w : e ≫ a = a') (V : X₀.Opens) : a ''ᵁ (e ''ᵁ V) = a' ''ᵁ V := by
  subst w
  apply TopologicalSpace.Opens.ext
  first
    | exact (Set.image_comp _ _ _).symm
    | exact Set.image_image _ _ _
    | (ext x; constructor
       · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z, hz, rfl⟩
       · rintro ⟨z, hz, rfl⟩; exact ⟨e.base z, ⟨z, hz, rfl⟩, rfl⟩)

theorem Φ_app {X₀ X₁ X₂ : Scheme.{u}} (e : X₀ ⟶ X₁) (a : X₁ ⟶ X₂) (a' : X₀ ⟶ X₂) [IsOpenImmersion e]
    [IsOpenImmersion a] [IsOpenImmersion a'] (w : e ≫ a = a') (M : X₂.Modules) (V : X₀.Opens)
    (x : Γ(M, a' ''ᵁ V)) :
    (Φ e a a' w M).app V x = (M.presheaf.map (eqToHom (image_comp_of_eq e a a' w V)).op x :
      Γ(M, a ''ᵁ (e ''ᵁ V))) := by
  have h1 := restrictFunctorCongr_hom_app_app (U := V) w.symm M
  have h2 := restrictFunctorComp_hom_app_app (U := V) e a M
  rw [Φ_eq_congr_comp]
  refine (show _ = (Hom.app ((restrictFunctorComp e a).hom.app M) V)
    ((Hom.app ((restrictFunctorCongr w.symm).hom.app M) V) x) from rfl).trans ?_
  refine (congrArg _ (ConcreteCategory.congr_hom h1 x)).trans ?_
  refine (ConcreteCategory.congr_hom h2 _).trans ?_
  exact (map_map _ _ _ _).trans (presheaf_map_congr _ _ _ _)

noncomputable def castComp {X₀ X₁ X₂ : Scheme.{u}} (e : X₀ ⟶ X₁) (a : X₁ ⟶ X₂) (a' : X₀ ⟶ X₂) [IsOpenImmersion e]
    [IsOpenImmersion a] [IsOpenImmersion a'] (w : e ≫ a = a') (M : X₂.Modules) :
    (restrictFunctor a').obj M ⟶ (restrictFunctor e).obj ((restrictFunctor a).obj M) :=
  (restrictFunctorCongr w.symm).hom.app M ≫ (restrictFunctorComp e a).hom.app M

noncomputable def castComp' {X₀ X₁ X₂ : Scheme.{u}} (e : X₀ ⟶ X₁) (a : X₁ ⟶ X₂) (a' : X₀ ⟶ X₂) [IsOpenImmersion e]
    [IsOpenImmersion a] [IsOpenImmersion a'] (w : e ≫ a = a') (M : X₂.Modules) :
    (restrictFunctor e).obj ((restrictFunctor a).obj M) ⟶ (restrictFunctor a').obj M :=
  (restrictFunctorComp e a).inv.app M ≫ (restrictFunctorCongr w).hom.app M

theorem castComp_app {X₀ X₁ X₂ : Scheme.{u}} (e : X₀ ⟶ X₁) (a : X₁ ⟶ X₂) (a' : X₀ ⟶ X₂) [IsOpenImmersion e]
    [IsOpenImmersion a] [IsOpenImmersion a'] (w : e ≫ a = a') (M : X₂.Modules) (V : X₀.Opens)
    (x : Γ(M, a' ''ᵁ V)) :
    (castComp e a a' w M).app V x = (M.presheaf.map (eqToHom (image_comp_of_eq e a a' w V)).op x :
      Γ(M, a ''ᵁ (e ''ᵁ V))) := by
  have h := Φ_app e a a' w M V x
  rw [Φ_eq_congr_comp] at h
  exact h

theorem castComp'_app {X₀ X₁ X₂ : Scheme.{u}} (e : X₀ ⟶ X₁) (a : X₁ ⟶ X₂) (a' : X₀ ⟶ X₂) [IsOpenImmersion e]
    [IsOpenImmersion a] [IsOpenImmersion a'] (w : e ≫ a = a') (M : X₂.Modules) (V : X₀.Opens)
    (x : Γ(M, a ''ᵁ (e ''ᵁ V))) :
    (castComp' e a a' w M).app V x = (M.presheaf.map (eqToHom (image_comp_of_eq e a a' w V).symm).op x :
      Γ(M, a' ''ᵁ V)) := by
  have h1 := restrictFunctorComp_inv_app_app (U := V) e a M
  have h2 := restrictFunctorCongr_hom_app_app (U := V) w M
  refine (show _ = (Hom.app ((restrictFunctorCongr w).hom.app M) V)
    ((Hom.app ((restrictFunctorComp e a).inv.app M) V) x) from rfl).trans ?_
  refine (congrArg _ (ConcreteCategory.congr_hom h1 x)).trans ?_
  refine (ConcreteCategory.congr_hom h2 _).trans ?_
  exact (map_map _ _ _ _).trans (presheaf_map_congr _ _ _ _)

theorem τ_hom_eq (i j : ι) (O : Y.Opens) (hi : O ≤ U i) (hj : O ≤ U j) : (τ U D i j O hi hj).hom =
    (restrictFunctorIsoPullback (incO U i O hi)).hom.app (Dobj U D i) ≫
      D.hom O.ι (incO U i O hi) (incO U j O hj) (Y.homOfLE_ι hi) (Y.homOfLE_ι hj) ≫
      (restrictFunctorIsoPullback (incO U j O hj)).inv.app (Dobj U D j) := by
  rfl

theorem τ_locality (i j : ι) {O O' : Y.Opens} (hO' : O' ≤ O) (hi : O ≤ U i) (hj : O ≤ U j) :
    (restrictFunctorIsoPullback (incO U i O' (hO'.trans hi))).hom.app (D.obj i) ≫
      D.hom O'.ι (incO U i O' (hO'.trans hi)) (incO U j O' (hO'.trans hj))
        (Y.homOfLE_ι (hO'.trans hi)) (Y.homOfLE_ι (hO'.trans hj)) ≫
      (restrictFunctorIsoPullback (incO U j O' (hO'.trans hj))).inv.app (D.obj j) =
    (restrictFunctorCongr (incO_comp U i hO' hi).symm).hom.app (D.obj i) ≫
      (restrictFunctorComp (Y.homOfLE hO') (incO U i O hi)).hom.app (D.obj i) ≫
      (restrictFunctor (Y.homOfLE hO')).map
        ((restrictFunctorIsoPullback (incO U i O hi)).hom.app (D.obj i) ≫
          D.hom O.ι (incO U i O hi) (incO U j O hj) (Y.homOfLE_ι hi) (Y.homOfLE_ι hj) ≫
          (restrictFunctorIsoPullback (incO U j O hj)).inv.app (D.obj j)) ≫
      (restrictFunctorComp (Y.homOfLE hO') (incO U j O hj)).inv.app (D.obj j) ≫
      (restrictFunctorCongr (incO_comp U j hO' hj)).hom.app (D.obj j) := by
  have hh := crux_MOD (Y.homOfLE hO') (incO U i O hi) (incO U j O hj)
    (incO U i O' (hO'.trans hi)) (incO U j O' (hO'.trans hj)) (incO_comp U i hO' hi) (incO_comp U j hO' hj)
    (D.obj i) (D.obj j) (D.hom O.ι (incO U i O hi) (incO U j O hj) (Y.homOfLE_ι hi) (Y.homOfLE_ι hj))
  rw [D_pullHom U D (Y.homOfLE hO') O.ι O'.ι (Y.homOfLE_ι hO') (incO U i O hi) (incO U j O hj)
    (Y.homOfLE_ι hi) (Y.homOfLE_ι hj) (incO U i O' (hO'.trans hi)) (incO U j O' (hO'.trans hj))
    (incO_comp U i hO' hi) (incO_comp U j hO' hj) (Y.homOfLE_ι _) (Y.homOfLE_ι _)] at hh
  exact hh

theorem T_indep (i j : ι) (O : Y.Opens) (hi : O ≤ U i) (hj : O ≤ U j) (V : Y.Opens) (hV : V ≤ O)
    (x : Γ(Dobj U D i, (U i).ι ⁻¹ᵁ V)) :
    T U D i j O hi hj V hV x = T U D i j V (hV.trans hi) (hV.trans hj) V le_rfl x := by
  symm
  simp only [T]
  have loc := τ_locality U D i j hV hi hj
  have hsub : (Y.homOfLE hV) ''ᵁ (V.ι ⁻¹ᵁ V) ≤ O.ι ⁻¹ᵁ V :=
    ((Y.homOfLE hV).image_le_opensRange _).trans (by rw [Scheme.opensRange_homOfLE])

  have ev : ∀ y, (τ U D i j V (hV.trans hi) (hV.trans hj)).hom.app (V.ι ⁻¹ᵁ V) y =
      ((restrictFunctorCongr (Scheme.homOfLE_homOfLE Y hV hj)).hom.app (Dobj U D j)).app (V.ι ⁻¹ᵁ V)
      (((restrictFunctorComp (Y.homOfLE hV) (incO U j O hj)).inv.app (Dobj U D j)).app (V.ι ⁻¹ᵁ V)
      (((restrictFunctorIsoPullback (incO U i O hi)).hom.app (Dobj U D i) ≫
          D.hom O.ι (incO U i O hi) (incO U j O hj) (Y.homOfLE_ι hi) (Y.homOfLE_ι hj) ≫
          (restrictFunctorIsoPullback (incO U j O hj)).inv.app (Dobj U D j)).app ((Y.homOfLE hV) ''ᵁ (V.ι ⁻¹ᵁ V))
      (((restrictFunctorComp (Y.homOfLE hV) (incO U i O hi)).hom.app (Dobj U D i)).app (V.ι ⁻¹ᵁ V)
      (((restrictFunctorCongr (Scheme.homOfLE_homOfLE Y hV hi).symm).hom.app (Dobj U D i)).app (V.ι ⁻¹ᵁ V) y)))) := by
    intro y; rw [τ_hom_eq, loc]; rfl
  have c1 := restrictFunctorCongr_hom_app_app (U := V.ι ⁻¹ᵁ V) (Scheme.homOfLE_homOfLE Y hV hi).symm (Dobj U D i)
  have c2 := restrictFunctorComp_hom_app_app (U := V.ι ⁻¹ᵁ V) (Y.homOfLE hV) (incO U i O hi) (Dobj U D i)
  have c3 := restrictFunctorComp_inv_app_app (U := V.ι ⁻¹ᵁ V) (Y.homOfLE hV) (incO U j O hj) (Dobj U D j)
  have c4 := restrictFunctorCongr_hom_app_app (U := V.ι ⁻¹ᵁ V) (Scheme.homOfLE_homOfLE Y hV hj) (Dobj U D j)
  erw [ev]
  erw [c1, c2, c3, c4, ← τ_hom_eq]
  refine (map_map _ _ _ _).trans ((map_map _ _ _ _).trans ?_)
  erw [map_map (Dobj U D i), map_map (Dobj U D i)]
  erw [presheaf_map_congr (Dobj U D i) _
    ((Hom.opensFunctor (incO U i O hi)).map (homOfLE hsub) ≫ homOfLE (T_le_in U i O hi V)) x]
  erw [← map_map (Dobj U D i) (homOfLE (T_le_in U i O hi V)) ((Hom.opensFunctor (incO U i O hi)).map (homOfLE hsub)) x]
  have nat := app_presheaf_map (τ U D i j O hi hj).hom (homOfLE hsub)
    ((Dobj U D i).presheaf.map (homOfLE (T_le_in U i O hi V)).op x)
  rw [restrict_map, restrict_map] at nat
  erw [nat]
  exact (map_map _ _ _ _).trans (presheaf_map_congr _ _ _ _)

theorem presheaf_map_injective_of_eq' {X : Scheme.{u}} (M : X.Modules) {V V' : X.Opens} (e : V' = V) (f : V' ⟶ V) :
    Function.Injective (M.presheaf.map f.op) := by
  subst e
  intro x y hxy
  rwa [map_self, map_self] at hxy

theorem preimage_ι_inf_self (O W : Y.Opens) : O.ι ⁻¹ᵁ (W ⊓ O) = O.ι ⁻¹ᵁ W := by
  show O.ι ⁻¹ᵁ W ⊓ O.ι ⁻¹ᵁ O = _
  rw [Scheme.Opens.ι_preimage_self, inf_top_eq]

theorem compat_of_T (W : Y.Opens) (s : ∀ i, Γ(P U D i, W)) (i j : ι)
    (h : T U D i j (U i ⊓ U j) inf_le_left inf_le_right (W ⊓ (U i ⊓ U j)) inf_le_right
        ((Dobj U D i).presheaf.map (homOfLE ((U i).ι.preimage_mono inf_le_left)).op (s i)) =
      (Dobj U D j).presheaf.map (homOfLE ((U j).ι.preimage_mono inf_le_left)).op (s j)) :
    (α U D i j).app W (s i) = (β U D i j).app W (s j) := by
  rw [α_app, β_app]

  have hm : (U i ⊓ U j).ι ⁻¹ᵁ (W ⊓ (U i ⊓ U j)) ≤ (U i ⊓ U j).ι ⁻¹ᵁ W := (U i ⊓ U j).ι.preimage_mono inf_le_left
  have he : (p₂ U i j) ''ᵁ ((U i ⊓ U j).ι ⁻¹ᵁ (W ⊓ (U i ⊓ U j))) = (p₂ U i j) ''ᵁ ((U i ⊓ U j).ι ⁻¹ᵁ W) := by
    rw [preimage_ι_inf_self]
  apply presheaf_map_injective_of_eq' (Dobj U D j) he ((Hom.opensFunctor (p₂ U i j)).map (homOfLE hm))
  have nat := app_presheaf_map (ρ U D i j).hom (homOfLE hm)
    ((Dobj U D i).presheaf.map (homOfLE (α_le U i j W)).op (s i))
  rw [restrict_map, restrict_map] at nat
  erw [← nat]
  conv_rhs => erw [map_map (Dobj U D j) _ _ (s j)]
  have eL : (Dobj U D i).presheaf.map ((Hom.opensFunctor (p₁ U i j)).map (homOfLE hm)).op
      ((Dobj U D i).presheaf.map (homOfLE (α_le U i j W)).op (s i)) =
      (Dobj U D i).presheaf.map (homOfLE (T_le_in U i (U i ⊓ U j) inf_le_left (W ⊓ (U i ⊓ U j)))).op
        ((Dobj U D i).presheaf.map (homOfLE ((U i).ι.preimage_mono inf_le_left)).op (s i)) :=
    (map_map _ _ _ _).trans ((presheaf_map_congr _ _ _ _).trans (map_map _ _ _ _).symm)
  erw [eL]

  simp only [T] at h
  have h' := congrArg ((Dobj U D j).presheaf.map
    (homOfLE (T_le_in U j (U i ⊓ U j) inf_le_right (W ⊓ (U i ⊓ U j)))).op) h
  have h'' := (map_map_self _ _ _ _).symm.trans (h'.trans (map_map _ _ _ _))
  erw [h'']
  exact presheaf_map_congr _ _ _ _

end Opens
end AlgebraicGeometry.Scheme.Modules.ObjGlue
end P2MW.S_AlgebraicGeometry_Scheme_Modules_toDescentData_essSurj_of_openCover

#print axioms P2MW.S_AlgebraicGeometry_Scheme_Modules_toDescentData_essSurj_of_openCover.AlgebraicGeometry.Scheme.Modules.ObjGlue.compat_of_T
