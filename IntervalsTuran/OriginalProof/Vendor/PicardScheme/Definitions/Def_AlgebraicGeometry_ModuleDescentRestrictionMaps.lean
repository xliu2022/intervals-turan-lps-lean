/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
Actual object descent proof split at declaration boundaries for bounded kernel checks.
Pinned source: TianyiPeng/fermats-last-theorem@9e5f05a13048588eeef806e16f4cb2161801bc8a,
P2M/Sol/S_AlgebraicGeometry_Scheme_Modules_toDescentData_essSurj_of_openCover.lean.
-/
module
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_ModuleDescentGluedSheaf

@[expose] public section
set_option autoImplicit false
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

noncomputable def projAb (k : ι) : gluedAb U D ⟶ (P U D k).presheaf where
  app W := AddCommGrpCat.ofHom
    { toFun := fun s => s.1 k, map_zero' := rfl, map_add' := fun _ _ => rfl }
  naturality {W W'} h := by apply AddCommGrpCat.ext; intro s; rfl

noncomputable def proj (k : ι) : glued U D ⟶ P U D k :=
  ⟨PresheafOfModules.homMk (M₁ := (glued U D).val) (M₂ := (P U D k).val) (projAb U D k) (fun W r s => rfl)⟩

theorem proj_app (k : ι) (W : Y.Opens) (s : compatible U D W) :
    (proj U D k).app W (show Γ(glued U D, W) from s) = s.1 k := rfl

theorem presheaf_map_congr {X : Scheme.{u}} (M : X.Modules) {V V' : X.Opens} (f g : V' ⟶ V) (x : Γ(M, V)) :
    M.presheaf.map f.op x = M.presheaf.map g.op x := by rw [Subsingleton.elim f g]

theorem preimage_comp' {X X' X'' : Scheme.{u}} (f : X ⟶ X') (g : X' ⟶ X'') (W : X''.Opens) :
    (f ≫ g) ⁻¹ᵁ W = f ⁻¹ᵁ (g ⁻¹ᵁ W) := rfl

theorem preimage_ι_inf_right (i j : ι) (W : Y.Opens) :
    (U i ⊓ U j).ι ⁻¹ᵁ W = (p₂ U i j) ⁻¹ᵁ ((U j).ι ⁻¹ᵁ W) := by
  rw [← preimage_comp', Scheme.homOfLE_ι]

theorem preimage_ι_inf_left (i j : ι) (W : Y.Opens) :
    (U i ⊓ U j).ι ⁻¹ᵁ W = (p₁ U i j) ⁻¹ᵁ ((U i).ι ⁻¹ᵁ W) := by
  rw [← preimage_comp', Scheme.homOfLE_ι]

theorem β_le (i j : ι) (W : Y.Opens) : (p₂ U i j) ''ᵁ ((U i ⊓ U j).ι ⁻¹ᵁ W) ≤ (U j).ι ⁻¹ᵁ W := by
  rw [preimage_ι_inf_right]; exact Scheme.Hom.image_preimage_le _ _

theorem α_le (i j : ι) (W : Y.Opens) : (p₁ U i j) ''ᵁ ((U i ⊓ U j).ι ⁻¹ᵁ W) ≤ (U i).ι ⁻¹ᵁ W := by
  rw [preimage_ι_inf_left]; exact Scheme.Hom.image_preimage_le _ _

theorem β_eq_of_le {i j : ι} {W : Y.Opens} (hW : W ≤ U i) :
    (p₂ U i j) ''ᵁ ((U i ⊓ U j).ι ⁻¹ᵁ W) = (U j).ι ⁻¹ᵁ W := by
  rw [preimage_ι_inf_right, Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.opensRange_homOfLE]
  refine inf_eq_right.mpr ?_
  show (U j).ι ⁻¹ᵁ W ≤ (U j).ι ⁻¹ᵁ (U i ⊓ U j)
  have h1 : (U j).ι ⁻¹ᵁ (U i ⊓ U j) = (U j).ι ⁻¹ᵁ (U i) ⊓ (U j).ι ⁻¹ᵁ (U j) := rfl
  rw [h1, Scheme.Opens.ι_preimage_self, inf_top_eq]
  exact fun y hy => hW hy

theorem β_app_hom (i j : ι) (W : Y.Opens) :
    (β U D i j).app W = (Dobj U D j).presheaf.map (homOfLE (β_le U i j W)).op := by
  have h1 := restrictAdjunction_unit_app_app (p₂ U i j) (Dobj U D j) ((U j).ι ⁻¹ᵁ W)
  have h2 := pushforwardComp_hom_app_app (M := (Dobj U D j).restrict (p₂ U i j)) (p₂ U i j) (incl U j) W
  have h3 := pushforwardCongr_hom_app_app (M := (Dobj U D j).restrict (p₂ U i j))
    (Y.homOfLE_ι (inf_le_right : U i ⊓ U j ≤ U j)) W
  rw [β, Hom.comp_app, Hom.comp_app, pushforward_map_app]
  erw [h1, h2, h3, Category.id_comp]
  rw [restrict_map]
  refine ((Dobj U D j).presheaf.map_comp _ _).symm.trans ?_
  congr 1

theorem β_app (i j : ι) (W : Y.Opens) (x : Γ(P U D j, W)) :
    (β U D i j).app W x = ((Dobj U D j).presheaf.map (homOfLE (β_le U i j W)).op x :) :=
  ConcreteCategory.congr_hom (β_app_hom U D i j W) x

theorem α_app_hom (i j : ι) (W : Y.Opens) :
    (α U D i j).app W = (Dobj U D i).presheaf.map (homOfLE (α_le U i j W)).op ≫
      (ρ U D i j).hom.app ((U i ⊓ U j).ι ⁻¹ᵁ W) := by
  have h1 := restrictAdjunction_unit_app_app (p₁ U i j) (Dobj U D i) ((U i).ι ⁻¹ᵁ W)
  have h2 := pushforwardComp_hom_app_app (M := (Dobj U D i).restrict (p₁ U i j)) (p₁ U i j) (incl U i) W
  have h3 := pushforwardCongr_hom_app_app (M := (Dobj U D i).restrict (p₁ U i j))
    (Y.homOfLE_ι (inf_le_left : U i ⊓ U j ≤ U i)) W
  rw [α, Hom.comp_app, Hom.comp_app, Hom.comp_app, pushforward_map_app, pushforward_map_app]
  erw [h1, h2, h3, Category.id_comp]
  rw [restrict_map]
  refine congrArg (fun t => t ≫ Hom.app (ρ U D i j).hom ((U i ⊓ U j).ι ⁻¹ᵁ W)) ?_
  refine ((Dobj U D i).presheaf.map_comp _ _).symm.trans ?_
  congr 1

theorem α_app (i j : ι) (W : Y.Opens) (x : Γ(P U D i, W)) :
    (α U D i j).app W x =
      (ρ U D i j).hom.app ((U i ⊓ U j).ι ⁻¹ᵁ W) ((Dobj U D i).presheaf.map (homOfLE (α_le U i j W)).op x) :=
  ConcreteCategory.congr_hom (α_app_hom U D i j W) x

theorem restrictFunctor_map_app {X : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] {M N : Y.Modules} (t : M ⟶ N)
    (V : X.Opens) : ((restrictFunctor f).map t).app V = t.app (f ''ᵁ V) := rfl

theorem presheaf_map_injective_of_eq {X : Scheme.{u}} (M : X.Modules) {V V' : X.Opens} (e : V' = V) (h : V' ≤ V) :
    Function.Injective (M.presheaf.map (homOfLE h).op) := by
  subst e
  intro x y hxy
  simpa using hxy

theorem compatible_ext_of_le {k : ι} {W : Y.Opens} (hW : W ≤ U k) {s s' : compatible U D W}
    (h : s.1 k = s'.1 k) : s = s' := by
  apply Subtype.ext; funext i
  have hs := s.2 k i
  have hs' := s'.2 k i
  rw [h, hs'] at hs
  rw [β_app, β_app] at hs
  exact (presheaf_map_injective_of_eq (Dobj U D i) (β_eq_of_le U hW) (β_le U k i W) hs).symm

theorem map_map {X : Scheme.{u}} (M : X.Modules) {V₁ V₂ V₃ : X.Opens} (f : V₂ ⟶ V₁) (g : V₃ ⟶ V₂) (x : Γ(M, V₁)) :
    M.presheaf.map g.op (M.presheaf.map f.op x) = M.presheaf.map (g ≫ f).op x :=
  (ConcreteCategory.congr_hom (M.presheaf.map_comp f.op g.op) x).symm

theorem map_self {X : Scheme.{u}} (M : X.Modules) {V : X.Opens} (f : V ⟶ V) (x : Γ(M, V)) :
    M.presheaf.map f.op x = x := by
  rw [Subsingleton.elim f (𝟙 V)]
  simp

theorem map_map_self {X : Scheme.{u}} (M : X.Modules) {V₁ V₂ : X.Opens} (f : V₂ ⟶ V₁) (g : V₁ ⟶ V₂) (x : Γ(M, V₁)) :
    M.presheaf.map g.op (M.presheaf.map f.op x) = x := by
  rw [map_map, map_self]

theorem preimage_ι_eq_incO (i : ι) (O : Y.Opens) (hi : O ≤ U i) (V : Y.Opens) :
    O.ι ⁻¹ᵁ V = (incO U i O hi) ⁻¹ᵁ ((U i).ι ⁻¹ᵁ V) := by
  rw [← preimage_comp', Scheme.homOfLE_ι]

theorem T_le_in (i : ι) (O : Y.Opens) (hi : O ≤ U i) (V : Y.Opens) :
    (incO U i O hi) ''ᵁ (O.ι ⁻¹ᵁ V) ≤ (U i).ι ⁻¹ᵁ V := by
  rw [preimage_ι_eq_incO U i O hi]; exact Scheme.Hom.image_preimage_le _ _

theorem T_eq (i : ι) (O : Y.Opens) (hi : O ≤ U i) (V : Y.Opens) (hV : V ≤ O) :
    (incO U i O hi) ''ᵁ (O.ι ⁻¹ᵁ V) = (U i).ι ⁻¹ᵁ V := by
  rw [preimage_ι_eq_incO U i O hi, Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.opensRange_homOfLE]
  refine inf_eq_right.mpr ?_
  exact fun y hy => hV hy

theorem T_le_out (i : ι) (O : Y.Opens) (hi : O ≤ U i) (V : Y.Opens) (hV : V ≤ O) :
    (U i).ι ⁻¹ᵁ V ≤ (incO U i O hi) ''ᵁ (O.ι ⁻¹ᵁ V) :=
  (T_eq U i O hi V hV).symm.le

noncomputable def T (i j : ι) (O : Y.Opens) (hi : O ≤ U i) (hj : O ≤ U j) (V : Y.Opens) (hV : V ≤ O)
    (x : Γ(Dobj U D i, (U i).ι ⁻¹ᵁ V)) : Γ(Dobj U D j, (U j).ι ⁻¹ᵁ V) :=
  (Dobj U D j).presheaf.map (homOfLE (T_le_out U j O hj V hV)).op
    ((τ U D i j O hi hj).hom.app (O.ι ⁻¹ᵁ V)
      ((Dobj U D i).presheaf.map (homOfLE (T_le_in U i O hi V)).op x))

theorem T_self (i : ι) (O : Y.Opens) (hi : O ≤ U i) (V : Y.Opens) (hV : V ≤ O)
    (x : Γ(Dobj U D i, (U i).ι ⁻¹ᵁ V)) : T U D i i O hi hi V hV x = x := by
  simp only [T, τ_self, Hom.id_app]
  exact map_map_self _ _ _ x

theorem T_comp (i j k : ι) (O : Y.Opens) (hi : O ≤ U i) (hj : O ≤ U j) (hk : O ≤ U k) (V : Y.Opens) (hV : V ≤ O)
    (x : Γ(Dobj U D i, (U i).ι ⁻¹ᵁ V)) :
    T U D j k O hj hk V hV (T U D i j O hi hj V hV x) = T U D i k O hi hk V hV x := by
  simp only [T]
  erw [map_map_self (Dobj U D j)]
  rw [← τ_comp U D i j k O hi hj hk, Hom.comp_app]
  rfl

theorem T_res (i j : ι) (O : Y.Opens) (hi : O ≤ U i) (hj : O ≤ U j) {V V' : Y.Opens} (hV : V ≤ O) (hV' : V' ≤ V)
    (x : Γ(Dobj U D i, (U i).ι ⁻¹ᵁ V)) :
    T U D i j O hi hj V' (hV'.trans hV) ((Dobj U D i).presheaf.map (homOfLE ((U i).ι.preimage_mono hV')).op x) =
      (Dobj U D j).presheaf.map (homOfLE ((U j).ι.preimage_mono hV')).op (T U D i j O hi hj V hV x) := by
  simp only [T]
  rw [map_map (Dobj U D i) (homOfLE ((U i).ι.preimage_mono hV')) (homOfLE (T_le_in U i O hi V')) x]
  conv_rhs =>
    erw [map_map (Dobj U D j) (homOfLE (T_le_out U j O hj V hV)) (homOfLE ((U j).ι.preimage_mono hV'))]
  have nat := app_presheaf_map (τ U D i j O hi hj).hom (homOfLE (O.ι.preimage_mono hV'))
    ((Dobj U D i).presheaf.map (homOfLE (T_le_in U i O hi V)).op x)
  rw [restrict_map, restrict_map] at nat
  have step1 : (Dobj U D i).presheaf.map (homOfLE (T_le_in U i O hi V') ≫ homOfLE ((U i).ι.preimage_mono hV')).op x =
      (Dobj U D i).presheaf.map ((Hom.opensFunctor (incO U i O hi)).map (homOfLE (O.ι.preimage_mono hV'))).op
        ((Dobj U D i).presheaf.map (homOfLE (T_le_in U i O hi V)).op x) := by
    rw [map_map]; exact presheaf_map_congr _ _ _ _
  rw [step1]
  erw [nat]
  exact (map_map _ _ _ _).trans (presheaf_map_congr _ _ _ _)

end Opens
end AlgebraicGeometry.Scheme.Modules.ObjGlue
end P2MW.S_AlgebraicGeometry_Scheme_Modules_toDescentData_essSurj_of_openCover

#print axioms P2MW.S_AlgebraicGeometry_Scheme_Modules_toDescentData_essSurj_of_openCover.AlgebraicGeometry.Scheme.Modules.ObjGlue.T_res
