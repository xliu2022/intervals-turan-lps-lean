/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
Actual object descent proof split at declaration boundaries for bounded kernel checks.
Pinned source: TianyiPeng/fermats-last-theorem@9e5f05a13048588eeef806e16f4cb2161801bc8a,
P2M/Sol/S_AlgebraicGeometry_Scheme_Modules_toDescentData_essSurj_of_openCover.lean.
-/
module
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_ModuleDescentCoherence

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 20000
namespace P2MW.S_AlgebraicGeometry_Scheme_Modules_toDescentData_essSurj_of_openCover
universe v v' u
p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry P2MW.S_AlgebraicGeometry_Scheme_Modules_toDescentData_essSurj_of_openCover.AlgebraicGeometry Opposite TopologicalSpace"
namespace AlgebraicGeometry.Scheme.Modules.ObjGlue
p2m_open "AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme AlgebraicGeometry"

section WLOG
variable {Y : Scheme.{u}} {ι : Type v} {V : ι → Scheme.{u}} (g : ∀ i, V i ⟶ Y) [∀ i, IsOpenImmersion (g i)]

abbrev Ranges : Type u := {O : Y.Opens // ∃ i, (g i).opensRange = O}

theorem sieve_ofArrows_eq_opensRange :
    Sieve.ofArrows _ g = Sieve.ofArrows (fun O : Ranges g => ((O.1 : Y.Opens) : Scheme.{u})) (fun O => O.1.ι) := by
  apply le_antisymm
  · rw [Sieve.ofArrows, Sieve.generate_le_iff]
    rintro Z _ ⟨i⟩
    exact ⟨_, (g i).isoOpensRange.hom, (⟨(g i).opensRange, i, rfl⟩ : Ranges g).1.ι,
      Presieve.ofArrows.mk (⟨(g i).opensRange, i, rfl⟩ : Ranges g), (g i).isoOpensRange_hom_ι⟩
  · rw [Sieve.ofArrows, Sieve.generate_le_iff]
    rintro Z _ ⟨O⟩
    obtain ⟨O, i, rfl⟩ := O
    exact ⟨_, (g i).isoOpensRange.inv, g i, Presieve.ofArrows.mk i, (g i).isoOpensRange_inv_comp⟩

omit [∀ i, IsOpenImmersion (g i)] in

theorem essSurj_iff_of_sieve_eq {ι' : Type v'} {V' : ι' → Scheme.{u}} (g' : ∀ i, V' i ⟶ Y)
    (h : Sieve.ofArrows _ g = Sieve.ofArrows _ g') :
    (MOD.toDescentData g).EssSurj ↔ (MOD.toDescentData g').EssSurj := by
  obtain ⟨e, ⟨iso⟩⟩ := Pseudofunctor.DescentData.exists_equivalence_of_sieve_eq MOD g g' h
  constructor
  · intro _
    haveI : (MOD.toDescentData g ⋙ e.functor).EssSurj := Functor.essSurj_comp _ _
    exact Functor.essSurj_of_iso iso
  · intro _
    haveI : (MOD.toDescentData g ⋙ e.functor).EssSurj := Functor.essSurj_of_iso iso.symm
    exact Functor.essSurj_of_comp_fully_faithful _ e.functor

end WLOG

section Opens
variable {Y : Scheme.{u}} {ι : Type u} (U : ι → Y.Opens)

abbrev incl (i : ι) : (U i : Scheme.{u}) ⟶ Y := (U i).ι

noncomputable abbrev p₁ (i j : ι) : ((U i ⊓ U j : Y.Opens) : Scheme.{u}) ⟶ (U i : Scheme.{u}) := Y.homOfLE inf_le_left
noncomputable abbrev p₂ (i j : ι) : ((U i ⊓ U j : Y.Opens) : Scheme.{u}) ⟶ (U j : Scheme.{u}) := Y.homOfLE inf_le_right

variable (D : (MOD.{u}).DescentData (incl U))

noncomputable abbrev Dobj (i : ι) : ((U i : Y.Opens) : Scheme.{u}).Modules := D.obj i

theorem D_pullHom ⦃Z Z' : Scheme.{u}⦄ (φ : Z' ⟶ Z) (q : Z ⟶ Y) (q' : Z' ⟶ Y) (hq : φ ≫ q = q') ⦃i j : ι⦄
    (f₁ : Z ⟶ (U i : Scheme.{u})) (f₂ : Z ⟶ (U j : Scheme.{u})) (hf₁ : f₁ ≫ incl U i = q) (hf₂ : f₂ ≫ incl U j = q)
    (g₁ : Z' ⟶ (U i : Scheme.{u})) (g₂ : Z' ⟶ (U j : Scheme.{u})) (hg₁ : φ ≫ f₁ = g₁) (hg₂ : φ ≫ f₂ = g₂)
    (hg₁' : g₁ ≫ incl U i = q') (hg₂' : g₂ ≫ incl U j = q') :
    Pseudofunctor.LocallyDiscreteOpToCat.pullHom (D.hom q f₁ f₂ hf₁ hf₂) φ g₁ g₂ hg₁ hg₂ =
      D.hom q' g₁ g₂ hg₁' hg₂' :=
  D.pullHom_hom φ q q' hq f₁ f₂ hf₁ hf₂ g₁ g₂ hg₁ hg₂

theorem ofObj_pullHom (M : Y.Modules) ⦃Z Z' : Scheme.{u}⦄ (φ : Z' ⟶ Z) (q : Z ⟶ Y) (q' : Z' ⟶ Y) (hq : φ ≫ q = q')
    ⦃i j : ι⦄ (f₁ : Z ⟶ (U i : Scheme.{u})) (f₂ : Z ⟶ (U j : Scheme.{u})) (hf₁ : f₁ ≫ incl U i = q)
    (hf₂ : f₂ ≫ incl U j = q) (g₁ : Z' ⟶ (U i : Scheme.{u})) (g₂ : Z' ⟶ (U j : Scheme.{u})) (hg₁ : φ ≫ f₁ = g₁)
    (hg₂ : φ ≫ f₂ = g₂) (hg₁' : g₁ ≫ incl U i = q') (hg₂' : g₂ ≫ incl U j = q') :
    Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := MOD) (((MOD.toDescentData (incl U)).obj M).hom q f₁ f₂ hf₁ hf₂) φ g₁ g₂
        hg₁ hg₂ = ((MOD.toDescentData (incl U)).obj M).hom q' g₁ g₂ hg₁' hg₂' :=
  D_pullHom U ((MOD.toDescentData (incl U)).obj M) φ q q' hq f₁ f₂ hf₁ hf₂ g₁ g₂ hg₁ hg₂ hg₁' hg₂'

theorem ofObj_hom_eq (M : Y.Modules) ⦃Z : Scheme.{u}⦄ (q : Z ⟶ Y) ⦃i j : ι⦄ (f₁ : Z ⟶ (U i : Scheme.{u}))
    (f₂ : Z ⟶ (U j : Scheme.{u})) (hf₁ : f₁ ≫ incl U i = q) (hf₂ : f₂ ≫ incl U j = q) :
    ((MOD.toDescentData (incl U)).obj M).hom q f₁ f₂ hf₁ hf₂ =
      ((Scheme.Modules.pullbackComp f₁ (incl U i)).hom.app M ≫ (Scheme.Modules.pullbackCongr hf₁).hom.app M) ≫
        (Scheme.Modules.pullbackCongr hf₂.symm).hom.app M ≫ (Scheme.Modules.pullbackComp f₂ (incl U j)).inv.app M := by
  rw [← HomZar.Mdl_mapComp'_inv_app f₁ (incl U i) M q hf₁, ← HomZar.Mdl_mapComp'_hom_app f₂ (incl U j) M q hf₂]
  rfl

noncomputable abbrev incO (i : ι) (O : Y.Opens) (h : O ≤ U i) : (O : Scheme.{u}) ⟶ (U i : Scheme.{u}) := Y.homOfLE h

theorem incO_comp (i : ι) {O O' : Y.Opens} (hO' : O' ≤ O) (hi : O ≤ U i) :
    Y.homOfLE hO' ≫ incO U i O hi = incO U i O' (hO'.trans hi) :=
  Scheme.homOfLE_homOfLE Y hO' hi

noncomputable def τ (i j : ι) (O : Y.Opens) (hi : O ≤ U i) (hj : O ≤ U j) :
    (Dobj U D i).restrict (incO U i O hi) ≅ (Dobj U D j).restrict (incO U j O hj) :=
  (restrictFunctorIsoPullback (incO U i O hi)).app (Dobj U D i) ≪≫
    D.iso O.ι (incO U i O hi) (incO U j O hj) (Y.homOfLE_ι hi) (Y.homOfLE_ι hj) ≪≫
    ((restrictFunctorIsoPullback (incO U j O hj)).app (Dobj U D j)).symm

noncomputable abbrev ρ (i j : ι) : (Dobj U D i).restrict (p₁ U i j) ≅ (Dobj U D j).restrict (p₂ U i j) :=
  τ U D i j (U i ⊓ U j) inf_le_left inf_le_right

theorem isoConjugate_id {A : Type*} [Category A] {X Y : A} (e : X ≅ Y) :
    e.hom ≫ 𝟙 Y ≫ e.inv = 𝟙 X := by simp

theorem isoConjugate_comp {A : Type*} [Category A] {X₁ X₂ X₃ Y₁ Y₂ Y₃ : A}
    (e₁ : X₁ ≅ Y₁) (e₂ : X₂ ≅ Y₂) (e₃ : X₃ ≅ Y₃)
    (f : Y₁ ⟶ Y₂) (g : Y₂ ⟶ Y₃) :
    (e₁.hom ≫ f ≫ e₂.inv) ≫ (e₂.hom ≫ g ≫ e₃.inv) =
      e₁.hom ≫ (f ≫ g) ≫ e₃.inv := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

theorem τ_self (i : ι) (O : Y.Opens) (hi : O ≤ U i) :
    (τ U D i i O hi hi).hom = 𝟙 ((Dobj U D i).restrict (incO U i O hi)) := by
  let e := (restrictFunctorIsoPullback (incO U i O hi)).app (Dobj U D i)
  have h := D.hom_self O.ι (incO U i O hi) (Y.homOfLE_ι hi)
  exact (congrArg (fun f : (pullback (incO U i O hi)).obj (Dobj U D i) ⟶
      (pullback (incO U i O hi)).obj (Dobj U D i) => e.hom ≫ f ≫ e.inv) h).trans
    (isoConjugate_id e)

theorem ρ_self (i : ι) : (ρ U D i i).hom = 𝟙 ((Dobj U D i).restrict (p₁ U i i)) := τ_self U D i _ _

theorem τ_comp (i j k : ι) (O : Y.Opens) (hi : O ≤ U i) (hj : O ≤ U j) (hk : O ≤ U k) :
    (τ U D i j O hi hj).hom ≫ (τ U D j k O hj hk).hom = (τ U D i k O hi hk).hom := by
  let e₁ := (restrictFunctorIsoPullback (incO U i O hi)).app (Dobj U D i)
  let e₂ := (restrictFunctorIsoPullback (incO U j O hj)).app (Dobj U D j)
  let e₃ := (restrictFunctorIsoPullback (incO U k O hk)).app (Dobj U D k)
  have h := D.hom_comp O.ι (incO U i O hi) (incO U j O hj) (incO U k O hk)
    (Y.homOfLE_ι hi) (Y.homOfLE_ι hj) (Y.homOfLE_ι hk)
  exact (isoConjugate_comp e₁ e₂ e₃
    (D.hom O.ι (incO U i O hi) (incO U j O hj) (Y.homOfLE_ι hi) (Y.homOfLE_ι hj))
    (D.hom O.ι (incO U j O hj) (incO U k O hk) (Y.homOfLE_ι hj) (Y.homOfLE_ι hk))).trans
      (congrArg (fun f : (pullback (incO U i O hi)).obj (Dobj U D i) ⟶
        (pullback (incO U k O hk)).obj (Dobj U D k) => e₁.hom ≫ f ≫ e₃.inv) h)

noncomputable abbrev P (i : ι) : Y.Modules := (pushforward (incl U i)).obj (Dobj U D i)
noncomputable abbrev Q (i j : ι) : Y.Modules := (pushforward (U i ⊓ U j).ι).obj ((Dobj U D j).restrict (p₂ U i j))

noncomputable def β (i j : ι) : P U D j ⟶ Q U D i j :=
  (pushforward (incl U j)).map ((restrictAdjunction (p₂ U i j)).unit.app (Dobj U D j)) ≫
    (pushforwardComp (p₂ U i j) (incl U j)).hom.app _ ≫
    (pushforwardCongr (Y.homOfLE_ι inf_le_right)).hom.app _

noncomputable def α (i j : ι) : P U D i ⟶ Q U D i j :=
  ((pushforward (incl U i)).map ((restrictAdjunction (p₁ U i j)).unit.app (Dobj U D i)) ≫
    (pushforwardComp (p₁ U i j) (incl U i)).hom.app _ ≫
    (pushforwardCongr (Y.homOfLE_ι inf_le_left)).hom.app _) ≫
    (pushforward (U i ⊓ U j).ι).map (ρ U D i j).hom

noncomputable def compatible (W : Y.Opens) : Submodule Γ(Y, W) (∀ i, Γ(P U D i, W)) where
  carrier := {s | ∀ i j, (α U D i j).app W (s i) = (β U D i j).app W (s j)}
  add_mem' := by
    intro s t hs ht i j
    simp only [Pi.add_apply, map_add, hs i j, ht i j]
  zero_mem' := by intro i j; simp only [Pi.zero_apply, map_zero]
  smul_mem' := by
    intro r s hs i j
    simp only [Pi.smul_apply, Hom.app_smul, hs i j]

theorem app_presheaf_map {X : Scheme.{u}} {M N : X.Modules} (φ : M ⟶ N) {W W' : X.Opens} (h : W' ⟶ W) (x : Γ(M, W)) :
    φ.app W' (M.presheaf.map h.op x) = N.presheaf.map h.op (φ.app W x) :=
  ConcreteCategory.congr_hom (φ.mapPresheaf.naturality h.op) x

theorem compatible_map {W W' : Y.Opens} (h : W' ⟶ W) (s : ∀ i, Γ(P U D i, W)) (hs : s ∈ compatible U D W) :
    (fun i => (P U D i).presheaf.map h.op (s i)) ∈ compatible U D W' := by
  intro i j
  show (α U D i j).app W' ((P U D i).presheaf.map h.op (s i)) = (β U D i j).app W' ((P U D j).presheaf.map h.op (s j))
  rw [app_presheaf_map, app_presheaf_map, hs i j]

noncomputable def gluedAb : (Opens Y)ᵒᵖ ⥤ Ab where
  obj W := AddCommGrpCat.of (compatible U D W.unop)
  map {W W'} h := AddCommGrpCat.ofHom
    { toFun := fun s => ⟨fun i => (P U D i).presheaf.map h (s.1 i), compatible_map U D h.unop s.1 s.2⟩
      map_zero' := by apply Subtype.ext; funext i; simp
      map_add' := by intro s t; apply Subtype.ext; funext i; simp }
  map_id W := by
    apply AddCommGrpCat.ext; intro s; apply Subtype.ext; funext i
    simp
  map_comp {W W' W''} h h' := by
    apply AddCommGrpCat.ext; intro s; apply Subtype.ext; funext i
    simp

theorem gluedAb_map_apply_coe {W W' : (Opens Y)ᵒᵖ} (h : W ⟶ W') (s : compatible U D W.unop) (i : ι) :
    ((gluedAb U D).map h s).1 i = (P U D i).presheaf.map h (s.1 i) := rfl

noncomputable def gluedPresheaf : Y.PresheafOfModules :=
  @PresheafOfModules.ofPresheaf _ _ _ (gluedAb U D)
    (fun W => show Module Γ(Y, W.unop) (compatible U D W.unop) from inferInstance)
    (by
      intro W W' h r s
      apply Subtype.ext; funext i
      exact (P U D i).map_smul h.unop r (s.1 i))

noncomputable abbrev abSheaf (M : Y.Modules) : TopCat.Sheaf Ab Y.toTopCat := ⟨M.presheaf, M.isSheaf⟩

theorem isSheaf_gluedPresheaf :
    Presheaf.IsSheaf (Opens.grothendieckTopology Y) (gluedPresheaf U D).presheaf := by
  change TopCat.Presheaf.IsSheaf (gluedAb U D)
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro κ W sf hsf

  have hc : ∀ i, TopCat.Presheaf.IsCompatible (P U D i).presheaf W (fun a => (sf a).1 i) :=
    fun i a b => congrArg (fun s : compatible U D _ => s.1 i) (hsf a b)
  choose t ht huniq using fun i => (abSheaf (P U D i)).existsUnique_gluing W (fun a => (sf a).1 i) (hc i)

  have hmem : t ∈ compatible U D (iSup W) := by
    intro i j
    apply (abSheaf (Q U D i j)).eq_of_locally_eq W
    intro a
    show (Q U D i j).presheaf.map (Opens.leSupr W a).op ((α U D i j).app (iSup W) (t i)) =
      (Q U D i j).presheaf.map (Opens.leSupr W a).op ((β U D i j).app (iSup W) (t j))
    rw [← app_presheaf_map, ← app_presheaf_map]
    erw [ht i a, ht j a]
    exact (sf a).2 i j
  refine ⟨⟨t, hmem⟩, fun a => ?_, fun y hy => ?_⟩
  · apply Subtype.ext; funext i; exact ht i a
  · apply Subtype.ext; funext i
    exact huniq i _ (fun a => congrArg (fun s : compatible U D _ => s.1 i) (hy a))

noncomputable def glued : Y.Modules := ⟨gluedPresheaf U D, isSheaf_gluedPresheaf U D⟩

theorem glued_presheaf_obj (W : Y.Opens) : ((glued U D).presheaf.obj (op W) : Type u) = compatible U D W := rfl

end Opens
end AlgebraicGeometry.Scheme.Modules.ObjGlue
end P2MW.S_AlgebraicGeometry_Scheme_Modules_toDescentData_essSurj_of_openCover

#print axioms P2MW.S_AlgebraicGeometry_Scheme_Modules_toDescentData_essSurj_of_openCover.AlgebraicGeometry.Scheme.Modules.ObjGlue.glued_presheaf_obj
