/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
Pinned source: P2M/Sol/S_AlgebraicGeometry_RelEffCartierDiv_exists_I_eq_prodKerGraph_of_isAlgClosed.lean
TianyiPeng/fermats-last-theorem@9e5f05a13048588eeef806e16f4cb2161801bc8a.
-/
module
public import Mathlib.Tactic
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_RelEffCartierDivOfPoint
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_RelEffCartierDivSum
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicGeometry_RelEffCartierDiv_exists_split
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicGeometry_prodKerGraph_comap_mapOnProdOver
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.P2M.Util

@[expose] public section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
p2m_native_aliases

namespace P2MW.S_AlgebraicGeometry_RelEffCartierDiv_exists_I_eq_prodKerGraph_of_isAlgClosed

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry P2MW.S_AlgebraicGeometry_RelEffCartierDiv_exists_I_eq_prodKerGraph_of_isAlgClosed.AlgebraicGeometry"

namespace AlgebraicGeometry p2m_export "AlgebraicGeometry" "SmoothOfRelativeDimension pointOfClosedPoint LocallyOfFiniteType Spec Scheme LocallyOfFiniteType.jacobsonSpace pointOfClosedPoint_comp IsSeparated RelEffCartierDiv mapOnProdOver RelEffCartierDiv.pullbackAlong_comp prodKerGraph RelEffCartierDiv.exists_split prodKerGraph_comap_mapOnProdOver" namespace SumPtsAux end AlgebraicGeometry.SumPtsAux
p2m_open_scoped "AlgebraicGeometry" in

theorem AlgebraicGeometry.SumPtsAux.exists_comp_eq_id_of_isAlgClosed
    {K : Type u} [Field K] [IsAlgClosed K] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K))
    [LocallyOfFiniteType f] [Nonempty X] :
    ∃ p : Spec (CommRingCat.of K) ⟶ X, p ≫ f = 𝟙 _ := by
  haveI : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  obtain ⟨x, -, hx⟩ :=
    nonempty_inter_closedPoints (X := X) Set.univ_nonempty isClosed_univ.isLocallyClosed
  exact ⟨pointOfClosedPoint f x hx, pointOfClosedPoint_comp f x hx⟩

theorem solution
    {𝒞 S : Scheme.{u}} {f : 𝒞 ⟶ S} [IsSeparated f] [SmoothOfRelativeDimension 1 f]
    {k : Type u} [Field k] [IsAlgClosed k] {x : Spec (CommRingCat.of k) ⟶ S}
    {r : ℕ} (D : RelEffCartierDiv f r x) :
    ∃ (a : Fin r → (Spec (CommRingCat.of k) ⟶ 𝒞)) (ha : ∀ i, a i ≫ f = x),
      D.I = prodKerGraph f a ha := by
  obtain ⟨P, gP, p, hp, b, hb, hfin, -, -, hsurj, -, hsplit, -⟩ := D.exists_split
  haveI : Nonempty P := by
    obtain ⟨y, -⟩ := p.surjective (Classical.arbitrary _)
    exact ⟨y⟩
  obtain ⟨u, hu⟩ := AlgebraicGeometry.SumPtsAux.exists_comp_eq_id_of_isAlgClosed p
  have hu' : u ≫ gP = x := by rw [← hp, ← Category.assoc, hu, Category.id_comp]
  have key : D = (D.pullbackAlong p hp).pullbackAlong u hu' := by
    rw [RelEffCartierDiv.pullbackAlong_comp]
    have aux : ∀ (φ : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of k)) (hφ : φ ≫ x = x),
        φ = 𝟙 _ → D.pullbackAlong φ hφ = D := by
      rintro φ hφ rfl
      exact D.pullbackAlong_id
    exact (aux _ _ hu).symm
  refine ⟨fun i => u ≫ b i, fun i => by rw [Category.assoc, hb, hu'], ?_⟩
  calc D.I = ((D.pullbackAlong p hp).pullbackAlong u hu').I := by rw [← key]
    _ = (D.pullbackAlong p hp).I.comap (mapOnProdOver f u hu') := rfl
    _ = (prodKerGraph f b hb).comap (mapOnProdOver f u hu') := by rw [hsplit]
    _ = prodKerGraph f (fun i => u ≫ b i) _ := prodKerGraph_comap_mapOnProdOver b hb u hu'
