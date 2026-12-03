/-
Copyright 2026 Anthropic, PBC. See the retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in the file LICENSE.

Extracted from TianyiPeng/fermats-last-theorem, commit
9e5f05a13048588eeef806e16f4cb2161801bc8a, selected graph-generation proofs in
S_Monoid_CoprodI_nonempty_freeGroupBasis_fin_kuroshRank.
See external-audit/adapter-v0.12/coprod-coset-generators/ for full source and patch.
-/
module

public import IntervalsTuran.OriginalProof.Section2.CoprodCosetGraph
public import IntervalsTuran.OriginalProof.Section2.ConnectedTransversal

/-!
# Generators from a connected orbit transversal

For two arbitrary groups and any subgroup of their actual free product, a
connected orbit transversal supplies edge generators. A free vertex action
ensures that the generators indexed by `nonTreeRep` generate the subgroup.
The retained historical name does not assert a tree or a free basis; neither
acyclicity nor finite index is assumed anywhere in this module.
-/

@[expose] public section

set_option autoImplicit false

open Subgroup SimpleGraph Monoid Monoid.CoprodI MulAction

namespace IntervalsTuran.OriginalProof.Section2.GroupTheory.BassSerre

open GraphTransversal
open scoped IntervalsTuran.OriginalProof.Section2.GroupTheory.BassSerre

variable {G : Fin 2 → Type*} [∀ i, Group (G i)] {H : Subgroup (CoprodI G)}
  {D : Set (Vertex G)}

theorem smul_adj_subgroup (η : H) {v w : Vertex G} (h : (graph G).Adj v w) :
    (graph G).Adj (η • v) (η • w) :=
  smul_adj (η : CoprodI G) h

theorem exists_transversal (H : Subgroup (CoprodI G)) (v₀ : Vertex G) :
    ∃ D : Set (Vertex G), v₀ ∈ D ∧ IsConnectedTransversal (graph G) H D :=
  GraphTransversal.exists_isConnectedTransversal
    (fun η {_ _} h => smul_adj_subgroup η h) connected.preconnected v₀

theorem forall_smul_eq_of_forall_mem
    (hfree : ∀ h ∈ H, ∀ v : Vertex G, h • v = v → h = 1) :
    ∀ (η : H) (v : Vertex G), η • v = v → η = 1 := fun η v hv =>
  Subtype.ext (hfree (η : CoprodI G) η.2 v hv)

noncomputable def edgeGen (hD : IsConnectedTransversal (graph G) H D) (g : CoprodI G) : H :=
  (transl hD (Vertex.mk 0 g))⁻¹ * transl hD (Vertex.mk 1 g)

theorem transl_mk_one_eq (hD : IsConnectedTransversal (graph G) H D) (g : CoprodI G) :
    transl hD (Vertex.mk 1 g) = transl hD (Vertex.mk 0 g) * edgeGen hD g :=
  (mul_inv_cancel_left _ _).symm

theorem transl_mk_mul (hD : IsConnectedTransversal (graph G) H D)
    (hfree : ∀ (η : H) (v : Vertex G), η • v = v → η = 1) (η : H) (i : Fin 2)
    (g : CoprodI G) :
    transl hD (Vertex.mk i ((η : CoprodI G) * g)) = η * transl hD (Vertex.mk i g) :=
  transl_smul hD hfree η (Vertex.mk i g)

theorem edgeGen_smul (hD : IsConnectedTransversal (graph G) H D)
    (hfree : ∀ (η : H) (v : Vertex G), η • v = v → η = 1) (η : H) (g : CoprodI G) :
    edgeGen hD ((η : CoprodI G) * g) = edgeGen hD g := by
  show (transl hD (Vertex.mk 0 ((η : CoprodI G) * g)))⁻¹ *
      transl hD (Vertex.mk 1 ((η : CoprodI G) * g)) =
    (transl hD (Vertex.mk 0 g))⁻¹ * transl hD (Vertex.mk 1 g)
  rw [transl_mk_mul hD hfree, transl_mk_mul hD hfree]
  group

theorem edgeGen_eq_one_iff (hD : IsConnectedTransversal (graph G) H D)
    (hfree : ∀ (η : H) (v : Vertex G), η • v = v → η = 1) (g : CoprodI G) :
    edgeGen hD g = 1 ↔ ∃ η : H, Vertex.mk 0 ((η : CoprodI G) * g) ∈ D ∧
      Vertex.mk 1 ((η : CoprodI G) * g) ∈ D := by
  constructor
  · intro h
    have hτ : transl hD (Vertex.mk 1 g) = transl hD (Vertex.mk 0 g) := by
      rw [transl_mk_one_eq hD g, h, mul_one]
    refine ⟨(transl hD (Vertex.mk 0 g))⁻¹, ?_, ?_⟩
    · exact mem_of_transl_eq_one hD
        (by rw [transl_mk_mul hD hfree]; exact inv_mul_cancel _)
    · exact mem_of_transl_eq_one hD
        (by rw [transl_mk_mul hD hfree, hτ]; exact inv_mul_cancel _)
  · rintro ⟨η, h0, h1⟩
    have e0 := transl_eq_one hD hfree h0
    have e1 := transl_eq_one hD hfree h1
    rw [transl_mk_mul hD hfree] at e0 e1
    show (transl hD (Vertex.mk 0 g))⁻¹ * transl hD (Vertex.mk 1 g) = 1
    rw [(inv_eq_of_mul_eq_one_right e0).symm, (inv_eq_of_mul_eq_one_right e1).symm]
    group

theorem inv_mul_transl_mem_closure (hD : IsConnectedTransversal (graph G) H D)
    {v w : Vertex G} (hadj : (graph G).Adj v w) :
    (transl hD v)⁻¹ * transl hD w ∈ Subgroup.closure (Set.range (edgeGen hD)) := by
  obtain ⟨hne, g, hgv, hgw⟩ := hadj
  rw [← hgv, ← hgw]
  rcases (by decide : ∀ a b : Fin 2, a ≠ b → a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0) v.1 w.1 hne with
    ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
    exact Subgroup.subset_closure (Set.mem_range_self g)
  · rw [h1, h2]
    have hkey : (transl hD (Vertex.mk 1 g))⁻¹ * transl hD (Vertex.mk 0 g) =
        (edgeGen hD g)⁻¹ := by
      show _ = ((transl hD (Vertex.mk 0 g))⁻¹ * transl hD (Vertex.mk 1 g))⁻¹
      group
    rw [hkey]
    exact (Subgroup.closure _).inv_mem (Subgroup.subset_closure (Set.mem_range_self g))

theorem inv_mul_transl_mem_closure_of_walk (hD : IsConnectedTransversal (graph G) H D)
    {a b : Vertex G} (p : (graph G).Walk a b) :
    (transl hD a)⁻¹ * transl hD b ∈ Subgroup.closure (Set.range (edgeGen hD)) := by
  induction p with
  | nil =>
    rw [inv_mul_cancel]
    exact (Subgroup.closure _).one_mem
  | @cons a c b hac p ih =>
    have key : (transl hD a)⁻¹ * transl hD b =
        ((transl hD a)⁻¹ * transl hD c) * ((transl hD c)⁻¹ * transl hD b) := by group
    rw [key]
    exact (Subgroup.closure _).mul_mem (inv_mul_transl_mem_closure hD hac) ih

theorem transl_mem_closure (hD : IsConnectedTransversal (graph G) H D)
    (hfree : ∀ (η : H) (v : Vertex G), η • v = v → η = 1) (v : Vertex G) :
    transl hD v ∈ Subgroup.closure (Set.range (edgeGen hD)) := by
  obtain ⟨d, hd, -⟩ := hD.exists_mem_orbit v
  obtain ⟨p⟩ := connected.preconnected d v
  have h := inv_mul_transl_mem_closure_of_walk hD p
  rwa [transl_eq_one hD hfree hd, inv_one, one_mul] at h

theorem closure_range_edgeGen (hD : IsConnectedTransversal (graph G) H D)
    (hfree : ∀ (η : H) (v : Vertex G), η • v = v → η = 1) :
    Subgroup.closure (Set.range (edgeGen hD)) = ⊤ := by
  rw [eq_top_iff]
  intro η _
  obtain ⟨d, hd, -⟩ := hD.exists_mem_orbit (Vertex.mk 0 1)
  have h1 : transl hD (η • d) = η := by
    have h1' := transl_smul hD hfree η d
    rw [transl_eq_one hD hfree hd, mul_one] at h1'
    exact h1'
  rw [← h1]
  exact transl_mem_closure hD hfree _

theorem closure_range_edgeGen_of_forall_mem (hD : IsConnectedTransversal (graph G) H D)
    (hfree : ∀ h ∈ H, ∀ v : Vertex G, h • v = v → h = 1) :
    Subgroup.closure (Set.range (edgeGen hD)) = ⊤ :=
  closure_range_edgeGen hD (forall_smul_eq_of_forall_mem hfree)


variable (hD : IsConnectedTransversal (graph G) H D)

variable (H) in

def nonTreeRep (hD : IsConnectedTransversal (graph G) H D) : Set (CoprodI G) :=
  {g | Vertex.mk 0 g ∈ D ∧ edgeGen hD g ≠ 1}

theorem mk_zero_mem_of_mem_nonTreeRep {g : CoprodI G} (hg : g ∈ nonTreeRep H hD) :
    Vertex.mk 0 g ∈ D :=
  hg.1

theorem edgeGen_ne_one_of_mem_nonTreeRep {g : CoprodI G} (hg : g ∈ nonTreeRep H hD) :
    edgeGen hD g ≠ 1 :=
  hg.2

include hD in

theorem eq_of_mk_zero_mem (hfree : ∀ (η : H) (v : Vertex G), η • v = v → η = 1)
    {g g' : CoprodI G} (hg : Vertex.mk 0 g ∈ D) (hg' : Vertex.mk 0 g' ∈ D) (η : H)
    (hη : (η : CoprodI G) * g = g') : g = g' := by
  have horb : Vertex.mk 0 g' ∈ orbit H (Vertex.mk (G := G) 0 g) := by
    refine mem_orbit_iff.mpr ⟨η, ?_⟩
    show (η : CoprodI G) • Vertex.mk 0 g = Vertex.mk 0 g'
    rw [smul_mk, hη]
  have heq : Vertex.mk (G := G) 0 g' = Vertex.mk 0 g := hD.eq_of_mem_orbit _ hg' _ hg horb
  have hfix : η • Vertex.mk (G := G) 0 g = Vertex.mk 0 g := by
    show (η : CoprodI G) • Vertex.mk 0 g = Vertex.mk 0 g
    rw [smul_mk, hη]
    exact heq
  have hone := hfree η _ hfix
  rw [← hη, hone, OneMemClass.coe_one, one_mul]


variable (H) in

noncomputable def basisFun (hD : IsConnectedTransversal (graph G) H D) (g : nonTreeRep H hD) :
    H :=
  edgeGen hD (g : CoprodI G)


theorem closure_range_basisFun (hfree : ∀ (η : H) (v : Vertex G), η • v = v → η = 1) :
    Subgroup.closure (Set.range (basisFun H hD)) = ⊤ := by
  rw [eq_top_iff, ← closure_range_edgeGen hD hfree]
  refine Subgroup.closure_le _ |>.mpr ?_
  rintro _ ⟨g, rfl⟩
  by_cases hg : edgeGen hD g = 1
  · rw [hg]
    exact Subgroup.one_mem _
  ·
    set η : H := (transl hD (Vertex.mk 0 g))⁻¹ with hη
    have hbased : Vertex.mk (G := G) 0 ((η : CoprodI G) * g) ∈ D := by
      refine mem_of_transl_eq_one hD ?_
      rw [transl_mk_mul hD hfree, hη, inv_mul_cancel]
    have hgen : edgeGen hD ((η : CoprodI G) * g) = edgeGen hD g := edgeGen_smul hD hfree η g
    refine Subgroup.subset_closure ⟨⟨(η : CoprodI G) * g, hbased, ?_⟩, hgen⟩
    rw [hgen]
    exact hg


end IntervalsTuran.OriginalProof.Section2.GroupTheory.BassSerre
