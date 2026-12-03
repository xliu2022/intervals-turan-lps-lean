/-
Copyright 2026 Anthropic, PBC. See the retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in the file LICENSE.

Selected orbit, edge-representative and partition proofs from the Kurosh source
at TianyiPeng/fermats-last-theorem 9e5f05a13048588eeef806e16f4cb2161801bc8a.
The two final cardinal inequalities are newly assembled using connectedness.
No acyclicity or free-basis theorem is used. Complete source and exact patch are
retained under external-audit/adapter-v0.12/coprod-generator-count/.
-/
module

public import IntervalsTuran.OriginalProof.Section2.CoprodCosetGenerators
public import IntervalsTuran.OriginalProof.Section2.FreeDoubleCosetOrbit
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.BigOperators.Fin

/-!
# A bound on the actual edge generating family

Count true group-labelled edge representatives before separating internal edges
and nontrivial generators. Only the internal edges are identified with the
induced simple graph. Its connectedness supplies the needed edge inequality;
parallel edge orbits in the quotient are never discarded.
-/

@[expose] public section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Subgroup MulAction Monoid SimpleGraph
open scoped IntervalsTuran.OriginalProof.Section2.GroupTheory.BassSerre

noncomputable section
namespace IntervalsTuran.OriginalProof.Section2.GroupTheory

namespace Kurosh
variable {G : Fin 2 → Type*} [∀ i, Group (G i)] [∀ i, Finite (G i)]

scoped instance finite_range_of (i : Fin 2) : Finite ((Monoid.CoprodI.of (i := i)).range :
    Subgroup (Monoid.CoprodI G)) :=
  Finite.of_equiv (G i) (MonoidHom.ofInjective (Monoid.CoprodI.of_injective i)).toEquiv

omit [∀ i, Finite (G i)] in

theorem card_range_of (i : Fin 2) :
    Nat.card ((Monoid.CoprodI.of (i := i)).range : Subgroup (Monoid.CoprodI G))
      = Nat.card (G i) :=
  (Nat.card_congr (MonoidHom.ofInjective (Monoid.CoprodI.of_injective i)).toEquiv).symm


end Kurosh

namespace FreeActionTree
section FreeOrbitCount

variable {M : Type*} [Group M] (H K : Subgroup M)

theorem card_orbitRelQuotient_mul_card' (hKH : Kurosh.ConjTrivial K H) :
    Nat.card (orbitRel.Quotient H (M ⧸ K)) * Nat.card K = H.index :=
  FreeDoubleCoset.card_orbitRelQuotient_mul_card' H K hKH

theorem finite_orbitRelQuotient [H.FiniteIndex] (hKH : Kurosh.ConjTrivial K H) :
    Finite (orbitRel.Quotient H (M ⧸ K)) := by
  refine Nat.finite_of_card_ne_zero fun h0 => ?_
  have := card_orbitRelQuotient_mul_card' H K hKH
  rw [h0, zero_mul] at this
  exact Subgroup.FiniteIndex.index_ne_zero this.symm

theorem card_orbitRelQuotient_eq_index_div (hK : Nat.card K ≠ 0)
    (hKH : Kurosh.ConjTrivial K H) :
    Nat.card (orbitRel.Quotient H (M ⧸ K)) = H.index / Nat.card K := by
  rw [← card_orbitRelQuotient_mul_card' H K hKH,
    Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hK)]

end FreeOrbitCount

section VertexOrbits

variable {G : Fin 2 → Type*} [∀ i, Group (G i)]

abbrev ComponentOrbits (H : Subgroup (CoprodI G)) (i : Fin 2) : Type _ :=
  orbitRel.Quotient H (CoprodI G ⧸ (CoprodI.of (M := G) (i := i)).range)

def vertexToSigma (H : Subgroup (CoprodI G)) (v : BassSerre.Vertex G) :
    Σ i : Fin 2, ComponentOrbits H i :=
  ⟨v.1, Quotient.mk'' v.2⟩

theorem vertexToSigma_smul (H : Subgroup (CoprodI G)) (η : H) (v : BassSerre.Vertex G) :
    vertexToSigma H ((η : CoprodI G) • v) = vertexToSigma H v := by
  obtain ⟨i, x⟩ := v
  show (⟨i, Quotient.mk'' ((η : CoprodI G) • x)⟩ : Σ i, ComponentOrbits H i)
    = ⟨i, Quotient.mk'' x⟩
  refine congrArg (Sigma.mk i) (Quotient.sound' ?_)
  exact mem_orbit_iff.mpr ⟨η, rfl⟩

theorem vertexToSigma_eq_of_mem_orbit (H : Subgroup (CoprodI G)) {v w : BassSerre.Vertex G}
    (hvw : v ∈ orbit H w) : vertexToSigma H v = vertexToSigma H w := by
  obtain ⟨η, hη⟩ := hvw
  rw [← hη]
  exact vertexToSigma_smul H η w

def sigmaToVertexOrbit (H : Subgroup (CoprodI G)) (p : Σ i : Fin 2, ComponentOrbits H i) :
    orbitRel.Quotient H (BassSerre.Vertex G) :=
  Quotient.liftOn' p.2
    (fun x => Quotient.mk'' (⟨p.1, x⟩ : BassSerre.Vertex G)) fun x y hxy => by
      obtain ⟨η, hη⟩ : x ∈ orbit H y := hxy
      refine Quotient.sound' (mem_orbit_iff.mpr ⟨η, ?_⟩)
      show (⟨p.1, (η : CoprodI G) • y⟩ : BassSerre.Vertex G) = ⟨p.1, x⟩
      rw [show (η : CoprodI G) • y = x from hη]

def vertexOrbitEquivSigma (H : Subgroup (CoprodI G)) :
    orbitRel.Quotient H (BassSerre.Vertex G) ≃ Σ i : Fin 2, ComponentOrbits H i where
  toFun q := Quotient.liftOn' q (vertexToSigma H)
    fun _ _ h => vertexToSigma_eq_of_mem_orbit H h
  invFun := sigmaToVertexOrbit H
  left_inv q := by
    induction q using Quotient.inductionOn' with
    | h v =>
      obtain ⟨i, x⟩ := v
      rfl
  right_inv p := by
    obtain ⟨i, ω⟩ := p
    induction ω using Quotient.inductionOn' with
    | h x => rfl

variable [∀ i, Finite (G i)]

theorem card_vertexOrbits (H : Subgroup (CoprodI G)) [H.FiniteIndex]
    (hCT : ∀ i, Kurosh.ConjTrivial (CoprodI.of (M := G) (i := i)).range H) :
    Nat.card (orbitRel.Quotient H (BassSerre.Vertex G)) =
      H.index / Nat.card (G 0) + H.index / Nat.card (G 1) := by
  classical
  haveI hfin : ∀ i : Fin 2, Finite (ComponentOrbits H i) := fun i =>
    finite_orbitRelQuotient H _ (hCT i)
  have hcard : ∀ i : Fin 2, Nat.card (ComponentOrbits H i) = H.index / Nat.card (G i) := by
    intro i
    rw [← Kurosh.card_range_of (G := G) i]
    refine card_orbitRelQuotient_eq_index_div H _ ?_ (hCT i)
    rw [Kurosh.card_range_of (G := G) i]
    exact Nat.card_pos.ne'
  rw [Nat.card_congr (vertexOrbitEquivSigma H), Nat.card_sigma, Fin.sum_univ_two, hcard 0,
    hcard 1]

omit [∀ i, Finite (G i)] in

theorem finite_vertexOrbits (H : Subgroup (CoprodI G)) [H.FiniteIndex]
    (hCT : ∀ i, Kurosh.ConjTrivial (CoprodI.of (M := G) (i := i)).range H) :
    Finite (orbitRel.Quotient H (BassSerre.Vertex G)) := by
  haveI hfin : ∀ i : Fin 2, Finite (ComponentOrbits H i) := fun i =>
    finite_orbitRelQuotient H _ (hCT i)
  exact Finite.of_equiv _ (vertexOrbitEquivSigma H).symm


end VertexOrbits
end FreeActionTree

namespace BassSerre
open GraphTransversal

variable {G : Fin 2 → Type*} [∀ i, Group (G i)] {H : Subgroup (CoprodI G)}
  {D : Set (Vertex G)} (hD : IsConnectedTransversal (graph G) H D)

variable (H) in

def baseRep (_hD : IsConnectedTransversal (graph G) H D) : Set (CoprodI G) :=
  {g | Vertex.mk 0 g ∈ D}

variable (H) in

def treeRep (hD : IsConnectedTransversal (graph G) H D) : Set (CoprodI G) :=
  {g | Vertex.mk 0 g ∈ D ∧ edgeGen hD g = 1}

theorem mk_one_mem_of_mem_treeRep (hfree : ∀ (η : H) (v : Vertex G), η • v = v → η = 1)
    {g : CoprodI G} (hg : g ∈ treeRep H hD) : Vertex.mk 1 g ∈ D := by
  refine mem_of_transl_eq_one hD ?_
  rw [transl_mk_one_eq hD, transl_eq_one hD hfree hg.1, one_mul, hg.2]

theorem mem_treeRep_of_mk_one_mem (hfree : ∀ (η : H) (v : Vertex G), η • v = v → η = 1)
    {g : CoprodI G} (hg : Vertex.mk 0 g ∈ D) (hg' : Vertex.mk 1 g ∈ D) :
    g ∈ treeRep H hD := by
  refine ⟨hg, ?_⟩
  have h1 := transl_eq_one hD hfree hg'
  rw [transl_mk_one_eq hD, transl_eq_one hD hfree hg, one_mul] at h1
  exact h1

noncomputable def baseRepEquivQuotient
    (hfree : ∀ (η : H) (v : Vertex G), η • v = v → η = 1) :
    baseRep H hD ≃ (CoprodI G ⧸ H) := by
  refine Equiv.ofBijective (fun g => QuotientGroup.mk (g : CoprodI G)⁻¹) ⟨?_, ?_⟩
  · intro g g' hgg'
    have hH : ((g : CoprodI G)⁻¹)⁻¹ * ((g' : CoprodI G))⁻¹ ∈ H := QuotientGroup.eq.mp hgg'
    rw [inv_inv] at hH
    refine Subtype.ext (eq_of_mk_zero_mem hD hfree g'.2 g.2 ⟨_, hH⟩ ?_).symm
    show (g : CoprodI G) * (g' : CoprodI G)⁻¹ * (g' : CoprodI G) = (g : CoprodI G)
    group
  · intro x
    induction x using QuotientGroup.induction_on with
    | H y =>
      refine ⟨⟨(((transl hD (Vertex.mk 0 y⁻¹))⁻¹ : H) : CoprodI G) * y⁻¹, ?_⟩, ?_⟩
      · refine mem_of_transl_eq_one hD ?_
        rw [transl_mk_mul hD hfree, inv_mul_cancel]
      · refine (QuotientGroup.eq).mpr ?_
        show (((((transl hD (Vertex.mk 0 y⁻¹))⁻¹ : H) : CoprodI G) * y⁻¹)⁻¹)⁻¹ * y ∈ H
        rw [inv_inv, mul_assoc, inv_mul_cancel, mul_one]
        exact SetLike.coe_mem _

theorem nat_card_baseRep (hfree : ∀ (η : H) (v : Vertex G), η • v = v → η = 1) :
    Nat.card (baseRep H hD) = H.index := by
  rw [Nat.card_congr (baseRepEquivQuotient hD hfree), Subgroup.index_eq_card]

theorem finite_baseRep [H.FiniteIndex]
    (hfree : ∀ (η : H) (v : Vertex G), η • v = v → η = 1) :
    Finite (baseRep H hD) :=
  Finite.of_equiv _ (baseRepEquivQuotient hD hfree).symm

include hD in

noncomputable def transversalEquivOrbits :
    D ≃ MulAction.orbitRel.Quotient H (Vertex G) := by
  refine Equiv.ofBijective (fun d => Quotient.mk'' (d : Vertex G)) ⟨?_, ?_⟩
  · intro d d' hdd'
    exact Subtype.ext (hD.eq_of_mem_orbit _ d.2 _ d'.2 (Quotient.exact' hdd'))
  · intro x
    induction x using Quotient.inductionOn' with
    | h v =>
      obtain ⟨d, hd, hdorb⟩ := hD.exists_mem_orbit v
      exact ⟨⟨d, hd⟩, Quotient.sound' hdorb⟩

include hD in
theorem nat_card_transversal :
    Nat.card D = Nat.card (MulAction.orbitRel.Quotient H (Vertex G)) :=
  Nat.card_congr (transversalEquivOrbits hD)

include hD in

theorem connected_induce_transversal : ((graph G).induce D).Connected := by
  obtain ⟨d₀, hd₀, -⟩ := hD.exists_mem_orbit (Vertex.mk 0 1)
  haveI : Nonempty D := ⟨⟨d₀, hd₀⟩⟩
  refine (connected_iff _).mpr ⟨?_, inferInstance⟩
  rintro ⟨v, hv⟩ ⟨w, hw⟩
  obtain ⟨p, hp⟩ := hD.walkConnected v hv w hw
  exact ⟨p.induce D hp⟩

noncomputable def treeRepEquivEdgeSet
    (hfree : ∀ (η : H) (v : Vertex G), η • v = v → η = 1) :
    treeRep H hD ≃ ((graph G).induce D).edgeSet := by
  refine Equiv.ofBijective (fun g =>
    ⟨s((⟨Vertex.mk 0 (g : CoprodI G), g.2.1⟩ : D),
       (⟨Vertex.mk 1 (g : CoprodI G), mk_one_mem_of_mem_treeRep hD hfree g.2⟩ : D)),
     adj_mk (by decide : (0 : Fin 2) ≠ 1) (g : CoprodI G)⟩) ⟨?_, ?_⟩
  ·
    intro g g' hgg'
    have he := congrArg Subtype.val hgg'
    rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Subtype.ext (eq_of_mk_eq_mk (by decide : (0 : Fin 2) ≠ 1)
        (congrArg Subtype.val h1) (congrArg Subtype.val h2))
    · have hcon : (0 : Fin 2) = 1 := congrArg (fun v => (Subtype.val v).1) h1
      exact absurd hcon (by decide)
  ·
    rintro ⟨e, he⟩
    revert he
    induction e using Sym2.ind with
    | _ u w =>
      intro he
      obtain ⟨hne, g, hgu, hgw⟩ := (he : ((graph G).induce D).Adj u w)
      rcases (by decide : ∀ a b : Fin 2, a ≠ b → a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0)
        _ _ hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1] at hgu
        rw [h2] at hgw
        refine ⟨⟨g, mem_treeRep_of_mk_one_mem hD hfree (by rw [hgu]; exact u.2)
          (by rw [hgw]; exact w.2)⟩, ?_⟩
        refine Subtype.ext (Sym2.eq_iff.mpr (Or.inl ⟨?_, ?_⟩))
        · exact Subtype.ext hgu
        · exact Subtype.ext hgw
      · rw [h1] at hgu
        rw [h2] at hgw
        refine ⟨⟨g, mem_treeRep_of_mk_one_mem hD hfree (by rw [hgw]; exact w.2)
          (by rw [hgu]; exact u.2)⟩, ?_⟩
        refine Subtype.ext (Sym2.eq_iff.mpr (Or.inr ⟨?_, ?_⟩))
        · exact Subtype.ext hgw
        · exact Subtype.ext hgu


/-- Connectedness is enough for the inequality required by the character bound. -/
theorem nat_card_transversal_le_treeRep_add_one
    (hfree : ∀ (η : H) (v : Vertex G), η • v = v → η = 1) :
    Nat.card D ≤ Nat.card (treeRep H hD) + 1 := by
  have h := (connected_induce_transversal hD).card_vert_le_card_edgeSet_add_one
  rw [← Nat.card_congr (treeRepEquivEdgeSet hD hfree)] at h
  exact h

/-- A bound on the genuine nontrivial edge generators, retaining all edge orbits. -/
theorem nat_card_nonTreeRep_add_card_vertexOrbits_le [H.FiniteIndex]
    (hfree : ∀ h ∈ H, ∀ v : Vertex G, h • v = v → h = 1) :
    Nat.card (nonTreeRep H hD) + Nat.card (MulAction.orbitRel.Quotient H (Vertex G))
      ≤ H.index + 1 := by
  have hfree' := forall_smul_eq_of_forall_mem hfree
  haveI := finite_baseRep hD hfree'
  have hsub : nonTreeRep H hD ⊆ baseRep H hD := fun g hg => hg.1
  have hdiff : baseRep H hD \ nonTreeRep H hD = treeRep H hD := by
    ext g
    simp only [Set.mem_diff, baseRep, nonTreeRep, treeRep, Set.mem_setOf_eq, not_and, not_not]
    exact ⟨fun ⟨hg, hg'⟩ => ⟨hg, hg' hg⟩, fun ⟨hg, hg'⟩ => ⟨hg, fun _ => hg'⟩⟩
  have hpart := Set.ncard_diff_add_ncard_of_subset hsub (Set.toFinite _)
  rw [hdiff] at hpart
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq] at hpart
  have htree := nat_card_transversal_le_treeRep_add_one hD hfree'
  have hbase := nat_card_baseRep hD hfree'
  have hvert := nat_card_transversal hD
  omega

theorem finite_nonTreeRep [H.FiniteIndex]
    (hfree : ∀ (η : H) (v : Vertex G), η • v = v → η = 1) :
    Finite (nonTreeRep H hD) :=
  haveI := finite_baseRep hD hfree
  Finite.Set.subset (baseRep H hD) (fun _ hg => hg.1)

end BassSerre
end IntervalsTuran.OriginalProof.Section2.GroupTheory
end
