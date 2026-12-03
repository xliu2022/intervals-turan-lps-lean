/-
Copyright 2026 Anthropic, PBC. See the retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in the file LICENSE.

Extracted from TianyiPeng/fermats-last-theorem, commit
9e5f05a13048588eeef806e16f4cb2161801bc8a, proof lines 18–21 and 167–333 of
S_Monoid_CoprodI_nonempty_freeGroupBasis_fin_kuroshRank.
See external-audit/adapter-v0.12/coprod-coset-graph/ for the complete source and patch.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.GroupTheory.CoprodI
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Tactic.Group

/-!
# The actual coset graph of a free product

The graph, its action and connectedness are constructed for an arbitrary family
of groups. Trivial intersection with every conjugate of a factor is equivalent
to a free vertex action. No tree, acyclicity or finite-index premise is used.
-/

@[expose] public section

set_option autoImplicit false

open Subgroup SimpleGraph Monoid Monoid.CoprodI

namespace IntervalsTuran.OriginalProof.Section2.GroupTheory

namespace Kurosh

variable {G : Type*} [Group G]

def ConjTrivial (A H : Subgroup G) : Prop :=
  ∀ g x : G, x ∈ A → g⁻¹ * x * g ∈ H → x = 1

end Kurosh

namespace BassSerre

variable {ι : Type*} (G : ι → Type*) [∀ i, Group (G i)]

abbrev Vertex : Type _ :=
  (i : ι) × (CoprodI G ⧸ (Monoid.CoprodI.of (M := G) (i := i)).range)

variable {G} in

abbrev Vertex.mk (i : ι) (g : CoprodI G) : Vertex G :=
  ⟨i, QuotientGroup.mk g⟩

def graph : SimpleGraph (Vertex G) where
  Adj v w := v.1 ≠ w.1 ∧ ∃ g : CoprodI G, Vertex.mk v.1 g = v ∧ Vertex.mk w.1 g = w
  symm := ⟨by
    rintro ⟨i, x⟩ ⟨j, y⟩ ⟨hij, g, hgv, hgw⟩
    exact ⟨hij.symm, g, hgw, hgv⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable {G}

theorem mk_eq_mk_iff {i : ι} {g h : CoprodI G} :
    Vertex.mk (G := G) i g = Vertex.mk i h ↔ g⁻¹ * h ∈ (of (M := G) (i := i)).range := by
  constructor
  · intro H
    exact QuotientGroup.eq.mp
      (sigma_mk_injective (β := fun j => CoprodI G ⧸ (of (M := G) (i := j)).range) H)
  · intro H
    exact congrArg (Sigma.mk i) (QuotientGroup.eq.mpr H)

theorem adj_mk {i j : ι} (hij : i ≠ j) (g : CoprodI G) :
    (graph G).Adj (Vertex.mk i g) (Vertex.mk j g) :=
  ⟨hij, g, rfl, rfl⟩

theorem adj_iff_exists {v w : Vertex G} :
    (graph G).Adj v w ↔ v.1 ≠ w.1 ∧ ∃ g, Vertex.mk v.1 g = v ∧ Vertex.mk w.1 g = w :=
  Iff.rfl

theorem adj_one {i j : ι} (hij : i ≠ j) :
    (graph G).Adj (Vertex.mk i (1 : CoprodI G)) (Vertex.mk j 1) :=
  adj_mk hij 1

scoped instance : SMul (CoprodI G) (Vertex G) where
  smul g v := ⟨v.1, g • v.2⟩

theorem smul_def (g : CoprodI G) (v : Vertex G) : g • v = ⟨v.1, g • v.2⟩ :=
  rfl

@[scoped simp]
theorem smul_mk (g : CoprodI G) (i : ι) (h : CoprodI G) :
    g • Vertex.mk i h = Vertex.mk i (g * h) :=
  rfl

scoped instance : MulAction (CoprodI G) (Vertex G) where
  one_smul := by
    rintro ⟨i, x⟩
    show (⟨i, (1 : CoprodI G) • x⟩ : Vertex G) = ⟨i, x⟩
    rw [one_smul]
  mul_smul g h := by
    rintro ⟨i, x⟩
    show (⟨i, (g * h) • x⟩ : Vertex G) = ⟨i, g • h • x⟩
    rw [mul_smul]

theorem smul_adj {v w : Vertex G} (g : CoprodI G) (h : (graph G).Adj v w) :
    (graph G).Adj (g • v) (g • w) := by
  obtain ⟨hvw, e, hev, hew⟩ := h
  exact ⟨hvw, g * e, by rw [← hev]; rfl, by rw [← hew]; rfl⟩

def smulHom (g : CoprodI G) : graph G →g graph G where
  toFun v := g • v
  map_rel' := smul_adj g

@[scoped simp]
theorem smulHom_apply (g : CoprodI G) (v : Vertex G) : smulHom g v = g • v :=
  rfl

theorem reachable_smul {v w : Vertex G} (g : CoprodI G) (h : (graph G).Reachable v w) :
    (graph G).Reachable (g • v) (g • w) :=
  h.map (smulHom g)

theorem smul_eq_self_iff {h : CoprodI G} {i : ι} {g : CoprodI G} :
    h • Vertex.mk i g = Vertex.mk i g ↔ g⁻¹ * h * g ∈ (of (M := G) (i := i)).range := by
  rw [smul_mk, mk_eq_mk_iff, show (h * g)⁻¹ * g = (g⁻¹ * h * g)⁻¹ by group, inv_mem_iff]

theorem conjTrivial_iff_forall_smul_ne {H : Subgroup (CoprodI G)} :
    (∀ i, Kurosh.ConjTrivial (of (M := G) (i := i)).range H) ↔
      ∀ h ∈ H, ∀ v : Vertex G, h • v = v → h = 1 := by
  constructor
  · rintro hCT h hH ⟨i, x⟩ hfix
    induction x using QuotientGroup.induction_on with
    | H g =>
      have hx : g⁻¹ * h * g ∈ (of (M := G) (i := i)).range := smul_eq_self_iff.mp hfix
      have hx' : (g⁻¹)⁻¹ * (g⁻¹ * h * g) * g⁻¹ ∈ H := by
        have : (g⁻¹)⁻¹ * (g⁻¹ * h * g) * g⁻¹ = h := by group
        rwa [this]
      have hone := hCT i g⁻¹ (g⁻¹ * h * g) hx hx'
      have hh : h = g * (g⁻¹ * h * g) * g⁻¹ := by group
      rw [hh, hone, mul_one, mul_inv_cancel]
  · rintro hfree i c x hx hcxc
    have hfix : (c⁻¹ * x * c) • Vertex.mk i c⁻¹ = Vertex.mk i c⁻¹ := by
      rw [smul_eq_self_iff]
      have : (c⁻¹)⁻¹ * (c⁻¹ * x * c) * c⁻¹ = x := by group
      rwa [this]
    have hone := hfree _ hcxc _ hfix
    have hx1 : x = c * (c⁻¹ * x * c) * c⁻¹ := by group
    rw [hx1, hone, mul_one, mul_inv_cancel]

theorem mk_of_eq_mk_one {i : ι} (m : G i) :
    Vertex.mk (G := G) i (of m) = Vertex.mk i 1 :=
  mk_eq_mk_iff.mpr (MonoidHom.mem_range.mpr ⟨m⁻¹, by simp⟩)

theorem reachable_one_one (i j : ι) :
    (graph G).Reachable (Vertex.mk i (1 : CoprodI G)) (Vertex.mk j 1) := by
  classical
  by_cases h : i = j
  · subst h; exact Reachable.refl _
  · exact (adj_one h).reachable

theorem reachable_one_of {i k : ι} (m : G k) :
    (graph G).Reachable (Vertex.mk i (1 : CoprodI G)) (Vertex.mk i (of m)) := by
  classical
  by_cases hki : k = i
  · subst hki
    rw [mk_of_eq_mk_one]
  · refine (reachable_one_one i k).trans ?_
    rw [← mk_of_eq_mk_one m]
    exact (adj_mk hki (of m)).reachable

theorem reachable_one (i : ι) (g : CoprodI G) (j : ι) :
    (graph G).Reachable (Vertex.mk i (1 : CoprodI G)) (Vertex.mk j g) := by
  induction g using CoprodI.induction_left with
  | one => exact reachable_one_one i j
  | mul m x ih =>
    have step := reachable_smul (of m) ih
    rw [smul_mk, smul_mk, mul_one] at step
    exact (reachable_one_of m).trans step

theorem connected [Nonempty ι] : (graph G).Connected := by
  inhabit ι
  rw [connected_iff_exists_forall_reachable]
  refine ⟨Vertex.mk default 1, ?_⟩
  rintro ⟨j, x⟩
  induction x using QuotientGroup.induction_on with
  | H g => exact reachable_one default g j

theorem eq_one_of_mem_range_of_mem_range {i j : ι} (hij : i ≠ j) {x : CoprodI G}
    (hi : x ∈ (of (M := G) (i := i)).range) (hj : x ∈ (of (M := G) (i := j)).range) :
    x = 1 := by
  classical
  obtain ⟨a, rfl⟩ := MonoidHom.mem_range.mp hi
  obtain ⟨b, hb⟩ := MonoidHom.mem_range.mp hj
  have key := congrArg (lift (Pi.mulSingle i (MonoidHom.id (G i)))) hb
  rw [lift_of, lift_of, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hij.symm] at key
  simp only [MonoidHom.one_apply, MonoidHom.id_apply] at key
  rw [← key, map_one]

theorem range_inf_range_eq_bot {i j : ι} (hij : i ≠ j) :
    (of (M := G) (i := i)).range ⊓ (of (M := G) (i := j)).range = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Subgroup.mem_inf] at hx
  exact mem_bot.mpr (eq_one_of_mem_range_of_mem_range hij hx.1 hx.2)

theorem eq_of_mk_eq_mk {i j : ι} (hij : i ≠ j) {g g' : CoprodI G}
    (hgi : Vertex.mk (G := G) i g = Vertex.mk i g')
    (hgj : Vertex.mk (G := G) j g = Vertex.mk j g') :
    g = g' :=
  inv_mul_eq_one.mp
    (eq_one_of_mem_range_of_mem_range hij (mk_eq_mk_iff.mp hgi) (mk_eq_mk_iff.mp hgj))


end BassSerre

end IntervalsTuran.OriginalProof.Section2.GroupTheory
