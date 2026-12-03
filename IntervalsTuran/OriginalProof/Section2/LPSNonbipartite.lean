/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.SpectralExtremalEigenvalues
public import Mathlib.LinearAlgebra.Projectivization.PSL.PSL2
public import Mathlib.GroupTheory.Abelianization.Defs

/-!
# Algebraic exclusion of the bipartite eigenvalue for the actual LPS groups

Perfectness and the absence of abelian characters are unconditional. The
conclusions about the concrete Cayley graphs explicitly retain generation
of the actual quaternion generators as a separate hypothesis. No spectral
bound is used to establish these algebraic facts.
-/

@[expose] public section

namespace IntervalsTuran.OriginalProof.Section2.LPS

open scoped BigOperators

theorem psl2_isPerfect (q : ℕ) [Fact q.Prime] (hq : 137 < q) :
    Group.IsPerfect (PSL2 q) := by
  refine ⟨SL2Simple.PSL_commutator_eq_top ⟨(2 : ZMod q), cast_two_ne_zero hq, ?_⟩⟩
  intro h
  have hthree : ((3 : ℕ) : ZMod q) = 0 := by linear_combination h
  have hdvd : q ∣ 3 := (ZMod.natCast_eq_zero_iff _ _).mp hthree
  exact (Nat.not_dvd_of_pos_of_lt (by norm_num) (by omega)) hdvd

theorem psl2_isSimple (q : ℕ) [Fact q.Prime] (hq : 137 < q) :
    IsSimpleGroup (PSL2 q) := by
  apply Matrix.ProjectiveSpecialLinearGroup.rank_two_simple
  simpa only [Nat.card_eq_fintype_card, ZMod.card] using (show 4 ≤ q by omega)

/-- Perfectness kills every abelian character, not just order-two ones. -/
theorem character_eq_one (q : ℕ) [Fact q.Prime] (hq : 137 < q)
    {A : Type*} [CommGroup A] (χ : PSL2 q →* A) : χ = 1 := by
  let := psl2_isPerfect q hq
  ext g
  exact Abelianization.commutator_subset_ker χ Group.IsPerfect.mem_commutator

theorem c2_character_eq_one (q : ℕ) [Fact q.Prime] (hq : 137 < q)
    (χ : PSL2 q →* Multiplicative (ZMod 2)) : χ = 1 :=
  character_eq_one q hq χ

/-- The actual generators normally generate PSL₂. This is deliberately a
statement about `normalClosure`; it does not assert Cayley connectedness. -/
theorem generators_normalClosure_eq_top (q : ℕ) [Fact q.Prime]
    (hq : 137 < q) (D : RootData q) :
    Subgroup.normalClosure (generators q hq D : Set (PSL2 q)) = ⊤ := by
  let := psl2_isSimple q hq
  apply Subgroup.normalClosure_normal.eq_bot_or_eq_top.resolve_left
  intro hbot
  have hpos : 0 < (generators q hq D).card := by rw [generators_card]; norm_num
  obtain ⟨s, hs⟩ := Finset.card_pos.mp hpos
  have hm : s ∈ Subgroup.normalClosure (generators q hq D : Set (PSL2 q)) :=
    Subgroup.subset_normalClosure hs
  have h1 : s = 1 := by simpa only [hbot, Subgroup.mem_bot] using hm
  exact one_not_mem_generators q hq D (h1 ▸ hs)

namespace Algebraic

variable {G : Type*} [Group G]

/-- Right translations that multiply a real function by a nonzero scalar. -/
noncomputable def scalarTranslations (f : G → ℝ) : Subgroup G where
  carrier := {g | ∃ a : ℝ, a ≠ 0 ∧ ∀ x, f (x * g) = a * f x}
  one_mem' := ⟨1, one_ne_zero, by simp⟩
  mul_mem' := by
    rintro g h ⟨a, ha, hfa⟩ ⟨b, hb, hfb⟩
    refine ⟨b * a, mul_ne_zero hb ha, ?_⟩
    intro x
    rw [← mul_assoc, hfb, hfa, mul_assoc]
  inv_mem' := by
    rintro g ⟨a, ha, hfa⟩
    refine ⟨a⁻¹, inv_ne_zero ha, ?_⟩
    intro x
    have h := hfa (x * g⁻¹)
    simp only [inv_mul_cancel_right] at h
    rw [h, inv_mul_cancel_left₀ ha]

theorem scalarTranslations_eq_top {S : Set G}
    (hgen : Subgroup.closure S = ⊤) (f : G → ℝ)
    (halt : ∀ s ∈ S, ∀ x, f (x * s) = -f x) :
    scalarTranslations f = ⊤ := by
  apply top_unique
  rw [← hgen, Subgroup.closure_le]
  intro s hs
  exact ⟨-1, by norm_num, fun x => by simpa using halt s hs x⟩

theorem ne_zero_of_scalarTranslations_eq_top (f : G → ℝ)
    (htrans : scalarTranslations f = ⊤) (h1 : f 1 ≠ 0) (g : G) : f g ≠ 0 := by
  have hg : g ∈ scalarTranslations f := by rw [htrans]; trivial
  obtain ⟨a, ha, hfa⟩ := hg
  have hf : f g = a * f 1 := by simpa only [one_mul] using hfa 1
  rw [hf]
  exact mul_ne_zero ha h1

/-- Normalize an everywhere nonzero scalar-translation function at the
identity. Its values form an actual character into the units of the reals. -/
noncomputable def translationCharacter (f : G → ℝ)
    (htrans : scalarTranslations f = ⊤) (h1 : f 1 ≠ 0) : G →* ℝˣ where
  toFun g := Units.mk0 (f g / f 1)
    (div_ne_zero (ne_zero_of_scalarTranslations_eq_top f htrans h1 g) h1)
  map_one' := by apply Units.ext; simp [h1]
  map_mul' := by
    intro g h
    apply Units.ext
    change f (g * h) / f 1 = f g / f 1 * (f h / f 1)
    have hh : h ∈ scalarTranslations f := by rw [htrans]; trivial
    obtain ⟨a, _, hfa⟩ := hh
    have hf1 : f h = a * f 1 := by simpa using hfa 1
    rw [hfa, hf1]
    field_simp

/-- A nonempty generating set in a perfect group admits no nonzero
real function that changes sign at every Cayley step. -/
theorem alternating_eq_zero [Group.IsPerfect G] {S : Set G}
    (hS : S.Nonempty) (hgen : Subgroup.closure S = ⊤) (f : G → ℝ)
    (halt : ∀ s ∈ S, ∀ x, f (x * s) = -f x) : f = 0 := by
  have htrans := scalarTranslations_eq_top hgen f halt
  have h1 : f 1 = 0 := by
    by_contra h1
    let χ := translationCharacter f htrans h1
    have hχ (g : G) : χ g = 1 :=
      Abelianization.commutator_subset_ker χ Group.IsPerfect.mem_commutator
    obtain ⟨s, hs⟩ := hS
    have hvalue : f s / f 1 = 1 := congrArg Units.val (hχ s)
    have hsvalue : f s = -f 1 := by simpa using halt s hs 1
    rw [hsvalue, neg_div, div_self h1] at hvalue
    norm_num at hvalue
  ext g
  have hg : g ∈ scalarTranslations f := by rw [htrans]; trivial
  obtain ⟨a, _, hfa⟩ := hg
  simpa only [one_mul, h1, mul_zero, Pi.zero_apply] using hfa 1

end Algebraic

namespace CayleyAlgebra

theorem alternating_eq_zero (C : Spectral.FiniteCayley)
    [Group.IsPerfect C.Vertex] (hd : 0 < C.valency)
    (hgen : Subgroup.closure (C.generators : Set C.Vertex) = ⊤)
    (f : C.Vertex → ℝ)
    (halt : ∀ s ∈ C.generators, ∀ x, f (x * s) = -f x) : f = 0 := by
  apply Algebraic.alternating_eq_zero _ hgen f halt
  exact Finset.coe_nonempty.mpr (Finset.card_pos.mp hd)

theorem neg_valency_eigenvector_eq_zero (C : Spectral.FiniteCayley)
    [Group.IsPerfect C.Vertex] (hd : 0 < C.valency)
    (hgen : Subgroup.closure (C.generators : Set C.Vertex) = ⊤)
    (f : C.Vertex → ℝ)
    (heigen : ∀ x, C.adjacency f x = -(C.valency : ℝ) * f x) : f = 0 := by
  apply alternating_eq_zero C hd hgen f
  have hrelation := C.generator_relation_of_signed_eigenvector f
    (ε := -1) (by norm_num) (by funext x; simpa using heigen x)
  intro s hs x
  simpa using hrelation x s hs

theorem no_two_coloring (C : Spectral.FiniteCayley)
    [Group.IsPerfect C.Vertex] (hd : 0 < C.valency)
    (hgen : Subgroup.closure (C.generators : Set C.Vertex) = ⊤) :
    ¬ ∃ c : C.Vertex → Bool, ∀ s ∈ C.generators, ∀ x, c (x * s) ≠ c x := by
  rintro ⟨c, hc⟩
  let f : C.Vertex → ℝ := fun x => if c x then 1 else -1
  have halt : ∀ s ∈ C.generators, ∀ x, f (x * s) = -f x := by
    intro s hs x
    have h := hc s hs x
    cases h₁ : c (x * s) <;> cases h₂ : c x <;> simp_all [f]
  have hz := congrFun (alternating_eq_zero C hd hgen f halt) 1
  cases hc1 : c 1 <;> norm_num [f, hc1] at hz

theorem not_hasBipartiteSign (C : Spectral.FiniteCayley)
    [Group.IsPerfect C.Vertex] (hd : 0 < C.valency)
    (hgen : Subgroup.closure (C.generators : Set C.Vertex) = ⊤) :
    ¬ C.HasBipartiteSign := by
  rintro ⟨f, hsign, halt⟩
  have hz := congrFun (alternating_eq_zero C hd hgen f
    (fun s hs x => halt x s hs)) 1
  have hs := hsign 1
  simp only [hz, Pi.zero_apply] at hs
  norm_num at hs

end CayleyAlgebra

theorem sequenceGraph_isPerfect (j : ℕ) : Group.IsPerfect (sequenceGraph j).Vertex := by
  let : Fact (primeSequence j).Prime := ⟨(primeSequence_spec j).1⟩
  exact psl2_isPerfect (primeSequence j) (primeSequence_spec j).2.1

/-- Generation alone excludes the bipartite eigenvalue. In particular this
does not use, or assume, the remaining Ramanujan bound. -/
theorem sequenceGraph_neg_138_eigenvector_eq_zero (hgen : SequenceGenerates)
    (j : ℕ) (f : (sequenceGraph j).Vertex → ℝ)
    (heigen : ∀ x, (sequenceGraph j).adjacency f x = -138 * f x) : f = 0 := by
  let := sequenceGraph_isPerfect j
  apply CayleyAlgebra.neg_valency_eigenvector_eq_zero (sequenceGraph j)
    (by rw [sequenceGraph_valency]; norm_num) (hgen j) f
  simpa only [sequenceGraph_valency, Nat.cast_ofNat] using heigen

theorem sequenceGraph_no_two_coloring (hgen : SequenceGenerates) (j : ℕ) :
    ¬ ∃ c : (sequenceGraph j).Vertex → Bool,
      ∀ s ∈ (sequenceGraph j).generators, ∀ x, c (x * s) ≠ c x := by
  let := sequenceGraph_isPerfect j
  exact CayleyAlgebra.no_two_coloring (sequenceGraph j)
    (by rw [sequenceGraph_valency]; norm_num) (hgen j)

theorem sequenceGraph_not_hasBipartiteSign (hgen : SequenceGenerates) (j : ℕ) :
    ¬ (sequenceGraph j).HasBipartiteSign := by
  let := sequenceGraph_isPerfect j
  exact CayleyAlgebra.not_hasBipartiteSign (sequenceGraph j)
    (by rw [sequenceGraph_valency]; norm_num) (hgen j)

/-- For these actual PSL₂ Cayley graphs the ordinary Ramanujan estimate
and generation suffice: nonbipartiteness is already proved algebraically. -/
theorem sequenceZeroSumBound_of_ramanujan_generation
    (hbound : ∀ j, (sequenceGraph j).HasNontrivialEigenvalueBound (2 * Real.sqrt 137))
    (hgen : SequenceGenerates) : SequenceZeroSumBound :=
  sequenceZeroSumBound_of_ramanujan_generation_noSign hbound hgen
    (sequenceGraph_not_hasBipartiteSign hgen)

end IntervalsTuran.OriginalProof.Section2.LPS
