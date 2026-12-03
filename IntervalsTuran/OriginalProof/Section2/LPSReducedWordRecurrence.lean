/-
Portions Copyright (c) 2026 QudeLeap2026.
Modifications Copyright (c) 2026 Xizhi Liu.
Released under the Apache License 2.0; see
IntervalsTuran/OriginalProof/Vendor/QECert/LICENSE.

Adapted from QudeLeap/Lean-QECert at fixed commit
c0ff74952c65b48e2ba5430fc4dfa4459d120440:
QEC/Coding/ExpanderCodes/LPSReducedWords.lean and CayleyWordTrace.lean.
Only finite word combinatorics is used. The original integer generators,
reduced predicate, and cardinality are the independently proved project data.
-/
module

public import IntervalsTuran.OriginalProof.Section2.LPSReducedWords
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.Fintype.Vector

/-!
# Exact nonbacktracking recurrence for the actual 138 LPS labels

The finite equivalences below count allowed prefixes. They prove the
137-branching recurrence with its exceptional 138-term root correction.
No arithmetic growth or spectral input is assumed.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000
-- Deep imported equivalence terms exceed this cosmetic linter's recursion bound.
set_option linter.constructorNameAsVariable false

namespace IntervalsTuran.OriginalProof.Section2.LPS.Nonbacktracking

open scoped BigOperators

abbrev branching : ℕ := 137

noncomputable local instance : DecidableEq IntegerGenerator := Classical.decEq _

variable {G : Type*} [Group G]

noncomputable local instance : DecidableEq G := Classical.decEq _

/-- A group labeling of the actual quaternion directions, respecting conjugation. -/
structure Labeling (G : Type*) [Group G] where
  label : IntegerGenerator → G
  conjugate : ∀ a, label (conjugateGenerator a) = (label a)⁻¹

/-- Group product represented by a vector of actual integer directions. -/
def cayleyVectorWordProduct (label : IntegerGenerator → G) {n : ℕ}
    (word : List.Vector IntegerGenerator n) : G :=
  (word.val.map label).prod

@[simp] theorem cayleyVectorWordProduct_cons
    (label : IntegerGenerator → G) (head : IntegerGenerator) {n : ℕ}
    (tail : List.Vector IntegerGenerator n) :
    cayleyVectorWordProduct label (head ::ᵥ tail) =
      label head * cayleyVectorWordProduct label tail := by
  simp [cayleyVectorWordProduct, List.Vector.cons_val]

noncomputable def cayleyGeneratorSum (label : IntegerGenerator → G) : MonoidAlgebra ℝ G :=
  ∑ a, MonoidAlgebra.single (label a) 1

noncomputable def cayleyWordElement (label : IntegerGenerator → G) (n : ℕ) :
    MonoidAlgebra ℝ G :=
  ∑ word : List.Vector IntegerGenerator n,
    MonoidAlgebra.single (cayleyVectorWordProduct label word) 1

@[simp] theorem cayleyWordElement_zero (label : IntegerGenerator → G) :
    cayleyWordElement label 0 = 1 := by
  classical
  have hproduct : ∀ word : List.Vector IntegerGenerator 0,
      cayleyVectorWordProduct label word = 1 := by
    intro word
    have hnil : word.val = [] := List.eq_nil_of_length_eq_zero word.property
    simp [cayleyVectorWordProduct, hnil]
  unfold cayleyWordElement
  simp_rw [hproduct]
  simp
  exact MonoidAlgebra.one_def.symm

@[simp] theorem cayleyWordElement_one (label : IntegerGenerator → G) :
    cayleyWordElement label 1 = cayleyGeneratorSum label := by
  classical
  let e : IntegerGenerator ≃ List.Vector IntegerGenerator 1 :=
    { toFun := fun a => ⟨[a], rfl⟩
      invFun := fun w => w.head
      left_inv := by intro a; rfl
      right_inv := by
        intro w
        apply Subtype.ext
        exact (List.Vector.toList_singleton w).symm }
  rw [cayleyWordElement, cayleyGeneratorSum]
  rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro a _
  simp [e, cayleyVectorWordProduct]

/-- Directions allowed immediately after `t` in a reduced LPS word. -/
noncomputable def lpsReducedSuccessors
    (t : IntegerGenerator) :
    Finset (IntegerGenerator) :=
  Finset.univ.erase (conjugateGenerator  t)

theorem mem_lpsReducedSuccessors_iff
    (t u : IntegerGenerator) :
    u ∈ lpsReducedSuccessors  t ↔
      u ≠ conjugateGenerator  t := by
  simp [lpsReducedSuccessors]

/-- Exactly `branching` directions remain after forbidding immediate backtracking. -/
theorem card_lpsReducedSuccessors
    
    (t : IntegerGenerator) :
    (lpsReducedSuccessors  t).card = branching := by
  rw [lpsReducedSuccessors, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_coe, integerGenerators_card]

noncomputable instance (word : List IntegerGenerator) :
    Decidable (WordIsReduced word) := Classical.propDecidable _

@[simp] theorem lpsWordIsReduced_nil :
    WordIsReduced  [] := by
  exact List.isChain_nil

@[simp] theorem lpsWordIsReduced_singleton
    (t : IntegerGenerator) :
    WordIsReduced  [t] := by
  exact List.isChain_singleton t

theorem lpsWordIsReduced_cons_cons
    (t u : IntegerGenerator)
    (word : List (IntegerGenerator)) :
    WordIsReduced  (t :: u :: word) ↔
      u ≠ conjugateGenerator  t ∧
        WordIsReduced  (u :: word) :=
  List.isChain_cons_cons

/-- The no-backtracking relation is symmetric after applying quaternion
conjugation to the opposite endpoint. -/
theorem ne_conjugateGenerator_comm
    (t u : IntegerGenerator) :
    u ≠ conjugateGenerator  t ↔
      t ≠ conjugateGenerator  u := by
  constructor
  · intro h htu
    apply h
    have hconj := congrArg (conjugateGenerator ) htu
    simpa using hconj.symm
  · intro h hut
    apply h
    have hconj := congrArg (conjugateGenerator ) hut
    simpa using hconj.symm

/-- The finite set of reduced LPS words of a fixed length. -/
noncomputable def lpsReducedWords
    (n : ℕ) :
    Finset (List.Vector (IntegerGenerator) n) :=
  Finset.univ.filter fun word => WordIsReduced  word.1

theorem mem_lpsReducedWords_iff
    {n : ℕ}
    (word : List.Vector (IntegerGenerator) n) :
    word ∈ lpsReducedWords  n ↔
      WordIsReduced  word.1 := by
  simp [lpsReducedWords]

/-- A reduced word of length at least two is uniquely a reduced tail
prefixed by one of the `branching` directions that does not backtrack. -/
noncomputable def lpsReducedWordConsEquiv
    (n : ℕ) :
    ReducedWord  (n + 2) ≃
      {pair : ReducedWord  (n + 1) × IntegerGenerator //
        pair.2 ∈ lpsReducedSuccessors  pair.1.1.head} where
  toFun word := by
    let tail : List.Vector (IntegerGenerator) (n + 1) := word.1.tail
    have htail : WordIsReduced  tail.1 := by
      dsimp [tail]
      rw [List.Vector.tail_val]
      exact word.2.tail
    let reducedTail : ReducedWord  (n + 1) := ⟨tail, htail⟩
    refine ⟨⟨reducedTail, word.1.head⟩, ?_⟩
    rw [mem_lpsReducedSuccessors_iff,
      ← ne_conjugateGenerator_comm]
    have hchain : WordIsReduced 
        (word.1.head :: word.1.tail.1) := by
      have hval := congrArg Subtype.val
        (List.Vector.cons_head_tail word.1)
      rw [List.Vector.cons_val] at hval
      rw [hval]
      exact word.2
    have htailVal := congrArg Subtype.val
      (List.Vector.cons_head_tail word.1.tail)
    rw [List.Vector.cons_val] at htailVal
    have htwo : WordIsReduced 
        (word.1.head :: word.1.tail.head :: word.1.tail.tail.1) := by
      rw [htailVal]
      exact hchain
    exact (lpsWordIsReduced_cons_cons _ _ _).mp htwo |>.1
  invFun pair := by
    refine ⟨pair.1.2 ::ᵥ pair.1.1.1, ?_⟩
    rw [List.Vector.cons_val]
    apply List.IsChain.cons pair.1.1.2
    intro u hu
    have huHead : u = pair.1.1.1.head := by
      exact Option.some.inj
        (hu.symm.trans (List.Vector.head?_toList pair.1.1.1))
    subst u
    rw [ne_conjugateGenerator_comm,
      ← mem_lpsReducedSuccessors_iff]
    exact pair.2
  left_inv word := by
    apply Subtype.ext
    exact List.Vector.cons_head_tail word.1
  right_inv pair := by
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      apply Subtype.ext
      simp
    · simp

/-- Prefix-oriented form of `lpsReducedWordConsEquiv`. -/
noncomputable def lpsReducedWordPrefixEquiv
    (n : ℕ) :
    {pair : IntegerGenerator × ReducedWord  (n + 1) //
      pair.1 ∈ lpsReducedSuccessors  pair.2.1.head} ≃
      ReducedWord  (n + 2) where
  toFun pair :=
    (lpsReducedWordConsEquiv  n).symm
      ⟨⟨pair.1.2, pair.1.1⟩, pair.2⟩
  invFun word :=
    let pair := lpsReducedWordConsEquiv  n word
    ⟨⟨pair.1.2, pair.1.1⟩, pair.2⟩
  left_inv pair := by
    apply Subtype.ext
    simp
  right_inv word := by
    simp

/-- A forbidden prefix is uniquely the conjugate of the first letter. -/
noncomputable def lpsBacktrackingPrefixEquiv
    (n : ℕ) :
    {pair : IntegerGenerator × ReducedWord  (n + 1) //
      pair.1 ∉ lpsReducedSuccessors  pair.2.1.head} ≃
      ReducedWord  (n + 1) where
  toFun pair := pair.1.2
  invFun word := by
    refine ⟨⟨conjugateGenerator  word.1.head, word⟩, ?_⟩
    simp [mem_lpsReducedSuccessors_iff]
  left_inv pair := by
    apply Subtype.ext
    apply Prod.ext
    · have hbacktrack : pair.1.1 =
          conjugateGenerator  pair.1.2.1.head := by
        simpa [mem_lpsReducedSuccessors_iff] using pair.2
      exact hbacktrack.symm
    · rfl
  right_inv word := rfl

@[simp] theorem lpsReducedWordConsEquiv_symm_tail
    (n : ℕ)
    (pair : {pair : ReducedWord  (n + 1) ×
        IntegerGenerator //
      pair.2 ∈ lpsReducedSuccessors  pair.1.1.head}) :
    ((lpsReducedWordConsEquiv  n).symm pair).1.tail =
      pair.1.1.1 := by
  apply Subtype.ext
  simp [lpsReducedWordConsEquiv]

/-- The subtype and finite-set presentations of reduced words have the same
cardinality. -/
theorem card_lpsReducedWords_eq_fintype_card
    (n : ℕ) :
    (lpsReducedWords  n).card =
      Fintype.card (ReducedWord  n) := by
  classical
  rw [Fintype.card_subtype]
  rfl

/-- After the first letter, every reduced LPS word has exactly `branching` possible
new prefixes. -/
theorem fintype_card_lpsReducedWord_add_two
    (n : ℕ) :
    Fintype.card (ReducedWord  (n + 2)) =
      branching * Fintype.card (ReducedWord  (n + 1)) := by
  classical
  rw [Fintype.card_congr (lpsReducedWordConsEquiv  n),
    Fintype.card_congr
      (Equiv.subtypeProdEquivSigmaSubtype fun
        (tail : ReducedWord  (n + 1))
        (t : IntegerGenerator) =>
          t ∈ lpsReducedSuccessors  tail.1.head),
    Fintype.card_sigma]
  simp_rw [Fintype.card_coe,
    card_lpsReducedSuccessors  ]
  simp [mul_comm]

/-- Finset form of the exact `branching`-branching recurrence for reduced words. -/
theorem card_lpsReducedWords_add_two
    (n : ℕ) :
    (lpsReducedWords  (n + 2)).card =
      branching * (lpsReducedWords  (n + 1)).card := by
  rw [card_lpsReducedWords_eq_fintype_card,
    card_lpsReducedWords_eq_fintype_card,
    fintype_card_lpsReducedWord_add_two  ]

@[simp] theorem card_lpsReducedWords_zero :
    (lpsReducedWords  0).card = 1 := by
  classical
  have hall : ∀ word : List.Vector (IntegerGenerator) 0,
      WordIsReduced  word.1 := by
    intro word
    have hnil : word.1 = [] := List.eq_nil_of_length_eq_zero word.2
    rw [hnil]
    exact lpsWordIsReduced_nil 
  rw [lpsReducedWords]
  simp_rw [hall]
  simp [card_vector]

@[simp] theorem card_lpsReducedWords_one
    :
    (lpsReducedWords  1).card = branching + 1 := by
  classical
  have hall : ∀ word : List.Vector (IntegerGenerator) 1,
      WordIsReduced  word.1 := by
    intro word
    have hlength := word.2
    obtain ⟨t, ht⟩ := List.length_eq_one_iff.mp hlength
    rw [ht]
    exact lpsWordIsReduced_singleton _
  rw [lpsReducedWords]
  simp_rw [hall]
  simp [card_vector,
    Fintype.card_coe, integerGenerators_card, branching]

/-- Exact size of the radius-`n+1` sphere in the free `(branching+1)`-regular LPS
quaternion tree. -/
theorem card_lpsReducedWords_add_one
    (n : ℕ) :
    (lpsReducedWords  (n + 1)).card =
      (branching + 1) * branching ^ n := by
  induction n with
  | zero => simp [card_lpsReducedWords_one  ]
  | succ n ih =>
      rw [show n + 1 + 1 = n + 2 by omega,
        card_lpsReducedWords_add_two   n, ih, pow_succ]
      ac_rfl

/-- Group-algebra sum of the finite reduced-word sphere. -/
noncomputable def lpsReducedWordElement
    (a : Labeling G) (n : ℕ) :
    MonoidAlgebra ℝ G :=
  ∑ word ∈ lpsReducedWords  n,
    MonoidAlgebra.single
      (cayleyVectorWordProduct (a.label) word) 1

/-- Subtype-sum presentation of the reduced-word sphere. -/
theorem lpsReducedWordElement_eq_sum
    (a : Labeling G) (n : ℕ) :
    lpsReducedWordElement a n =
      ∑ word : ReducedWord  n,
        MonoidAlgebra.single
          (cayleyVectorWordProduct (a.label) word.1) 1 := by
  classical
  rw [lpsReducedWordElement]
  exact Finset.sum_subtype
    (lpsReducedWords  n)
    (fun word => mem_lpsReducedWords_iff word)
    (fun word => MonoidAlgebra.single
      (cayleyVectorWordProduct (a.label) word) 1)

@[simp] theorem cayleyVectorWordProduct_lpsReducedWordPrefixEquiv
    (a : Labeling G) (n : ℕ)
    (pair : {pair : IntegerGenerator ×
        ReducedWord  (n + 1) //
      pair.1 ∈ lpsReducedSuccessors
         pair.2.1.head}) :
    cayleyVectorWordProduct (a.label)
        (lpsReducedWordPrefixEquiv  n pair).1 =
      a.label pair.1.1 *
        cayleyVectorWordProduct (a.label) pair.1.2.1 := by
  exact cayleyVectorWordProduct_cons _ _ _

/-- Prefixing a letter and then its conjugate cancels in the finite LPS
vertex group.  This is the algebraic half of the non-backtracking Hecke
recurrence. -/
@[simp] theorem cayleyVectorWordProduct_lps_backtrack
    (a : Labeling G) (t : IntegerGenerator) {n : ℕ}
    (tail : List.Vector (IntegerGenerator) n) :
    cayleyVectorWordProduct (a.label)
        (t ::ᵥ (conjugateGenerator  t ::ᵥ tail)) =
      cayleyVectorWordProduct (a.label) tail := by
  simp [cayleyVectorWordProduct_cons, a.conjugate]

/-- Product carried by the canonical forbidden prefix reduces to the tail of
the reduced word. -/
@[simp] theorem lpsBacktrackingPrefixEquiv_symm_product
    (a : Labeling G) (n : ℕ)
    (word : ReducedWord  (n + 1)) :
    a.label
        ((lpsBacktrackingPrefixEquiv  n).symm word).1.1 *
      cayleyVectorWordProduct (a.label)
        ((lpsBacktrackingPrefixEquiv  n).symm word).1.2.1 =
      cayleyVectorWordProduct (a.label) word.1.tail := by
  change a.label
        (conjugateGenerator  word.1.head) *
      cayleyVectorWordProduct (a.label) word.1 = _
  rw [← cayleyVectorWordProduct_cons,
    ← List.Vector.cons_head_tail word.1]
  simpa using cayleyVectorWordProduct_lps_backtrack a
    (conjugateGenerator  word.1.head) word.1.tail

/-- Summing the products left after one immediate backtrack gives exactly
`branching` copies of the preceding reduced sphere. -/
theorem sum_lpsReducedWord_tail_add_two
    (a : Labeling G) (n : ℕ) :
    (∑ word : ReducedWord  (n + 2),
      MonoidAlgebra.single
        (cayleyVectorWordProduct (a.label) word.1.tail) (1 : ℝ)) =
      branching • lpsReducedWordElement a (n + 1) := by
  classical
  rw [lpsReducedWordElement_eq_sum]
  let e := lpsReducedWordConsEquiv  n
  let sigmaEquiv := Equiv.subtypeProdEquivSigmaSubtype fun
    (tail : ReducedWord  (n + 1))
    (t : IntegerGenerator) =>
      t ∈ lpsReducedSuccessors  tail.1.head
  calc
    (∑ word : ReducedWord  (n + 2),
        MonoidAlgebra.single
          (cayleyVectorWordProduct (a.label) word.1.tail) (1 : ℝ)) =
        ∑ pair,
          MonoidAlgebra.single
            (cayleyVectorWordProduct (a.label)
              ((e.symm pair).1.tail)) (1 : ℝ) := by
                exact (Equiv.sum_comp e.symm _).symm
    _ = ∑ pair : {pair :
          ReducedWord  (n + 1) × IntegerGenerator //
          pair.2 ∈ lpsReducedSuccessors
             pair.1.1.head},
          MonoidAlgebra.single
            (cayleyVectorWordProduct (a.label) pair.1.1.1) (1 : ℝ) := by
              apply Finset.sum_congr rfl
              intro pair _hpair
              rw [show e = lpsReducedWordConsEquiv  n by rfl,
                lpsReducedWordConsEquiv_symm_tail]
    _ = ∑ pair : Σ tail : ReducedWord  (n + 1),
          {t // t ∈ lpsReducedSuccessors
             tail.1.head},
          MonoidAlgebra.single
            (cayleyVectorWordProduct (a.label) pair.1.1) (1 : ℝ) := by
              change (∑ x, MonoidAlgebra.single
                  (cayleyVectorWordProduct (a.label)
                    (sigmaEquiv x).1.1) (1 : ℝ)) = _
              exact Equiv.sum_comp sigmaEquiv
                (fun pair : Σ tail : ReducedWord
                     (n + 1),
                    {t // t ∈ lpsReducedSuccessors
                       tail.1.head} =>
                  MonoidAlgebra.single
                    (cayleyVectorWordProduct
                      (a.label) pair.1.1) (1 : ℝ))
    _ = ∑ tail : ReducedWord  (n + 1),
          ∑ _t : {t // t ∈ lpsReducedSuccessors
             tail.1.head},
            MonoidAlgebra.single
              (cayleyVectorWordProduct (a.label) tail.1) (1 : ℝ) := by
                rw [Fintype.sum_sigma]
    _ = branching • ∑ tail : ReducedWord  (n + 1),
          MonoidAlgebra.single
            (cayleyVectorWordProduct (a.label) tail.1) (1 : ℝ) := by
              have hcard (tail : ReducedWord
                   (n + 1)) :
                  Fintype.card {t // t ∈ lpsReducedSuccessors
                     tail.1.head} = branching := by
                simpa only [Fintype.card_coe] using
                  card_lpsReducedSuccessors
                      tail.1.head
              rw [Finset.smul_sum]
              apply Finset.sum_congr rfl
              intro tail _htail
              rw [Finset.sum_const, Finset.card_univ, hcard tail]

/-- Whether a generator can prefix a reduced word without backtracking. -/
def LPSPrefixIsReduced (_a : Labeling G) (n : ℕ)
    (pair : IntegerGenerator ×
      ReducedWord  (n + 1)) : Prop :=
  pair.1 ∈ lpsReducedSuccessors  pair.2.1.head

noncomputable instance (a : Labeling G) (n : ℕ)
    (pair : IntegerGenerator ×
      ReducedWord  (n + 1)) :
    Decidable (LPSPrefixIsReduced a n pair) :=
  Classical.propDecidable _

/-- Prefix equivalence with the named prefix predicate as its exact domain. -/
noncomputable def lpsPrefixIsReducedEquiv
    (a : Labeling G) (n : ℕ) :
    {pair : IntegerGenerator ×
        ReducedWord  (n + 1) //
      LPSPrefixIsReduced a n pair} ≃
      ReducedWord  (n + 2) :=
  lpsReducedWordPrefixEquiv  n

/-- Forbidden-prefix equivalence with the named prefix predicate as its exact
domain. -/
noncomputable def lpsPrefixIsBacktrackingEquiv
    (a : Labeling G) (n : ℕ) :
    {pair : IntegerGenerator ×
        ReducedWord  (n + 1) //
      ¬LPSPrefixIsReduced a n pair} ≃
      ReducedWord  (n + 1) :=
  lpsBacktrackingPrefixEquiv  n

/-- Group-algebra contribution of a generator prefixed to a reduced word. -/
noncomputable def lpsPrefixTerm (a : Labeling G) {n : ℕ}
    (pair : IntegerGenerator ×
      ReducedWord  n) :
    MonoidAlgebra ℝ G :=
  MonoidAlgebra.single
    (a.label pair.1 *
      cayleyVectorWordProduct (a.label) pair.2.1) 1

@[simp] theorem lpsPrefixTerm_reducedPrefixEquiv
    (a : Labeling G) (n : ℕ)
    (pair : {pair : IntegerGenerator ×
        ReducedWord  (n + 1) //
      LPSPrefixIsReduced a n pair}) :
    lpsPrefixTerm a pair.1 =
      MonoidAlgebra.single
        (cayleyVectorWordProduct (a.label)
          (lpsReducedWordPrefixEquiv  n pair).1) 1 := by
  apply congrArg (fun g => MonoidAlgebra.single g (1 : ℝ))
  exact (cayleyVectorWordProduct_lpsReducedWordPrefixEquiv
    a n pair).symm

@[simp] theorem lpsPrefixTerm_backtrackingPrefixEquiv_symm
    (a : Labeling G) (n : ℕ)
    (word : ReducedWord  (n + 1)) :
    lpsPrefixTerm a
        ((lpsBacktrackingPrefixEquiv  n).symm word).1 =
      MonoidAlgebra.single
        (cayleyVectorWordProduct (a.label) word.1.tail) 1 := by
  apply congrArg (fun g => MonoidAlgebra.single g (1 : ℝ))
  exact lpsBacktrackingPrefixEquiv_symm_product a n word

/-- The non-backtracking part of a prefixed sphere is the next sphere. -/
theorem sum_lpsPrefixTerm_filter_reduced
    (a : Labeling G) (n : ℕ) :
    (∑ pair ∈ Finset.univ with LPSPrefixIsReduced a n pair,
      lpsPrefixTerm a pair) =
      lpsReducedWordElement a (n + 2) := by
  classical
  calc
    (∑ pair ∈ Finset.univ with LPSPrefixIsReduced a n pair,
        lpsPrefixTerm a pair) =
        ∑ pair : {pair // LPSPrefixIsReduced a n pair},
          lpsPrefixTerm a pair.1 := by
            exact Finset.sum_subtype
              (Finset.univ.filter (LPSPrefixIsReduced a n))
              (fun pair => by simp) (lpsPrefixTerm a)
    _ = ∑ word : ReducedWord  (n + 2),
        MonoidAlgebra.single
          (cayleyVectorWordProduct (a.label) word.1) 1 := by
            let prefixEquiv := lpsPrefixIsReducedEquiv a n
            calc
              (∑ pair : {pair // LPSPrefixIsReduced a n pair},
                  lpsPrefixTerm a pair.1) =
                  ∑ pair, MonoidAlgebra.single
                    (cayleyVectorWordProduct (a.label)
                      (prefixEquiv pair).1) (1 : ℝ) := by
                        apply Finset.sum_congr rfl
                        intro pair _hpair
                        exact lpsPrefixTerm_reducedPrefixEquiv a n pair
              _ = _ := Equiv.sum_comp prefixEquiv
                (fun word : ReducedWord  (n + 2) =>
                  MonoidAlgebra.single
                    (cayleyVectorWordProduct
                      (a.label) word.1) (1 : ℝ))
    _ = lpsReducedWordElement a (n + 2) :=
      (lpsReducedWordElement_eq_sum a (n + 2)).symm

/-- The backtracking part of a prefixed sphere is `branching` copies of the sphere
two radii below. -/
theorem sum_lpsPrefixTerm_filter_backtracking_add_two
    (a : Labeling G) (n : ℕ) :
    (∑ pair ∈ Finset.univ with ¬LPSPrefixIsReduced a (n + 1) pair,
      lpsPrefixTerm a pair) =
      branching • lpsReducedWordElement a (n + 1) := by
  classical
  let backtrackEquiv := lpsPrefixIsBacktrackingEquiv a (n + 1)
  calc
    (∑ pair ∈ Finset.univ with ¬LPSPrefixIsReduced a (n + 1) pair,
        lpsPrefixTerm a pair) =
        ∑ pair : {pair : IntegerGenerator ×
        ReducedWord  (n + 2) //
        ¬LPSPrefixIsReduced a (n + 1) pair},
          lpsPrefixTerm a pair.1 := by
            exact Finset.sum_subtype
              (Finset.univ.filter fun pair =>
                ¬LPSPrefixIsReduced a (n + 1) pair)
              (fun pair => by simp) (lpsPrefixTerm a)
    _ = ∑ word : ReducedWord  (n + 2),
          MonoidAlgebra.single
            (cayleyVectorWordProduct
              (a.label) word.1.tail) 1 := by
            calc
              (∑ pair : {pair : IntegerGenerator ×
                  ReducedWord  (n + 2) //
                  ¬LPSPrefixIsReduced a (n + 1) pair},
                  lpsPrefixTerm a pair.1) =
                  ∑ word, lpsPrefixTerm a
                    (backtrackEquiv.symm word).1 := by
                      exact (Equiv.sum_comp backtrackEquiv.symm
                        (fun pair => lpsPrefixTerm a pair.1)).symm
              _ = _ := by
                apply Finset.sum_congr rfl
                intro word _hword
                exact lpsPrefixTerm_backtrackingPrefixEquiv_symm
                  a (n + 1) word
    _ = branching • lpsReducedWordElement a (n + 1) :=
      sum_lpsReducedWord_tail_add_two a n

/-- Exact non-backtracking recurrence in the finite LPS group algebra.  The
coefficient `branching` is proved by the reduced-prefix fibre count above. -/
theorem cayleyGeneratorSum_mul_lpsReducedWordElement_add_two
    (a : Labeling G) (n : ℕ) :
    cayleyGeneratorSum (a.label) *
        lpsReducedWordElement a (n + 2) =
      lpsReducedWordElement a (n + 3) +
        branching • lpsReducedWordElement a (n + 1) := by
  classical
  rw [cayleyGeneratorSum, lpsReducedWordElement_eq_sum,
    Finset.sum_mul]
  simp only [Finset.mul_sum, MonoidAlgebra.single_mul_single, one_mul]
  rw [← Fintype.sum_prod_type
    (fun pair : IntegerGenerator ×
        ReducedWord  (n + 2) =>
      MonoidAlgebra.single
        (a.label pair.1 *
          cayleyVectorWordProduct (a.label) pair.2.1)
        (1 : ℝ))]
  change (∑ pair, lpsPrefixTerm a pair) = _
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (LPSPrefixIsReduced a (n + 1)) (lpsPrefixTerm a),
    sum_lpsPrefixTerm_filter_reduced a (n + 1),
    sum_lpsPrefixTerm_filter_backtracking_add_two a n]

/-- A coefficient of the reduced-word element counts reduced words with the
chosen finite group product. -/
theorem coeff_lpsReducedWordElement
    (a : Labeling G) (n : ℕ)
    (g : G) :
    (lpsReducedWordElement a n).coeff g =
      (((lpsReducedWords  n).filter fun word =>
        cayleyVectorWordProduct (a.label) word = g).card : ℝ) := by
  classical
  rw [lpsReducedWordElement, MonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply]
  simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [Finset.sum_boole]

/-- Reduced words of length `n` that close at the identity in the finite LPS
Cayley graph. -/
noncomputable def lpsClosedReducedWords
    (a : Labeling G) (n : ℕ) :
    Finset (List.Vector (IntegerGenerator) n) :=
  (lpsReducedWords  n).filter fun word =>
    cayleyVectorWordProduct (a.label) word = 1

theorem mem_lpsClosedReducedWords_iff
    (a : Labeling G) {n : ℕ}
    (word : List.Vector (IntegerGenerator) n) :
    word ∈ lpsClosedReducedWords a n ↔
      WordIsReduced  word.1 ∧
        cayleyVectorWordProduct (a.label) word = 1 := by
  simp [lpsClosedReducedWords, mem_lpsReducedWords_iff]

/-- The identity coefficient of a reduced-word sphere is its number of closed
reduced words. -/
theorem coeff_lpsReducedWordElement_one
    (a : Labeling G) (n : ℕ) :
    (lpsReducedWordElement a n).coeff 1 =
      ((lpsClosedReducedWords a n).card : ℝ) := by
  simpa [lpsClosedReducedWords] using
    coeff_lpsReducedWordElement a n (1 : G)

/-- The alternating reduced spheres occurring in the LPS Hecke operator
`L_n = S_n + S_{n-2} + ⋯`. -/
noncomputable def lpsAlternatingReducedWordElement
    (a : Labeling G) : ℕ →
    MonoidAlgebra ℝ G
  | 0 => lpsReducedWordElement a 0
  | 1 => lpsReducedWordElement a 1
  | n + 2 => lpsReducedWordElement a (n + 2) +
      lpsAlternatingReducedWordElement a n

/-- Number of closed reduced words in the alternating LPS spheres of parity
`n`.  This is the finite Cayley-graph quantity denoted `L_n(e,e)` in LPS. -/
noncomputable def lpsAlternatingClosedReducedWordCount
    (a : Labeling G) : ℕ → ℕ
  | 0 => (lpsClosedReducedWords a 0).card
  | 1 => (lpsClosedReducedWords a 1).card
  | n + 2 => (lpsClosedReducedWords a (n + 2)).card +
      lpsAlternatingClosedReducedWordCount a n

/-- The identity coefficient of the alternating reduced-sphere element is the
LPS closed-walk count `L_n(e,e)`. -/
theorem coeff_lpsAlternatingReducedWordElement_one
    (a : Labeling G) (n : ℕ) :
    (lpsAlternatingReducedWordElement a n).coeff 1 =
      (lpsAlternatingClosedReducedWordCount a n : ℝ) := by
  classical
  induction n using Nat.twoStepInduction with
  | zero => simp [lpsAlternatingReducedWordElement,
      lpsAlternatingClosedReducedWordCount,
      coeff_lpsReducedWordElement_one]
  | one => simp [lpsAlternatingReducedWordElement,
      lpsAlternatingClosedReducedWordCount,
      coeff_lpsReducedWordElement_one]
  | more m hm _hmOne =>
    rw [lpsAlternatingReducedWordElement,
      lpsAlternatingClosedReducedWordCount, MonoidAlgebra.coeff_add]
    change (lpsReducedWordElement a (m + 2)).coeff 1 +
      (lpsAlternatingReducedWordElement a m).coeff 1 = _
    rw [coeff_lpsReducedWordElement_one, hm]
    exact_mod_cast rfl

@[simp] theorem lpsReducedWordElement_zero
    (a : Labeling G) :
    lpsReducedWordElement a 0 = 1 := by
  classical
  rw [lpsReducedWordElement, lpsReducedWords]
  simp only [Finset.sum_filter]
  have hall : ∀ word : List.Vector (IntegerGenerator) 0,
      WordIsReduced  word.1 := by
    intro word
    have hnil : word.1 = [] := List.eq_nil_of_length_eq_zero word.2
    rw [hnil]
    exact lpsWordIsReduced_nil 
  simp_rw [hall]
  simp only [ite_true]
  change cayleyWordElement (a.label) 0 = 1
  exact cayleyWordElement_zero _

@[simp] theorem lpsReducedWordElement_one
    (a : Labeling G) :
    lpsReducedWordElement a 1 =
      cayleyGeneratorSum (a.label) := by
  classical
  rw [lpsReducedWordElement, lpsReducedWords]
  simp only [Finset.sum_filter]
  have hall : ∀ word : List.Vector (IntegerGenerator) 1,
      WordIsReduced  word.1 := by
    intro word
    have hlength := word.2
    obtain ⟨t, ht⟩ := List.length_eq_one_iff.mp hlength
    rw [ht]
    exact lpsWordIsReduced_singleton _
  simp_rw [hall]
  simp only [ite_true]
  change cayleyWordElement (a.label) 1 =
    cayleyGeneratorSum (a.label)
  exact cayleyWordElement_one _

/-- At radius one, the backtracking fibre has `branching+1` choices because there is
no preceding letter to exclude. -/
theorem sum_lpsPrefixTerm_filter_backtracking_zero
    (a : Labeling G) :
    (∑ pair ∈ Finset.univ with ¬LPSPrefixIsReduced a 0 pair,
      lpsPrefixTerm a pair) =
      (branching + 1) • lpsReducedWordElement a 0 := by
  classical
  let backtrackEquiv := lpsPrefixIsBacktrackingEquiv a 0
  have hcard : Fintype.card
      (ReducedWord  1) = branching + 1 := by
    rw [← card_lpsReducedWords_eq_fintype_card,
      card_lpsReducedWords_one  ]
  calc
    (∑ pair ∈ Finset.univ with ¬LPSPrefixIsReduced a 0 pair,
        lpsPrefixTerm a pair) =
        ∑ pair : {pair : IntegerGenerator ×
            ReducedWord  1 //
          ¬LPSPrefixIsReduced a 0 pair},
          lpsPrefixTerm a pair.1 := by
            exact Finset.sum_subtype
              (Finset.univ.filter fun pair =>
                ¬LPSPrefixIsReduced a 0 pair)
              (fun pair => by simp) (lpsPrefixTerm a)
    _ = ∑ word : ReducedWord  1,
          MonoidAlgebra.single
            (cayleyVectorWordProduct
              (a.label) word.1.tail) 1 := by
            calc
              (∑ pair : {pair : IntegerGenerator ×
                  ReducedWord  1 //
                  ¬LPSPrefixIsReduced a 0 pair},
                  lpsPrefixTerm a pair.1) =
                  ∑ word, lpsPrefixTerm a
                    (backtrackEquiv.symm word).1 := by
                      exact (Equiv.sum_comp backtrackEquiv.symm
                        (fun pair => lpsPrefixTerm a pair.1)).symm
              _ = _ := by
                apply Finset.sum_congr rfl
                intro word _hword
                exact lpsPrefixTerm_backtrackingPrefixEquiv_symm a 0 word
    _ = ∑ _word : ReducedWord  1,
          (1 : MonoidAlgebra ℝ G) := by
            apply Finset.sum_congr rfl
            intro word _hword
            rw [List.Vector.singleton_tail word.1]
            rfl
    _ = (branching + 1) • (1 : MonoidAlgebra ℝ G) := by
      rw [Finset.sum_const, Finset.card_univ, hcard]
    _ = (branching + 1) • lpsReducedWordElement a 0 := by simp

/-- Exceptional first non-backtracking recurrence at the root of the
`(branching+1)`-regular tree. -/
theorem cayleyGeneratorSum_mul_lpsReducedWordElement_one
    (a : Labeling G) :
    cayleyGeneratorSum (a.label) *
        lpsReducedWordElement a 1 =
      lpsReducedWordElement a 2 +
        (branching + 1) • lpsReducedWordElement a 0 := by
  classical
  rw [cayleyGeneratorSum, lpsReducedWordElement_eq_sum,
    Finset.sum_mul]
  simp only [Finset.mul_sum, MonoidAlgebra.single_mul_single, one_mul]
  rw [← Fintype.sum_prod_type
    (fun pair : IntegerGenerator ×
        ReducedWord  1 =>
      MonoidAlgebra.single
        (a.label pair.1 *
          cayleyVectorWordProduct (a.label) pair.2.1)
        (1 : ℝ))]
  change (∑ pair, lpsPrefixTerm a pair) = _
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (LPSPrefixIsReduced a 0) (lpsPrefixTerm a),
    sum_lpsPrefixTerm_filter_reduced a 0,
    sum_lpsPrefixTerm_filter_backtracking_zero a]

@[simp] theorem lpsAlternatingReducedWordElement_zero
    (a : Labeling G) :
    lpsAlternatingReducedWordElement a 0 = 1 := by
  simp [lpsAlternatingReducedWordElement]

@[simp] theorem lpsAlternatingReducedWordElement_one
    (a : Labeling G) :
    lpsAlternatingReducedWordElement a 1 =
      cayleyGeneratorSum (a.label) := by
  simp [lpsAlternatingReducedWordElement]

/-- The alternating reduced spheres satisfy the exact LPS Hecke recurrence. -/
theorem cayleyGeneratorSum_mul_lpsAlternatingReducedWordElement_add_one
    (a : Labeling G) (n : ℕ) :
    cayleyGeneratorSum (a.label) *
        lpsAlternatingReducedWordElement a (n + 1) =
      lpsAlternatingReducedWordElement a (n + 2) +
        branching • lpsAlternatingReducedWordElement a n := by
  induction n using Nat.twoStepInduction with
  | zero =>
      simp only [lpsAlternatingReducedWordElement]
      rw [cayleyGeneratorSum_mul_lpsReducedWordElement_one]
      simp [add_assoc, add_comm, add_left_comm]
  | one =>
      simp only [lpsAlternatingReducedWordElement]
      rw [mul_add,
        cayleyGeneratorSum_mul_lpsReducedWordElement_add_two a 0]
      simp [add_comm, add_left_comm]
  | more n hn _hnOne =>
      simp only [lpsAlternatingReducedWordElement]
      rw [mul_add,
        cayleyGeneratorSum_mul_lpsReducedWordElement_add_two a (n + 1),
        hn, nsmul_add]
      rw [show lpsAlternatingReducedWordElement a (n + 2) =
        lpsReducedWordElement a (n + 2) +
          lpsAlternatingReducedWordElement a n by rfl]
      simp only [Nat.add_assoc, Nat.reduceAdd]
      abel_nf


end IntervalsTuran.OriginalProof.Section2.LPS.Nonbacktracking
