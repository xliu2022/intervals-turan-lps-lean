/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.LPSProjective
public import IntervalsTuran.OriginalProof.Section2.LPSOrder
public import IntervalsTuran.OriginalProof.Section2.PrimeSequence
public import IntervalsTuran.Spectral.Family

/-!
# The concrete original LPS family and its precise remaining spectral obligation

All group, generator, degree and smooth-order data in this file are actual
constructions proved without a spectral assumption. `SequenceZeroSumBound`
names a remaining theorem; it is not asserted. The final adapter states
explicitly that this one bound would complete the old `SmoothSpectralFamily`
interface. The separate generation proposition is also left unasserted.
-/

@[expose] public section

namespace IntervalsTuran.OriginalProof.Section2.LPS

open Filter
open scoped Topology

noncomputable instance psl2Fintype (q : ℕ) [Fact q.Prime] : Fintype (PSL2 q) :=
  Fintype.ofFinite _

noncomputable instance psl2DecidableEq (q : ℕ) [Fact q.Prime] : DecidableEq (PSL2 q) :=
  Classical.decEq _

/-- The actual Cayley data on PSL2 for an explicit choice of the two roots. -/
noncomputable def cayley (q : ℕ) [Fact q.Prime] (hq : 137 < q)
    (D : RootData q) : Spectral.FiniteCayley where
  Vertex := PSL2 q
  generators := generators q hq D
  one_not_mem := one_not_mem_generators q hq D
  inverse_closed := fun _ h => inv_mem_generators q hq D h

theorem cayley_valency (q : ℕ) [Fact q.Prime] (hq : 137 < q) (D : RootData q) :
    (cayley q hq D).valency = 138 := generators_card q hq D

theorem cayley_order (q : ℕ) [Fact q.Prime] (hq : 137 < q) (D : RootData q) :
    (cayley q hq D).order = q * (q^2 - 1) / 2 := by
  change Fintype.card (PSL2 q) = _
  rw [← Nat.card_eq_fintype_card]
  exact card_PSL2 q (by omega)

noncomputable def chosenRoots (q : ℕ) [Fact q.Prime] (hq : 137 < q)
    (hmod : q ≡ 1 [MOD 548]) : RootData q :=
  Classical.choice (exists_rootData q hq hmod)

noncomputable def canonicalCayley (q : ℕ) [Fact q.Prime] (hq : 137 < q)
    (hmod : q ≡ 1 [MOD 548]) : Spectral.FiniteCayley :=
  cayley q hq (chosenRoots q hq hmod)

theorem canonicalCayley_valency (q : ℕ) [Fact q.Prime] (hq : 137 < q)
    (hmod : q ≡ 1 [MOD 548]) : (canonicalCayley q hq hmod).valency = 138 :=
  cayley_valency q hq _

theorem canonicalCayley_order (q : ℕ) [Fact q.Prime] (hq : 137 < q)
    (hmod : q ≡ 1 [MOD 548]) :
    (canonicalCayley q hq hmod).order = q * (q^2 - 1) / 2 := cayley_order q hq _

/-- Actual original-route Cayley graphs indexed by the proved AP prime sequence. -/
noncomputable def sequenceGraph (j : ℕ) : Spectral.FiniteCayley := by
  letI : Fact (primeSequence j).Prime := ⟨(primeSequence_spec j).1⟩
  exact canonicalCayley (primeSequence j) (primeSequence_spec j).2.1
    (primeSequence_spec j).2.2

theorem sequenceGraph_valency (j : ℕ) : (sequenceGraph j).valency = 138 := by
  let : Fact (primeSequence j).Prime := ⟨(primeSequence_spec j).1⟩
  exact canonicalCayley_valency (primeSequence j) (primeSequence_spec j).2.1
    (primeSequence_spec j).2.2

theorem sequenceGraph_order (j : ℕ) : (sequenceGraph j).order = orderSequence j := by
  let : Fact (primeSequence j).Prime := ⟨(primeSequence_spec j).1⟩
  rw [orderSequence_eq]
  exact canonicalCayley_order (primeSequence j) (primeSequence_spec j).2.1
    (primeSequence_spec j).2.2

theorem sequenceGraph_order_strictMono : StrictMono (fun j => (sequenceGraph j).order) := by
  simpa only [sequenceGraph_order] using orderSequence_strictMono

theorem sequenceGraph_order_tendsto :
    Tendsto (fun j => ((sequenceGraph j).order : ℝ)) atTop atTop := by
  simpa only [sequenceGraph_order] using orderSequence_tendsto

theorem sequenceGraph_order_ratio_tendsto :
    Tendsto (fun j => ((sequenceGraph (j + 1)).order : ℝ) / (sequenceGraph j).order)
      atTop (𝓝 1) := by
  simpa only [sequenceGraph_order] using orderSequence_ratio_tendsto

/-- The exact original-route spectral theorem still to be proved. This is a
bound on the entire zero-sum subspace; an exception at the eigenvalue `-138`
would not suffice. No inhabitant of this proposition is asserted here. -/
def SequenceZeroSumBound : Prop :=
  ∀ j, (sequenceGraph j).HasZeroSumBound (2 * Real.sqrt 137)

/-- A separate, presently unproved generation statement for the actual
integer-quaternion images. It is not used as a substitute for a spectral bound. -/
def SequenceGenerates : Prop :=
  ∀ j, Subgroup.closure ((sequenceGraph j).generators : Set (sequenceGraph j).Vertex) = ⊤

/-- Once the remaining LPS zero-sum theorem is proved, all other fields of
the original spectral interface are supplied by the concrete construction. -/
noncomputable def smoothSpectralFamilyOfZeroSum (h : SequenceZeroSumBound) :
    Spectral.SmoothSpectralFamily where
  graph := sequenceGraph
  valency_eq := by intro j; exact sequenceGraph_valency j
  zeroSum_bound := by
    intro j f hf
    apply (h j f hf).trans
    apply mul_le_mul_of_nonneg_right
    · exact Spectral.ramanujanBound_le_spectralBound
    · exact Real.sqrt_nonneg _
  order_strictMono := sequenceGraph_order_strictMono
  order_tendsto := sequenceGraph_order_tendsto
  consecutive_ratio_tendsto := sequenceGraph_order_ratio_tendsto

theorem spectral_family_exists_of_zeroSum (h : SequenceZeroSumBound) :
    Nonempty Spectral.SmoothSpectralFamily := ⟨smoothSpectralFamilyOfZeroSum h⟩

end IntervalsTuran.OriginalProof.Section2.LPS
