/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.LPSFamily
public import Mathlib.Algebra.Group.Subgroup.Lattice

/-!
# Generation from the entire zero-sum Cayley norm bound

For a proper subgroup containing every generator, its centered indicator
is a nonzero zero-sum function fixed by every generator translation. The
adjacency operator therefore multiplies it by the valency. A zero-sum
operator bound strictly below the valency rules this out.

Consequently the remaining full zero-sum spectral theorem for the concrete
LPS sequence also implies that its generators generate PSL2. Generation is
not a second independent premise. The spectral theorem itself remains an
explicit hypothesis of the final implication below.
-/

@[expose] public section

open scoped BigOperators

namespace IntervalsTuran.Spectral.FiniteCayley

noncomputable section

theorem l2Norm_const_mul_nonneg (G : FiniteCayley) (c : ℝ) (hc : 0 ≤ c)
    (f : G.Vertex → ℝ) :
    G.l2Norm (fun u => c * f u) = c * G.l2Norm f := by
  unfold l2Norm
  simp_rw [mul_pow]
  rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

theorem l2Norm_pos_of_exists_ne_zero (G : FiniteCayley) (f : G.Vertex → ℝ)
    (hf : ∃ u, f u ≠ 0) : 0 < G.l2Norm f := by
  obtain ⟨u, hu⟩ := hf
  apply Real.sqrt_pos.mpr
  exact (sq_pos_of_ne_zero hu).trans_le
    (Finset.single_le_sum (fun v _ => sq_nonneg (f v)) (Finset.mem_univ u))

/-- A strict norm bound on the entire zero-sum space implies that the
specified generators generate the whole finite group. -/
theorem closure_generators_eq_top_of_zeroSum (G : FiniteCayley) {θ : ℝ}
    (hbound : G.HasZeroSumBound θ) (hθ : θ < (G.valency : ℝ)) :
    Subgroup.closure (G.generators : Set G.Vertex) = ⊤ := by
  classical
  apply (Subgroup.eq_top_iff' _).mpr
  intro u
  by_contra hu
  let H : Subgroup G.Vertex := Subgroup.closure (G.generators : Set G.Vertex)
  let f : G.Vertex → ℝ := fun v => if v ∈ H then 1 else 0
  have hsH (s : G.Vertex) (hs : s ∈ G.generators) : s ∈ H :=
    Subgroup.subset_closure hs
  have hinvariant (v s : G.Vertex) (hs : s ∈ G.generators) :
      G.centered f (v * s) = G.centered f v := by
    change (if v * s ∈ H then (1 : ℝ) else 0) - G.mean f =
      (if v ∈ H then (1 : ℝ) else 0) - G.mean f
    rw [H.mul_mem_cancel_right (hsH s hs)]
  have heigen : G.adjacency (G.centered f) =
      fun v => (G.valency : ℝ) * G.centered f v := by
    funext v
    unfold adjacency
    calc
      _ = ∑ s ∈ G.generators, G.centered f v :=
        Finset.sum_congr rfl (fun s hs => hinvariant v s hs)
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, valency]
  have hf : ∃ v, G.centered f v ≠ 0 := by
    by_cases h1 : G.centered f 1 = 0
    · refine ⟨u, ?_⟩
      intro hz
      have hf1 : f 1 = 1 := by simp [f]
      have hfu : f u = 0 := by simp only [f, if_neg (show u ∉ H from hu)]
      change f 1 - G.mean f = 0 at h1
      change f u - G.mean f = 0 at hz
      rw [hf1] at h1
      rw [hfu] at hz
      linarith
    · exact ⟨1, h1⟩
  have hnorm : 0 < G.l2Norm (G.centered f) := G.l2Norm_pos_of_exists_ne_zero _ hf
  have hb := hbound (G.centered f) (G.sum_centered f)
  rw [heigen, G.l2Norm_const_mul_nonneg _ (Nat.cast_nonneg _)] at hb
  exact (not_le_of_gt (mul_lt_mul_of_pos_right hθ hnorm)) hb

end

end IntervalsTuran.Spectral.FiniteCayley

namespace IntervalsTuran.OriginalProof.Section2.LPS

theorem ramanujanBound_lt_valency : 2 * Real.sqrt (137 : ℝ) < 138 := by
  have h := Spectral.ramanujanBound_le_spectralBound
  norm_num [Spectral.auxiliaryPrime, Spectral.spectralBound] at h
  linarith

/-- The still-unproved full zero-sum spectral estimate already entails
connectedness/generation for every member of the actual LPS sequence. -/
theorem sequenceGenerates_of_zeroSum (h : SequenceZeroSumBound) : SequenceGenerates := by
  intro j
  apply (sequenceGraph j).closure_generators_eq_top_of_zeroSum (h j)
  rw [sequenceGraph_valency]
  exact ramanujanBound_lt_valency

end IntervalsTuran.OriginalProof.Section2.LPS
