module

public import IntervalsTuran.Analysis.GreedyApproximation
public import IntervalsTuran.Analysis.RecursiveValues
public import Mathlib.Data.Nat.Nth

/-!
# The infinite set selected by the paper's greedy construction

Author and maintainer: Xizhi Liu.
Source: Liu--Pikhurko, arXiv:2605.25914v1, proof of Theorem 1.4.

The accepted indices are defined by the strict lower-endpoint test in the
paper. We prove this set is infinite, identify finite greedy compositions
with prefixes of its increasing enumeration, and prove that the resulting
infinite recursive value equals the prescribed target.
-/

@[expose] public section

namespace IntervalsTuran.OriginalProof

open Filter Set Topology Analysis

noncomputable section

attribute [local instance] Classical.propDecidable

def greedyAccepted (ψ : ℕ → ℝ → ℝ) (μ y : ℝ) (n : ℕ) : Prop :=
  greedyPrefix ψ μ y n (ψ n μ) < y

/-- If all later indices are rejected, the greedy composition is constant. -/
theorem greedyPrefix_eq_of_no_later_acceptance
    (ψ : ℕ → ℝ → ℝ) (μ y : ℝ) (N : ℕ)
    (hN : ∀ n, N ≤ n → ¬ greedyAccepted ψ μ y n) :
    ∀ n, N ≤ n → greedyPrefix ψ μ y n = greedyPrefix ψ μ y N := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have hnot : ¬ greedyPrefix ψ μ y n (ψ n μ) < y := hN n hn
    rw [greedyPrefix_succ, ite_eq_right hnot]
    exact ih

/-- The paper's accepted index set really is infinite. -/
theorem greedyAccepted_infinite
    {ψ : ℕ → ℝ → ℝ} {μ y : ℝ} {ν : ℕ → ℝ}
    (hψmono : ∀ n, Monotone (ψ n))
    (hψlip : ∀ n, LipschitzWith 1 (ψ n))
    (hνμ : ∀ n, μ ≤ ν n) (hνlim : Tendsto ν atTop (𝓝 μ))
    (hrec : ∀ n, ν n = ψ n (ν (n + 1)))
    (hoverlap : ∀ n, ψ n μ ≤ ν (n + 1))
    (hμy : μ < y) (hyν : y ≤ ν 0) :
    {n | greedyAccepted ψ μ y n}.Infinite := by
  by_contra hfin
  have hf : {n | greedyAccepted ψ μ y n}.Finite := Set.not_infinite.mp hfin
  obtain ⟨B, hB⟩ := hf.bddAbove
  have hstop : ∀ n, B + 1 ≤ n → ¬ greedyAccepted ψ μ y n := by
    intro n hn hacc
    have := hB hacc
    omega
  have hevent : (fun n => greedyPrefix ψ μ y n μ) =ᶠ[atTop]
      fun _ => greedyPrefix ψ μ y (B + 1) μ := by
    filter_upwards [eventually_ge_atTop (B + 1)] with n hn
    rw [greedyPrefix_eq_of_no_later_acceptance ψ μ y (B + 1) hstop n hn]
  have hlim := greedyPrefix_tendsto hψmono hψlip hνμ hνlim hrec hoverlap hμy hyν
  have heq : y = greedyPrefix ψ μ y (B + 1) μ :=
    tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hevent.symm)
  have hlt := (greedyPrefix_invariant hψmono hrec hoverlap hμy hyν (B + 1)).1
  exact hlt.ne heq.symm

/-- Appending a last map to the finite prefix. -/
theorem prefixMap_snoc (S : RecursiveSystem) (b : ℕ → DensityInterval)
    (n : ℕ) (t : DensityInterval) :
    S.prefixMap b (n + 1) t = S.prefixMap b n (S.step (b n) t) := by
  rw [S.prefix_add b n 1 t]
  simp only [RecursiveSystem.prefix_succ, RecursiveSystem.prefix_zero, Nat.zero_add]

/-- Greedy prefixes are exactly the prefixes of the increasing enumeration of
the accepted set; `Nat.count` counts the indices accepted before stage `n`. -/
theorem greedyPrefix_eq_enumerated_prefix
    (S : RecursiveSystem) (b : ℕ → DensityInterval)
    (ψ : ℕ → ℝ → ℝ) (μ y : ℝ)
    (hstep : ∀ n (t : DensityInterval), (S.step (b n) t : ℝ) = ψ n t)
    (n : ℕ) (t : DensityInterval) :
    greedyPrefix ψ μ y n t =
      (S.prefixMap (b ∘ Nat.nth (greedyAccepted ψ μ y))
        (Nat.count (greedyAccepted ψ μ y) n) t : ℝ) := by
  classical
  induction n generalizing t with
  | zero => simp only [greedyPrefix_zero, id_eq, Nat.count_zero, RecursiveSystem.prefix_zero]
  | succ n ih =>
    rw [greedyPrefix_succ, Nat.count_succ]
    by_cases hn : greedyAccepted ψ μ y n
    · have hn' : greedyPrefix ψ μ y n (ψ n μ) < y := hn
      rw [ite_eq_left hn', ite_eq_left hn]
      change greedyPrefix ψ μ y n (ψ n t) = _
      rw [← hstep n t, ih, prefixMap_snoc]
      rw [Function.comp_apply, Nat.nth_count hn]
    · have hn' : ¬ greedyPrefix ψ μ y n (ψ n μ) < y := hn
      rw [ite_eq_right hn', ite_eq_right hn, Nat.add_zero]
      exact ih t

/-- Original infinite-set realization: the target is the value of the
recursive construction on an actual increasing subsequence of the supplied
side sequence. The baseline is the constant recursive value at `a`. -/
theorem exists_greedy_subsequence_value
    (S : RecursiveSystem) (a : DensityInterval) (b : ℕ → DensityInterval)
    (ψ : ℕ → ℝ → ℝ) (ν : ℕ → ℝ) (y : ℝ)
    (hstep : ∀ n (t : DensityInterval), (S.step (b n) t : ℝ) = ψ n t)
    (hψmono : ∀ n, Monotone (ψ n))
    (hψlip : ∀ n, LipschitzWith 1 (ψ n))
    (hab : ∀ n, a ≤ b n)
    (hνμ : ∀ n, (S.value (fun _ => a) : ℝ) ≤ ν n)
    (hνlim : Tendsto ν atTop (𝓝 (S.value (fun _ => a) : ℝ)))
    (hrec : ∀ n, ν n = ψ n (ν (n + 1)))
    (hoverlap : ∀ n, ψ n (S.value (fun _ => a)) ≤ ν (n + 1))
    (hμy : (S.value (fun _ => a) : ℝ) < y) (hyν : y ≤ ν 0) :
    ∃ A : ℕ → ℕ, StrictMono A ∧
      Set.range A = {n | greedyAccepted ψ (S.value (fun _ => a)) y n} ∧
      (S.value (b ∘ A) : ℝ) = y := by
  classical
  let μ : DensityInterval := S.value (fun _ => a)
  let P := greedyAccepted ψ μ y
  have hP : {n | P n}.Infinite :=
    greedyAccepted_infinite hψmono hψlip hνμ hνlim hrec hoverlap hμy hyν
  let A := Nat.nth P
  have hA : StrictMono A := Nat.nth_strictMono hP
  refine ⟨A, hA, Nat.range_nth_of_infinite hP, ?_⟩
  have hprefix (n : ℕ) (t : DensityInterval) :
      greedyPrefix ψ μ y (A n) t = (S.prefixMap (b ∘ A) n t : ℝ) := by
    rw [greedyPrefix_eq_enumerated_prefix S b ψ μ y hstep]
    change (S.prefixMap (b ∘ A) (Nat.count P (Nat.nth P n)) t : ℝ) = _
    rw [Nat.count_nth_of_infinite hP]
  have hlim : Tendsto (fun n => (S.prefixMap (b ∘ A) n μ : ℝ)) atTop (𝓝 y) := by
    have h := (greedyPrefix_tendsto hψmono hψlip hνμ hνlim hrec hoverlap hμy hyν).comp
      hA.tendsto_atTop
    change Tendsto (fun n => greedyPrefix ψ μ y (A n) μ) atTop (𝓝 y) at h
    simpa only [hprefix] using h
  apply le_antisymm
  · apply le_of_tendsto (S.tendsto_truncation_real (b ∘ A))
    apply Eventually.of_forall
    intro n
    have hlt := (greedyPrefix_invariant hψmono hrec hoverlap hμy hyν (A n)).1
    rw [hprefix] at hlt
    exact (show (S.truncation (b ∘ A) n : ℝ) ≤ (S.prefixMap (b ∘ A) n μ : ℝ)
      from S.prefix_monotone (b ∘ A) n bot_le).trans hlt.le
  · apply le_of_tendsto hlim
    apply Eventually.of_forall
    intro n
    have htail : μ ≤ S.value (fun i => (b ∘ A) (i + n)) :=
      S.value_parameter_mono (fun i => hab (A (i + n)))
    have hp := S.prefix_monotone (b ∘ A) n htail
    rw [← S.value_prefix] at hp
    exact hp

end
end IntervalsTuran.OriginalProof
