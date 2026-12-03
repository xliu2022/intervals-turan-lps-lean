module

public import IntervalsTuran.OriginalProof.Section4.GreedySet
public import IntervalsTuran.OriginalProof.Section4.AConfiguration
public import IntervalsTuran.OriginalProof.Section4.Endpoint
public import IntervalsTuran.Construction.PerturbedRecursion
public import IntervalsTuran.Analysis.TailOverlap

/-!
# The interval obtained from the paper's infinite A-configurations

The analytic overlap estimate is followed by the original infinite greedy
selection and by the actual A-configuration forbidden family. No Lagrangian-cap
realization or closure of the Turan spectrum is used in this proof.

Every point of `(μ,ν_N]` is realized by an increasing infinite subsequence of
the supplied finite side graphs. This also yields a nondegenerate closed
subinterval consisting entirely of A-configuration densities. The separate
baseline theorem uses an actual finite-graph limit to add `μ` itself and
therefore recover the full interval `[μ,ν_N]`.

As in the underlying clique modules, the natural parameter `m` denotes a
clique with `m+2` parts; the two distinguished parts are labelled `0` and `1`.
-/

@[expose] public section

namespace IntervalsTuran.OriginalProof.Section4

open Filter Set Topology Spectrum Analysis

noncomputable section

/-- The analytic tail-overlap conclusion, before any density realization. -/
theorem eventual_tail_overlap (m : ℕ) (a : DensityInterval) (b : ℕ → DensityInterval)
    (hgap : (a : ℝ) < cliqueRatioValue m a)
    (hab : ∀ n, a < b n) (_hanti : Antitone b)
    (hlim : Tendsto (fun n => (b n : ℝ)) atTop (𝓝 (a : ℝ)))
    (hratio : Tendsto (fun n => ((b n : ℝ) - a) / ((b (n + 1) : ℝ) - a))
      atTop (𝓝 1)) :
    ∀ᶠ n in atTop, cliqueStep m (cliqueRatioValue m a) (b n) ≤
      cliqueSequenceValue m (fun i => b (i + (n + 1))) := by
  let μ := cliqueRatioValue m a
  let ν : ℕ → ℝ := fun n => cliqueSequenceValue m (fun i => b (i + n))
  let ε : ℕ → ℝ := fun n => (b n : ℝ) - a
  have hε : ∀ n, 0 < ε n := fun n => sub_pos.mpr (hab n)
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    simpa only [sub_self] using hlim.sub (tendsto_const_nhds (x := (a : ℝ)))
  have hμ : 0 < μ := a.property.1.trans_lt hgap
  have hν : ∀ n, μ < ν n := fun n =>
    cliqueSequenceValue_gt_base m a (fun i => b (i + n)) hμ (fun i => hab (i + n))
  have hrec : ∀ n, ν n = cliqueStep m (ν (n + 1)) (b n) :=
    cliqueSequenceValue_shift_succ m b
  obtain ⟨z, hz, hq, -, hR, hzval, hzmax⟩ :=
    exists_nondegenerate_base_maximizer m a.property.1 hgap
  have hδ : ∀ n, 0 ≤ ν n - μ := fun n => sub_nonneg.mpr (hν n).le
  have hδrec (n : ℕ) : z 0 ^ 3 * (ν (n + 1) - μ) + z 1 ^ 3 * ε n ≤ ν n - μ := by
    have h := cliqueStep_lower_from_base_maximizer m hz hzval (ν (n + 1) - μ) (ε n)
    have ht : cliqueRatioValue m a + (ν (n + 1) - μ) = ν (n + 1) := by dsimp [μ]; ring
    have hb : (a : ℝ) + ε n = b n := by dsimp [ε]; ring
    rw [ht, hb, ← hrec n] at h
    dsimp only [μ] at *
    linarith
  have hright : Tendsto ε atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hεlim, Eventually.of_forall hε⟩
  have hs : Tendsto (fun n => (cliqueStep m μ (b n) - μ) / ε n)
      atTop (𝓝 (z 1 ^ 3)) := by
    have h := (cliqueStep_right_slope m hz hzval hzmax).comp hright
    have hb (n : ℕ) : (a : ℝ) + ε n = b n := by dsimp [ε]; ring
    simpa only [Function.comp_def, hb, μ] using h
  have h := eventually_lt_next_tail_of_ratio_limit hε hratio hq hR hδ hδrec hs
  filter_upwards [h] with n hn
  change cliqueStep m μ (b n) ≤ ν (n + 1)
  linarith

theorem finiteGraph_order_pos_of_lagrangian_pos (H : FiniteGraph 3)
    (hH : 0 < H.2.lagrangian) : 0 < H.1 := by
  rcases H with ⟨n, G⟩
  cases n with
  | zero =>
    have hz := G.lagrangian_of_isEmpty
    change 0 < G.lagrangian at hH
    rw [hz] at hH
    exact (lt_irrefl 0 hH).elim
  | succ n => exact Nat.zero_lt_succ n

/-- The full half-open interval is realized by actual A-configuration families
on strictly increasing subsequences of the original side-graph sequence. -/
theorem exists_aConfiguration_tail_interval
    (m : ℕ) (a : DensityInterval) (H : ℕ → FiniteGraph 3)
    (hgap : (a : ℝ) < cliqueRatioValue m a)
    (hab : ∀ n, (a : ℝ) < (H n).2.lagrangian)
    (hanti : Antitone (fun n => (H n).2.lagrangian))
    (hlim : Tendsto (fun n => (H n).2.lagrangian) atTop (𝓝 (a : ℝ)))
    (hratio : Tendsto (fun n => ((H n).2.lagrangian - a) /
      ((H (n + 1)).2.lagrangian - a)) atTop (𝓝 1)) :
    ∃ N : ℕ,
      cliqueRatioValue m a < cliqueSequenceValue m (configurationCoefficients H N) ∧
      ∀ y : ℝ, cliqueRatioValue m a < y →
        y ≤ cliqueSequenceValue m (configurationCoefficients H N) →
        ∃ A : ℕ → ℕ, StrictMono A ∧ (∀ i, N ≤ A i) ∧
          SetFamily.turanDensity (aConfigurationForbidden m (H ∘ A)) = y := by
  let b := configurationCoefficients H 0
  have hb (n : ℕ) : (b n : ℝ) = (H n).2.lagrangian := rfl
  have hab' : ∀ n, a < b n := hab
  have hanti' : Antitone b := hanti
  have hlim' : Tendsto (fun n => (b n : ℝ)) atTop (𝓝 (a : ℝ)) := hlim
  have hratio' : Tendsto (fun n => ((b n : ℝ) - a) / ((b (n + 1) : ℝ) - a))
      atTop (𝓝 1) := hratio
  let μ := cliqueRatioValue m a
  let ν : ℕ → ℝ := fun n => cliqueSequenceValue m (fun i => b (i + n))
  have hνeq (n : ℕ) : ν n = cliqueSequenceValue m (configurationCoefficients H n) := rfl
  have hμ : 0 < μ := a.property.1.trans_lt hgap
  have hν : ∀ n, μ < ν n := fun n =>
    cliqueSequenceValue_gt_base m a (fun i => b (i + n)) hμ (fun i => hab' (i + n))
  have hνlim : Tendsto ν atTop (𝓝 μ) :=
    cliqueSequenceValue_tails_tendsto m b a hanti' hlim'
  have hrec : ∀ n, ν n = cliqueStep m (ν (n + 1)) (b n) :=
    cliqueSequenceValue_shift_succ m b
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventual_tail_overlap m a b hgap hab' hanti' hlim' hratio')
  refine ⟨N, hν N, ?_⟩
  intro y hμy hyν
  let S := cliqueRecursiveSystem m
  let B : ℕ → DensityInterval := fun n => b (n + N)
  let ψ : ℕ → ℝ → ℝ := fun n t => cliqueStep m t (B n)
  let ν' : ℕ → ℝ := fun n => ν (n + N)
  have hconstant : (S.value (fun _ => a) : ℝ) = μ := cliqueSequenceValue_constant m a
  have hstep : ∀ n (t : DensityInterval), (S.step (B n) t : ℝ) = ψ n t := by
    intro n t
    exact cliqueRecursiveSystem_step m (B n) t
  have hB : ∀ n, a ≤ B n := fun n => (hab' (n + N)).le
  have hνμ' : ∀ n, (S.value (fun _ => a) : ℝ) ≤ ν' n := by
    intro n
    rw [hconstant]
    exact (hν (n + N)).le
  have hνlim' : Tendsto ν' atTop (𝓝 (S.value (fun _ => a) : ℝ)) := by
    rw [hconstant]
    exact hνlim.comp (tendsto_add_atTop_nat N)
  have hrec' : ∀ n, ν' n = ψ n (ν' (n + 1)) := by
    intro n
    simpa only [ν', ψ, B, Nat.add_right_comm] using hrec (n + N)
  have hoverlap : ∀ n, ψ n (S.value (fun _ => a)) ≤ ν' (n + 1) := by
    intro n
    rw [hconstant]
    simpa only [ν', ψ, B, ν, Nat.add_right_comm] using hN (n + N) (by omega)
  have hμy' : (S.value (fun _ => a) : ℝ) < y := by rwa [hconstant]
  have hyν' : y ≤ ν' 0 := by simpa only [ν', Nat.zero_add, hνeq] using hyν
  obtain ⟨A, hA, -, hvalue⟩ := exists_greedy_subsequence_value S a B ψ ν' y hstep
    (fun n => cliqueStep_monotone_input m (B n))
    (fun n => cliqueStep_lipschitz_input m (B n)) hB hνμ' hνlim' hrec' hoverlap hμy' hyν'
  let A' : ℕ → ℕ := fun n => A n + N
  have hA' : StrictMono A' := fun i j hij => Nat.add_lt_add_right (hA hij) N
  have hH : ∀ n, 0 < (H n).1 := fun n =>
    finiteGraph_order_pos_of_lagrangian_pos (H n) (a.property.1.trans_lt (hab n))
  refine ⟨A', hA', fun i => by dsimp [A']; omega, ?_⟩
  rw [aConfiguration_turanDensity_eq_subsequence m H hH A' hA']
  have hcoeff : configurationCoefficients (H ∘ A') 0 = B ∘ A := by
    funext i
    apply Subtype.ext
    rfl
  change ((cliqueRecursiveSystem m).value (configurationCoefficients (H ∘ A') 0) : ℝ) = y
  rw [hcoeff]
  exact hvalue

/-- A closed subinterval strictly inside the half-open interval requires no
separate realization of its baseline endpoint. -/
theorem exists_closed_aConfiguration_interval
    (m : ℕ) (a : DensityInterval) (H : ℕ → FiniteGraph 3)
    (hgap : (a : ℝ) < cliqueRatioValue m a)
    (hab : ∀ n, (a : ℝ) < (H n).2.lagrangian)
    (hanti : Antitone (fun n => (H n).2.lagrangian))
    (hlim : Tendsto (fun n => (H n).2.lagrangian) atTop (𝓝 (a : ℝ)))
    (hratio : Tendsto (fun n => ((H n).2.lagrangian - a) /
      ((H (n + 1)).2.lagrangian - a)) atTop (𝓝 1)) :
    ∃ u v : ℝ, u < v ∧ ∀ y ∈ Icc u v,
      ∃ A : ℕ → ℕ, StrictMono A ∧
        SetFamily.turanDensity (aConfigurationForbidden m (H ∘ A)) = y := by
  obtain ⟨N, hN, hrealize⟩ :=
    exists_aConfiguration_tail_interval m a H hgap hab hanti hlim hratio
  let μ := cliqueRatioValue m a
  let ν := cliqueSequenceValue m (configurationCoefficients H N)
  refine ⟨(μ + ν) / 2, ν, by change μ < ν at hN; linarith, ?_⟩
  intro y hy
  have hμy : μ < y := by change μ < ν at hN; linarith [hy.1]
  obtain ⟨A, hA, -, heq⟩ := hrealize y hμy hy.2
  exact ⟨A, hA, heq⟩

/-- The full interval, including the separately realized baseline, together
with positive-order finite Lagrangian witnesses for every point. Interior
witnesses are truncations of the actual selected infinite A-configuration;
the baseline witnesses are the diagonal constant-side templates. -/
theorem exists_full_interval_with_finite_witnesses
    (m : ℕ) (a : DensityInterval) (H : ℕ → FiniteGraph 3)
    (hgap : (a : ℝ) < cliqueRatioValue m a)
    (hab : ∀ n, (a : ℝ) < (H n).2.lagrangian)
    (hanti : Antitone (fun n => (H n).2.lagrangian))
    (hlim : Tendsto (fun n => (H n).2.lagrangian) atTop (𝓝 (a : ℝ)))
    (hratio : Tendsto (fun n => ((H n).2.lagrangian - a) /
      ((H (n + 1)).2.lagrangian - a)) atTop (𝓝 1)) :
    ∃ v : ℝ, cliqueRatioValue m a < v ∧
      Icc (cliqueRatioValue m a) v ⊆ turanSpectrum 3 ∧
      ∀ y ∈ Icc (cliqueRatioValue m a) v,
        ∃ T : ℕ → FiniteGraph 3, (∀ n, 0 < (T n).1) ∧
          Tendsto (fun n => (T n).2.lagrangian) atTop (𝓝 y) := by
  obtain ⟨N, hN, hrealize⟩ :=
    exists_aConfiguration_tail_interval m a H hgap hab hanti hlim hratio
  have hH : ∀ n, 0 < (H n).1 := fun n =>
    finiteGraph_order_pos_of_lagrangian_pos (H n) (a.property.1.trans_lt (hab n))
  refine ⟨cliqueSequenceValue m (configurationCoefficients H N), hN, ?_, ?_⟩
  · intro y hy
    rcases eq_or_lt_of_le hy.1 with heq | hlt
    · rw [← heq]
      exact baseline_mem_turanSpectrum_of_side_sequence m H hH a (fun n => (hab n).le) hlim
    · obtain ⟨A, -, -, heq⟩ := hrealize y hlt hy.2
      exact ⟨aConfigurationForbidden m (H ∘ A), heq⟩
  · intro y hy
    rcases eq_or_lt_of_le hy.1 with heq | hlt
    · refine ⟨endpointTemplate m H, endpointTemplate_pos m H hH, ?_⟩
      rw [← heq]
      exact endpointTemplate_lagrangian_tendsto m H hH a (fun n => (hab n).le) hlim
    · obtain ⟨A, hA, -, hπ⟩ := hrealize y hlt hy.2
      have hHA : ∀ i, 0 < ((H ∘ A) i).1 := fun i => hH (A i)
      have hvalue : configurationValue m (H ∘ A) = y :=
        (aConfiguration_turanDensity_eq_subsequence m H hH A hA).symm.trans hπ
      refine ⟨configurationTemplate m (H ∘ A) 0,
        configurationTemplate_pos m (H ∘ A) hHA 0, ?_⟩
      rw [← hvalue]
      exact configurationTemplate_lagrangian_tendsto m (H ∘ A) hHA

/-- Theorem 4.1's full nondegenerate interval, realized by actual
A-configuration families in the interior and the proven limit theorem at its
baseline endpoint. -/
theorem theorem_4_1_of_sequence
    (m : ℕ) {a : ℝ} (ha : 0 ≤ a)
    (hgap : a < cliqueRatioValue m a) (H : ℕ → FiniteGraph 3)
    (hab : ∀ n, a < (H n).2.lagrangian)
    (hanti : Antitone (fun n => (H n).2.lagrangian))
    (hlim : Tendsto (fun n => (H n).2.lagrangian) atTop (𝓝 a))
    (hratio : Tendsto (fun n => ((H n).2.lagrangian - a) /
      ((H (n + 1)).2.lagrangian - a)) atTop (𝓝 1)) :
    ∃ u v : ℝ, u < v ∧ Icc u v ⊆ turanSpectrum 3 := by
  let a' : DensityInterval := ⟨a, ha, (hab 0).le.trans (H 0).2.lagrangian_le_one⟩
  obtain ⟨v, hv, hI, -⟩ :=
    exists_full_interval_with_finite_witnesses m a' H hgap hab hanti hlim hratio
  exact ⟨cliqueRatioValue m a, v, hv, hI⟩

end

end IntervalsTuran.OriginalProof.Section4
