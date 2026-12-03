module

public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic

/-!
# The tail-envelope extraction in Lemma 3.8

This module follows the proof printed in the paper: take tail suprema of the
two error sequences, add the positive floor `1/(i+1)^2`, and select the first
index at which the scale has grown by `1 + sqrt η`. Minimality bounds the
overshoot; the square-root scale dominates the errors and forces eventual
strict decrease. The final finite prefix is discarded.

It does not use the record-minimum proof in `Analysis.SmoothSubsequence`.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace IntervalsTuran.OriginalProof.Section3

noncomputable section

def tailSup (u : ℕ → ℝ) (n : ℕ) : ℝ := sSup (u '' Ici n)

theorem le_tailSup {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0))
    {n j : ℕ} (hnj : n ≤ j) : u j ≤ tailSup u n := by
  apply le_csSup
  · exact hu.bddAbove_range.mono (image_subset_range _ _)
  · exact mem_image_of_mem u hnj

theorem tailSup_nonneg {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0))
    (hpos : ∀ j, 0 ≤ u j) (n : ℕ) : 0 ≤ tailSup u n :=
  (hpos n).trans (le_tailSup hu le_rfl)

theorem tailSup_tendsto {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0))
    (hpos : ∀ j, 0 ≤ u j) : Tendsto (tailSup u) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hu.eventually (gt_mem_nhds (half_pos hε)))
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tailSup_nonneg hu hpos n)]
  have hb : tailSup u n ≤ ε / 2 := by
    apply csSup_le ⟨u n, mem_image_of_mem u le_rfl⟩
    rintro _ ⟨j, hj, rfl⟩
    exact (hN j (hn.trans hj)).le
  exact hb.trans_lt (half_lt_self hε)

/-- The paper's `η_i`, with the indices shifted to start at zero. -/
def extractionError (ε m : ℕ → ℝ) (i n : ℕ) : ℝ :=
  max (tailSup (fun j => |ε j|) n)
    (max (tailSup (fun j => |m (j + 1) / m j - 1|) n)
      (1 / ((i : ℝ) + 1) ^ 2))

theorem extractionError_pos (ε m : ℕ → ℝ) (i n : ℕ) :
    0 < extractionError ε m i n := by
  have hp : (0 : ℝ) < 1 / ((i : ℝ) + 1) ^ 2 := by positivity
  exact hp.trans_le ((le_max_right _ _).trans (le_max_right _ _))

theorem extractionError_bounds {ε m : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0))
    (hm : Tendsto (fun j => m (j + 1) / m j) atTop (𝓝 1))
    (i : ℕ) {n j : ℕ} (hnj : n ≤ j) :
    |ε j| ≤ extractionError ε m i n ∧
      |m (j + 1) / m j - 1| ≤ extractionError ε m i n := by
  have heabs : Tendsto (fun j => |ε j|) atTop (𝓝 0) := by
    simpa using hε.abs
  have hmabs : Tendsto (fun j => |m (j + 1) / m j - 1|) atTop (𝓝 0) := by
    simpa using (hm.sub (tendsto_const_nhds (x := (1 : ℝ)))).abs
  exact ⟨(le_tailSup heabs hnj).trans (le_max_left _ _),
    (le_tailSup hmabs hnj).trans ((le_max_left _ _).trans (le_max_right _ _))⟩

theorem extractionError_tendsto {ε m : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0))
    (hm : Tendsto (fun j => m (j + 1) / m j) atTop (𝓝 1))
    {j : ℕ → ℕ} (hj : StrictMono j) :
    Tendsto (fun i => extractionError ε m i (j i)) atTop (𝓝 0) := by
  have heabs : Tendsto (fun n => |ε n|) atTop (𝓝 0) := by simpa using hε.abs
  have hmabs : Tendsto (fun n => |m (n + 1) / m n - 1|) atTop (𝓝 0) := by
    simpa using (hm.sub (tendsto_const_nhds (x := (1 : ℝ)))).abs
  have hte := (tailSup_tendsto heabs (fun _ => abs_nonneg _)).comp hj.tendsto_atTop
  have htm := (tailSup_tendsto hmabs (fun _ => abs_nonneg _)).comp hj.tendsto_atTop
  have hinv : Tendsto (fun i : ℕ => ((i : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hfloor : Tendsto (fun i : ℕ => 1 / ((i : ℝ) + 1) ^ 2) atTop (𝓝 0) := by
    simpa only [one_div, inv_pow, zero_pow (by decide : 2 ≠ 0)] using hinv.pow 2
  simpa only [extractionError, Function.comp_def, max_self] using hte.max (htm.max hfloor)

/-- The precise tail-envelope version of Lemma 3.8. Positive real scales are
enough for the proof, so in particular it applies to increasing integer orders. -/
theorem lemma_3_8 {a m : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hmpos : ∀ n, 0 < m n) (hmtop : Tendsto m atTop atTop)
    (hscaled : Tendsto (fun n => m n * a n) atTop (𝓝 c))
    (hmratio : Tendsto (fun n => m (n + 1) / m n) atTop (𝓝 1)) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ StrictAnti (a ∘ j) ∧
      (∀ n, 0 < a (j n)) ∧
      Tendsto (fun n => m (j (n + 1)) / m (j n)) atTop (𝓝 1) ∧
      Tendsto (fun n => a (j n) / a (j (n + 1))) atTop (𝓝 1) := by
  classical
  let ε : ℕ → ℝ := fun n => m n * a n - c
  have hε : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε, sub_self] using hscaled.sub (tendsto_const_nhds (x := c))
  have ha (n : ℕ) : a n = (c + ε n) / m n := by
    dsimp only [ε]
    field_simp [ne_of_gt (hmpos n)]
    ring
  have hex (i n : ℕ) : ∃ l : ℕ, n < l ∧
      (1 + Real.sqrt (extractionError ε m i n)) * m n ≤ m l := by
    obtain ⟨l, hl⟩ := ((hmtop.eventually (eventually_ge_atTop
      ((1 + Real.sqrt (extractionError ε m i n)) * m n))).and
        (eventually_gt_atTop n)).exists
    exact ⟨l, hl.2, hl.1⟩
  let next (i n : ℕ) : ℕ := Nat.find (hex i n)
  have hnext (i n : ℕ) : n < next i n ∧
      (1 + Real.sqrt (extractionError ε m i n)) * m n ≤ m (next i n) :=
    Nat.find_spec (hex i n)
  have hminimal (i n l : ℕ) (hl : l < next i n) :
      ¬ (n < l ∧ (1 + Real.sqrt (extractionError ε m i n)) * m n ≤ m l) :=
    Nat.find_min (hex i n) hl
  let j : ℕ → ℕ := fun i => Nat.rec 0 (fun i n => next i n) i
  have hjstep (i : ℕ) : j (i + 1) = next i (j i) := rfl
  have hj : StrictMono j := by
    apply strictMono_nat_of_lt_succ
    intro i
    rw [hjstep]
    exact (hnext i (j i)).1
  let η : ℕ → ℝ := fun i => extractionError ε m i (j i)
  have hηpos (i : ℕ) : 0 < η i := extractionError_pos ε m i (j i)
  have hη : Tendsto η atTop (𝓝 0) := extractionError_tendsto hε hmratio hj
  have hsqrt : Tendsto (fun i => Real.sqrt (η i)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero] using hη.sqrt
  have hcross (i : ℕ) : (1 + Real.sqrt (η i)) * m (j i) ≤ m (j (i + 1)) := by
    rw [hjstep]
    exact (hnext i (j i)).2
  have hprev (i : ℕ) : m (j (i + 1) - 1) < (1 + Real.sqrt (η i)) * m (j i) := by
    have hji : j i < j (i + 1) := hj (Nat.lt_succ_self i)
    have hθ := Real.sqrt_pos_of_pos (hηpos i)
    rcases eq_or_ne (j (i + 1) - 1) (j i) with heq | heq
    · rw [heq]
      nlinarith only [hmpos (j i), hθ]
    · have hlt : j i < j (i + 1) - 1 := by omega
      have hp : j (i + 1) - 1 < next i (j i) := by rw [← hjstep]; omega
      apply lt_of_not_ge
      intro h
      have hmin := hminimal i (j i) (j (i + 1) - 1) hp
      exact hmin ⟨hlt, h⟩
  have hratio_bounds (i : ℕ) :
      1 + Real.sqrt (η i) ≤ m (j (i + 1)) / m (j i) ∧
      m (j (i + 1)) / m (j i) ≤ (1 + Real.sqrt (η i)) * (1 + η i) := by
    constructor
    · exact (le_div_iff₀ (hmpos (j i))).mpr (hcross i)
    · have hji : j i < j (i + 1) := hj (Nat.lt_succ_self i)
      have hp : j i ≤ j (i + 1) - 1 := by omega
      have hstep := (extractionError_bounds hε hmratio i hp).2
      have hpos : 1 ≤ j (i + 1) := by omega
      rw [Nat.sub_add_cancel hpos] at hstep
      have hs : m (j (i + 1)) / m (j (i + 1) - 1) ≤ 1 + η i := by
        have h := (abs_le.mp hstep).2
        change _ ≤ extractionError ε m i (j i) at h
        dsimp only [η]
        linarith only [h]
      have hmul := (div_le_iff₀ (hmpos (j (i + 1) - 1))).mp hs
      have hηone : 0 ≤ 1 + η i := by linarith [hηpos i]
      have hu := hmul.trans
        (mul_le_mul_of_nonneg_left (hprev i).le hηone)
      apply (div_le_iff₀ (hmpos (j i))).mpr
      nlinarith only [hu]
  have hjratio : Tendsto (fun i => m (j (i + 1)) / m (j i)) atTop (𝓝 1) := by
    have hl := (tendsto_const_nhds (x := (1 : ℝ))).add hsqrt
    have hu := hl.mul ((tendsto_const_nhds (x := (1 : ℝ))).add hη)
    simp only [add_zero, mul_one] at hl hu
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu
      (fun i => (hratio_bounds i).1) (fun i => (hratio_bounds i).2)
  have hsmall : ∀ᶠ i in atTop, 2 * Real.sqrt (η i) + η i < c := by
    have h := (hsqrt.const_mul 2).add hη
    simp only [mul_zero, add_zero] at h
    exact h.eventually (gt_mem_nhds hc)
  have hdecrease : ∀ᶠ i in atTop, a (j (i + 1)) < a (j i) ∧ 0 < a (j i) := by
    filter_upwards [hsmall] with i hi
    have hθ := Real.sqrt_pos_of_pos (hηpos i)
    have hsquare := Real.sq_sqrt (hηpos i).le
    have he₀ := (extractionError_bounds hε hmratio i (le_refl (j i))).1
    have he₁ := (extractionError_bounds hε hmratio i (hj (Nat.lt_succ_self i)).le).1
    change |ε (j i)| ≤ η i at he₀
    change |ε (j (i + 1))| ≤ η i at he₁
    have hnumpos : 0 < c - η i := by linarith only [hi, hθ]
    have hstrict : (c + η i) / (1 + Real.sqrt (η i)) < c - η i := by
      apply (div_lt_iff₀ (by linarith only [hθ] : 0 < 1 + Real.sqrt (η i))).mpr
      have hmul := mul_lt_mul_of_pos_right hi hθ
      nlinarith only [hmul, hsquare]
    have hlo : (c - η i) / m (j i) ≤ a (j i) := by
      rw [ha]
      exact div_le_div_of_nonneg_right
        (by linarith only [(abs_le.mp he₀).1]) (hmpos (j i)).le
    have hupper : a (j (i + 1)) ≤
        ((c + η i) / (1 + Real.sqrt (η i))) / m (j i) := by
      rw [ha]
      calc
        _ ≤ (c + η i) / m (j (i + 1)) :=
          div_le_div_of_nonneg_right (add_le_add (le_refl c) (abs_le.mp he₁).2)
            (hmpos (j (i + 1))).le
        _ ≤ (c + η i) / ((1 + Real.sqrt (η i)) * m (j i)) :=
          div_le_div_of_nonneg_left (by linarith only [hc, hηpos i])
            (mul_pos (by linarith only [hθ]) (hmpos (j i))) (hcross i)
        _ = _ := by rw [div_div]
    exact ⟨hupper.trans_lt ((div_lt_div_of_pos_right hstrict (hmpos (j i))).trans_le hlo),
      (div_pos hnumpos (hmpos (j i))).trans_le hlo⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hdecrease
  let J : ℕ → ℕ := fun n => j (n + N)
  have hJ : StrictMono J := fun a b hab => hj (Nat.add_lt_add_right hab N)
  have hJpos (n : ℕ) : 0 < a (J n) := (hN (n + N) (by omega)).2
  have hJanti : StrictAnti (a ∘ J) := by
    apply strictAnti_nat_of_succ_lt
    intro n
    simpa only [Function.comp_apply, J, Nat.add_right_comm] using
      (hN (n + N) (by omega)).1
  have hJratio : Tendsto (fun n => m (J (n + 1)) / m (J n)) atTop (𝓝 1) := by
    simpa only [J, Function.comp_def, Nat.add_right_comm] using
      hjratio.comp (tendsto_add_atTop_nat N)
  have hprod := hscaled.comp hJ.tendsto_atTop
  have hprodNext := hprod.comp (tendsto_add_atTop_nat 1)
  have hrat := (hprod.div hprodNext (ne_of_gt hc)).mul hJratio
  simp only [div_self (ne_of_gt hc), one_mul] at hrat
  refine ⟨J, hJ, hJanti, hJpos, hJratio, ?_⟩
  apply hrat.congr'
  exact Eventually.of_forall fun n => by
    dsimp only [Function.comp_def, Pi.div_apply]
    field_simp [ne_of_gt (hmpos (J n)), ne_of_gt (hmpos (J (n + 1))),
      ne_of_gt (hJpos (n + 1))]

end

end IntervalsTuran.OriginalProof.Section3
