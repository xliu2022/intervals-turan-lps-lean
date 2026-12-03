module

public import IntervalsTuran.OriginalProof.Section3.Perturbation
public import IntervalsTuran.Construction.CompleteJoinCubic
public import IntervalsTuran.Spectral.GadgetScaling

/-!
# Proposition 3.6 by the original maximum-point and perturbation argument

The input is the original degree-138 Cayley graph, with its three-link gadget
`z = x*s*y`. The outer graph is the complete join of thirty copies. We first
bound the masses of an actual maximizing probability vector, use their smallness
to replace square sums by their Cauchy lower bounds, and finally apply the
compact perturbation theorem from Lemma 3.7.

No exact formula for the outer Lagrangian is used. In particular this module
does not import `Construction.OuterGraph`, `Construction.OuterSequence`, or any
MGG / weak-expander construction. The first-order conclusion is proved by the
same lower and upper bounds as equations (3.8)--(3.10) of the paper.
-/

@[expose] public section

open scoped BigOperators Topology
open Filter Set

namespace IntervalsTuran.OriginalProof.Section3

open Spectral

noncomputable section

abbrev OuterVertex (G : FiniteCayley) := Fin 30 × (Fin 3 × G.Vertex)

/-- Construction 3.5, on the original tripartite Cayley gadget. -/
def outerGraph (G : FiniteCayley) : RGraph (OuterVertex G) 3 :=
  G.tripartiteGraph.completeJoin (Fin 30)

/-- The paper's `m_j`, not the order of the outer graph. -/
def gadgetOrder (G : FiniteCayley) : ℝ := 3 * (G.order : ℝ)

theorem gadgetOrder_pos (G : FiniteCayley) : 0 < gadgetOrder G := by
  have hn : (0 : ℝ) < G.order := by exact_mod_cast G.order_pos
  exact mul_pos (by norm_num) hn

def partMass (G : FiniteCayley) (x : OuterVertex G → ℝ) (i : Fin 30) : ℝ :=
  ∑ v, x (i, v)

def partSquare (G : FiniteCayley) (x : OuterVertex G → ℝ) (i : Fin 30) : ℝ :=
  ∑ v, x (i, v) ^ 2

def partPolynomial (G : FiniteCayley) (x : OuterVertex G → ℝ) (i : Fin 30) : ℝ :=
  6 * G.tripartiteGraph.edgePolynomial (fun v => x (i, v))

theorem partMass_probability (G : FiniteCayley) (x : OuterVertex G → ℝ)
    (hx : ProbabilityWeights x) : ProbabilityWeights (partMass G x) := by
  refine ⟨fun i => Finset.sum_nonneg (fun v _ => hx.1 (i, v)), ?_⟩
  simpa only [partMass, Fintype.sum_prod_type] using hx.2

/-- Equation (3.6), written with raw square masses to include zero-mass parts. -/
theorem outerGraph_polynomial (G : FiniteCayley) (x : OuterVertex G → ℝ)
    (hx : ProbabilityWeights x) :
    6 * (outerGraph G).edgePolynomial x =
      Construction.rawOuter (partMass G x) (partSquare G x) (partPolynomial G x) := by
  rw [outerGraph, G.tripartiteGraph.completeJoin_three_polynomial x hx]
  rfl

theorem outer_uniform_probability (G : FiniteCayley) :
    ProbabilityWeights (fun _ : OuterVertex G => (30 * gadgetOrder G)⁻¹) := by
  have hcard : (Fintype.card (OuterVertex G) : ℝ) = 30 * gadgetOrder G := by
    simp [OuterVertex, gadgetOrder, FiniteCayley.order]
  simpa only [hcard] using (probabilityWeights_uniform (V := OuterVertex G))

/-- Equation (3.8), obtained by evaluating the actual graph at uniform weights. -/
theorem outer_uniform_evaluation (G : FiniteCayley) (hdegree : G.valency = degree) :
    6 * (outerGraph G).edgePolynomial (fun _ => (30 * gadgetOrder G)⁻¹) =
      limitValue + firstOrderCoefficient / gadgetOrder G := by
  rw [outerGraph, G.tripartiteGraph.completeJoin_three_polynomial _
    (outer_uniform_probability G)]
  simp only [G.tripartiteGraph.edgePolynomial_uniform, G.tripartiteGraph_edge_card,
    Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, hdegree, degree, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  change 1 - (30 : ℝ) * ((3 * (G.order : ℝ)) * (30 * gadgetOrder G)⁻¹) ^ 3 -
      3 * (30 * ((1 - (3 * (G.order : ℝ)) * (30 * gadgetOrder G)⁻¹) *
        ((3 * (G.order : ℝ)) * ((30 * gadgetOrder G)⁻¹) ^ 2))) +
      30 * (6 * (138 * (G.order : ℝ) ^ 2 * ((30 * gadgetOrder G)⁻¹) ^ 3)) = _
  unfold gadgetOrder limitValue firstOrderCoefficient
  field_simp [G.order_real_ne_zero]
  ring

theorem outer_lagrangian_lower (G : FiniteCayley) (hdegree : G.valency = degree) :
    limitValue + firstOrderCoefficient / gadgetOrder G ≤ (outerGraph G).lagrangian := by
  rw [← outer_uniform_evaluation G hdegree]
  have h := (outerGraph G).normalizedPolynomial_le_lagrangian _ (outer_uniform_probability G)
  norm_num only [Nat.factorial] at h
  exact h

theorem outer_lagrangian_gt (G : FiniteCayley) (hdegree : G.valency = degree) :
    limitValue < (outerGraph G).lagrangian :=
  (lt_add_of_pos_right _ (div_pos firstOrderCoefficient_pos (gadgetOrder_pos G))).trans_le
    (outer_lagrangian_lower G hdegree)

/-- At an actual maximizer, the coarse tripartite estimate gives the paper's
quantitative mass bound before any spectral substitution is made. -/
theorem maximizer_sumCubes_le (G : FiniteCayley) (hdegree : G.valency = degree)
    (x : OuterVertex G → ℝ) (hx : ProbabilityWeights x)
    (hmax : 6 * (outerGraph G).edgePolynomial x = (outerGraph G).lagrangian) :
    Construction.sumCubes (partMass G x) ≤
      (9 / 7) * (1 / 900 - firstOrderCoefficient / gadgetOrder G) := by
  have hcoarse := Construction.rawOuter_coarse_le
    (partMass G x) (partSquare G x) (partPolynomial G x) (partMass_probability G x hx)
    (fun i => Finset.sum_nonneg (fun v _ => sq_nonneg (x (i, v))))
    (fun i => G.tripartiteGraph_raw_coarse_le (fun v => x (i, v))
      (fun v => hx.1 (i, v)))
  rw [← outerGraph_polynomial G x hx, hmax] at hcoarse
  have hlo := outer_lagrangian_lower G hdegree
  norm_num only [limitValue] at hlo
  linarith only [hlo, hcoarse]

theorem maximizer_mass_cube_le (G : FiniteCayley) (hdegree : G.valency = degree)
    (x : OuterVertex G → ℝ) (hx : ProbabilityWeights x)
    (hmax : 6 * (outerGraph G).edgePolynomial x = (outerGraph G).lagrangian)
    (i : Fin 30) : (partMass G x i) ^ 3 ≤ 1 / 700 := by
  have hsum := maximizer_sumCubes_le G hdegree x hx hmax
  have hterm : (partMass G x i) ^ 3 ≤ Construction.sumCubes (partMass G x) :=
    Finset.single_le_sum
      (fun j _ => pow_nonneg ((partMass_probability G x hx).1 j) 3) (Finset.mem_univ i)
  have hc := div_pos firstOrderCoefficient_pos (gadgetOrder_pos G)
  linarith only [hsum, hterm, hc]

/-- The sign that permits replacing `r_i` by `1/m_j` in equation (3.7). -/
theorem maximizer_coefficient_neg (G : FiniteCayley) (hdegree : G.valency = degree)
    (x : OuterVertex G → ℝ) (hx : ProbabilityWeights x)
    (hmax : 6 * (outerGraph G).edgePolynomial x = (outerGraph G).lagrangian)
    (i : Fin 30) : (spectralBound + 3) * partMass G x i - 3 < 0 :=
  Construction.coefficient_neg_of_cube_le ((partMass_probability G x hx).1 i)
    (maximizer_mass_cube_le G hdegree x hx hmax i)

/-- Equation (3.9) at a maximizing vector, obtained from the original gadget's
spectral estimate and the negative coefficient established above. -/
theorem maximizer_spectral_reduction (G : FiniteCayley) (hdegree : G.valency = degree)
    (hbound : G.HasZeroSumBound spectralBound)
    (x : OuterVertex G → ℝ) (hx : ProbabilityWeights x)
    (hmax : 6 * (outerGraph G).edgePolynomial x = (outerGraph G).lagrangian) :
    6 * (outerGraph G).edgePolynomial x ≤
      Construction.reducedOuter (gadgetOrder G) (partMass G x) := by
  rw [outerGraph_polynomial G x hx]
  exact Construction.rawOuter_le_reduced (gadgetOrder G)
    (partMass G x) (partSquare G x) (partPolynomial G x)
    (fun i => G.tripartiteGraph_square_mass_le (fun v => x (i, v)))
    (fun i => G.tripartiteGraph_raw_fixed_spectral_le hdegree hbound
      (fun v => x (i, v)) (fun v => hx.1 (i, v)))
    (fun i => (maximizer_coefficient_neg G hdegree x hx hmax i).le)

theorem outer_lagrangian_le_upperEnvelope (G : FiniteCayley)
    (hdegree : G.valency = degree) (hbound : G.HasZeroSumBound spectralBound) :
    (outerGraph G).lagrangian ≤ upperEnvelope (gadgetOrder G) := by
  obtain ⟨x, hx, hmax⟩ := (outerGraph G).exists_lagrangian_maximizer
  norm_num only [Nat.factorial] at hmax
  rw [← hmax]
  exact (maximizer_spectral_reduction G hdegree hbound x hx hmax).trans
    (reducedOuter_le_upperEnvelope (gadgetOrder G) _ (partMass_probability G x hx))

/-- Proposition 3.6 as a first-order limit. The graph sequence and original
degree/spectral bounds are inputs; only divergence of its orders is needed. -/
theorem proposition_3_6_of_sequence (G : ℕ → FiniteCayley)
    (hdegree : ∀ j, (G j).valency = degree)
    (hbound : ∀ j, (G j).HasZeroSumBound spectralBound)
    (horder : Tendsto (fun j => ((G j).order : ℝ)) atTop atTop) :
    Tendsto (fun j => gadgetOrder (G j) * ((outerGraph (G j)).lagrangian - limitValue))
      atTop (𝓝 firstOrderCoefficient) := by
  have hm : Tendsto (fun j => gadgetOrder (G j)) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) horder
  have hu := upperEnvelope_scaled_limit (fun j => gadgetOrder_pos (G j)) hm
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
  · intro j
    have hlo := outer_lagrangian_lower (G j) (hdegree j)
    have hdiv : firstOrderCoefficient / gadgetOrder (G j) ≤
        (outerGraph (G j)).lagrangian - limitValue := by linarith only [hlo]
    have h := (div_le_iff₀ (gadgetOrder_pos (G j))).mp hdiv
    simpa only [mul_comm] using h
  · intro j
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub_right (outer_lagrangian_le_upperEnvelope (G j) (hdegree j) (hbound j)) _)
      (gadgetOrder_pos (G j)).le

theorem proposition_3_6 (F : SmoothSpectralFamily) :
    Tendsto (fun j => gadgetOrder (F.graph j) *
      ((outerGraph (F.graph j)).lagrangian - limitValue))
      atTop (𝓝 firstOrderCoefficient) :=
  proposition_3_6_of_sequence F.graph F.valency_eq F.zeroSum_bound F.order_tendsto

/-- The literal `α + (c₀ + o(1))/m_j` form of Proposition 3.6. -/
theorem proposition_3_6_expansion (F : SmoothSpectralFamily) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ j, (outerGraph (F.graph j)).lagrangian = limitValue +
        (firstOrderCoefficient + ε j) / gadgetOrder (F.graph j) := by
  refine ⟨fun j => gadgetOrder (F.graph j) *
    ((outerGraph (F.graph j)).lagrangian - limitValue) - firstOrderCoefficient, ?_, ?_⟩
  · simpa only [sub_self] using
      (proposition_3_6 F).sub (tendsto_const_nhds (x := firstOrderCoefficient))
  · intro j
    field_simp [ne_of_gt (gadgetOrder_pos (F.graph j))]
    ring

end

end IntervalsTuran.OriginalProof.Section3
