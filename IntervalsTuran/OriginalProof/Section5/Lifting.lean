/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section5.LimitValues
public import IntervalsTuran.Construction.Lifting
public import IntervalsTuran.Hypergraph.BlowupCount
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Original proof, Construction 5.5: the balanced transverse lift

The old vertices have one clone each, while each of the new `s = r - 3`
vertices has exactly `N / 3` clones. Thus this is the paper's actual finite
graph, with `N + s * (N / 3)` vertices and `|E(G)| * (N / 3)^s` edges.
The projection and a section identify its Lagrangian with that of the
singleton suspension; growing tight witnesses also have the required
ordinary binomial density limit.
-/

@[expose] public section

namespace IntervalsTuran.OriginalProof.Section5

open Filter Topology Density RGraph
open scoped BigOperators

noncomputable section

/-- The new vertex classes have size `m`; original vertices stay single. -/
def liftCloneSizes (N s m : ℕ) : Fin s ⊕ Fin N → ℕ :=
  Sum.elim (fun _ => m) (fun _ => 1)

/-- The unlabelled complete transverse lift with new part size `m`. -/
def transverseLift (G : FiniteGraph 3) (s m : ℕ) :
    RGraph (RGraph.BlowupVertex (liftCloneSizes G.1 s m)) (s + 3) :=
  (G.2.suspension s).blowup (liftCloneSizes G.1 s m)

theorem transverseLift_vertex_card (G : FiniteGraph 3) (s m : ℕ) :
    Fintype.card (RGraph.BlowupVertex (liftCloneSizes G.1 s m)) = G.1 + s * m := by
  calc
    _ = ∑ v, liftCloneSizes G.1 s m v := RGraph.blowup_vertex_card _
    _ = G.1 + s * m := by
      simp [liftCloneSizes, Fintype.sum_sum_type, Nat.add_comm]

theorem transverseLift_edges_card (G : FiniteGraph 3) (s m : ℕ) :
    (transverseLift G s m).edges.card = G.2.edges.card * m ^ s := by
  rw [transverseLift, RGraph.blowup_edges_card]
  have hp (e : Finset (Fin G.1)) :
      (∏ v ∈ RGraph.suspendEdge s e, liftCloneSizes G.1 s m v) = m ^ s := by
    rw [RGraph.suspendEdge,
      Finset.prod_union (RGraph.suspendEdge_disjoint s e)]
    simp [liftCloneSizes]
  change (∑ e ∈ G.2.edges.image (RGraph.suspendEdge s),
    ∏ v ∈ e, liftCloneSizes G.1 s m v) = _
  rw [Finset.sum_image (fun _ _ _ _ h => RGraph.suspendEdge_injective s h)]
  simp [hp]

theorem transverseLift_lagrangian (G : FiniteGraph 3) (s m : ℕ) (hm : 0 < m) :
    (transverseLift G s m).lagrangian = liftScale (s + 3) * G.2.lagrangian := by
  have hc (v : Fin s ⊕ Fin G.1) : 0 < liftCloneSizes G.1 s m v := by
    cases v <;> simp [liftCloneSizes, hm]
  have h₁ := ((G.2.suspension s).blowup_projection (liftCloneSizes G.1 s m)).lagrangian_le
  have h₂ := ((G.2.suspension s).blowup_section (liftCloneSizes G.1 s m)
    (fun v => ⟨0, hc v⟩)).isHom.lagrangian_le
  exact (le_antisymm h₁ h₂).trans (G.2.lagrangian_suspension s)

/-- Construction 5.5 on a standard finite labelled vertex set. -/
def balancedLift (G : FiniteGraph 3) (s : ℕ) : FiniteGraph (s + 3) :=
  ⟨Fintype.card (RGraph.BlowupVertex (liftCloneSizes G.1 s (G.1 / 3))),
    (transverseLift G s (G.1 / 3)).pullback
      (Fintype.equivFin (RGraph.BlowupVertex
        (liftCloneSizes G.1 s (G.1 / 3)))).symm.toEmbedding⟩

@[simp] theorem balancedLift_order (G : FiniteGraph 3) (s : ℕ) :
    (balancedLift G s).1 = G.1 + s * (G.1 / 3) :=
  transverseLift_vertex_card G s (G.1 / 3)

theorem balancedLift_edges_card (G : FiniteGraph 3) (s : ℕ) :
    (balancedLift G s).2.edges.card = G.2.edges.card * (G.1 / 3) ^ s := by
  have h := (transverseLift G s (G.1 / 3)).pullback_equiv_polynomial
    (Fintype.equivFin (RGraph.BlowupVertex
      (liftCloneSizes G.1 s (G.1 / 3)))).symm (fun _ => (1 : ℝ))
  have hc : ((balancedLift G s).2.edges.card : ℝ) =
      ((transverseLift G s (G.1 / 3)).edges.card : ℝ) := by
    simpa only [balancedLift, Function.comp_def, RGraph.edgePolynomial_uniform,
      one_pow, mul_one] using h
  exact (Nat.cast_injective hc).trans (transverseLift_edges_card G s (G.1 / 3))

theorem balancedLift_lagrangian (G : FiniteGraph 3) (s : ℕ) (hG : 3 ≤ G.1) :
    (balancedLift G s).2.lagrangian = liftScale (s + 3) * G.2.lagrangian := by
  exact (RGraph.lagrangian_pullback_equiv _ _).trans
    (transverseLift_lagrangian G s (G.1 / 3) (Nat.div_pos hG (by norm_num)))

/-- The exact scaling of ordered densities as a function of the new-to-old
part size ratio. -/
def transverseScale (s : ℕ) (t : ℝ) : ℝ :=
  ((s + 3).factorial : ℝ) / 6 * t ^ s / (1 + (s : ℝ) * t) ^ (s + 3)

theorem transverseScale_third (s : ℕ) :
    transverseScale s (1 / 3) = liftScale (s + 3) := by
  have hbase : 1 + (s : ℝ) * (1 / 3) = ((s : ℝ) + 3) / 3 := by ring
  have hr : (s : ℝ) + 3 ≠ 0 := by positivity
  unfold transverseScale liftScale
  rw [hbase]
  simp only [Nat.cast_add, Nat.cast_ofNat, div_pow, one_pow, pow_add]
  field_simp
  ring

theorem balancedLift_homDensity (G : FiniteGraph 3) (s : ℕ) (hG : 0 < G.1) :
    (oneEdge (s + 3)).homDensity (balancedLift G s).2 =
      transverseScale s ((G.1 / 3 : ℕ) / (G.1 : ℝ)) *
        (oneEdge 3).homDensity G.2 := by
  have hn : (G.1 : ℝ) ≠ 0 := by exact_mod_cast hG.ne'
  have hbase : 1 + (s : ℝ) * ((G.1 / 3 : ℕ) / (G.1 : ℝ)) =
      ((G.1 : ℝ) + s * (G.1 / 3 : ℕ)) / G.1 := by
    field_simp
  rw [RGraph.oneEdge_homDensity, balancedLift_edges_card, RGraph.oneEdge_homDensity]
  simp only [Fintype.card_fin, balancedLift_order, Nat.cast_pow, Nat.cast_mul,
    Nat.cast_add, transverseScale, Nat.factorial_succ, Nat.factorial_zero,
    Nat.cast_ofNat]
  rw [hbase]
  simp only [div_pow, pow_add]
  field_simp
  ring

theorem third_part_ratio_tendsto :
    Tendsto (fun n : ℕ => ((n / 3 : ℕ) : ℝ) / n) atTop (𝓝 (1 / 3 : ℝ)) := by
  have hlim : Tendsto (fun n : ℕ => (1 - (n % 3 : ℕ) / (n : ℝ)) / 3)
      atTop (𝓝 (1 / 3 : ℝ)) := by
    have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    simpa using (hone.sub
      (tendsto_mod_div_atTop_nhds_zero_nat (by norm_num : 0 < 3))).div_const (3 : ℝ)
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have he : ((n % 3 : ℕ) : ℝ) + 3 * (n / 3 : ℕ) = n := by
    exact_mod_cast (Nat.mod_add_div n 3)
  field_simp
  nlinarith

theorem transverseScale_tendsto (s : ℕ) :
    Tendsto (fun n : ℕ => transverseScale s ((n / 3 : ℕ) / (n : ℝ)))
      atTop (𝓝 (liftScale (s + 3))) := by
  rw [← transverseScale_third s]
  have hd : (1 : ℝ) + s * (1 / 3) ≠ 0 := by positivity
  exact ((third_part_ratio_tendsto.pow s).const_mul _).div
    ((tendsto_const_nhds.add (third_part_ratio_tendsto.const_mul (s : ℝ))).pow (s + 3))
    (pow_ne_zero _ hd)

theorem balancedLift_order_tendsto (G : ℕ → FiniteGraph 3) (s : ℕ)
    (hG : Tendsto (fun n => (G n).1) atTop atTop) :
    Tendsto (fun n => (balancedLift (G n) s).1) atTop atTop := by
  apply tendsto_atTop_mono _ hG
  intro n
  rw [balancedLift_order]
  exact Nat.le_add_right _ _

theorem balancedLift_order_ge (G : FiniteGraph 3) (s : ℕ) (hG : 3 ≤ G.1) :
    s + 3 ≤ (balancedLift G s).1 := by
  rw [balancedLift_order]
  have hm : 1 ≤ G.1 / 3 := Nat.div_pos hG (by norm_num)
  have hs := Nat.mul_le_mul_left s hm
  omega

theorem balancedLift_lagrangian_tendsto (G : ℕ → FiniteGraph 3) (s : ℕ)
    (hG : ∀ n, 3 ≤ (G n).1) {x : ℝ}
    (hlim : Tendsto (fun n => (G n).2.lagrangian) atTop (𝓝 x)) :
    Tendsto (fun n => (balancedLift (G n) s).2.lagrangian)
      atTop (𝓝 (liftScale (s + 3) * x)) := by
  simpa only [balancedLift_lagrangian _ _ (hG _)] using hlim.const_mul (liftScale (s + 3))

/-- The exact finite edge formula has the paper's ordinary-density limit.
The binomial correction is retained and tends to one. -/
theorem balancedLift_density_tendsto (G : ℕ → FiniteGraph 3) (s : ℕ)
    (hG : ∀ n, 3 ≤ (G n).1)
    (horder : Tendsto (fun n => (G n).1) atTop atTop) {x : ℝ}
    (hlim : Tendsto (fun n => ordinaryDensity (G n)) atTop (𝓝 x)) :
    Tendsto (fun n => ordinaryDensity (balancedLift (G n) s))
      atTop (𝓝 (liftScale (s + 3) * x)) := by
  have hpos (n : ℕ) : 0 < (G n).1 := lt_of_lt_of_le (by norm_num) (hG n)
  have hhom : Tendsto (fun n => (oneEdge 3).homDensity (G n).2) atTop (𝓝 x) := by
    have h := ((samplingFactor_tendsto 3).comp horder).mul hlim
    simpa only [Function.comp_def, one_mul,
      homDensity_eq_factor_density _ (hpos _) (hG _)] using h
  have hlift : Tendsto (fun n => (oneEdge (s + 3)).homDensity (balancedLift (G n) s).2)
      atTop (𝓝 (liftScale (s + 3) * x)) := by
    have h := ((transverseScale_tendsto s).comp horder).mul hhom
    simpa only [Function.comp_def, balancedLift_homDensity _ _ (hpos _)] using h
  have hfactor := (samplingFactor_tendsto (s + 3)).comp
    (balancedLift_order_tendsto G s horder)
  have hquot := hlift.div hfactor (by norm_num : (1 : ℝ) ≠ 0)
  have heq (n : ℕ) :
      (oneEdge (s + 3)).homDensity (balancedLift (G n) s).2 /
          samplingFactor (s + 3) (balancedLift (G n) s).1 =
        ordinaryDensity (balancedLift (G n) s) := by
    have hlarge := balancedLift_order_ge (G n) s (hG n)
    have hp : 0 < (balancedLift (G n) s).1 := by omega
    rw [homDensity_eq_factor_density _ hp hlarge]
    exact mul_div_cancel_left₀ _ (samplingFactor_pos hp hlarge).ne'
  simpa only [div_one] using hquot.congr heq

/-- Simultaneous ordinary-density and Lagrangian witnesses, using exactly
the balanced construction of the paper at every index. -/
theorem FiniteLagrangianLimit.exists_balancedLift_sequence {x : ℝ}
    (h : FiniteLagrangianLimit 3 x) (s : ℕ) :
    ∃ G : ℕ → FiniteGraph 3,
      (∀ n, (G n).1 = n + 4) ∧
      Tendsto (fun n => (balancedLift (G n) s).1) atTop atTop ∧
      Tendsto (fun n => ordinaryDensity (balancedLift (G n) s))
        atTop (𝓝 (liftScale (s + 3) * x)) ∧
      Tendsto (fun n => (balancedLift (G n) s).2.lagrangian)
        atTop (𝓝 (liftScale (s + 3) * x)) := by
  obtain ⟨G, hsize, horder, hdensity, hlag⟩ := h.exists_tightSequence
  have hG (n : ℕ) : 3 ≤ (G n).1 := by rw [hsize]; omega
  refine ⟨G, ?_, balancedLift_order_tendsto G s horder,
    balancedLift_density_tendsto G s hG horder hdensity,
    balancedLift_lagrangian_tendsto G s hG hlag⟩
  intro n
  simpa only [Nat.add_assoc] using hsize n

/-- Construction 5.5 acts on the actual simultaneous density/Lagrangian
witnesses, with all added parts of size `floor(N/3)`. -/
theorem FiniteLagrangianLimit.lift_add_three {x : ℝ}
    (h : FiniteLagrangianLimit 3 x) (s : ℕ) :
    FiniteLagrangianLimit (s + 3) (liftScale (s + 3) * x) := by
  obtain ⟨G, hsize, _, _, hlim⟩ := h.exists_balancedLift_sequence s
  have hG (n : ℕ) : 3 ≤ (G n).1 := by rw [hsize]; omega
  refine ⟨fun n => balancedLift (G n) s, ?_, hlim⟩
  intro n
  change 0 < (balancedLift (G n) s).1
  have hl := balancedLift_order_ge (G n) s (hG n)
  omega

theorem FiniteLagrangianLimit.lift {x : ℝ} (h : FiniteLagrangianLimit 3 x)
    {r : ℕ} (hr : 3 ≤ r) : FiniteLagrangianLimit r (liftScale r * x) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℕ, r = s + 3 := ⟨r - 3, (Nat.sub_add_cancel hr).symm⟩
  exact h.lift_add_three s

end

end IntervalsTuran.OriginalProof.Section5
