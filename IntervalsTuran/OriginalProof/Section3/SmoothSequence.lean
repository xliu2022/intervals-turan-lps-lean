module

public import IntervalsTuran.OriginalProof.Section3.OuterAsymptotics
public import IntervalsTuran.OriginalProof.Section3.Extraction
public import IntervalsTuran.Hypergraph.Relabel
public import IntervalsTuran.Hypergraph.LagrangianHom

/-!
# Theorem 3.1 along the original Section 3 proof

Starting from the original Cayley spectral-family input, Proposition 3.6 is
proved by a maximizing-vector mass bound and compact perturbation. Lemma 3.8
then selects a strict subsequence by the paper's tail-envelope construction.
Relabeling produces actual `FiniteGraph 3` witnesses. No exact outer
Lagrangian formula and no alternative expander family is used here.

The spectral-family parameter remains explicit: this file does not assert
that the original LPS input has been constructed.
-/

@[expose] public section

open Filter
open scoped Topology

namespace IntervalsTuran.OriginalProof.Section3

open Spectral

noncomputable section

def outerFiniteGraph (G : FiniteCayley) : FiniteGraph 3 :=
  ⟨Fintype.card (OuterVertex G),
    (outerGraph G).pullback (Fintype.equivFin (OuterVertex G)).symm.toEmbedding⟩

theorem outerFiniteGraph_lagrangian (G : FiniteCayley) :
    (outerFiniteGraph G).2.lagrangian = (outerGraph G).lagrangian := by
  let e : Fin (Fintype.card (OuterVertex G)) ≃ OuterVertex G := (Fintype.equivFin _).symm
  exact le_antisymm
    (RGraph.IsHom.lagrangian_le ((outerGraph G).pullback_equiv_embedding e).2)
    (RGraph.IsHom.lagrangian_le ((outerGraph G).pullback_equiv_inverse e).2)

def originalOuterSequence (F : SmoothSpectralFamily) (j : ℕ) : FiniteGraph 3 :=
  outerFiniteGraph (F.graph j)

theorem originalOuterSequence_lagrangian (F : SmoothSpectralFamily) (j : ℕ) :
    (originalOuterSequence F j).2.lagrangian = (outerGraph (F.graph j)).lagrangian :=
  outerFiniteGraph_lagrangian (F.graph j)

theorem gadgetOrder_tendsto (F : SmoothSpectralFamily) :
    Tendsto (fun j => gadgetOrder (F.graph j)) atTop atTop :=
  Tendsto.const_mul_atTop (by norm_num) F.order_tendsto

theorem gadgetOrder_ratio_tendsto (F : SmoothSpectralFamily) :
    Tendsto (fun j => gadgetOrder (F.graph (j + 1)) / gadgetOrder (F.graph j))
      atTop (𝓝 1) := by
  apply F.consecutive_ratio_tendsto.congr'
  exact Eventually.of_forall fun j => by
    dsimp only [gadgetOrder]
    field_simp [(F.graph j).order_real_ne_zero]

theorem originalOuterSequence_gt (F : SmoothSpectralFamily) (j : ℕ) :
    limitValue < (originalOuterSequence F j).2.lagrangian := by
  rw [originalOuterSequence_lagrangian]
  exact outer_lagrangian_gt (F.graph j) (F.valency_eq j)

theorem originalOuterSequence_scaled_limit (F : SmoothSpectralFamily) :
    Tendsto (fun j => gadgetOrder (F.graph j) *
      ((originalOuterSequence F j).2.lagrangian - limitValue))
      atTop (𝓝 firstOrderCoefficient) := by
  simpa only [originalOuterSequence_lagrangian] using proposition_3_6 F

theorem originalOuterSequence_tendsto (F : SmoothSpectralFamily) :
    Tendsto (fun j => (originalOuterSequence F j).2.lagrangian)
      atTop (𝓝 limitValue) := by
  have hg : Tendsto (fun j => (originalOuterSequence F j).2.lagrangian - limitValue)
      atTop (𝓝 0) := by
    have h := (originalOuterSequence_scaled_limit F).div_atTop (gadgetOrder_tendsto F)
    apply h.congr'
    exact Eventually.of_forall fun j => by
      field_simp [ne_of_gt (gadgetOrder_pos (F.graph j))]
  simpa only [sub_add_cancel, zero_add] using
    hg.add (tendsto_const_nhds (x := limitValue))

/-- The paper's actual outer graphs admit the strictly decreasing smooth
subsequence selected in Lemma 3.8. The selected order ratio is also retained. -/
theorem exists_original_outer_subsequence (F : SmoothSpectralFamily) :
    ∃ j : ℕ → ℕ, StrictMono j ∧
      StrictAnti (fun i => (originalOuterSequence F (j i)).2.lagrangian) ∧
      Tendsto (fun i => (originalOuterSequence F (j i)).2.lagrangian)
        atTop (𝓝 limitValue) ∧
      Tendsto (fun i => gadgetOrder (F.graph (j (i + 1))) / gadgetOrder (F.graph (j i)))
        atTop (𝓝 1) ∧
      Tendsto (fun i => ((originalOuterSequence F (j i)).2.lagrangian - limitValue) /
        ((originalOuterSequence F (j (i + 1))).2.lagrangian - limitValue))
        atTop (𝓝 1) := by
  obtain ⟨j, hj, hanti, -, hmratio, haratio⟩ := lemma_3_8 firstOrderCoefficient_pos
    (fun n => gadgetOrder_pos (F.graph n)) (gadgetOrder_tendsto F)
    (originalOuterSequence_scaled_limit F) (gadgetOrder_ratio_tendsto F)
  refine ⟨j, hj, ?_, (originalOuterSequence_tendsto F).comp hj.tendsto_atTop,
    hmratio, haratio⟩
  intro i l hil
  have h := hanti hil
  change (originalOuterSequence F (j l)).2.lagrangian - limitValue <
    (originalOuterSequence F (j i)).2.lagrangian - limitValue at h
  linarith only [h]

/-- Theorem 3.1, using the original Section 3 route and retaining the exact
spectral existence input until the LPS family is supplied separately. -/
theorem theorem_3_1 (F : SmoothSpectralFamily) :
    ∃ P : ℕ → FiniteGraph 3,
      (∀ i, limitValue < (P i).2.lagrangian) ∧
      StrictAnti (fun i => (P i).2.lagrangian) ∧
      Tendsto (fun i => (P i).2.lagrangian) atTop (𝓝 limitValue) ∧
      Tendsto (fun i => ((P i).2.lagrangian - limitValue) /
        ((P (i + 1)).2.lagrangian - limitValue)) atTop (𝓝 1) := by
  obtain ⟨j, -, hanti, hlim, -, hratio⟩ := exists_original_outer_subsequence F
  exact ⟨fun i => originalOuterSequence F (j i),
    fun i => originalOuterSequence_gt F (j i), hanti, hlim, hratio⟩

end

end IntervalsTuran.OriginalProof.Section3
