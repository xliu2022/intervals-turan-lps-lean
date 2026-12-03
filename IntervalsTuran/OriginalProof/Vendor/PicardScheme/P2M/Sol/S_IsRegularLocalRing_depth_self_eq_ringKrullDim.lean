/-
Pinned common proof body is in RegularLocalDepthCore.
The two original files have 2652 identical initial lines after namespace renaming.
See verification/resume-work/arithmetic/picard-regular-depth-shared-source.json.
-/
module
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.RegularLocalDepthCore

@[expose] public section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 60000
namespace P2MW.S_IsRegularLocalRing_depth_self_eq_ringKrullDim
namespace Ws14Port
end Ws14Port
p2m_reactivate "P2MW.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.Ws14Port.PowerSeries P2MW.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.Ws14Port.QuotSMulTop P2MW.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.Ws14Port"

p2m_open "P2MW.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.Ws14Port P2MW.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.Ws14Port.No4PatchingCore P2MW.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.Ws14Port.Module P2MW.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.Ws14Port.DepthZeroAssociatedPrime IsLocalRing P2MW.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.Ws14Port.IsLocalRing"
open scoped Pointwise

theorem regCM_aux :
    ∀ (d : ℕ) (R : Type*) [CommRing R] [IsRegularLocalRing R],
      (maximalIdeal R).spanFinrank = d → Module.depth R R = (d : ℕ∞) := by
  intro d
  induction d with
  | zero =>
    intro R _ _ h0
    have hfield := isField_of_spanFinrank_maximalIdeal_eq_zero R h0
    letI : Field R := hfield.toField
    exact_mod_cast gate_field_depth_eq_zero R
  | succ d ih =>
    intro R _ _ hsucc
    have hdim : ringKrullDim R = ((d + 1 : ℕ) : WithBot ℕ∞) := by
      rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R), hsucc]
    have hpos : (0 : WithBot ℕ∞) < ringKrullDim R := by
      rw [hdim]; exact_mod_cast Nat.succ_pos d
    have hdepth_pos : 0 < Module.depth R R :=
      depth_self_pos_of_isRegularLocalRing R hpos
    obtain ⟨x, hxm, hxm2, hxR, _⟩ :=
      jointRegularElementSelection_holds R R hdepth_pos hpos
    have hspan_ne : Ideal.span {x} ≠ (⊤ : Ideal R) :=
      ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal R).ne_top
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hxm))
    haveI : Nontrivial (R ⧸ Ideal.span {x}) := by
      rw [← not_subsingleton_iff_nontrivial, Ideal.Quotient.subsingleton_iff]
      exact hspan_ne
    haveI : IsLocalRing (R ⧸ Ideal.span {x}) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
    obtain ⟨hregQ, hsf⟩ := isRegularLocalRing_quotient_span_singleton R hxm hxm2 hxR
    have hsfQ : (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank = d := by omega
    have hihQ := ih (R ⧸ Ideal.span {x}) hsfQ
    have hstep := depth_quotient_self_succ_eq (R := R) hxm hxR

    have heq : Module.depth (R ⧸ Ideal.span {x}) (QuotSMulTop x R) =
        Module.depth (R ⧸ Ideal.span {x}) (R ⧸ Ideal.span {x}) := by
      rw [depth_quotient_eq_depth (R := R) (Ideal.span {x}) (QuotSMulTop x R),
          depth_quotient_eq_depth (R := R) (Ideal.span {x}) (R ⧸ Ideal.span {x})]
      exact depth_eq_of_linearEquiv
        (Submodule.quotEquivOfEq _ _ (by rw [← Submodule.ideal_span_singleton_smul]; simp))
    rw [heq, hihQ] at hstep
    rw [← hstep]; push_cast; ring

theorem solution
    (R : Type*) [CommRing R] [IsNoetherianRing R] [IsRegularLocalRing R] :
    (Module.depth R R : WithBot ℕ∞) = ringKrullDim R := by
  have h := regCM_aux (maximalIdeal R).spanFinrank R rfl
  rw [h, ← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)]
  norm_cast


end P2MW.S_IsRegularLocalRing_depth_self_eq_ringKrullDim

#print axioms P2MW.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.solution
