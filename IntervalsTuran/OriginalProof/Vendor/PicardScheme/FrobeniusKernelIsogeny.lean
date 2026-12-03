/-
Isogeny step of the Frobenius kernel-resultant calculation.
Adapted from the Apache-2.0 FLT source at commit
9e5f05a13048588eeef806e16f4cb2161801bc8a; see LICENSE and NOTICE.
The representing group scheme and the differential condition are inputs here.
-/
module
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.KernelResultantCalculus
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_etale_endKerStr_endAeval_of_map_maximalIdeal_le_sq
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_isFinite_endKerStr_and_natCard_eq_endDegree_of_etale
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_isFinite_of_isFinite_endKerStr
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_GoodReductionJacobian_AbelianSchemePropertyBundle_flat_of_isFinite
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_endDegree_schemeHomOverComp_of_isFinite_of_flat

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
universe u
namespace P2MW.S_AlgebraicCurve_Pic0_exists_monic_natCard_ker_aeval_eq_resultant_map_of_pushforwardAlong_frobenius.P2mDfrsepQ

section Isogeny

variable {K : Type u} [Field K] [IsAlgClosed K] {J : Scheme.{u}} {f : J ⟶ Spec (CommRingCat.of K)}

local infixl:80 " ⊚ " => NeronModelInfra.schemeHomOverComp

theorem connectedSpace (hA : AbelianSchemePropertyBundle K f) : ConnectedSpace J := by
  have h := hA.connectedFibres (IsLocalRing.closedPoint K)
  have h' : _root_.IsConnected (Set.univ : Set J) := by
    convert h using 1
    exact (Set.eq_univ_of_forall fun _ => Subsingleton.elim _ _).symm
  exact connectedSpace_iff_univ.mpr h'

variable (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle K f)
  (π : SchemeHomOver f f) (hπ : IsHom L π)
  (hdπ : ∀ x : J, (IsLocalRing.maximalIdeal (J.presheaf.stalk (π.1.base x))).map (π.1.stalkMap x).hom ≤
    IsLocalRing.maximalIdeal (J.presheaf.stalk x) ^ 2)

include hA hdπ in

theorem etale_ker (G : Polynomial ℤ) (hG : ((G.coeff 0 : ℤ) : K) ≠ 0) : Etale (L.endKerStr (L.endAeval hc π G)) :=
  GoodReductionJacobian.RelativeGroupLaw.etale_endKerStr_endAeval_of_map_maximalIdeal_le_sq K f L hc hA π hdπ G hG

include hA hdπ in

theorem ker_facts (G : Polynomial ℤ) (hG : ((G.coeff 0 : ℤ) : K) ≠ 0) :
    IsFinite (L.endKerStr (L.endAeval hc π G)) ∧ Finite (kerPts L (L.endAeval hc π G)) ∧
      Nat.card (kerPts L (L.endAeval hc π G)) = L.endDegree (L.endAeval hc π G) := by
  haveI := hA.proper
  haveI := etale_ker L hc hA π hdπ G hG
  exact GoodReductionJacobian.RelativeGroupLaw.isFinite_endKerStr_and_natCard_eq_endDegree_of_etale K f L
    (L.endAeval hc π G)

include hA hdπ hπ in

theorem isFinite_flat (G : Polynomial ℤ) (hG : ((G.coeff 0 : ℤ) : K) ≠ 0) :
    IsFinite (L.endAeval hc π G).1 ∧ Flat (L.endAeval hc π G).1 := by
  haveI := hA.proper
  haveI := (ker_facts L hc hA π hdπ G hG).1
  haveI : IsFinite (L.endAeval hc π G).1 :=
    GoodReductionJacobian.RelativeGroupLaw.isFinite_of_isFinite_endKerStr K f L (L.endAeval hc π G)
      (fun t x y => isHom_endAeval L hc π hπ G t x y)
  exact ⟨inferInstance, GoodReductionJacobian.AbelianSchemePropertyBundle.flat_of_isFinite K hA _⟩

include hA hdπ hπ in

theorem deg_mul (G H : Polynomial ℤ) (hG : ((G.coeff 0 : ℤ) : K) ≠ 0) (hH : ((H.coeff 0 : ℤ) : K) ≠ 0) :
    L.endDegree (L.endAeval hc π (G * H)) = L.endDegree (L.endAeval hc π G) * L.endDegree (L.endAeval hc π H) := by
  haveI := hA.proper
  haveI := connectedSpace hA
  obtain ⟨h1, h2⟩ := isFinite_flat L hc hA π hπ hdπ G hG
  obtain ⟨h3, h4⟩ := isFinite_flat L hc hA π hπ hdπ H hH
  haveI := h1; haveI := h2; haveI := h3; haveI := h4
  rw [endAeval_mul L hc π hπ]
  exact GoodReductionJacobian.RelativeGroupLaw.endDegree_schemeHomOverComp_of_isFinite_of_flat K f L _ _

include hπ in

theorem deg_one : L.endDegree (L.endAeval hc π 1) = 1 := by
  rw [endAeval_one L hc π hπ, RelativeGroupLaw.endDegree_schemeHomOverId]

end Isogeny

end P2MW.S_AlgebraicCurve_Pic0_exists_monic_natCard_ker_aeval_eq_resultant_map_of_pushforwardAlong_frobenius.P2mDfrsepQ
end

#print axioms P2MW.S_AlgebraicCurve_Pic0_exists_monic_natCard_ker_aeval_eq_resultant_map_of_pushforwardAlong_frobenius.P2mDfrsepQ.connectedSpace
#print axioms P2MW.S_AlgebraicCurve_Pic0_exists_monic_natCard_ker_aeval_eq_resultant_map_of_pushforwardAlong_frobenius.P2mDfrsepQ.etale_ker
#print axioms P2MW.S_AlgebraicCurve_Pic0_exists_monic_natCard_ker_aeval_eq_resultant_map_of_pushforwardAlong_frobenius.P2mDfrsepQ.ker_facts
#print axioms P2MW.S_AlgebraicCurve_Pic0_exists_monic_natCard_ker_aeval_eq_resultant_map_of_pushforwardAlong_frobenius.P2mDfrsepQ.isFinite_flat
#print axioms P2MW.S_AlgebraicCurve_Pic0_exists_monic_natCard_ker_aeval_eq_resultant_map_of_pushforwardAlong_frobenius.P2mDfrsepQ.deg_mul
#print axioms P2MW.S_AlgebraicCurve_Pic0_exists_monic_natCard_ker_aeval_eq_resultant_map_of_pushforwardAlong_frobenius.P2mDfrsepQ.deg_one
