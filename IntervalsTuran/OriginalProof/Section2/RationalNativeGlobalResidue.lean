/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
-/
module
public import IntervalsTuran.OriginalProof.Section2.RationalNativeLocalResidues
public import IntervalsTuran.OriginalProof.Section2.RationalFunctionPartialFractions

/-! # Native global residue theorem for the rational function field

The partial fraction decomposition is evaluated by the actual native residues.
Polynomial terms have zero total residue; simple fractions contribute +1 and
-1 at their two places; higher fractions contribute zero at every place. This
proves the full theorem in arbitrary characteristic for every canonical local
residue family, not merely for differentials with simple poles.
-/
@[expose] public section
noncomputable section
namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.RationalNativeResidues
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open RationalFunctionField NativeResidues Polynomial
open scoped IntermediateField
variable {K : Type*} [Field K] [IsAlgClosed K]
  [HasCanonicalLocalResidueKStar K (RatFunc K)]

theorem residueTheoremK : AlgebraicCurve.ResidueTheoremK K (RatFunc K) := by
  classical
  intro Rfam _ ω hω f
  letI : HasCanonicalLocalResidueKStar K (RatFunc K) := ⟨Rfam⟩
  have hterm (P : Place K (RatFunc K)) (g : RatFunc K) :
      kaehlerResidueTermKFam Rfam dX (diagonalHom K (RatFunc K) g) P =
        residue P (g • dX) := by
    rw [residue_apply, P.differentialCoeff_smul]
    rfl
  have hpoly (n : ℕ) : kaehlerResidueFunctionalK Rfam (dX_ne_zero (K := K))
      ((RatFunc.X : RatFunc K) ^ n) = 0 := by
    apply kaehlerResidueFunctionalK_eq_zero_of_singleton Rfam dX_ne_zero (v₀ := placeInfty K)
    · intro P hP
      rw [hterm]
      exact residue_polynomial_finite P hP n
    · rw [hterm]
      exact residue_polynomial_infty n
  have hatom (a : K) (n : ℕ) : kaehlerResidueFunctionalK Rfam (dX_ne_zero (K := K))
      ((RatFunc.X - algebraMap K (RatFunc K) a)⁻¹ ^ (n + 1)) = 0 := by
    apply kaehlerResidueFunctionalK_eq_zero_of_pair Rfam dX_ne_zero (placeOfPoint_ne_placeInfty K a)
    · intro P hpa hpi
      rw [hterm]
      exact residue_atom_other a n P hpa hpi
    · rw [hterm, hterm]
      rcases eq_or_ne n 0 with rfl | hn
      · rw [zero_add, pow_one, residue_atom_point_simple, residue_atom_infty_simple, add_neg_cancel]
      · rw [residue_atom_point_higher a n (by omega),
          residue_atom_infty_higher a n (by omega), add_zero]
  have hall (g : RatFunc K) : kaehlerResidueFunctionalK Rfam (dX_ne_zero (K := K)) g = 0 := by
    let S := LinearMap.ker (kaehlerResidueFunctionalK Rfam (dX_ne_zero (K := K)))
    have hp (p : Polynomial K) : aeval (RatFunc.X : RatFunc K) p ∈ S := by
      induction p using Polynomial.induction_on' with
      | add p q hp hq =>
          rw [map_add]
          exact S.add_mem hp hq
      | monomial n a =>
          have hmem : (RatFunc.X : RatFunc K) ^ n ∈ S := hpoly n
          simpa only [aeval_monomial, Algebra.smul_def] using S.smul_mem a hmem
    have hg : g ∈ K⟮(RatFunc.X : RatFunc K)⟯ := by rw [adjoin_X_eq_top]; trivial
    exact RationalFunctionPartialFractions.mem_submodule_of_mem_adjoin
      RatFunc.X RatFunc.transcendental_X S hp (fun a n => hatom a n) hg
  have hex : ∃ g : RatFunc K, ω = g • (dX : Ω[(RatFunc K)⁄K]) := by
    let P := placeOfPoint K 0
    have hDX : P.differentialCoeff (dX : Ω[(RatFunc K)⁄K]) ≠ 0 :=
      P.differentialCoeff_ne_zero dX_ne_zero
    refine ⟨P.differentialCoeff ω / P.differentialCoeff dX, ?_⟩
    apply P.differentialCoeffLinearMap_injective
    change P.differentialCoeff ω = P.differentialCoeff (_ • dX)
    rw [P.differentialCoeff_smul, div_mul_cancel₀ _ hDX]
  obtain ⟨g, rfl⟩ := hex
  exact (weilOfKaehlerK_smul_diagonal Rfam dX_ne_zero hω f).trans (hall (g * f))

end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.RationalNativeResidues
