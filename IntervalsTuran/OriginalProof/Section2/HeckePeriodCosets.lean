/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.HeckeGammaZeroTransport

@[expose] public section

/-!
# Actual Hecke representatives for integral periods

The original weight-two operator on `GammaH N ⊤` is a finite sum of the
genuine positive determinant-p representatives. Right multiplication by any
element of the same group permutes those representatives up to genuine
elements of that group. The permutation and factors come from the already
proved integral factorization, not an additional double-coset assumption.
-/

set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.HeckePeriodCosets

open QEC.Coding.TannerLiftedProduct
open scoped MatrixGroups ModularForm UpperHalfPlane

/-- The actual determinant-p representatives, indexed by the original p+1 set. -/
abbrev representative (p : ℕ) [Fact p.Prime] (i : Option (Fin p)) : GL (Fin 2) ℝ :=
  lpsHeckeUpperGL ℝ p i

/-- Every representative is orientation preserving on the upper half-plane. -/
theorem determinant_pos (p : ℕ) [Fact p.Prime] (i : Option (Fin p)) :
    0 < (representative p i).val.det := by
  change 0 < (lpsHeckeUpperGL ℝ p i).det.val
  rw [lpsHeckeUpperGL_det]
  exact_mod_cast (Fact.out : p.Prime).pos

/-- Actual right multiplication has a finite permutation and integral group factors. -/
theorem exists_right_factors (N p : ℕ) [Fact p.Prime] (hNp : p.Coprime N)
    (γ : CohCarrier.GammaH N ⊤) :
    ∃ σ : Equiv.Perm (Option (Fin p)),
      ∃ δ : Option (Fin p) → CohCarrier.GammaH N ⊤,
        ∀ i, representative p i * Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℤ)) =
          Matrix.SpecialLinearGroup.mapGL ℝ (δ i : SL(2, ℤ)) * representative p (σ i) := by
  have hγ : (γ : SL(2, ℤ)) ∈ CongruenceSubgroup.Gamma0 N := by
    simpa only [CohCarrier.GammaH_top] using γ.property
  let σ : Equiv.Perm (Option (Fin p)) :=
    Equiv.ofBijective (lpsHeckeRightIndex N p hNp (γ : SL(2, ℤ)) hγ)
      (lpsHeckeRightIndex_bijective N p hNp (γ : SL(2, ℤ)) hγ)
  have hfactor (i : Option (Fin p)) :
      ∃ δ : CohCarrier.GammaH N ⊤,
        representative p i * Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℤ)) =
          Matrix.SpecialLinearGroup.mapGL ℝ (δ : SL(2, ℤ)) * representative p (σ i) := by
    obtain ⟨δ, hδ, he⟩ := lpsHeckeRightIndex_spec N p hNp (γ : SL(2, ℤ)) hγ i
    refine ⟨⟨δ, by simpa only [CohCarrier.GammaH_top] using hδ⟩, ?_⟩
    exact lpsHeckeRightFactorGL ℝ p _ _ (γ : SL(2, ℤ)) δ he
  choose δ hδ using hfactor
  exact ⟨σ, δ, hδ⟩

/-- The original GammaH-top Hecke operator uses precisely these representatives. -/
theorem coe_heckeTLinH_eq_sum (N p : ℕ) [NeZero N] [Fact p.Prime]
    (hNp : p.Coprime N) (f : CuspForm (CohCarrier.GammaH N ⊤) 2) :
    ⇑(CuspForm.heckeTLinH (M := N) (H := ⊤) 2 (Fact.out : p.Prime)
      ((Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).mp hNp) f) =
      ∑ i : Option (Fin p), (⇑f ∣[(2 : ℤ)] representative p i) := by
  rw [CuspForm.coe_heckeTLinH_apply 2 (Fact.out : p.Prime)
    ((Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).mp hNp)
    (HeckeGammaZeroTransport.stableT_top N p hNp), SlashAction.slash_mul]
  have hlift :
      ((CuspForm.gammaLift N
        (CuspForm.unitOfPrimeNotDvd (Fact.out : p.Prime)
          ((Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).mp hNp))) : SL(2, ℤ)) ∈
        CohCarrier.GammaH N ⊤ := by
    rw [CohCarrier.GammaH_top]
    exact Subtype.property _
  rw [SlashInvariantFormClass.slash_action_eq f _ (Subgroup.mem_map_of_mem _ hlift),
    ← ModularForm.heckeT_eq_heckeU_add,
    HeckeNormalization.heckeT_eq_lpsHeckeSlashSum]
  rfl

/-- Pointwise finite-sum form used in the period integral calculation. -/
theorem heckeTLinH_apply_eq_sum (N p : ℕ) [NeZero N] [Fact p.Prime]
    (hNp : p.Coprime N) (f : CuspForm (CohCarrier.GammaH N ⊤) 2) (z : ℍ) :
    CuspForm.heckeTLinH (M := N) (H := ⊤) 2 (Fact.out : p.Prime)
      ((Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).mp hNp) f z =
      ∑ i : Option (Fin p), (⇑f ∣[(2 : ℤ)] representative p i) z := by
  simpa only [Finset.sum_apply] using congrFun (coe_heckeTLinH_eq_sum N p hNp f) z

end IntervalsTuran.OriginalProof.Section2.HeckePeriodCosets
