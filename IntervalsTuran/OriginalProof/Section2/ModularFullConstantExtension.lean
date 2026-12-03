/- Constant extension preserves the degree of the full divisor-level j field. -/
module
public import IntervalsTuran.OriginalProof.Section2.LaurentGenericRelativeDegree
public import IntervalsTuran.OriginalProof.Section2.ModularFullDegreePositiveCharacteristic

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open IntermediateField
namespace ModularCurve
namespace LaurentConstantExtension
variable {K : Type*} [Field K] (L : Type*) [Field L] [Algebra K L]

theorem coeffEmb_mem_full (M : ℕ) {x : LaurentSeries K}
    (hx : x ∈ modularFunctionFieldFullC K M) :
    coeffEmb L x ∈ modularFunctionFieldFullC L M := by
  change x ∈ IntermediateField.adjoin K (divisorExpansionsC K M) at hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨d, hdne, hd, rfl⟩ := hx
    haveI := hdne
    simpa only [coeffEmb, coeffMap_qExpand, coeffMap_jqModC] using
      jqModCd_mem_full L M hd
  | algebraMap c =>
    rw [coeffEmb, algebraMap_laurentSeries_eq_single, coeffMap_single,
      ← algebraMap_laurentSeries_eq_single]
    exact (modularFunctionFieldFullC L M).algebraMap_mem _
  | add x y hx hy ihx ihy => simpa only [map_add] using add_mem ihx ihy
  | inv x hx ihx => simpa only [map_inv₀] using inv_mem ihx
  | mul x y hx hy ihx ihy => simpa only [map_mul] using mul_mem ihx ihy

theorem laurentBaseChange_full (M : ℕ) :
    laurentBaseChange L (modularFunctionFieldFullC K M) = modularFunctionFieldFullC L M := by
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro x ⟨y, hy, rfl⟩
    exact coeffEmb_mem_full L M hy
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro x ⟨d, hdne, hd, rfl⟩
    haveI := hdne
    change qExpand L d (jqModC L) ∈ laurentBaseChange L (modularFunctionFieldFullC K M)
    have h := coeffEmb_mem_laurentBaseChange L (jqModCd_mem_full K M hd)
    simpa only [coeffEmb, coeffMap_qExpand, coeffMap_jqModC] using h

theorem fullDegree_baseChange (M : ℕ) :
    relfinrank (IntermediateField.adjoin L ({jqModC L} : Set (LaurentSeries L)))
      (modularFunctionFieldFullC L M) =
    relfinrank (IntermediateField.adjoin K ({jqModC K} : Set (LaurentSeries K)))
      (modularFunctionFieldFullC K M) := by
  simpa only [coeffEmb, coeffMap_jqModC, laurentBaseChange_full] using
    relfinrank_baseChange L (modularFunctionFieldFullC K M) (jqModC K)
      (jqModC_mem_full K M) (transcendental_jqModC K)
end LaurentConstantExtension

theorem modularFullDegree_of_charP
    (K : Type*) [Field K] (ℓ : ℕ) [Fact ℓ.Prime] [CharP K ℓ]
    (M : ℕ) [NeZero M] (hℓM : ¬ ℓ ∣ M) :
    relfinrank (IntermediateField.adjoin K ({jqModC K} : Set (LaurentSeries K)))
      (modularFunctionFieldFullC K M) = dedekindPsi M := by
  rw [← LaurentConstantExtension.fullDegree_baseChange (AlgebraicClosure K) M]
  exact modularFullDegree_of_isAlgClosed (AlgebraicClosure K) ℓ M hℓM
end ModularCurve
#print axioms ModularCurve.LaurentConstantExtension.fullDegree_baseChange
#print axioms ModularCurve.modularFullDegree_of_charP
