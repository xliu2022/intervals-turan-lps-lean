/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.RegularProlongationIntegralClosure

/-! # Genus cannot increase under a regular reduction preserving the parameter degree

The reduction of each bounded pole space lies in the corresponding bounded
pole space of the residue field and preserves its dimension. Riemann's
eventual dimension formula then compares the two actual adelic genera.
-/

@[expose] public section
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.RegularProlongation
open IsLocalRing

theorem genusFF_residue_le_of_finrank_eq
    {L : Type*} [Field L] [IsAlgClosed L] (A : ValuationSubring L)
    {F : Type*} [Field F] [Algebra L F] [IsCurveOver L F]
    {Fbar : Type*} [Field Fbar] [Algebra (ResidueField A) Fbar]
    [IsCurveOver (ResidueField A) Fbar]
    (R : RegularProlongation A F Fbar) (x : R.integers)
    (hx : Transcendental (ResidueField A) (R.residue x))
    (hfin : 0 < Module.finrank
      (IntermediateField.adjoin (ResidueField A) ({R.residue x} : Set Fbar)) Fbar)
    (hdeg : Module.finrank (IntermediateField.adjoin L ({(x : F)} : Set F)) F =
      Module.finrank
        (IntermediateField.adjoin (ResidueField A) ({R.residue x} : Set Fbar)) Fbar) :
    genusFF (ResidueField A) Fbar ≤ genusFF L F := by
  classical
  have : IsAlgClosed (ResidueField A) := CbPrime.isAlgClosed_residueField
  have : PerfectField (ResidueField A) := IsAlgClosed.perfectField _
  have : PerfectField L := IsAlgClosed.perfectField _
  have hxL : Transcendental L (x : F) := CbPrime.transcendental_coe R x hx
  have : FiniteDimensional
      (IntermediateField.adjoin (ResidueField A) ({R.residue x} : Set Fbar)) Fbar :=
    Module.finite_of_finrank_pos hfin
  have : FiniteDimensional (IntermediateField.adjoin L ({(x : F)} : Set F)) F :=
    Module.finite_of_finrank_pos (hdeg ▸ hfin)
  have : Nonempty (Place L F) := CbPrime.nonempty_place_of_transcendental hxL
  have : Nonempty (Place (ResidueField A) Fbar) := CbPrime.nonempty_place_of_transcendental hx
  have hC : ConstantsAreBase L F := constantsAreBase_of_nonempty
  have hCb : ConstantsAreBase (ResidueField A) Fbar := constantsAreBase_of_nonempty
  have : FiniteDimensional L (LSpace (0 : Divisor L F)) :=
    CbPrime.finiteDimensional_lSpace_zero_of_constantsAreBase hC
  have : FiniteDimensional (ResidueField A) (LSpace (0 : Divisor (ResidueField A) Fbar)) :=
    CbPrime.finiteDimensional_lSpace_zero_of_constantsAreBase hCb
  obtain ⟨-, -, γ, D₀, hR⟩ :=
    stichtenothGenusExists_of_perfectField_of_transcendental (x : F) hxL
  obtain ⟨-, -, γb, Db₀, hRb⟩ :=
    stichtenothGenusExists_of_perfectField_of_transcendental (R.residue x) hx
  have hγ : (genusFF L F : ℤ) = γ := CbPrime.genusFF_eq_of_riemannGenusReachedAt hC hR
  have hγb : (genusFF (ResidueField A) Fbar : ℤ) = γb :=
    CbPrime.genusFF_eq_of_riemannGenusReachedAt hCb hRb
  have hx0 : (x : F) ≠ 0 := fun h0 => hxL (h0 ▸ isAlgebraic_zero)
  have hxb0 : R.residue x ≠ 0 := fun h0 => hx (h0 ▸ isAlgebraic_zero)
  obtain ⟨D, hD, -⟩ := CbPrime.exists_poleDivisor (K := L) hx0
  obtain ⟨Db, hDb, -⟩ := CbPrime.exists_poleDivisor (K := ResidueField A) hxb0
  have hdegD := Divisor.degree_eq_finrank_adjoin_of_eq_max_neg_ord (x : F) hxL D hD
  have hdegDb := Divisor.degree_eq_finrank_adjoin_of_eq_max_neg_ord (R.residue x) hx Db hDb
  have hDD : Divisor.degree D = Divisor.degree Db := by rw [hdegD, hdegDb, hdeg]
  have hDbpos : 0 < Divisor.degree Db := by rw [hdegDb]; exact_mod_cast hfin
  have hDpos : 0 < Divisor.degree D := hDD ▸ hDbpos
  obtain ⟨m₁, hm₁⟩ := CbPrime.exists_forall_degree_nsmul_sub_ell_eq hR hDpos
  obtain ⟨m₂, hm₂⟩ := CbPrime.exists_forall_degree_nsmul_sub_ell_eq hRb hDbpos
  let m : ℕ := max m₁ m₂
  have : FiniteDimensional L (LSpace (m • D)) := finiteDimensional_lSpace _
  have : FiniteDimensional (ResidueField A) (LSpace (m • Db)) := finiteDimensional_lSpace _
  let S : Submodule (ResidueField A) Fbar := Submodule.span (ResidueField A)
    {h : Fbar | ∃ f : R.integers, (f : F) ∈ LSpace (m • D) ∧ R.residue f = h}
  have hSle : S ≤ LSpace (m • Db) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨f, hf, rfl⟩
    exact CbPrime.residue_mem_lSpace_nsmul R x hx hfin hdeg hD hDb m hf
  have hfinS : Module.finrank (ResidueField A) S = Module.finrank L (LSpace (m • D)) :=
    finrank_span_residue_eq_finrank A R x hx hfin hdeg (LSpace (m • D))
  have hell : ell (m • D) ≤ ell (m • Db) := by
    change Module.finrank L (LSpace (m • D)) ≤ Module.finrank (ResidueField A) (LSpace (m • Db))
    rw [← hfinS]
    exact Submodule.finrank_mono hSle
  have hsource := hm₁ m (le_max_left _ _)
  have htarget := hm₂ m (le_max_right _ _)
  have hdegree : Divisor.degree (m • D) = Divisor.degree (m • Db) := by
    rw [map_nsmul, map_nsmul, hDD]
  have hgenus : (genusFF (ResidueField A) Fbar : ℤ) ≤ (genusFF L F : ℤ) := by
    rw [hγ, hγb]
    omega
  exact_mod_cast hgenus

end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.RegularProlongation
