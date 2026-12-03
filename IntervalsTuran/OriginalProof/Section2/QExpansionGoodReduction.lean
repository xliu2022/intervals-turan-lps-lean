/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in the file LICENSE.
Source: TianyiPeng/fermats-last-theorem,
9e5f05a13048588eeef806e16f4cb2161801bc8a,
P2M/Sol/S_ModularCurve_reductionInputsQExpModL_of_finrank_le_of_genusFF_eq.lean.
-/
module

public import IntervalsTuran.OriginalProof.Section2.QExpansionRegularProlongation
public import IntervalsTuran.OriginalProof.Section2.QExpansionIntegralGenerators
public import IntervalsTuran.OriginalProof.Section2.RegularProlongationGoodReduction
public import IntervalsTuran.OriginalProof.Section2.PerfectConstantCurve

/-! # Specialization on the actual modular q-expansion fields

This constructs the original place/divisor/Picard reduction data from the two
geometric good-reduction conclusions: preservation of the parameter extension
degree and preservation of genus. Both hypotheses remain explicit here; their
GammaH specialization is a separate theorem.
-/

@[expose] public section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
open IntervalsTuran.OriginalProof.Section2.AlgebraicCurve
open ModularCurve Polynomial IntermediateField

namespace IntervalsTuran.OriginalProof.Section2.QExpDeuring
variable {L : Type*} [Field L] [Algebra ℚ L] (A : ValuationSubring L)
variable (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ))
local notation "FF" => laurentBaseChange L (qExpFunctionFieldC ℚ Γ)
local notation "kk" => IsLocalRing.ResidueField A
local notation "Fb" => qExpFunctionFieldC (IsLocalRing.ResidueField A) Γ

theorem exists_placeMap (hmem : ∀ f : gaussRing A Γ, resHom A Γ f ∈ qExpFunctionFieldC kk Γ) [IsAlgClosed L] [IsCurveOver L FF] [IsCurveOver kk Fb]
    (hfin : Module.finrank (IntermediateField.adjoin L {(jF Γ : FF)}) FF =
      Module.finrank (IntermediateField.adjoin kk {(jbar Γ kk : Fb)}) Fb)
    (hpos : 0 < Module.finrank (IntermediateField.adjoin kk {(jbar Γ kk : Fb)}) Fb)
    (hgood : genusFF kk Fb = genusFF L FF) :
    ∃ r : Place L FF → Place kk Fb,
      ∀ f : gaussRing A Γ, resF A Γ hmem f ≠ 0 → ∀ D : Divisor L FF, (∀ P, D P = P.ord (f : FF)) →
        ∀ Q, Finsupp.mapDomain r D Q = Q.ord (resF A Γ hmem f : Fb) :=
  AlgebraicCurve.exists_placeMap_mapDomain_eq_ord_of_good_constantReduction A
    (gaussRing A Γ) (resF A Γ hmem) (algebraMap_mem_gaussRing_iff A Γ) (resF_surjective A Γ hmem)
    (ker_resF A Γ hmem) (fun a => resF_algebraMap A Γ hmem a _) (exists_smul_mem_resF A Γ hmem)
    ⟨⟨jF Γ, jF_mem_gaussRing A Γ⟩, by
      rw [resF_jF]
      exact ⟨transcendental_jbar Γ kk, hpos, hfin⟩⟩
    hgood


end IntervalsTuran.OriginalProof.Section2.QExpDeuring

open IntervalsTuran.OriginalProof.Section2

open IntervalsTuran.OriginalProof.Section2.QExpDeuring in
set_option synthInstance.maxHeartbeats 1600000 in
set_option maxHeartbeats 3200000 in
theorem ModularCurve.reductionInputsQExpModL_of_finrank_le_of_genusFF_eq
    (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)) [Γ.FiniteIndex]
    (hT : ModularGroup.T ∈ Γ) (A : ValuationSubring (AlgebraicClosure ℚ))
    (hdeg : ∀ (x : ModularCurve.qExpFunctionFieldC (IsLocalRing.ResidueField A) Γ)
      (y : ModularCurve.laurentBaseChange (AlgebraicClosure ℚ) (ModularCurve.qExpFunctionFieldC ℚ Γ)),
      (x : LaurentSeries (IsLocalRing.ResidueField A)) =
          ModularCurve.jqModC (IsLocalRing.ResidueField A) →
      (y : LaurentSeries (AlgebraicClosure ℚ)) = ModularCurve.jqModC (AlgebraicClosure ℚ) →
      Module.finrank
          (IntermediateField.adjoin (AlgebraicClosure ℚ)
            ({y} : Set (ModularCurve.laurentBaseChange (AlgebraicClosure ℚ)
              (ModularCurve.qExpFunctionFieldC ℚ Γ))))
          (ModularCurve.laurentBaseChange (AlgebraicClosure ℚ) (ModularCurve.qExpFunctionFieldC ℚ Γ)) ≤
        Module.finrank
          (IntermediateField.adjoin (IsLocalRing.ResidueField A)
            ({x} : Set (ModularCurve.qExpFunctionFieldC (IsLocalRing.ResidueField A) Γ)))
          (ModularCurve.qExpFunctionFieldC (IsLocalRing.ResidueField A) Γ))
    (hgen : AlgebraicCurve.genusFF (IsLocalRing.ResidueField A)
        (ModularCurve.qExpFunctionFieldC (IsLocalRing.ResidueField A) Γ) =
      AlgebraicCurve.genusFF (AlgebraicClosure ℚ)
        (ModularCurve.laurentBaseChange (AlgebraicClosure ℚ) (ModularCurve.qExpFunctionFieldC ℚ Γ))) :
    ModularCurve.ReductionInputsQExpModL A Γ := by

  obtain ⟨x, hx, htr, hfinb, hleP⟩ :=
    ModularCurve.exists_transcendental_finiteDimensional_qExpFunctionFieldC_residueField
      (AlgebraicClosure ℚ) A Γ hT
  obtain rfl : x = jbar Γ (IsLocalRing.ResidueField A) := Subtype.ext hx
  haveI := hfinb
  have hpos : 0 < Module.finrank
      (IntermediateField.adjoin (IsLocalRing.ResidueField A) {(jbar Γ (IsLocalRing.ResidueField A) :
        qExpFunctionFieldC (IsLocalRing.ResidueField A) Γ)})
      (qExpFunctionFieldC (IsLocalRing.ResidueField A) Γ) := Module.finrank_pos
  have h1 := hleP (jF Γ) (coe_jF Γ)
  haveI : Module.Finite (IntermediateField.adjoin (AlgebraicClosure ℚ)
      {(jF Γ : laurentBaseChange (AlgebraicClosure ℚ) (qExpFunctionFieldC ℚ Γ))})
      (laurentBaseChange (AlgebraicClosure ℚ) (qExpFunctionFieldC ℚ Γ)) :=
    Module.finite_of_finrank_pos (lt_of_lt_of_le hpos h1)
  have h2 := hdeg (jbar Γ (IsLocalRing.ResidueField A)) (jF Γ) rfl (coe_jF Γ)
  have hfin := le_antisymm h2 h1
  have hmem : ∀ f : gaussRing A Γ, resHom A Γ f ∈ qExpFunctionFieldC (IsLocalRing.ResidueField A) Γ :=
    resHom_mem A Γ h2

  haveI : IsAlgClosed (IsLocalRing.ResidueField A) := ValuationSubring.isAlgClosed_residueField A
  haveI : PerfectField (IsLocalRing.ResidueField A) := IsAlgClosed.perfectField _
  haveI : IsCurveOver (AlgebraicClosure ℚ) (laurentBaseChange (AlgebraicClosure ℚ) (qExpFunctionFieldC ℚ Γ)) := by
    obtain ⟨z, hz, hzfin⟩ :=
      ModularCurve.JOneES.exists_transcendental_finiteDimensional_laurentBaseChange (AlgebraicClosure ℚ) Γ hT
    exact AlgebraicCurve.isCurveOver_of_perfectField_of_exists_transcendental ⟨z, hz, hzfin⟩
  haveI : IsCurveOver (IsLocalRing.ResidueField A) (qExpFunctionFieldC (IsLocalRing.ResidueField A) Γ) :=
    AlgebraicCurve.isCurveOver_of_perfectField_of_exists_transcendental ⟨jbar Γ (IsLocalRing.ResidueField A), htr, hfinb⟩

  obtain ⟨r, hr⟩ := exists_placeMap A Γ hmem hfin hpos hgen
  refine ⟨r, ⟨fun P => ?_, fun y hy hyk hy0 D hD Q => ?_⟩,
    IntervalsTuran.OriginalProof.Section2.QExpIntegralGenerators.laurentPrincipalGeneratedByIntegral_of A Γ hT fun y hyF => ?_⟩
  · rw [IsCurveOver.deg_eq_one_of_isAlgClosed (K := IsLocalRing.ResidueField A) (r P),
      IsCurveOver.deg_eq_one_of_isAlgClosed (K := AlgebraicClosure ℚ) P]
  · have hres : resF A Γ hmem ⟨⟨ι A y, hy⟩, ι_mem_gaussRing A Γ hy⟩ =
        ⟨ϖ A y, hyk⟩ := Subtype.ext (resHom_ι A Γ hy)
    have hne : resF A Γ hmem ⟨⟨ι A y, hy⟩, ι_mem_gaussRing A Γ hy⟩ ≠ 0 := by
      rw [hres]; exact fun h => hy0 (congrArg Subtype.val h)
    have := hr ⟨⟨ι A y, hy⟩, ι_mem_gaussRing A Γ hy⟩ hne D hD Q
    rwa [hres] at this
  · have h := hmem ⟨⟨ι A y, hyF⟩, ι_mem_gaussRing A Γ hyF⟩
    rwa [resHom_ι A Γ hyF] at h

