/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
-/
module
public import IntervalsTuran.OriginalProof.Section2.ConstantReduction
public import IntervalsTuran.OriginalProof.Section2.QExpansionGoodReduction
public import IntervalsTuran.OriginalProof.Section2.DivisorTorsionAgreement

/-! # The actual Gauss constant reduction and agreement on torsion

The place map obtained from the regular Gauss prolongation defines an actual
constant reduction. Its Picard map agrees on torsion with every choice of the
original Laurent reduction inputs. Agreement follows from integral principal
generators and the torsion-freeness of the target divisor group.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

open IntervalsTuran.OriginalProof.Section2.AlgebraicCurve
open ModularCurve IntermediateField

namespace IntervalsTuran.OriginalProof.Section2.QExpDeuring

variable {L : Type*} [Field L] [Algebra ℚ L] [IsAlgClosed L]
  (A : ValuationSubring L)
  (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ))

local notation "FF" => laurentBaseChange L (qExpFunctionFieldC ℚ Γ)
local notation "kk" => IsLocalRing.ResidueField A
local notation "Fb" => qExpFunctionFieldC kk Γ

variable [IsCurveOver L (laurentBaseChange L (qExpFunctionFieldC ℚ Γ))]
  [IsCurveOver (IsLocalRing.ResidueField A) (qExpFunctionFieldC (IsLocalRing.ResidueField A) Γ)]
  (hmem : ∀ f : gaussRing A Γ, resHom A Γ f ∈ qExpFunctionFieldC (IsLocalRing.ResidueField A) Γ)
  (hfin : Module.finrank
      (IntermediateField.adjoin L {(jF Γ : laurentBaseChange L (qExpFunctionFieldC ℚ Γ))})
      (laurentBaseChange L (qExpFunctionFieldC ℚ Γ)) =
    Module.finrank (IntermediateField.adjoin (IsLocalRing.ResidueField A)
      {(jbar Γ (IsLocalRing.ResidueField A) : qExpFunctionFieldC (IsLocalRing.ResidueField A) Γ)})
      (qExpFunctionFieldC (IsLocalRing.ResidueField A) Γ))
  (hpos : 0 < Module.finrank (IntermediateField.adjoin (IsLocalRing.ResidueField A)
      {(jbar Γ (IsLocalRing.ResidueField A) : qExpFunctionFieldC (IsLocalRing.ResidueField A) Γ)})
      (qExpFunctionFieldC (IsLocalRing.ResidueField A) Γ))
  (hgood : genusFF (IsLocalRing.ResidueField A) (qExpFunctionFieldC (IsLocalRing.ResidueField A) Γ) =
    genusFF L (laurentBaseChange L (qExpFunctionFieldC ℚ Γ)))

def constantReduction : ConstantReduction A FF Fb := by
  letI : IsAlgClosed kk := ValuationSubring.isAlgClosed_residueField A
  let hex := exists_placeMap A Γ hmem hfin hpos hgood
  exact {
    integers := gaussRing A Γ
    residue := resF A Γ hmem
    placeMap := hex.choose
    algebraMap_mem_iff := algebraMap_mem_gaussRing_iff A Γ
    residue_surjective := resF_surjective A Γ hmem
    ker_residue := ker_resF A Γ hmem
    residue_algebraMap := fun a => resF_algebraMap A Γ hmem a _
    exists_smul_mem := exists_smul_mem_resF A Γ hmem
    deg_placeMap := fun P => by
      rw [IsCurveOver.deg_eq_one_of_isAlgClosed (K := kk),
        IsCurveOver.deg_eq_one_of_isAlgClosed (K := L)]
    mapDomain_placeMap := hex.choose_spec }

theorem constantReduction_isLaurentPlaceReduction :
    IsLaurentPlaceReduction A (IsLocalRing.residue A)
      (qExpFunctionFieldC ℚ Γ) (qExpFunctionFieldC kk Γ)
      (constantReduction A Γ hmem hfin hpos hgood).placeMap := by
  let R := constantReduction A Γ hmem hfin hpos hgood
  refine ⟨R.deg_placeMap, ?_⟩
  intro y hy hyk hy0 D hD Q
  have hres : resF A Γ hmem ⟨⟨ι A y, hy⟩, ι_mem_gaussRing A Γ hy⟩ =
      ⟨ϖ A y, hyk⟩ := Subtype.ext (resHom_ι A Γ hy)
  have hne : resF A Γ hmem ⟨⟨ι A y, hy⟩, ι_mem_gaussRing A Γ hy⟩ ≠ 0 := by
    rw [hres]
    exact fun h => hy0 (congrArg Subtype.val h)
  have h := R.mapDomain_placeMap ⟨⟨ι A y, hy⟩, ι_mem_gaussRing A Γ hy⟩ hne D hD Q
  change Finsupp.mapDomain R.placeMap D Q =
    Q.ord (resF A Γ hmem ⟨⟨ι A y, hy⟩, ι_mem_gaussRing A Γ hy⟩) at h
  rwa [hres] at h

theorem constantReduction_pic0Map_eq_of_torsion
    (h : LaurentReductionInputs A (IsLocalRing.residue A)
      (qExpFunctionFieldC ℚ Γ) (qExpFunctionFieldC kk Γ))
    (z : Pic0 L FF) (m : ℕ) (hm : m ≠ 0) (hz : m • z = 0) :
    (constantReduction A Γ hmem hfin hpos hgood).pic0Map z =
      laurentReductionPic0 h.choose h.choose_spec.1 h.choose_spec.2 z := by
  let R := constantReduction A Γ hmem hfin hpos hgood
  have hR := constantReduction_isLaurentPlaceReduction A Γ hmem hfin hpos hgood
  obtain ⟨D, rfl⟩ := Pic0.mk_surjective z
  have heq := Divisor.hom_eq_of_agree_on_principal_generators_of_torsion
    (laurentIntegralPrincipalDivisors A (IsLocalRing.residue A)
      (qExpFunctionFieldC ℚ Γ) (qExpFunctionFieldC kk Γ))
    h.choose_spec.2 R.divMap (Finsupp.mapDomain.addMonoidHom h.choose)
    (fun E hE => by
      obtain ⟨y, hy, hyk, hy0, hEy⟩ := hE
      ext Q
      exact (hR.2 y hy hyk hy0 E hEy Q).trans
        (h.choose_spec.1.2 y hy hyk hy0 E hEy Q).symm)
    D m hm hz
  rw [ConstantReduction.pic0Map_mk, laurentReductionPic0_mk]
  apply congrArg Pic0.mk
  exact Subtype.ext heq

end IntervalsTuran.OriginalProof.Section2.QExpDeuring
