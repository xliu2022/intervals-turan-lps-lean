/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in the file LICENSE.
Source: TianyiPeng/fermats-last-theorem,
9e5f05a13048588eeef806e16f4cb2161801bc8a.
Exact source retained under verification/resume-work/torsion/reduction-upstream/.
-/
module

public import IntervalsTuran.OriginalProof.Section2.RegularProlongationIntegralClosure
public import IntervalsTuran.OriginalProof.Section2.RegularProlongationDivisorSpecialization

@[expose] public section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option linter.deprecated false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2
open AlgebraicCurve IsLocalRing Polynomial


open AlgebraicCurve

theorem AlgebraicCurve.exists_placeMap_mapDomain_eq_ord_of_good_constantReduction
    {L : Type*} [Field L] [IsAlgClosed L] (A : ValuationSubring L)
    {F : Type*} [Field F] [Algebra L F] [IsCurveOver L F]
    {Fbar : Type*} [Field Fbar] [Algebra (IsLocalRing.ResidueField A) Fbar]
    [IsCurveOver (IsLocalRing.ResidueField A) Fbar]
    (O : ValuationSubring F) (res : O →+* Fbar)
    (hOA : ∀ c : L, algebraMap L F c ∈ O ↔ c ∈ A)
    (hsurj : Function.Surjective res)
    (hker : RingHom.ker res = IsLocalRing.maximalIdeal O)
    (hconst : ∀ a : A, res ⟨algebraMap L F a, (hOA a).mpr a.2⟩ =
      algebraMap (IsLocalRing.ResidueField A) Fbar (IsLocalRing.residue A a))
    (he : ∀ f : F, f ≠ 0 → ∃ c : L, ∃ h : c • f ∈ O, res ⟨c • f, h⟩ ≠ 0)
    (hreg : ∃ x : O, Transcendental (IsLocalRing.ResidueField A) (res x) ∧
      0 < Module.finrank
        (IntermediateField.adjoin (IsLocalRing.ResidueField A) ({res x} : Set Fbar)) Fbar ∧
      Module.finrank (IntermediateField.adjoin L ({(x : F)} : Set F)) F =
        Module.finrank
          (IntermediateField.adjoin (IsLocalRing.ResidueField A) ({res x} : Set Fbar)) Fbar)
    (hgood : genusFF (IsLocalRing.ResidueField A) Fbar = genusFF L F) :
    ∃ r : Place L F → Place (IsLocalRing.ResidueField A) Fbar,
      ∀ f : O, res f ≠ 0 → ∀ D : Divisor L F, (∀ P, D P = P.ord (f : F)) →
        ∀ Q, Finsupp.mapDomain r D Q = Q.ord (res f) := by

  let R : RegularProlongation A F Fbar :=
    { integers := O
      residue := res
      algebraMap_mem_iff := hOA
      residue_surjective := hsurj
      ker_residue := hker
      residue_algebraMap := hconst
      exists_smul_mem := he }
  obtain ⟨x, hx, hfin, hdeg⟩ := hreg

  have hchart :
      (∀ h : Fbar, IsIntegral (Algebra.adjoin (IsLocalRing.ResidueField A) {R.residue x}) h →
        ∃ f : R.integers, IsIntegral (Algebra.adjoin L {(x : F)}) (f : F) ∧ R.residue f = h) ∧
      (∀ h : Fbar, IsIntegral (Algebra.adjoin (IsLocalRing.ResidueField A) {(R.residue x)⁻¹}) h →
        ∃ f : R.integers, IsIntegral (Algebra.adjoin L {(x : F)⁻¹}) (f : F) ∧ R.residue f = h) :=
    RegularProlongation.residue_integralClosure_surjective_of_genusFF_eq
      A R x hx hfin hdeg hgood

  exact
    RegularProlongation.exists_placeMap_mapDomain_eq_ord_of_residue_integralClosure_surjective
      A R x hx hfin hdeg hchart

end IntervalsTuran.OriginalProof.Section2
