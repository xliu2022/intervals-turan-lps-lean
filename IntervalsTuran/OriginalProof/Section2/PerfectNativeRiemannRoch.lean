/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.PerfectDifferentialSupport
public import IntervalsTuran.OriginalProof.Section2.AlgebraicCurveResidueDuality
public import IntervalsTuran.OriginalProof.Section2.SeparableRiemannGenus
public import IntervalsTuran.OriginalProof.Section2.AlgebraicCurveCohomology

/-! # Native Riemann--Roch from the actual global residue identity

The reached adelic genus is identified with the original H1 genus. A global
residue identity then identifies the divisor of each native differential with
the maximal Weil divisor. The global residue identity remains explicit here;
its separate construction in arbitrary characteristic is not assumed proved.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open IntermediateField KaehlerDifferential
namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve
namespace NativeRiemannRoch

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

scoped instance canonicalLocalResidue : HasCanonicalLocalResidueKStar K F where
  dataKStar v := v.canonicalLocalResidueDataKOfExtend

theorem separableResidue [PerfectField K] [IsCurveOver K F] : HasSeparableResidue K F where
  trace_ne_zero v := by
    haveI := IsCurveOver.finite_residueField v
    exact Algebra.trace_ne_zero K v.ResidueField

variable [PerfectField K] [IsCurveOver K F]
variable [HasCanonicalDivisor (K := K) (F := F)] [∀ v : Place K F, v.DCoordGenerates]

theorem degree_and_riemannRoch_of_residueTheoremK
    (hfg : ∃ x : F, Transcendental K x ∧ FiniteDimensional K⟮x⟯ F)
    (hC : ConstantsAreBase K F) (hRT : ResidueTheoremK K F) :
    (∀ {ω : Ω[F⁄K]} (hω : ω ≠ 0),
      Divisor.degree (canonicalDivisorOf hω) = 2 * (genusFF K F : ℤ) - 2) ∧
    (∀ {ω : Ω[F⁄K]} (hω : ω ≠ 0) (D : Divisor K F),
      (ell D : ℤ) - (ell (canonicalDivisorOf hω - D) : ℤ) =
        Divisor.degree D + 1 - (genusFF K F : ℤ)) := by
  classical
  obtain ⟨x, hx, hfin⟩ := hfg
  haveI := hfin
  haveI : HasSeparableResidue K F := separableResidue
  obtain ⟨hne, hfin0, γ, D₀, hR⟩ :=
    stichtenothGenusExists_of_perfectField_of_transcendental x hx
  haveI : Nonempty (Place K F) := hne
  have hidx := (indexOfSpecialty_eq_of_genusReached hR (0 : Divisor K F)).2
  have hzero : indexOfSpecialty (0 : Divisor K F) = genusFF K F :=
    indexOfSpecialty_eq_finrank_H1 0
  have hγ : (genusFF K F : ℤ) = γ := by
    rw [hzero, ell_zero_eq_one_of_constantsAreBase hC, map_zero] at hidx
    push_cast at hidx
    linarith
  have hs := fun {η : Ω[F⁄K]} (hη : η ≠ 0) =>
    exists_weilMax_of_residueTheoremK hRT hη
  constructor
  · intro ω hω
    rw [hγ]
    exact degree_canonicalDivisor_eq_of_weilMax hR hs hC hω
  · intro ω hω D
    obtain ⟨φ, hne, hmem, hmax⟩ := hs hω
    have hd := finrank_omegaSpace_eq_ell_of_genusReached_of_weilMax
      hR hω hne hmem hmax D
    have hi := (indexOfSpecialty_eq_of_genusReached hR D).2
    rw [← finrank_omegaSpace_eq_indexOfSpecialty, hd] at hi
    rw [hγ]
    linarith

end NativeRiemannRoch
end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve

