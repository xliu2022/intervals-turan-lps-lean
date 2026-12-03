/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.SimpleFieldGeneralPrincipalDivisors
public import IntervalsTuran.OriginalProof.Section2.PerfectFieldSeparating
public import IntervalsTuran.OriginalProof.Section2.AlgebraicCurveFiniteExtension

/-! # Genuine curves over perfect constants, including finite fields

The product formula on the simple field uses irreducible-polynomial residue
degrees. Norms transport principal divisors to a finite separable extension;
finite residue fields and the actual Kähler basis supply the other curve
axioms. A separating parameter is constructed over every perfect field.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve

open IntermediateField

theorem isCurveOver_of_separating_transcendental
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    {t : F} (ht : Transcendental K t) (hfin : FiniteDimensional K⟮t⟯ F)
    (hsep : Algebra.IsSeparable K⟮t⟯ F) : IsCurveOver K F := by
  have := hfin
  have := hsep
  have : HasPrincipalDivisors K K⟮t⟯ :=
    SimpleFieldPlace.hasPrincipalDivisors_arbitraryConstants t ht
  refine
    { toHasPrincipalDivisors :=
        hasPrincipalDivisors_of_finiteDimensional_of_isSeparable (F := K⟮t⟯)
      finiteResidue := ?_
      kaehler_free_rank_one :=
        ⟨TranscendentalKaehler.free ht, TranscendentalKaehler.finrank_eq_one ht⟩ }
  intro v
  have : Module.Finite K (v.restrict K⟮t⟯).ResidueField :=
    SimpleFieldPlace.finite_residueField t ht (v.restrict K⟮t⟯)
  exact Place.finite_residueField_over_constants (F := K⟮t⟯) v

theorem isCurveOver_of_perfectField_of_transcendental
    {K F : Type*} [Field K] [Field F] [Algebra K F] [PerfectField K]
    {x : F} (hx : Transcendental K x) (hfin : FiniteDimensional K⟮x⟯ F) :
    IsCurveOver K F := by
  obtain ⟨t, ht, htfin, htsep⟩ :=
    exists_separating_transcendental_of_perfectField hx hfin
  exact isCurveOver_of_separating_transcendental ht htfin htsep

theorem isCurveOver_of_perfectField_of_exists_transcendental
    {K F : Type*} [Field K] [Field F] [Algebra K F] [PerfectField K]
    (hfg : ∃ x : F, Transcendental K x ∧ FiniteDimensional K⟮x⟯ F) :
    IsCurveOver K F := by
  obtain ⟨x, hx, hfin⟩ := hfg
  exact isCurveOver_of_perfectField_of_transcendental hx hfin

theorem exists_place_of_separating_transcendental
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    (t : F) (ht : Transcendental K t)
    [FiniteDimensional K⟮t⟯ F] [Algebra.IsSeparable K⟮t⟯ F] :
    Nonempty (Place K F) := by
  let v : Place K K⟮t⟯ := SimpleFieldPlace.basePlace t ht 0
  have hs := Place.sum_ramificationIndex_mul_inertiaDeg_fiberOver (F' := F) v
  have hpos : 0 < Module.finrank K⟮t⟯ F := Module.finrank_pos
  have hne : (v.fiberOver F).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h] at hs
    simp only [Finset.sum_empty] at hs
    omega
  obtain ⟨w, -⟩ := hne
  exact ⟨w⟩

theorem exists_place_of_perfectField_of_transcendental
    {K F : Type*} [Field K] [Field F] [Algebra K F] [PerfectField K]
    {x : F} (hx : Transcendental K x) (hfin : FiniteDimensional K⟮x⟯ F) :
    Nonempty (Place K F) := by
  obtain ⟨t, ht, htfin, htsep⟩ :=
    exists_separating_transcendental_of_perfectField hx hfin
  have := htfin
  have := htsep
  exact exists_place_of_separating_transcendental t ht

end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve
