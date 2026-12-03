/-
Exact original curve contracts on the already-verified native carriers.
The separating-parameter, principal-divisor, residue-degree and genus proofs
are reused directly. The degree-one constant-field statement follows from
the proved native bound on L(0), without any algebraic-closedness assumption.
-/
module
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.NativeCore
public import IntervalsTuran.OriginalProof.Section2.PerfectConstantCurve
public import IntervalsTuran.OriginalProof.Section2.CurveSeparatingParameter
public import IntervalsTuran.OriginalProof.Section2.SeparableRiemannGenus
public import IntervalsTuran.OriginalProof.Section2.DivisorFunctionSpaceFinite

@[expose] public section
p2m_native_aliases
set_option autoImplicit false
noncomputable section
open KaehlerDifferential

namespace AlgebraicCurve

theorem isCurveOver_of_transcendental
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    {x : F} (htr : Transcendental K x)
    (hfd : FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F)
    (hsep : Algebra.IsSeparable (IntermediateField.adjoin K ({x} : Set F)) F) :
    IsCurveOver K F :=
  isCurveOver_of_separating_transcendental htr hfd hsep

theorem hasPrincipalDivisors_of_transcendental_of_isSeparable
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    {x : F} (htr : Transcendental K x)
    (hfd : FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F)
    (hsep : Algebra.IsSeparable (IntermediateField.adjoin K ({x} : Set F)) F) :
    HasPrincipalDivisors K F :=
  (isCurveOver_of_transcendental htr hfd hsep).toHasPrincipalDivisors

theorem kaehlerRankOne_of_transcendental
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    {x : F} (htr : Transcendental K x)
    (hsep : Algebra.IsSeparable (IntermediateField.adjoin K ({x} : Set F)) F) :
    Module.Free F Ω[F⁄K] ∧ Module.finrank F Ω[F⁄K] = 1 := by
  letI := hsep
  exact ⟨TranscendentalKaehler.free htr, TranscendentalKaehler.finrank_eq_one htr⟩

theorem Place.finite_residueField_of_finiteDimensional
    {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
    [Algebra F F'] [IsScalarTower K F F'] [FiniteDimensional F F']
    (w : Place K F') : Module.Finite (w.restrict F).ResidueField w.ResidueField :=
  Place.finite_residueField w

theorem stichtenothGenusExists_of_isCurveOver
    {K F : Type*} [Field K] [Field F] [Algebra K F] [PerfectField K]
    [Algebra.EssFiniteType K F] [IsCurveOver K F] (_hC : ConstantsAreBase K F) :
    StichtenothGenusExists K F := by
  obtain ⟨x, hx, hfin, -⟩ := IsCurveOver.exists_separating_transcendental (K := K) (F := F)
  letI := hfin
  exact stichtenothGenusExists_of_perfectField_of_transcendental x hx

theorem constantsAreBase_of_deg_eq_one
    {K F : Type*} [Field K] [Field F] [Algebra K F] [HasPrincipalDivisors K F]
    (v₀ : Place K F) (hdeg : v₀.deg = 1) : ConstantsAreBase K F := by
  letI : Module.Finite K v₀.ResidueField :=
    Module.finite_of_finrank_pos (by change 0 < v₀.deg; omega)
  obtain ⟨hfinite, hbound⟩ := finite_and_ell_bound_of_place v₀ hdeg (0 : Divisor K F)
  letI : Module.Finite K (LSpace (0 : Divisor K F)) := hfinite
  let oneL : LSpace (0 : Divisor K F) := ⟨1, one_mem_lSpace_zero⟩
  have hone : oneL ≠ 0 := fun h => one_ne_zero (congrArg Subtype.val h)
  letI : Nontrivial (LSpace (0 : Divisor K F)) := ⟨⟨oneL, 0, hone⟩⟩
  have hpos : 0 < Module.finrank K (LSpace (0 : Divisor K F)) := Module.finrank_pos
  have hdim : Module.finrank K (LSpace (0 : Divisor K F)) = 1 := by
    simp only [map_zero, zero_add, Int.toNat_one] at hbound
    exact Nat.le_antisymm hbound hpos
  ext f
  constructor
  · intro hf
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' oneL hone).mp hdim ⟨f, hf⟩
    refine ⟨c, ?_⟩
    simpa [oneL, Algebra.smul_def] using congrArg Subtype.val hc
  · rintro ⟨c, rfl⟩
    exact algebraMap_mem_lSpace_zero c

end AlgebraicCurve

#print axioms AlgebraicCurve.isCurveOver_of_transcendental
#print axioms AlgebraicCurve.hasPrincipalDivisors_of_transcendental_of_isSeparable
#print axioms AlgebraicCurve.kaehlerRankOne_of_transcendental
#print axioms AlgebraicCurve.Place.finite_residueField_of_finiteDimensional
#print axioms AlgebraicCurve.stichtenothGenusExists_of_isCurveOver
#print axioms AlgebraicCurve.constantsAreBase_of_deg_eq_one
