/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Generalizes the verified finite-different and local-coefficient arguments to
all finite transcendental extensions of perfect constant fields.
-/
module

public import IntervalsTuran.OriginalProof.Section2.PerfectLocalDifferentials
public import IntervalsTuran.OriginalProof.Section2.GlobalDifferentialSupport
public import IntervalsTuran.OriginalProof.Section2.CanonicalDivisors

/-! # Actual canonical differential divisors over perfect constants

The different ideal controls the support of a separating parameter's native
differential. Actual local derivative integrality makes its order zero away
from those places. Every nonzero differential is a scalar multiple of this
parameter differential, giving the original canonical-divisor structure.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.PerfectDifferentialSupport
open IntermediateField KaehlerDifferential

variable {K F : Type*} [Field K] [Field F] [Algebra K F] [PerfectField K]

section Local
variable {x : F} (hx : Transcendental K x) [FiniteDimensional K⟮x⟯ F]
include hx

theorem ordDifferential_D_eq_zero_of_span_eq_top (P : Place K F)
    (s : P.toValuationSubring)
    (hs : Submodule.span P.toValuationSubring
      ({KaehlerDifferential.D K P.toValuationSubring s} : Set Ω[P.toValuationSubring⁄K]) = ⊤) :
    P.ordDifferential (KaehlerDifferential.D K (F) (s : F)) = 0 := by
  haveI : IsCurveOver K F := isCurveOver_of_perfectField_of_transcendental hx inferInstance
  haveI : P.DCoordGenerates := PerfectLocalDifferentials.dCoordGenerates hx P
  let π : P.toValuationSubring :=
    (IsDiscreteValuationRing.exists_irreducible P.toValuationSubring).choose
  have hmem : KaehlerDifferential.D K P.toValuationSubring π ∈
      Submodule.span P.toValuationSubring
        ({KaehlerDifferential.D K P.toValuationSubring s} : Set Ω[P.toValuationSubring⁄K]) := by
    rw [hs]
    exact Submodule.mem_top
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hmem
  have h2 : P.dCoord = (b : F) •
      KaehlerDifferential.D K (F) (s : F) := by
    have h := congrArg (KaehlerDifferential.map K K P.toValuationSubring (F)) hb
    rw [LinearMap.map_smul_of_tower, KaehlerDifferential.map_D,
      KaehlerDifferential.map_D] at h
    calc
      P.dCoord = b • KaehlerDifferential.D K (F) (s : F) := h.symm
      _ = (b : F) • KaehlerDifferential.D K (F) (s : F) :=
        (algebraMap_smul (F) b _).symm
  let a := P.differentialCoeff (KaehlerDifferential.D K (F) (s : F))
  have ha : a ∈ P.toValuationSubring :=
    PerfectLocalDifferentials.differentialCoeff_D_mem hx P s.2
  have hba : (b : F) * a = 1 := by
    have h := congrArg P.differentialCoeff h2
    simpa only [P.differentialCoeff_dCoord, P.differentialCoeff_smul] using h.symm
  have ha0 : a ≠ 0 := by intro h; rw [h, mul_zero] at hba; exact zero_ne_one hba
  have hb0 : (b : F) ≠ 0 := by
    intro h; rw [h, zero_mul] at hba; exact zero_ne_one hba
  have hsum : P.ord (b : F) + P.ord a = 0 := by
    rw [← P.ord_mul hb0 ha0, hba, P.ord_one]
  have haord := P.ord_nonneg_of_mem ha
  have hbord := P.ord_nonneg_of_mem b.2
  change P.ord a = 0
  omega


end Local

theorem finite_support_D_of_separating {t : F} (ht : Transcendental K t)
    [FiniteDimensional K⟮t⟯ F] [Algebra.IsSeparable K⟮t⟯ F] :
    {P : Place K F | P.ordDifferential (D K F t) ≠ 0}.Finite := by
  haveI : IsCurveOver K F := isCurveOver_of_separating_transcendental ht inferInstance inferInstance
  exact GlobalDifferentialSupport.finite_support_D_of_local_span ht
    (finite_setOf_ord_ne_zero_of_hasPrincipalDivisors t)
    (ordDifferential_D_eq_zero_of_span_eq_top ht)

/-- Every nonzero native differential has an actual finite divisor, over any
perfect constant field. The original place orders are retained. -/
theorem finite_support {x : F} (hx : Transcendental K x) [FiniteDimensional K⟮x⟯ F]
    {ω : Ω[F⁄K]} (hω : ω ≠ 0) :
    {P : Place K F | P.ordDifferential ω ≠ 0}.Finite := by
  classical
  obtain ⟨t, ht, hfin, hsep⟩ := exists_separating_transcendental_of_perfectField hx inferInstance
  haveI := hfin
  haveI := hsep
  haveI : IsCurveOver K F := isCurveOver_of_separating_transcendental ht hfin hsep
  let b := TranscendentalKaehler.basis ht
  let a := (b.repr ω) ()
  have hrep : a • D K F t = ω := by
    change ((TranscendentalKaehler.basis ht).repr ω) () • D K F t = ω
    rw [← TranscendentalKaehler.basis_apply ht]
    simpa only [Fintype.sum_unique] using (TranscendentalKaehler.basis ht).sum_repr ω
  have ha : a ≠ 0 := by
    intro h
    apply hω
    rw [h, zero_smul] at hrep
    exact hrep.symm
  apply ((finite_setOf_ord_ne_zero_of_hasPrincipalDivisors a).union
    (finite_support_D_of_separating ht)).subset
  intro P hP
  change P.ord a ≠ 0 ∨ P.ordDifferential (D K F t) ≠ 0
  haveI : P.DCoordGenerates := PerfectLocalDifferentials.dCoordGenerates ht P
  by_cases h₁ : P.ord a = 0
  · refine Or.inr ?_
    intro h₂
    apply hP
    have hcoeff : P.differentialCoeff (D K F t) ≠ 0 := by
      intro h
      have he := P.differentialCoeff_smul_dCoord (D K F t)
      rw [h, zero_smul] at he
      exact TranscendentalKaehler.D_ne_zero ht he.symm
    rw [← hrep, P.ordDifferential_smul ha hcoeff, h₁, h₂, add_zero]
  · exact Or.inl h₁

/-- The original canonical-divisor structure follows from actual finite support. -/
theorem hasCanonicalDivisor {x : F} (hx : Transcendental K x) [FiniteDimensional K⟮x⟯ F] :
    HasCanonicalDivisor (K := K) (F := F) :=
  hasCanonicalDivisor_iff_finite_support.mpr fun _ hω => finite_support hx hω

end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.PerfectDifferentialSupport

