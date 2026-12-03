/- Prime-to-residue-characteristic Picard torsion has trivial specialization kernel.
The degree-preserving regular parameter is supplied explicitly here and proved
for the actual Gamma-zero reduction in the application module. -/
module
public import IntervalsTuran.OriginalProof.Section2.ConstantReduction
public import IntervalsTuran.OriginalProof.Section2.RegularProlongationKummerLifting
public import IntervalsTuran.OriginalProof.Section2.PerfectConstantCurve
public import IntervalsTuran.OriginalProof.Section2.ConstantFieldConstants
public import IntervalsTuran.OriginalProof.Section2.AlgebraicCurvePicard
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
namespace IntervalsTuran.OriginalProof.Section2
open AlgebraicCurve IsLocalRing


set_option autoImplicit false

namespace TorsionInjectsUnderGoodReduction

open IsLocalRing

section Classes

variable {K : Type*} {F : Type*} [Field K] [Field F] [Algebra K F]

private theorem mk_nsmul (n : ℕ) (D : Divisor.degZero (K := K) (F := F)) :
    Pic0.mk (n • D) = n • Pic0.mk D := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, succ_nsmul, Pic0.mk_add, ih]

private theorem mk_eq_zero_iff (D : Divisor.degZero (K := K) (F := F)) :
    Pic0.mk D = 0 ↔ (D : Divisor K F) ∈ Divisor.principal (K := K) (F := F) :=
  (QuotientAddGroup.eq_zero_iff D).trans AddSubgroup.mem_addSubgroupOf

private theorem nsmul_apply (n : ℕ) (D : Divisor K F) (v : Place K F) : (n • D) v = (n : ℤ) * D v := by
  rw [Finsupp.smul_apply, nsmul_eq_mul]

private theorem ord_pow (v : Place K F) (f : F) (n : ℕ) : v.ord (f ^ n) = (n : ℤ) * v.ord f := by
  rw [← zpow_natCast, v.ord_zpow]

private theorem mem_torsion_iff (n : ℕ) (x : Pic0 K F) : x ∈ Pic0.torsion K F n ↔ n • x = 0 := by
  rw [Pic0.mem_torsion, natCast_zsmul]

end Classes

section Injective

variable {L : Type*} [Field L] [IsAlgClosed L] (A : ValuationSubring L)
  (F : Type*) [Field F] [Algebra L F]
  (hF : ∃ x : F, Transcendental L x ∧ FiniteDimensional (IntermediateField.adjoin L ({x} : Set F)) F)
  (Fbar : Type*) [Field Fbar] [Algebra (ResidueField A) Fbar]
  (R : ConstantReduction A F Fbar) (hR : R.IsGood)
  (hreg : ∃ x : R.integers, Transcendental (ResidueField A) (R.residue x) ∧
    0 < Module.finrank (IntermediateField.adjoin (ResidueField A) {R.residue x}) Fbar ∧
    Module.finrank (IntermediateField.adjoin L {(x : F)}) F =
      Module.finrank (IntermediateField.adjoin (ResidueField A) {R.residue x}) Fbar)

include hF hR hreg

private theorem eq_zero_of_prime {q : ℕ} [hq : Fact q.Prime] (hqk : (q : ResidueField A) ≠ 0)
    (xr : R.integers) (hxr : Transcendental (ResidueField A) (R.residue xr))
    [FiniteDimensional (IntermediateField.adjoin (ResidueField A) ({R.residue xr} : Set Fbar)) Fbar]
    (z : Pic0 L F) (hz : q • z = 0) (h0 : R.pic0Map z = 0) : z = 0 := by
  classical
  haveI : IsAlgClosed (ResidueField A) := ValuationSubring.isAlgClosed_residueField A
  have hqpos : 0 < q := hq.out.pos
  have hqZ : (q : ℤ) ≠ 0 := by exact_mod_cast hq.out.ne_zero
  obtain ⟨D, rfl⟩ := Pic0.mk_surjective z

  have hqD : ((q • D : Divisor.degZero (K := L) (F := F)) : Divisor L F) ∈ Divisor.principal (K := L) (F := F) := by
    rw [← mk_eq_zero_iff, mk_nsmul]; exact hz
  rw [AddSubmonoidClass.coe_nsmul] at hqD
  obtain ⟨u, hu0, huD⟩ := hqD

  have hD0 : Finsupp.mapDomain R.placeMap (D : Divisor L F) ∈
      Divisor.principal (K := ResidueField A) (F := Fbar) := by
    have h := h0
    rw [R.pic0Map_mk, mk_eq_zero_iff, R.coe_degZeroMap] at h
    exact h
  obtain ⟨wbar, hwbar0, hwD⟩ := hD0

  obtain ⟨c, hcu, hres⟩ := R.exists_smul_mem u hu0
  have hc0 : c ≠ 0 := by
    rintro rfl
    apply hres
    have : (⟨(0 : L) • u, hcu⟩ : R.integers) = 0 := Subtype.ext (by simp)
    rw [this, map_zero]
  set u₁ : R.integers := ⟨c • u, hcu⟩ with hu₁
  have hu₁D : ∀ P : Place L F, (q : ℤ) * (D : Divisor L F) P = P.ord (u₁ : F) := fun P => by
    rw [← nsmul_apply, huD P]
    exact (ConstantReduction.ord_smul P hc0 u).symm
  have hdvd : ∀ P : Place L F, (q : ℤ) ∣ P.ord (u₁ : F) := fun P => ⟨(D : Divisor L F) P, (hu₁D P).symm⟩

  have hred : ∀ Q : Place (ResidueField A) Fbar, Q.ord (R.residue u₁) = (q : ℤ) * Q.ord wbar := fun Q => by
    have h := R.mapDomain_placeMap u₁ hres (q • (D : Divisor L F)) (fun P => by rw [nsmul_apply, hu₁D P]) Q
    rw [Finsupp.mapDomain_smul, nsmul_apply, hwD Q] at h
    exact h.symm
  have hres0 : R.residue u₁ ≠ 0 := hres
  set r : Fbar := R.residue u₁ * (wbar ^ q)⁻¹ with hr
  have hr0 : r ≠ 0 := mul_ne_zero hres0 (inv_ne_zero (pow_ne_zero _ hwbar0))
  have hrord : ∀ Q : Place (ResidueField A) Fbar, Q.ord r = 0 := fun Q => by
    rw [hr, Q.ord_mul hres0 (inv_ne_zero (pow_ne_zero _ hwbar0)), Q.ord_inv, ord_pow, hred Q]
    ring
  haveI : IsCurveOver (ResidueField A) Fbar :=
    isCurveOver_of_perfectField_of_transcendental hxr inferInstance
  haveI : Nonempty (Place (ResidueField A) Fbar) :=
    exists_place_of_perfectField_of_transcendental hxr inferInstance
  have hrmem : r ∈ LSpace (0 : Divisor (ResidueField A) Fbar) :=
    mem_lSpace_iff_ord.mpr (Or.inr fun Q => by simp [hrord Q])
  rw [constantsAreBase_of_nonempty] at hrmem
  obtain ⟨a, ha⟩ := hrmem
  change algebraMap (ResidueField A) Fbar a = r at ha
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq a hqpos
  set w : Fbar := algebraMap (ResidueField A) Fbar b * wbar with hw
  have hwq : w ^ q = R.residue u₁ := by
    rw [hw, mul_pow, ← map_pow, hb, ha, hr, inv_mul_cancel_right₀ (pow_ne_zero _ hwbar0)]
  have hw0 : w ≠ 0 := by
    intro h
    apply hres0
    rw [← hwq, h, zero_pow hq.out.ne_zero]

  obtain ⟨x, hx, hxpos, hxdeg⟩ := hreg
  obtain ⟨h, hh⟩ : ∃ h : F, h ^ q = (u₁ : F) :=
    RegularProlongation.exists_pow_eq_of_residue_eq_pow_of_finrank_eq_of_isAlgClosed A hF R.toRegularProlongation
      ((R.isGood_iff).mp hR) ⟨x, hx, hxpos, hxdeg⟩ hqk u₁ hdvd w hw0 hwq

  have hh0 : h ≠ 0 := by
    rintro rfl
    apply hres0
    have : (u₁ : F) = 0 := by rw [← hh, zero_pow hq.out.ne_zero]
    have h' : u₁ = 0 := Subtype.ext this
    rw [h', map_zero]
  rw [mk_eq_zero_iff]
  refine ⟨h, hh0, fun P => ?_⟩
  have h1 := hu₁D P
  rw [← hh, ord_pow] at h1
  exact mul_left_cancel₀ hqZ h1

private theorem eq_zero_of_nsmul_eq_zero
    (xr : R.integers) (hxr : Transcendental (ResidueField A) (R.residue xr))
    [FiniteDimensional (IntermediateField.adjoin (ResidueField A) ({R.residue xr} : Set Fbar)) Fbar] :
    ∀ (n : ℕ), (n : ResidueField A) ≠ 0 → ∀ z : Pic0 L F, n • z = 0 → R.pic0Map z = 0 → z = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn z hz h0
    rcases Nat.lt_or_ge n 2 with hn2 | hn2
    · interval_cases n
      · exact absurd Nat.cast_zero hn
      · simpa using hz
    · obtain ⟨q, hq, hqn⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
      obtain ⟨n', rfl⟩ := hqn
      haveI : Fact q.Prime := ⟨hq⟩
      have hcast : (q : ResidueField A) * n' ≠ 0 := by exact_mod_cast hn
      have hqk : (q : ResidueField A) ≠ 0 := left_ne_zero_of_mul hcast
      have hn'k : (n' : ResidueField A) ≠ 0 := right_ne_zero_of_mul hcast
      have hn'lt : n' < q * n' := by
        have : 0 < n' := Nat.pos_of_ne_zero (by rintro rfl; exact hn'k Nat.cast_zero)
        nlinarith [hq.two_le]

      have hz' : q • (n' • z) = 0 := by rwa [← mul_smul]
      have h0' : R.pic0Map (n' • z) = 0 := by rw [map_nsmul, h0, smul_zero]
      have hz'' : n' • z = 0 := eq_zero_of_prime A F hF Fbar R hR hreg hqk xr hxr (n' • z) hz' h0'
      exact ih n' hn'lt hn'k z hz'' h0

end Injective

end TorsionInjectsUnderGoodReduction

theorem AlgebraicCurve.ConstantReduction.eq_zero_of_nsmul_eq_zero_of_pic0Map_eq_zero_of_regular_parameter
    {L : Type*} [Field L] [IsAlgClosed L] (A : ValuationSubring L)
    (F : Type*) [Field F] [Algebra L F]
    (hF : ∃ x : F, Transcendental L x ∧
      FiniteDimensional (IntermediateField.adjoin L ({x} : Set F)) F)
    (Fbar : Type*) [Field Fbar] [Algebra (IsLocalRing.ResidueField A) Fbar]
    (R : ConstantReduction A F Fbar) (hR : R.IsGood)
    (hreg : ∃ x : R.integers, Transcendental (ResidueField A) (R.residue x) ∧
    0 < Module.finrank (IntermediateField.adjoin (ResidueField A) {R.residue x}) Fbar ∧
    Module.finrank (IntermediateField.adjoin L {(x : F)}) F =
      Module.finrank (IntermediateField.adjoin (ResidueField A) {R.residue x}) Fbar)
    (m : ℕ) (hm : (m : IsLocalRing.ResidueField A) ≠ 0)
    (z : Pic0 L F) (hmz : m • z = 0) (hz : R.pic0Map z = 0) : z = 0 := by
  obtain ⟨xr, hxr, hpos, hdeg⟩ := hreg
  haveI : FiniteDimensional (IntermediateField.adjoin (ResidueField A) {R.residue xr}) Fbar :=
    Module.finite_of_finrank_pos hpos
  exact TorsionInjectsUnderGoodReduction.eq_zero_of_nsmul_eq_zero
    A F hF Fbar R hR ⟨xr, hxr, hpos, hdeg⟩ xr hxr m hm z hmz hz

end IntervalsTuran.OriginalProof.Section2
