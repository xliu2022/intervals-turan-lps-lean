/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction, adaptations and integration copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in the file LICENSE.
Selected canonical-only residue duality argument from the fixed upstream RR
supplier retained in verification/hdimension-work/genus/source-readings/.
-/
module

public import IntervalsTuran.OriginalProof.Section2.AlgebraicCurveResiduePairing
public import IntervalsTuran.OriginalProof.Section2.AdelicWeilRankOne

/-! # Canonical degree from a maximal residue functional
A simple-pole test adele proves nonvanishing and maximality of the local-residue
functional. Once global residue vanishing is supplied, the actual pairing
identifies the two specialty indices needed for the canonical degree formula.
The remaining global residue assertion is explicit, not an axiom or instance.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module KaehlerDifferential
open scoped Classical

namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve
variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [HasCanonicalLocalResidueKStar K F]
variable [HasCanonicalDivisor (K := K) (F := F)] [∀ v : Place K F, v.DCoordGenerates]

theorem weilOfKaehlerK_mem_omegaSpace_of_residueTheoremK [HasPrincipalDivisors K F]
    (hRT : ResidueTheoremK K F) (Rfam : ∀ v : Place K F, v.CanonicalLocalResidueDataK)
    {ω : Ω[F⁄K]} (hω : ω ≠ 0) :
    weilOfKaehlerK Rfam hω ∈ omegaSpace (canonicalDivisorOf hω) := by
  rw [omegaSpace, Submodule.mem_dualAnnihilator]
  intro α hα
  obtain ⟨β, hβ, γ, hγ, rfl⟩ := Submodule.mem_sup.mp hα
  rw [map_add, weilOfKaehlerK_vanish_adeleBdd_canonical Rfam hω (Submodule.mem_comap.mp hβ)]
  obtain ⟨f, hf⟩ := Submodule.mem_comap.mp hγ
  have hγ' : γ = ⟨diagonalHom K F f, diagonal_mem_adeleSpace f⟩ := Subtype.ext hf.symm
  rw [hγ', hRT Rfam hω f, add_zero]


def simplePoleProbe {ω : Ω[F⁄K]} (_hω : ω ≠ 0) (v : Place K F)
    (c : v.toValuationSubring) : adeleSpace K F :=
  adeleSingle v ((c : F) * v.uniformizer⁻¹ * (v.differentialCoeff ω)⁻¹)


theorem simplePoleProbe_mem_adeleBdd {ω : Ω[F⁄K]} (hω : ω ≠ 0) (v : Place K F)
    (c : v.toValuationSubring) {D : Divisor K F} (hDv : canonicalDivisorOf hω v < D v) :
    (simplePoleProbe hω v c : Place K F → F) ∈ adeleBdd D := by
  unfold simplePoleProbe
  rw [adeleSingle_coe]
  refine single_mem_adeleBdd v _ D ?_
  rcases eq_or_ne (c : F) 0 with hc | hc
  · rw [hc, zero_mul, zero_mul, Valuation.map_zero]; exact zero_le'
  · set g : F := (c : F) * v.uniformizer⁻¹ * (v.differentialCoeff ω)⁻¹ with hg
    have hg0 : g ≠ 0 :=
      mul_ne_zero (mul_ne_zero hc (inv_ne_zero v.uniformizer_ne_zero))
        (inv_ne_zero (v.differentialCoeff_ne_zero hω))
    rw [v.adicValuation_eq_exp_neg_ord hg0, WithZero.exp_le_exp, neg_le]

    rw [hg, v.ord_mul (mul_ne_zero hc (inv_ne_zero v.uniformizer_ne_zero))
        (inv_ne_zero (v.differentialCoeff_ne_zero hω)),
      v.ord_mul hc (inv_ne_zero v.uniformizer_ne_zero),
      v.ord_inv, v.ord_uniformizer, v.ord_inv]
    have hcnn : 0 ≤ v.ord (c : F) := v.ord_nonneg_of_mem c.2
    rw [canonicalDivisorOf_apply hω v, Place.ordDifferential] at hDv
    linarith



theorem Place.exists_trace_residue_ne_zero [HasSeparableResidue K F] (v : Place K F) :
    ∃ c : v.toValuationSubring,
      Algebra.trace K v.ResidueField (IsLocalRing.residue _ c) ≠ 0 := by
  have htr := HasSeparableResidue.trace_ne_zero (K := K) (F := F) v
  rw [ne_eq, LinearMap.ext_iff, not_forall] at htr
  obtain ⟨x, hx⟩ := htr
  obtain ⟨c, rfl⟩ := IsLocalRing.residue_surjective x
  exact ⟨c, by simpa using hx⟩



theorem kaehlerResidueTermKFam_single_of_ne
    (Rfam : ∀ v : Place K F, v.CanonicalLocalResidueDataK) (ω : Ω[F⁄K])
    {v : Place K F} (g : F) {w : Place K F} (hw : w ≠ v) :
    kaehlerResidueTermKFam Rfam ω (Pi.single v g) w = 0 := by
  rw [kaehlerResidueTermKFam_apply, Pi.single_eq_of_ne hw, zero_mul, _root_.map_zero, _root_.map_zero]

theorem localResidueData_res_mul_uniformizer_inv
    {v : Place K F} (R : v.LocalResidueData) (c : v.toValuationSubring) :
    R.res ((c : F) * v.uniformizer⁻¹) = IsLocalRing.residue _ c := by
  have hmul : v.uniformizer * ((c : F) * v.uniformizer⁻¹) = (c : F) := by
    rw [mul_comm (c : F), ← mul_assoc, mul_inv_cancel₀ v.uniformizer_ne_zero, one_mul]
  have hmem : v.uniformizer * ((c : F) * v.uniformizer⁻¹) ∈ v.toValuationSubring := by
    rw [hmul]; exact c.2
  rw [R.res_simplePole _ hmem]
  congr 1
  exact Subtype.ext hmul

variable [HasCanonicalDivisor (K := K) (F := F)] [∀ v : Place K F, v.DCoordGenerates]


theorem weilOfKaehlerK_single
    (Rfam : ∀ v : Place K F, v.CanonicalLocalResidueDataK)
    {ω : Ω[F⁄K]} (hω : ω ≠ 0) (v : Place K F) (g : F) :
    weilOfKaehlerK Rfam hω (adeleSingle v g)
      = Algebra.trace K v.ResidueField ((Rfam v).res (g * v.differentialCoeff ω)) := by
  rw [weilOfKaehlerK_apply, adeleSingle_coe]
  refine (finsum_eq_single _ v
    fun w hw => kaehlerResidueTermKFam_single_of_ne Rfam ω g hw).trans ?_
  rw [kaehlerResidueTermKFam_apply, Pi.single_eq_same]

theorem weilOfKaehlerK_simplePoleProbe
    (Rfam : ∀ v : Place K F, v.CanonicalLocalResidueDataK)
    {ω : Ω[F⁄K]} (hω : ω ≠ 0) (v : Place K F) (c : v.toValuationSubring) :
    weilOfKaehlerK Rfam hω (simplePoleProbe hω v c)
      = Algebra.trace K v.ResidueField (IsLocalRing.residue _ c) := by
  unfold simplePoleProbe
  rw [weilOfKaehlerK_single Rfam hω,
    mul_assoc, inv_mul_cancel₀ (v.differentialCoeff_ne_zero hω), mul_one,
    localResidueData_res_mul_uniformizer_inv (Rfam v).toLocalResidueData c]



theorem weilOfKaehlerK_ne_zero [HasSeparableResidue K F] [Nonempty (Place K F)]
    (Rfam : ∀ v : Place K F, v.CanonicalLocalResidueDataK)
    {ω : Ω[F⁄K]} (hω : ω ≠ 0) : weilOfKaehlerK Rfam hω ≠ 0 := by
  obtain ⟨v⟩ := ‹Nonempty (Place K F)›
  obtain ⟨c, hc⟩ := v.exists_trace_residue_ne_zero
  intro h
  apply hc
  rw [← weilOfKaehlerK_simplePoleProbe Rfam hω v c, h, LinearMap.zero_apply]

theorem trace_eq_zero_of_weilOfKaehlerK_mem
    (Rfam : ∀ v : Place K F, v.CanonicalLocalResidueDataK)
    {ω : Ω[F⁄K]} (hω : ω ≠ 0) {D : Divisor K F}
    (hD : weilOfKaehlerK Rfam hω ∈ omegaSpace D)
    {v : Place K F} (hDv : canonicalDivisorOf hω v < D v) :
    (Algebra.trace K v.ResidueField : _ →ₗ[K] K) = 0 := by
  ext x
  obtain ⟨c, rfl⟩ := IsLocalRing.residue_surjective x
  rw [LinearMap.zero_apply, ← weilOfKaehlerK_simplePoleProbe Rfam hω v c]
  exact omegaSpace_vanishBdd hD (simplePoleProbe_mem_adeleBdd hω v c hDv)

theorem weilOfKaehlerK_omegaSpace_le_canonical [HasSeparableResidue K F]
    (Rfam : ∀ v : Place K F, v.CanonicalLocalResidueDataK)
    {ω : Ω[F⁄K]} (hω : ω ≠ 0) {D : Divisor K F}
    (hD : weilOfKaehlerK Rfam hω ∈ omegaSpace D) :
    D ≤ canonicalDivisorOf hω := by
  intro v
  rcases le_or_gt (D v) (canonicalDivisorOf hω v) with h | h
  · exact h
  · exact absurd (trace_eq_zero_of_weilOfKaehlerK_mem Rfam hω hD h)
      (HasSeparableResidue.trace_ne_zero v)



theorem exists_weilMax_of_residueTheoremK
    [HasSeparableResidue K F] [Nonempty (Place K F)] [HasPrincipalDivisors K F]
    (hRTK : ResidueTheoremK K F) {ω : Ω[F⁄K]} (hω : ω ≠ 0) :
    ∃ φ : Module.Dual K (adeleSpace K F), φ ≠ 0 ∧
      φ ∈ omegaSpace (canonicalDivisorOf hω) ∧
      ∀ D : Divisor K F, φ ∈ omegaSpace D → D ≤ canonicalDivisorOf hω :=
  ⟨weilOfKaehlerK (fun v => v.canonicalLocalResidueDataKOfExtend) hω,
    weilOfKaehlerK_ne_zero _ hω,
    weilOfKaehlerK_mem_omegaSpace_of_residueTheoremK hRTK _ hω,
    fun _ hD => weilOfKaehlerK_omegaSpace_le_canonical _ hω hD⟩



variable [IsCurveOver K F] [Nonempty (Place K F)]

theorem finrank_omegaSpace_eq_ell_of_genusReached_of_weilMax
    {γ : ℤ} {D₀ : Divisor K F} (h : RiemannGenusReachedAt γ D₀)
    {ω : Ω[F⁄K]} (hω : ω ≠ 0)
    {φ : Module.Dual K (adeleSpace K F)} (hne : φ ≠ 0)
    (hmem : φ ∈ omegaSpace (canonicalDivisorOf hω))
    (hmax : ∀ D : Divisor K F, φ ∈ omegaSpace D → D ≤ canonicalDivisorOf hω)
    (D : Divisor K F) :
    Module.finrank K (omegaSpace (K := K) (F := F) D) = ell (canonicalDivisorOf hω - D) := by
  have hinj := residuePairing_injective (canonicalDivisorOf hω) D hmem hne
  have hsurj := residuePairing_surjective_of_rankOne_max
    (weilDifferentialRankOne_of_genusReached h) hmem hne hmax D
  exact (LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩).finrank_eq.symm

theorem ell_canonicalDivisor_eq_gamma_of_weilMax
    {γ : ℤ} {D₀ : Divisor K F} (h : RiemannGenusReachedAt γ D₀)
    (hsup : ∀ {ω : Ω[F⁄K]} (hω : ω ≠ 0), ∃ φ : Module.Dual K (adeleSpace K F),
      φ ≠ 0 ∧ φ ∈ omegaSpace (canonicalDivisorOf hω) ∧
      ∀ D : Divisor K F, φ ∈ omegaSpace D → D ≤ canonicalDivisorOf hω)
    (hC : ConstantsAreBase K F) {ω : Ω[F⁄K]} (hω : ω ≠ 0) :
    (ell (canonicalDivisorOf hω) : ℤ) = γ := by
  obtain ⟨φ, hne, hmem, hmax⟩ := hsup hω
  have hΩ0 := finrank_omegaSpace_eq_ell_of_genusReached_of_weilMax
    h hω hne hmem hmax 0
  rw [sub_zero] at hΩ0
  have hi0 := (indexOfSpecialty_eq_of_genusReached h 0).2
  rw [← finrank_omegaSpace_eq_indexOfSpecialty, hΩ0, _root_.map_zero,
    ell_zero_eq_one_of_constantsAreBase hC] at hi0
  push_cast at hi0
  linarith

theorem degree_canonicalDivisor_eq_of_weilMax
    {γ : ℤ} {D₀ : Divisor K F} (h : RiemannGenusReachedAt γ D₀)
    (hsup : ∀ {ω : Ω[F⁄K]} (hω : ω ≠ 0), ∃ φ : Module.Dual K (adeleSpace K F),
      φ ≠ 0 ∧ φ ∈ omegaSpace (canonicalDivisorOf hω) ∧
      ∀ D : Divisor K F, φ ∈ omegaSpace D → D ≤ canonicalDivisorOf hω)
    (hC : ConstantsAreBase K F) {ω : Ω[F⁄K]} (hω : ω ≠ 0) :
    Divisor.degree (canonicalDivisorOf hω) = 2 * γ - 2 := by
  obtain ⟨φ, hne, hmem, hmax⟩ := hsup hω
  have hΩW := finrank_omegaSpace_eq_ell_of_genusReached_of_weilMax
    h hω hne hmem hmax (canonicalDivisorOf hω)
  rw [sub_self] at hΩW
  have hiW := (indexOfSpecialty_eq_of_genusReached h (canonicalDivisorOf hω)).2
  rw [← finrank_omegaSpace_eq_indexOfSpecialty, hΩW,
    ell_zero_eq_one_of_constantsAreBase hC] at hiW
  have hℓW := ell_canonicalDivisor_eq_gamma_of_weilMax h hsup hC hω
  push_cast at hiW
  linarith

end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve
