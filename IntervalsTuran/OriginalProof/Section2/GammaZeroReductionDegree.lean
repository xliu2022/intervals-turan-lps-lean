/- The actual Gamma-zero q-expansion field has the full divisor-j field degree.
This uses integral level raising, the proved modular polynomial degree, and
Deuring's dimension inequality; no diamond-action or good-reduction hypothesis.
-/
module
public import IntervalsTuran.OriginalProof.Section2.ModularFullConstantExtension
public import IntervalsTuran.OriginalProof.Section2.QExpansionDegeneracy
public import IntervalsTuran.OriginalProof.Section2.QExpansionDegreeUpper
public import IntervalsTuran.OriginalProof.Section2.QExpansionReductionDimension
public import IntervalsTuran.OriginalProof.Section2.GammaZeroIndex

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open IntermediateField CongruenceSubgroup
open scoped MatrixGroups
namespace ModularCurve.GammaZeroReductionDegree

theorem gamma0_one : Gamma0 1 = ⊤ := by
  ext γ
  rw [Gamma0_mem]
  simp only [Subgroup.mem_top, iff_true]
  exact Subsingleton.elim _ _

theorem gamma0_le_of_dvd {d M : ℕ} (h : d ∣ M) : Gamma0 M ≤ Gamma0 d := by
  intro γ hγ
  rw [Gamma0_mem] at hγ ⊢
  have hd : ((d : ℕ) : ℤ) ∣ γ 1 0 :=
    (show (d : ℤ) ∣ (M : ℤ) by exact_mod_cast h).trans
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp hγ)
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mpr hd

theorem full_le_qExp (K : Type*) [Field K] (M : ℕ) :
    modularFunctionFieldFullC K M ≤ qExpFunctionFieldC K (Gamma0 M) := by
  apply IntermediateField.adjoin_le_iff.mpr
  rintro x ⟨d, hdne, hd, rfl⟩
  haveI := hdne
  have hj : jqModC K ∈ xHFunctionFieldC K 1 ⊤ :=
    intFormRatiosC_subset K _ (jqModC_mem_intFormRatiosC K _)
  have h := HeckeDegeneracy.qExpand_mem_xHTopFunctionFieldC (M := 1) (H := ⊤) (ℓ := d) K hj
  have h' : qExpand K d (jqModC K) ∈ qExpFunctionFieldC K (Gamma0 d) := by
    simpa only [xHTopFunctionFieldC, CohCarrier.GammaH_top, gamma0_one, one_mul, top_inf_eq] using h
  exact qExpFunctionFieldC_mono K (gamma0_le_of_dvd hd) h'

variable (L : Type*) [Field L] [Algebra ℚ L] (A : ValuationSubring L)
variable (M : ℕ) [NeZero M]
local notation "Γ" => Gamma0 M
local notation "kk" => IsLocalRing.ResidueField A
local notation "FF" => laurentBaseChange L (qExpFunctionFieldC ℚ Γ)
local notation "Fb" => qExpFunctionFieldC kk Γ
open IntervalsTuran.OriginalProof.Section2.QExpDeuring

theorem translation_mem : ModularGroup.T ∈ Gamma0 M := by
  rw [Gamma0_mem]
  simp [ModularGroup.coe_T, Matrix.of_apply]

/-- The relative degrees of the actual characteristic-zero and residue fields
are equal to the congruence index when the residue characteristic avoids M. -/
theorem degree_eq (p : ℕ) [Fact p.Prime] [CharP kk p] (hpM : ¬ p ∣ M) :
    Module.finrank (IntermediateField.adjoin L {(jF Γ : FF)}) FF = dedekindPsi M ∧
    Module.finrank (IntermediateField.adjoin kk {(jbar Γ kk : Fb)}) Fb = dedekindPsi M ∧
    qExpFunctionFieldC kk Γ = modularFunctionFieldFullC kk M := by
  haveI := finite_adjoin_jF L Γ (translation_mem M)
  obtain ⟨hfin, hred⟩ := finiteDimensional_and_finrank_le A Γ
  haveI := hfin
  have hupper : Module.finrank (IntermediateField.adjoin L {(jF Γ : FF)}) FF ≤ dedekindPsi M := by
    have h := finrank_adjoin_jqModC_laurentBaseChange_qExpFunctionFieldC_le_index L Γ
      (translation_mem M) Γ le_rfl (fun γ hγ => Or.inl hγ) (jF Γ) rfl
    simpa only [Gamma0_index M] using h
  let J := IntermediateField.adjoin kk ({jqModC kk} : Set (LaurentSeries kk))
  let F := modularFunctionFieldFullC kk M
  have hJF : J ≤ F := IntermediateField.adjoin_simple_le_iff.mpr (jqModC_mem_full kk M)
  have hFE : F ≤ Fb := full_le_qExp kk M
  have hfull : IntermediateField.relfinrank J F = dedekindPsi M := modularFullDegree_of_charP kk p M hpM
  have hjrel : Module.finrank (IntermediateField.adjoin kk {(jbar Γ kk : Fb)}) Fb =
      IntermediateField.relfinrank J Fb := FIdxAlg.finrank_adjoin_simple_eq_relfinrank Fb (jbar Γ kk)
  have htower : IntermediateField.relfinrank J F * IntermediateField.relfinrank F Fb =
      IntermediateField.relfinrank J Fb := by
    simpa only [inf_of_le_left hJF] using
      IntermediateField.relfinrank_mul_relfinrank_eq_inf_relfinrank J hFE
  have hpos : 0 < IntermediateField.relfinrank J Fb := by
    rw [← hjrel]
    exact Module.finrank_pos
  have hfac : 0 < IntermediateField.relfinrank F Fb := by
    by_contra h
    have hz : IntermediateField.relfinrank F Fb = 0 := by omega
    rw [hz, mul_zero] at htower
    omega
  have hlower : dedekindPsi M ≤ IntermediateField.relfinrank J Fb := by
    rw [← htower, hfull]
    exact Nat.le_mul_of_pos_right _ hfac
  have hres : Module.finrank (IntermediateField.adjoin kk {(jbar Γ kk : Fb)}) Fb = dedekindPsi M :=
    le_antisymm (hred.trans hupper) (by rwa [hjrel])
  have hchar : Module.finrank (IntermediateField.adjoin L {(jF Γ : FF)}) FF = dedekindPsi M :=
    le_antisymm hupper (by rw [← hres]; exact hred)
  have hpsi : 0 < dedekindPsi M := by rw [← hres, hjrel]; exact hpos
  have hrelone : IntermediateField.relfinrank F Fb = 1 := by
    have h := htower
    rw [hfull, ← hjrel, hres] at h
    exact (Nat.mul_left_cancel_iff hpsi).mp (by simpa using h)
  exact ⟨hchar, hres, le_antisymm (IntermediateField.relfinrank_eq_one_iff.mp hrelone) hFE⟩

end ModularCurve.GammaZeroReductionDegree
#print axioms ModularCurve.GammaZeroReductionDegree.full_le_qExp
#print axioms ModularCurve.GammaZeroReductionDegree.degree_eq
