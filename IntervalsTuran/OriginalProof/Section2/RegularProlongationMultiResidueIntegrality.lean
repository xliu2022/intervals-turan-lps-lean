/- Complete multi-prolongation residue integrality and polynomial clearing. -/
module
public import IntervalsTuran.OriginalProof.Section2.RegularProlongationMultiUniqueness
public import IntervalsTuran.OriginalProof.Section2.RegularProlongationMinpoly
public import IntervalsTuran.OriginalProof.Section2.RegularProlongationResidueIntegrality
public import IntervalsTuran.OriginalProof.Section2.ValuationPoleClearing
public import IntervalsTuran.OriginalProof.Section2.ValuationPrimitiveDenominator
public import IntervalsTuran.OriginalProof.Section2.PlaceApproximation
public import IntervalsTuran.OriginalProof.Section2.PlaceOrderBasics

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
namespace IntervalsTuran.OriginalProof.Section2
open AlgebraicCurve IsLocalRing Polynomial
namespace AlgebraicCurve.Place
variable {K F : Type*} [Field K] [Field F] [Algebra K F]
theorem ord_smul_of_ne_zero (w : Place K F) {c : K} (hc : c ≠ 0) (x : F) :
    w.ord (c • x) = w.ord x := by
  by_cases hx : x = 0
  · simp [hx]
  rw [Algebra.smul_def, w.ord_mul ((map_ne_zero (algebraMap K F)).mpr hc) hx,
    w.ord_algebraMap, zero_add]
theorem ord_nonneg_of_isIntegral_adjoin_of_ord_nonneg (w : Place K F) {j x : F}
    (hx : IsIntegral (Algebra.adjoin K {j}) x) (hj : 0 ≤ w.ord j) : 0 ≤ w.ord x := by
  apply w.ord_nonneg_of_mem
  apply w.mem_toValuationSubring_of_isIntegral_adjoin ?_ hx
  by_cases hj0 : j = 0
  · simpa only [hj0] using w.toValuationSubring.zero_mem
  · exact w.mem_of_ord_nonneg hj0 hj
end AlgebraicCurve.Place

set_option autoImplicit false
set_option maxHeartbeats 4800000

open AlgebraicCurve IsLocalRing

theorem AlgebraicCurve.RegularProlongation.exists_forall_residue_eq
    {L : Type*} [Field L] (A : ValuationSubring L)
    {F : Type*} [Field F] [Algebra L F]
    {ι : Type*} [Finite ι] (Fb : ι → Type*) [∀ i, Field (Fb i)]
    [∀ i, Algebra (IsLocalRing.ResidueField A) (Fb i)]
    (R : ∀ i, RegularProlongation A F (Fb i))
    (hR : Function.Injective fun i => (R i).integers)
    (a : ∀ i, Fb i) :
    ∃ z : F, ∀ i, ∃ h : z ∈ (R i).integers, (R i).residue ⟨z, h⟩ = a i := by
  classical

  choose b hb using fun i => (R i).residue_surjective (a i)

  have hincomp : ∀ i j, (R i).integers ≤ (R j).integers → i = j := by
    intro i j hij
    apply hR
    refine le_antisymm hij (fun f hfj => ?_)
    rcases eq_or_ne f 0 with rfl | hf0
    · exact zero_mem _

    obtain ⟨c, hcf, hcfu⟩ := (R i).exists_smul_mem f hf0
    have hc0 : c ≠ 0 := (R i).smul_const_ne_zero hcf hcfu
    have hac0 : (algebraMap L F c) ≠ 0 := fun h => hc0 ((algebraMap L F).injective (by simp [h]))
    have hcfUi : IsUnit (⟨c • f, hcf⟩ : (R i).integers) :=
      (R i).isUnit_of_residue_ne_zero hcfu

    have hvcf : (R i).integers.valuation (c • f) = 1 :=
      ((R i).integers.valuation_eq_one_iff ⟨c • f, hcf⟩).mp hcfUi
    have hcfi : (c • f)⁻¹ ∈ (R i).integers := by
      have : (R i).integers.valuation (c • f)⁻¹ ≤ 1 := by
        rw [map_inv₀, hvcf, inv_one]
      exact ((R i).integers.valuation_le_one_iff _).mp this

    have hmul : (algebraMap L F c⁻¹ : F) = (c • f)⁻¹ * f := by
      rw [Algebra.smul_def, map_inv₀, mul_inv_rev, mul_assoc,
        mul_comm ((algebraMap L F c)⁻¹) f, ← mul_assoc, inv_mul_cancel₀ hf0, one_mul]
    have hcinv_in_j : algebraMap L F c⁻¹ ∈ (R j).integers := by
      rw [hmul]; exact mul_mem (hij hcfi) hfj
    have hcinvA : c⁻¹ ∈ A := ((R j).algebraMap_mem_iff c⁻¹).mp hcinv_in_j

    have hcinv_i : algebraMap L F c⁻¹ ∈ (R i).integers :=
      ((R i).algebraMap_mem_iff c⁻¹).mpr hcinvA
    have hfeq : f = algebraMap L F c⁻¹ * (c • f) := by
      rw [Algebra.smul_def, map_inv₀, ← mul_assoc, inv_mul_cancel₀ hac0, one_mul]
    rw [hfeq]
    exact mul_mem hcinv_i hcf

  obtain ⟨z, hz⟩ := ValuationSubring.exists_forall_mem_and_sub_mem_nonunits
    (fun i => (R i).integers) hincomp (fun i => ↑(b i)) (fun i => (b i).2)
  refine ⟨z, fun i => ⟨(hz i).1, ?_⟩⟩

  set zO : (R i).integers := ⟨z, (hz i).1⟩ with hzO
  have hcoe : (↑(zO - b i) : F) = z - ↑(b i) := rfl
  have hval : (R i).integers.valuation (↑(zO - b i) : F) < 1 := by
    rw [hcoe]
    have := (hz i).2
    rwa [ValuationSubring.mem_nonunits_iff] at this
  have hnu : ¬ IsUnit (zO - b i) := fun hu =>
    ne_of_lt hval (((R i).integers.valuation_eq_one_iff (zO - b i)).mp hu)
  have h0 : (R i).residue (zO - b i) = 0 := by
    have hker : zO - b i ∈ RingHom.ker (R i).residue := by
      rw [(R i).ker_residue, mem_maximalIdeal]; exact hnu
    exact hker
  rw [map_sub, hb i, sub_eq_zero] at h0
  exact h0



set_option autoImplicit false
set_option maxHeartbeats 8000000

noncomputable section
open AlgebraicCurve IsLocalRing Polynomial

namespace FF39

section ConstHom
variable {L : Type*} [Field L] {A : ValuationSubring L}
variable {F : Type*} [Field F] [Algebra L F]
variable {Fbar : Type*} [Field Fbar] [Algebra (ResidueField A) Fbar]

def constHom (R : RegularProlongation A F Fbar) : A →+* R.integers where
  toFun a := ⟨algebraMap L F a, (R.algebraMap_mem_iff a).mpr a.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' a b := Subtype.ext (by simp)

@[scoped simp] theorem coe_constHom (R : RegularProlongation A F Fbar) (a : A) :
    ((constHom R a : R.integers) : F) = algebraMap L F a := rfl

theorem subtype_comp_eval₂_constHom (R : RegularProlongation A F Fbar) (f : R.integers) :
    (R.integers.subtype : R.integers →+* F).comp (eval₂RingHom (constHom R) f) =
      eval₂RingHom ((algebraMap L F).comp A.subtype) (f : F) := by
  refine Polynomial.ringHom_ext (fun a => ?_) ?_
  · simp only [RingHom.comp_apply, coe_eval₂RingHom, eval₂_C]; exact coe_constHom R a
  · simp

theorem eval₂_mem_integers' (R : RegularProlongation A F Fbar)
    (q : Polynomial A) (f : F) (hf : f ∈ R.integers) :
    Polynomial.eval₂ ((algebraMap L F).comp A.subtype) f q ∈ R.integers := by
  have h := congrArg (· q) (subtype_comp_eval₂_constHom R ⟨f, hf⟩)
  simp only [RingHom.coe_comp, Function.comp_apply, coe_eval₂RingHom] at h
  exact h ▸ (eval₂ (constHom R) ⟨f, hf⟩ q).2

theorem eval₂_mk (R : RegularProlongation A F Fbar) (q : Polynomial A) (f : F) (hf : f ∈ R.integers) :
    (⟨_, eval₂_mem_integers' R q f hf⟩ : R.integers) = eval₂ (constHom R) ⟨f, hf⟩ q := by
  apply Subtype.ext
  have h := congrArg (· q) (subtype_comp_eval₂_constHom R ⟨f, hf⟩)
  simp only [RingHom.coe_comp, Function.comp_apply, coe_eval₂RingHom] at h
  exact h.symm

theorem residue_comp_eval₂_constHom (R : RegularProlongation A F Fbar) (f : R.integers) :
    (R.residue : R.integers →+* Fbar).comp (eval₂RingHom (constHom R) f) =
      (eval₂RingHom (algebraMap (ResidueField A) Fbar) (R.residue f)).comp
        (Polynomial.mapRingHom (IsLocalRing.residue A)) := by
  refine Polynomial.ringHom_ext (fun a => ?_) ?_
  · simp only [RingHom.comp_apply, coe_eval₂RingHom, eval₂_C, coe_mapRingHom, map_C]
    exact R.residue_algebraMap a
  · simp only [RingHom.comp_apply, coe_eval₂RingHom, eval₂_X, coe_mapRingHom, Polynomial.map_X]

theorem residue_eval₂' (R : RegularProlongation A F Fbar)
    (q : Polynomial A) (f : F) (hf : f ∈ R.integers) :
    R.residue ⟨_, eval₂_mem_integers' R q f hf⟩ =
      Polynomial.aeval (R.residue ⟨f, hf⟩) (q.map (IsLocalRing.residue A)) := by
  rw [eval₂_mk R q f hf]
  have h := congrArg (· q) (residue_comp_eval₂_constHom R ⟨f, hf⟩)
  simp only [RingHom.coe_comp, Function.comp_apply, coe_eval₂RingHom, coe_mapRingHom] at h
  rw [h, Polynomial.aeval_def, eval₂_map]

end ConstHom

theorem isIntegral_residue_of_mem_T
    {L : Type*} [Field L] [IsAlgClosed L] (A : ValuationSubring L)
    {F : Type*} [Field F] [Algebra L F]
    {ι : Type*} [Fintype ι] [Nonempty ι] (Fb : ι → Type*) [∀ i, Field (Fb i)]
    [∀ i, Algebra (IsLocalRing.ResidueField A) (Fb i)]
    (R : ∀ i, RegularProlongation A F (Fb i))
    (hR : Function.Injective fun i => (R i).integers)
    (f : F) (hf : ∀ i, f ∈ (R i).integers)
    (htr : ∀ i, Transcendental (IsLocalRing.ResidueField A) ((R i).residue ⟨f, hf i⟩))
    [FiniteDimensional (IntermediateField.adjoin L ({f} : Set F)) F]
    (heq : ∑ i, Module.finrank (IntermediateField.adjoin (IsLocalRing.ResidueField A)
        ({(R i).residue ⟨f, hf i⟩} : Set (Fb i))) (Fb i)
      = Module.finrank (IntermediateField.adjoin L ({f} : Set F)) F)
    (u : F)
    (h₁ : ∀ V : ValuationSubring F, (∀ a : L, algebraMap L F a ∈ V) → f ∈ V → u ∈ V)
    (huO : ∀ i, u ∈ (R i).integers) (i : ι) :
    IsIntegral (Algebra.adjoin (IsLocalRing.ResidueField A) {(R i).residue ⟨f, hf i⟩})
      ((R i).residue ⟨u, huO i⟩) := by
  obtain ⟨m, h₂⟩ := ValuationSubring.exists_mul_pow_inv_mem_of_finiteDimensional_adjoin f u h₁
  have h₃ : ∀ V : ValuationSubring F,
      (∀ e : F, e ∈ IntermediateField.adjoin L {f} → (e ∈ V ↔ e ∈ (R i).integers)) → u ∈ V := by
    intro V hV
    obtain ⟨j, hj⟩ := RegularProlongation.exists_eq_integers_of_forall_mem_adjoin_iff_of_sum_finrank_eq_of_isAlgClosed A Fb R hR f hf htr heq i V hV
    rw [hj]; exact huO j
  obtain ⟨p, hpmon, _hpdeg, hpev⟩ :=
    RegularProlongation.exists_monic_coeff_natDegree_le_of_forall_valuationSubring A (R i) ⟨f, hf i⟩ (htr i) u m h₁ h₂ h₃
  exact RegularProlongation.isIntegral_adjoin_residue_of_exists_monic_bivariate_eval_eq_zero A (R i) ⟨f, hf i⟩ ⟨u, huO i⟩ ⟨p, hpmon, hpev⟩

end FF39

open FF39

theorem AlgebraicCurve.RegularProlongation.forall_ord_residueSpan_nonneg_and_exists_monic_of_isAlgClosed
    {L : Type*} [Field L] [IsAlgClosed L] (A : ValuationSubring L)
    {F : Type*} [Field F] [Algebra L F]
    {ι : Type*} [Fintype ι] (Fb : ι → Type*) [∀ i, Field (Fb i)]
    [∀ i, Algebra (IsLocalRing.ResidueField A) (Fb i)]
    (R : ∀ i, RegularProlongation A F (Fb i))
    (hR : Function.Injective fun i => (R i).integers)
    (f : F) (hf : ∀ i, f ∈ (R i).integers)
    (hfd : FiniteDimensional (IntermediateField.adjoin L ({f} : Set F)) F)
    (htr : ∀ i, Transcendental (IsLocalRing.ResidueField A) ((R i).residue ⟨f, hf i⟩))
    (heq : ∑ i, Module.finrank (IntermediateField.adjoin (IsLocalRing.ResidueField A)
        ({(R i).residue ⟨f, hf i⟩} : Set (Fb i))) (Fb i)
      = Module.finrank (IntermediateField.adjoin L ({f} : Set F)) F) :
    (∀ h ∈ Submodule.span (IsLocalRing.ResidueField A)
        {h : ∀ i, Fb i | ∃ u : F, ∃ hu : ∀ i, u ∈ (R i).integers,
          (∀ V : ValuationSubring F, (∀ a : L, algebraMap L F a ∈ V) → f ∈ V → u ∈ V) ∧
          ∀ i, (R i).residue ⟨u, hu i⟩ = h i},
      ∀ i, ∀ w : Place (IsLocalRing.ResidueField A) (Fb i),
        0 ≤ w.ord ((R i).residue ⟨f, hf i⟩) → 0 ≤ w.ord (h i)) ∧
    ∀ h : ∀ i, Fb i, ∃ c : Polynomial (IsLocalRing.ResidueField A), c.Monic ∧
      (fun i => Polynomial.aeval ((R i).residue ⟨f, hf i⟩) c * h i) ∈
        Submodule.span (IsLocalRing.ResidueField A)
          {h : ∀ i, Fb i | ∃ u : F, ∃ hu : ∀ i, u ∈ (R i).integers,
            (∀ V : ValuationSubring F, (∀ a : L, algebraMap L F a ∈ V) → f ∈ V → u ∈ V) ∧
            ∀ i, (R i).residue ⟨u, hu i⟩ = h i} := by
  refine ⟨fun h hh => ?_, fun h => ?_⟩
  ·
    rcases isEmpty_or_nonempty ι with hι | hι
    · exact fun i => hι.elim i

    induction hh using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨u, huO, h₁, hres⟩ := hg
      intro i w hw
      have hint := isIntegral_residue_of_mem_T A Fb R hR f hf htr heq u h₁ huO i
      rw [← hres i]
      exact Place.ord_nonneg_of_isIntegral_adjoin_of_ord_nonneg w hint hw
    | zero => intro i w _; rw [Pi.zero_apply, Place.ord_zero]
    | add a b _ _ ha hb =>
      intro i w hw
      rcases eq_or_ne (a i + b i) 0 with h0 | h0
      · rw [Pi.add_apply, h0, Place.ord_zero]
      rcases eq_or_ne (a i) 0 with ha0 | ha0
      · rw [Pi.add_apply, ha0, zero_add]; exact hb i w hw
      rcases eq_or_ne (b i) 0 with hb0 | hb0
      · rw [Pi.add_apply, hb0, add_zero]; exact ha i w hw
      exact (le_min (ha i w hw) (hb i w hw)).trans
        (by rw [Pi.add_apply]; exact Place.min_ord_le_ord_add w ha0 hb0 h0)
    | smul c a _ ha =>
      intro i w hw
      rcases eq_or_ne c 0 with rfl | hc
      · rw [zero_smul, Pi.zero_apply, Place.ord_zero]
      rw [Pi.smul_apply, Place.ord_smul_of_ne_zero w hc]
      exact ha i w hw
  ·
    obtain ⟨z, hz⟩ := RegularProlongation.exists_forall_residue_eq A Fb R hR h
    have hzO : ∀ i, z ∈ (R i).integers := fun i => (hz i).choose
    have hzres : ∀ i, (R i).residue ⟨z, hzO i⟩ = h i := fun i => (hz i).choose_spec
    obtain ⟨q, hq0, hqT⟩ := ValuationSubring.exists_polynomial_map_residue_ne_zero_eval_mul_mem A f z
    set qbar : Polynomial (IsLocalRing.ResidueField A) := q.map (IsLocalRing.residue A) with hqbar
    have hqbar0 : qbar ≠ 0 := hq0
    set qf : F := Polynomial.eval₂ ((algebraMap L F).comp A.subtype) f q with hqf
    have hqfO : ∀ i, qf ∈ (R i).integers := fun i => eval₂_mem_integers' (R i) q f (hf i)
    have huO : ∀ i, qf * z ∈ (R i).integers := fun i => mul_mem (hqfO i) (hzO i)
    have hures : ∀ i, (R i).residue ⟨qf * z, huO i⟩ =
        Polynomial.aeval ((R i).residue ⟨f, hf i⟩) qbar * h i := by
      intro i
      have heq : (⟨qf * z, huO i⟩ : (R i).integers) = ⟨qf, hqfO i⟩ * ⟨z, hzO i⟩ := rfl
      rw [heq, map_mul, hzres i, hqbar]
      congr 1
      exact residue_eval₂' (R i) q f (hf i)

    have hmem : (fun i => Polynomial.aeval ((R i).residue ⟨f, hf i⟩) qbar * h i) ∈
        Submodule.span (IsLocalRing.ResidueField A)
          {h : ∀ i, Fb i | ∃ u : F, ∃ hu : ∀ i, u ∈ (R i).integers,
            (∀ V : ValuationSubring F, (∀ a : L, algebraMap L F a ∈ V) → f ∈ V → u ∈ V) ∧
            ∀ i, (R i).residue ⟨u, hu i⟩ = h i} :=
      Submodule.subset_span ⟨qf * z, huO, hqT, fun i => hures i⟩

    set lc := qbar.leadingCoeff with hlc
    have hlc0 : lc ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hqbar0
    refine ⟨C lc⁻¹ * qbar, ?_, ?_⟩
    · rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
      exact inv_mul_cancel₀ hlc0
    · have heq' : (fun i => aeval ((R i).residue ⟨f, hf i⟩) (C lc⁻¹ * qbar) * h i) =
          lc⁻¹ • (fun i => aeval ((R i).residue ⟨f, hf i⟩) qbar * h i) := by
        funext i
        rw [map_mul, aeval_C, Pi.smul_apply, Algebra.smul_def, mul_assoc]
      rw [heq']
      exact Submodule.smul_mem _ _ hmem
end
end IntervalsTuran.OriginalProof.Section2
