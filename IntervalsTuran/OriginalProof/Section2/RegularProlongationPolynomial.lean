/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in the file LICENSE.
Source: TianyiPeng/fermats-last-theorem,
9e5f05a13048588eeef806e16f4cb2161801bc8a.
Complete supplier sources retained under verification/resume-work/torsion/reduction-upstream/.
-/
module

public import IntervalsTuran.OriginalProof.Section2.RegularProlongation
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

@[expose] public section
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace IntervalsTuran.OriginalProof.Section2
open AlgebraicCurve

section

set_option autoImplicit false
set_option maxHeartbeats 4000000

open AlgebraicCurve IsLocalRing Polynomial

theorem AlgebraicCurve.RegularProlongation.transcendental_of_residue_transcendental
    {L : Type*} [Field L] (A : ValuationSubring L)
    {F : Type*} [Field F] [Algebra L F]
    {Fbar : Type*} [Field Fbar] [Algebra (IsLocalRing.ResidueField A) Fbar]
    (R : RegularProlongation A F Fbar)
    (x : R.integers) (hx : Transcendental (IsLocalRing.ResidueField A) (R.residue x)) :
    Transcendental L (x : F) := by
  intro halg
  obtain ⟨q, hq0, hqx⟩ := halg
  have hsupp : q.support.Nonempty := Polynomial.support_nonempty.mpr hq0
  apply hx

  obtain ⟨j₀, hj₀, hj₀max⟩ := Finset.exists_max_image q.support
    (fun j => A.valuation (q.coeff j)) hsupp
  have hcj₀ : q.coeff j₀ ≠ 0 := Polynomial.mem_support_iff.mp hj₀
  set c : L := (q.coeff j₀)⁻¹ with hc
  have hc0 : c ≠ 0 := inv_ne_zero hcj₀

  have hcoeff : ∀ j, c * q.coeff j ∈ A := by
    intro j
    by_cases hj : j ∈ q.support
    · have hv := hj₀max j hj
      rw [← A.valuation_le_one_iff, map_mul, hc, map_inv₀]
      have hvj₀ : A.valuation (q.coeff j₀) ≠ 0 := by
        simp only [ne_eq, map_eq_zero]; exact hcj₀
      calc (A.valuation (q.coeff j₀))⁻¹ * A.valuation (q.coeff j)
          ≤ (A.valuation (q.coeff j₀))⁻¹ * A.valuation (q.coeff j₀) :=
            mul_le_mul_right hv _
        _ = 1 := inv_mul_cancel₀ hvj₀
    · rw [Polynomial.notMem_support_iff.mp hj, mul_zero]
      exact A.zero_mem

  set q' : Polynomial A := q.support.sum
    (fun j => Polynomial.C ⟨c * q.coeff j, hcoeff j⟩ * Polynomial.X ^ j) with hq'

  have hq'map : q'.map A.subtype = c • q := by
    rw [hq']
    ext j
    simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero, Polynomial.coeff_smul,
      smul_eq_mul]
    rw [Finset.sum_ite_eq q.support j]
    by_cases hj : j ∈ q.support
    · simp [hj]
    · simp [hj, Polynomial.notMem_support_iff.mp hj]

  have hq'j₀ : q'.coeff j₀ = ⟨1, A.one_mem⟩ := by
    rw [hq']
    simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq q.support j₀, if_pos hj₀]
    refine Subtype.ext ?_
    show c * q.coeff j₀ = 1
    rw [hc, inv_mul_cancel₀ hcj₀]

  set q'' : Polynomial (ResidueField A) := q'.map (IsLocalRing.residue A) with hq''
  refine ⟨q'', ?_, ?_⟩
  ·
    intro hq''0
    have : q''.coeff j₀ = 0 := by rw [hq''0]; simp
    rw [hq'', Polynomial.coeff_map, hq'j₀] at this
    exact one_ne_zero (α := ResidueField ↥A)
      ((map_one (IsLocalRing.residue ↥A)).symm.trans this)
  ·

    have heval0 : (Polynomial.aeval (x : F)) (q'.map A.subtype) = 0 := by
      rw [hq'map, map_smul, hqx, smul_zero]

    let φ : A →+* R.integers :=
      { toFun := fun a => ⟨algebraMap L F a, (R.algebraMap_mem_iff a).mpr a.2⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }

    have hsub : R.integers.subtype.comp φ = (algebraMap L F).comp A.subtype := by
      ext a; rfl
    have hevO : (Polynomial.eval₂ φ x q' : R.integers) = 0 := by
      apply Subtype.ext
      show ((Polynomial.eval₂ φ x q' : R.integers) : F) = ((0 : R.integers) : F)
      have h1 : ((Polynomial.eval₂ φ x q' : R.integers) : F) =
          Polynomial.eval₂ ((algebraMap L F).comp A.subtype) (↑x) q' := by
        rw [← hsub]
        exact Polynomial.hom_eval₂ q' φ R.integers.subtype x
      rw [h1, ← Polynomial.eval₂_map]
      simpa [Polynomial.aeval_def] using heval0

    have hresφ : R.residue.comp φ = (algebraMap (ResidueField A) Fbar).comp (IsLocalRing.residue A) := by
      ext a
      exact R.residue_algebraMap a
    calc (Polynomial.aeval (R.residue x)) q''
        = Polynomial.eval₂ (algebraMap (ResidueField A) Fbar) (R.residue x)
            (q'.map (IsLocalRing.residue A)) := by rw [hq'', Polynomial.aeval_def]
      _ = Polynomial.eval₂ ((algebraMap (ResidueField A) Fbar).comp (IsLocalRing.residue A))
            (R.residue x) q' := by rw [Polynomial.eval₂_map]
      _ = Polynomial.eval₂ (R.residue.comp φ) (R.residue x) q' := by rw [hresφ]
      _ = R.residue (Polynomial.eval₂ φ x q') := (Polynomial.hom_eval₂ q' φ R.residue x).symm
      _ = R.residue 0 := by rw [hevO]
      _ = 0 := map_zero _

end

section

set_option autoImplicit false
set_option maxHeartbeats 4000000

open AlgebraicCurve IsLocalRing Polynomial

theorem AlgebraicCurve.RegularProlongation.coeff_mem_of_aeval_mem_integers
    {L : Type*} [Field L] (A : ValuationSubring L)
    {F : Type*} [Field F] [Algebra L F]
    {Fbar : Type*} [Field Fbar] [Algebra (IsLocalRing.ResidueField A) Fbar]
    (R : RegularProlongation A F Fbar)
    (x : R.integers) (hx : Transcendental (IsLocalRing.ResidueField A) (R.residue x))
    (c : Polynomial L) (hc : Polynomial.aeval (x : F) c ∈ R.integers) (i : ℕ) :
    c.coeff i ∈ A := by
  classical

  by_cases hci : c.coeff i = 0
  · exact hci ▸ A.zero_mem
  have hi : i ∈ c.support := Polynomial.mem_support_iff.mpr hci

  obtain ⟨j₀, hj₀, hj₀max⟩ := Finset.exists_max_image c.support
    (fun j => A.valuation (c.coeff j)) ⟨i, hi⟩
  have hcj₀ : c.coeff j₀ ≠ 0 := Polynomial.mem_support_iff.mp hj₀

  suffices hAj₀ : c.coeff j₀ ∈ A by
    rw [← A.valuation_le_one_iff] at hAj₀ ⊢
    exact (hj₀max i hi).trans hAj₀
  by_contra hnA

  set s : L := (c.coeff j₀)⁻¹ with hs
  have hsnon : s ∈ A.nonunits := A.inv_mem_nonunits_iff.mpr (Or.inr hnA)
  have hsA : s ∈ A := (A.valuation_le_one_iff s).mp (A.mem_nonunits_iff.mp hsnon).le
  have hsres : IsLocalRing.residue A ⟨s, hsA⟩ = 0 :=
    (IsLocalRing.residue_eq_zero_iff _).mpr (A.coe_mem_nonunits_iff.mp hsnon)

  have hcoeff : ∀ j, s * c.coeff j ∈ A := by
    intro j
    by_cases hj : j ∈ c.support
    · have hv := hj₀max j hj
      rw [← A.valuation_le_one_iff, map_mul, hs, map_inv₀]
      have hvj₀ : A.valuation (c.coeff j₀) ≠ 0 := by
        simp only [ne_eq, map_eq_zero]; exact hcj₀
      calc (A.valuation (c.coeff j₀))⁻¹ * A.valuation (c.coeff j)
          ≤ (A.valuation (c.coeff j₀))⁻¹ * A.valuation (c.coeff j₀) :=
            mul_le_mul_right hv _
        _ = 1 := inv_mul_cancel₀ hvj₀
    · rw [Polynomial.notMem_support_iff.mp hj, mul_zero]; exact A.zero_mem

  set c' : Polynomial A := c.support.sum
    (fun j => Polynomial.C ⟨s * c.coeff j, hcoeff j⟩ * Polynomial.X ^ j) with hc'
  have hc'map : c'.map A.subtype = s • c := by
    rw [hc']; ext j
    simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero, Polynomial.coeff_smul, smul_eq_mul]
    rw [Finset.sum_ite_eq c.support j]
    by_cases hj : j ∈ c.support
    · simp [hj]
    · simp [hj, Polynomial.notMem_support_iff.mp hj]

  have hc'j₀ : c'.coeff j₀ = 1 := by
    rw [hc']
    simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq c.support j₀, if_pos hj₀]
    exact Subtype.ext (show s * c.coeff j₀ = 1 from by rw [hs, inv_mul_cancel₀ hcj₀])

  set cbar : Polynomial (ResidueField A) := c'.map (IsLocalRing.residue A) with hcbar
  have hcbar0 : cbar ≠ 0 := by
    intro h0
    have : cbar.coeff j₀ = 0 := by rw [h0]; simp
    rw [hcbar, Polynomial.coeff_map, hc'j₀, map_one] at this
    exact one_ne_zero this

  let φ : A →+* R.integers :=
    { toFun := fun a => ⟨algebraMap L F a, (R.algebraMap_mem_iff a).mpr a.2⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }
  have hresφ : R.residue.comp φ = (algebraMap (ResidueField A) Fbar).comp (IsLocalRing.residue A) := by
    ext a; exact R.residue_algebraMap a

  have hresEval : R.residue (Polynomial.eval₂ φ x c') =
      Polynomial.aeval (R.residue x) cbar := by
    calc R.residue (Polynomial.eval₂ φ x c')
        = Polynomial.eval₂ (R.residue.comp φ) (R.residue x) c' :=
          Polynomial.hom_eval₂ c' φ R.residue x
      _ = Polynomial.eval₂ ((algebraMap (ResidueField A) Fbar).comp (IsLocalRing.residue A))
            (R.residue x) c' := by rw [hresφ]
      _ = Polynomial.eval₂ (algebraMap (ResidueField A) Fbar) (R.residue x)
            (c'.map (IsLocalRing.residue A)) := by rw [Polynomial.eval₂_map]
      _ = Polynomial.aeval (R.residue x) cbar := by rw [hcbar, Polynomial.aeval_def]
  have hne0 : R.residue (Polynomial.eval₂ φ x c') ≠ 0 := by
    rw [hresEval]
    exact fun h => hx ⟨cbar, hcbar0, h⟩

  have hfactor : (Polynomial.eval₂ φ x c' : R.integers) = φ ⟨s, hsA⟩ * ⟨_, hc⟩ := by
    apply Subtype.ext
    show ((Polynomial.eval₂ φ x c' : R.integers) : F) =
      algebraMap L F s * Polynomial.aeval (x : F) c
    have h1 : ((Polynomial.eval₂ φ x c' : R.integers) : F) =
        Polynomial.eval₂ ((algebraMap L F).comp A.subtype) (↑x) c' := by
      have hsub : R.integers.subtype.comp φ = (algebraMap L F).comp A.subtype := by
        ext a; rfl
      rw [← hsub]
      exact Polynomial.hom_eval₂ c' φ R.integers.subtype x
    rw [h1, ← Polynomial.eval₂_map, ← Polynomial.aeval_def, hc'map, map_smul,
      Algebra.smul_def]
  apply hne0
  rw [hfactor, map_mul]
  have hresφs : R.residue (φ ⟨s, hsA⟩) = 0 := by
    change (R.residue.comp φ) ⟨s, hsA⟩ = 0
    rw [hresφ]
    change algebraMap (ResidueField A) Fbar (IsLocalRing.residue A ⟨s, hsA⟩) = 0
    rw [hsres, map_zero]
  rw [hresφs, zero_mul]

end

section

set_option autoImplicit false
set_option maxHeartbeats 8000000

open IsLocalRing

theorem _root_.ValuationSubring.mem_of_forall_mem_iff_of_subset
    {F : Type*} [Field F] (K : Subfield F) (O V : ValuationSubring F)
    (hKV : ∀ e ∈ K, e ∈ O → e ∈ V) (g : F)
    (hg : ∀ V' : ValuationSubring F, (∀ e ∈ K, e ∈ V' ↔ e ∈ O) → g ∈ V') :
    g ∈ V := by
  classical

  set W : ValuationSubring K := O.comap K.subtype with hW
  let ιWV : ↥W →+* ↥V :=
    { toFun := fun w => ⟨(w : K), hKV _ w.1.2 w.2⟩
      map_one' := rfl, map_mul' := fun _ _ => rfl
      map_zero' := rfl, map_add' := fun _ _ => rfl }

  let ρ : ↥W →+* ResidueField ↥V := (IsLocalRing.residue ↥V).comp ιWV
  let S : LocalSubring (ResidueField ↥V) := LocalSubring.range ρ

  obtain ⟨Vt, hVt⟩ := S.exists_le_valuationSubring
  obtain ⟨hSle, hSloc⟩ := hVt

  have hρloc : IsLocalHom ρ.rangeRestrict :=
    IsLocalHom.of_surjective ρ.rangeRestrict ρ.rangeRestrict_surjective

  have hunit_inv : ∀ f (hfV : f ∈ V), IsUnit (⟨f, hfV⟩ : ↥V) → f ≠ 0 →
      ∃ hfiV : f⁻¹ ∈ V, IsLocalRing.residue ↥V ⟨f⁻¹, hfiV⟩ = (IsLocalRing.residue ↥V ⟨f, hfV⟩)⁻¹ := by
    intro f hfV hfu hf0
    have hfiV : f⁻¹ ∈ V := by
      have h1 : ((hfu.unit⁻¹ : (↥V)ˣ) : ↥V).1 = f⁻¹ := by
        have h2 : f * ((hfu.unit⁻¹ : (↥V)ˣ) : ↥V).1 = 1 :=
          congrArg Subtype.val (hfu.unit_spec ▸ hfu.unit.mul_inv)
        exact eq_inv_of_mul_eq_one_right h2
      exact h1 ▸ ((hfu.unit⁻¹ : (↥V)ˣ) : ↥V).2
    refine ⟨hfiV, ?_⟩
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul, show (⟨f⁻¹, hfiV⟩ : ↥V) * ⟨f, hfV⟩ = 1 from
      Subtype.ext (inv_mul_cancel₀ hf0), map_one]

  let V₀ : ValuationSubring F :=
    { carrier := {f | ∃ hf : f ∈ V, IsLocalRing.residue ↥V ⟨f, hf⟩ ∈ Vt}
      one_mem' := ⟨V.one_mem, by rw [show (⟨1,_⟩:↥V)=1 from rfl, map_one]; exact Vt.one_mem⟩
      mul_mem' := fun ⟨ha, hra⟩ ⟨hb, hrb⟩ => ⟨mul_mem ha hb, by
        rw [show (⟨_,_⟩:↥V)=⟨_,ha⟩*⟨_,hb⟩ from rfl, map_mul]; exact mul_mem hra hrb⟩
      zero_mem' := ⟨V.zero_mem, by rw [show (⟨0,_⟩:↥V)=0 from rfl, map_zero]; exact Vt.zero_mem⟩
      add_mem' := fun ⟨ha, hra⟩ ⟨hb, hrb⟩ => ⟨add_mem ha hb, by
        rw [show (⟨_,_⟩:↥V)=⟨_,ha⟩+⟨_,hb⟩ from rfl, map_add]; exact add_mem hra hrb⟩
      neg_mem' := fun ⟨ha, hra⟩ => ⟨neg_mem ha, by
        rw [show (⟨_,_⟩:↥V)=-⟨_,ha⟩ from rfl, map_neg]; exact neg_mem hra⟩
      mem_or_inv_mem' := by
        intro f
        rcases V.mem_or_inv_mem f with hfV | hfiV
        · by_cases hfu : IsUnit (⟨f, hfV⟩ : ↥V)
          · by_cases hf0 : f = 0
            · exact Or.inl ⟨hf0 ▸ V.zero_mem, by
                simp only [hf0, show (⟨0,_⟩:↥V)=0 from rfl, map_zero]; exact Vt.zero_mem⟩
            obtain ⟨hfiV, hres⟩ := hunit_inv f hfV hfu hf0
            rcases Vt.mem_or_inv_mem (IsLocalRing.residue ↥V ⟨f, hfV⟩) with hr | hr
            · exact Or.inl ⟨hfV, hr⟩
            · exact Or.inr ⟨hfiV, hres ▸ hr⟩
          · exact Or.inl ⟨hfV, by
              rw [show IsLocalRing.residue ↥V ⟨f,hfV⟩ = 0 from
                (residue_eq_zero_iff _).mpr ((mem_maximalIdeal _).mpr hfu)]
              exact Vt.zero_mem⟩
        · by_cases hfiu : IsUnit (⟨f⁻¹, hfiV⟩ : ↥V)
          · by_cases hf0 : f = 0
            · exact Or.inl ⟨hf0 ▸ V.zero_mem, by
                simp only [hf0, show (⟨0,_⟩:↥V)=0 from rfl, map_zero]; exact Vt.zero_mem⟩
            have hfi0 : f⁻¹ ≠ 0 := inv_ne_zero hf0
            obtain ⟨hfV', hres⟩ := hunit_inv f⁻¹ hfiV hfiu hfi0
            simp only [inv_inv] at hfV' hres
            rcases Vt.mem_or_inv_mem (IsLocalRing.residue ↥V ⟨f⁻¹, hfiV⟩) with hr | hr
            · exact Or.inr ⟨hfiV, hr⟩
            · exact Or.inl ⟨hfV', hres ▸ hr⟩
          · exact Or.inr ⟨hfiV, by
              rw [show IsLocalRing.residue ↥V ⟨f⁻¹,hfiV⟩ = 0 from
                (residue_eq_zero_iff _).mpr ((mem_maximalIdeal _).mpr hfiu)]
              exact Vt.zero_mem⟩ }
  have hV₀V : V₀ ≤ V := fun f ⟨hf, _⟩ => hf

  have hV₀K : ∀ e ∈ K, e ∈ V₀ ↔ e ∈ O := by
    intro e heK
    constructor
    · rintro ⟨heV, hre⟩
      by_contra heO
      have he0 : e ≠ 0 := fun h => heO (h ▸ O.zero_mem)
      have heW : (⟨e, heK⟩ : K) ∉ W := heO
      have heiNon : (⟨e, heK⟩ : K)⁻¹ ∈ W.nonunits :=
        W.inv_mem_nonunits_iff.mpr (Or.inr heW)
      have heiW : (⟨e, heK⟩ : K)⁻¹ ∈ W :=
        (W.valuation_le_one_iff _).mp (W.mem_nonunits_iff.mp heiNon).le
      have heimax : (⟨_, heiW⟩ : ↥W) ∈ maximalIdeal ↥W :=
        W.coe_mem_nonunits_iff.mp heiNon

      have hρei_nonunitS : ¬ IsUnit (ρ.rangeRestrict ⟨_, heiW⟩) :=
        fun hu => (mem_maximalIdeal _).mp heimax (hρloc.1 _ hu)
      have hρei_nonunitVt : ¬ IsUnit
          (⟨ρ ⟨_, heiW⟩, hSle (RingHom.mem_range_self _ _)⟩ : ↥Vt) :=
        fun hu => hρei_nonunitS (hSloc.1 _ hu)

      have heiF : ((⟨e, heK⟩ : K)⁻¹ : K) = e⁻¹ := by
        rw [Subfield.coe_inv]
      have heiV : e⁻¹ ∈ V := heiF ▸ hKV _ (K.inv_mem heK) heiW
      have hprod : (⟨IsLocalRing.residue ↥V ⟨e, heV⟩, hre⟩ : ↥Vt) *
          ⟨ρ ⟨_, heiW⟩, hSle (RingHom.mem_range_self _ _)⟩ = 1 := by
        apply Subtype.ext
        show IsLocalRing.residue ↥V ⟨e, heV⟩ * ρ ⟨_, heiW⟩ = 1
        have hρeq : ρ ⟨_, heiW⟩ = IsLocalRing.residue ↥V ⟨e⁻¹, heiV⟩ :=
          congrArg (IsLocalRing.residue ↥V) (Subtype.ext heiF)
        rw [hρeq, ← map_mul,
          show (⟨e,heV⟩:↥V)*⟨e⁻¹,heiV⟩ = 1 from Subtype.ext (mul_inv_cancel₀ he0), map_one]
      refine hρei_nonunitVt ⟨⟨_, ⟨IsLocalRing.residue ↥V ⟨e, heV⟩, hre⟩, ?_, hprod⟩, rfl⟩
      rw [mul_comm]; exact hprod
    · intro heO
      have heW : (⟨e, heK⟩ : K) ∈ W := heO
      refine ⟨hKV e heK heO, ?_⟩
      have hρeq2 : IsLocalRing.residue ↥V ⟨e, hKV e heK heO⟩ = ρ ⟨_, heW⟩ := rfl
      rw [hρeq2]; exact hSle (RingHom.mem_range_self _ _)

  exact hV₀V (hg V₀ hV₀K)

end

section

set_option autoImplicit false
set_option maxHeartbeats 8000000

open Polynomial

theorem _root_.Subalgebra.isIntegrallyClosed_adjoin_singleton_of_transcendental
    {L : Type*} [Field L] {F : Type*} [CommRing F] [IsDomain F] [Algebra L F]
    (x : F) (hxL : Transcendental L x) :
    IsIntegrallyClosed (Algebra.adjoin L ({x} : Set F)) := by
  classical

  have hinj : Function.Injective (Polynomial.aeval (R := L) x) :=
    transcendental_iff_injective.mp hxL
  have hrange : (Polynomial.aeval (R := L) x).range = Algebra.adjoin L ({x} : Set F) :=
    (Algebra.adjoin_singleton_eq_range_aeval L x).symm
  let e : Polynomial L ≃ₐ[L] Algebra.adjoin L ({x} : Set F) :=
    (AlgEquiv.ofInjective (Polynomial.aeval (R := L) x) hinj).trans
      (Subalgebra.equivOfEq _ _ hrange)

  haveI : IsPrincipalIdealRing (Algebra.adjoin L ({x} : Set F)) := by
    constructor
    intro I

    obtain ⟨a, ha⟩ := IsPrincipalIdealRing.principal (I.comap e.toRingHom)
    refine ⟨e a, ?_⟩
    show I = Ideal.span {e a}
    rw [← Ideal.map_comap_of_surjective e.toRingHom e.surjective I,
      show Ideal.comap e.toRingHom I = Ideal.span {a} from ha,
      Ideal.map_span, Set.image_singleton]
    rfl

  infer_instance

end

section

set_option autoImplicit false
set_option maxHeartbeats 4000000

open Polynomial

theorem _root_.Polynomial.natDegree_le_of_aeval_mul_inv_pow_mem_adjoin_inv
    {L : Type*} [Field L] {F : Type*} [Field F] [Algebra L F]
    (x : F) (hxL : Transcendental L x) (hx0 : x ≠ 0)
    (c : Polynomial L) (n : ℕ)
    (h : Polynomial.aeval x c * (x ^ n)⁻¹ ∈ Algebra.adjoin L ({x⁻¹} : Set F)) :
    c.natDegree ≤ n := by
  classical
  by_cases hc0 : c = 0
  · simp [hc0]

  rw [Algebra.adjoin_singleton_eq_range_aeval L x⁻¹, AlgHom.mem_range] at h
  obtain ⟨p, hp⟩ := h
  set N : ℕ := max n p.natDegree with hN
  have hnN : n ≤ N := le_max_left _ _
  have hpN : p.natDegree ≤ N := le_max_right _ _

  haveI : Invertible (x⁻¹) := invertibleOfNonzero (inv_ne_zero hx0)
  have hxinvinv : ⅟(x⁻¹) = x := by rw [invOf_eq_inv, inv_inv]
  have hrefl : Polynomial.aeval x (p.reflect N) * (x⁻¹) ^ N = Polynomial.aeval x⁻¹ p := by
    rw [Polynomial.aeval_def, Polynomial.aeval_def]
    have := Polynomial.eval₂_reflect_mul_pow (algebraMap L F) x⁻¹ N p hpN
    rwa [hxinvinv] at this

  have heq : Polynomial.aeval x (p.reflect N) = Polynomial.aeval x (c * Polynomial.X ^ (N - n)) := by
    have hxN0 : (x ^ N : F) ≠ 0 := pow_ne_zero N hx0
    have h1 : Polynomial.aeval x (p.reflect N) * (x⁻¹) ^ N * x ^ N =
        Polynomial.aeval x c * (x ^ n)⁻¹ * x ^ N := by rw [hrefl, hp]
    rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hx0, one_pow, mul_one] at h1
    rw [h1, map_mul, Polynomial.aeval_X_pow, mul_assoc, mul_comm ((x ^ n)⁻¹) (x ^ N),
      ← pow_sub₀ x hx0 hnN]

  have hpoly : p.reflect N = c * Polynomial.X ^ (N - n) :=
    (transcendental_iff_injective.mp hxL) heq

  have hdeg : c.natDegree + (N - n) ≤ N := by
    have hXne : (Polynomial.X : Polynomial L) ^ (N - n) ≠ 0 :=
      pow_ne_zero _ Polynomial.X_ne_zero
    calc c.natDegree + (N - n)
        = (c * Polynomial.X ^ (N - n)).natDegree := by
          rw [Polynomial.natDegree_mul hc0 hXne, Polynomial.natDegree_X_pow]
      _ = (p.reflect N).natDegree := by rw [hpoly]
      _ ≤ max N p.natDegree := Polynomial.natDegree_reflect_le
      _ = N := max_eq_left hpN
  omega

end

end IntervalsTuran.OriginalProof.Section2

end
