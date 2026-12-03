/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction, adaptations and integration copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in the file LICENSE.

Selected source: TianyiPeng/fermats-last-theorem at
9e5f05a13048588eeef806e16f4cb2161801bc8a.
Complete source, statements and exact adaptations are retained in
external-audit/adapter-v0.20/.
-/
module

public import IntervalsTuran.OriginalProof.Section2.PlaceLocalDifferentialAux
public import Mathlib.RingTheory.Unramified.Basic
public import Mathlib.RingTheory.Unramified.LocalRing
public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.RingTheory.EssentialFiniteness
public import Mathlib.FieldTheory.Perfect

/-! # Integral coefficients of differentials at a rational uniformizer

A finite separable extension of the rational function field, at a place where
X has order one, is locally unramified over the parameter DVR. The native
Kähler exact sequence then gives an actual valuation-ring coefficient for
the differential of every valuation-ring element. The constant-field algebra
and all intermediate scalar maps remain the original compatible ones.
-/
@[expose] public section
set_option autoImplicit false
noncomputable section
open IsDedekindDomain WithZero IsLocalRing
open KaehlerDifferential
open scoped TensorProduct
namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.Place.LocalDifferential

theorem exists_integral_differential_coefficient {K : Type*} [Field K] [PerfectField K] {F : Type*} [Field F] [Algebra K F]
    [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F] [FiniteDimensional (RatFunc K) F]
    [Algebra.IsSeparable (RatFunc K) F]
    (v : Place K F) {u : Place K (RatFunc K)} (hu : Place.restrict (RatFunc K) v = u)
    (ht : v.ord (algebraMap (RatFunc K) F RatFunc.X) = 1)
    {f : F} (hf : f ∈ v.toValuationSubring) :
    ∃ g : F, g ∈ v.toValuationSubring ∧
      D K F f = g • D K F (algebraMap (RatFunc K) F RatFunc.X) := by
  classical

  haveI : Algebra.IsAlgebraic (RatFunc K) F := Algebra.IsAlgebraic.of_finite _ _
  haveI : Algebra.IsIntegral (RatFunc K) F := Algebra.IsIntegral.of_finite _ _

  have hepos : 0 < v.ramificationIndex (RatFunc K) := v.ramificationIndex_pos
  have hres : v.ord (algebraMap (RatFunc K) F RatFunc.X)
      = (v.ramificationIndex (RatFunc K) : ℤ)
        * (Place.restrict (RatFunc K) v).ord RatFunc.X :=
    v.ord_restrict RatFunc.X
  rw [hu, ht] at hres
  have huX : u.ord RatFunc.X = 1 := by
    have hdvd : ((v.ramificationIndex (RatFunc K) : ℤ)) ∣ 1 := ⟨u.ord RatFunc.X, hres⟩
    have hle := Int.le_of_dvd one_pos hdvd
    have he1 : v.ramificationIndex (RatFunc K) = 1 := by omega
    rw [he1] at hres
    omega

  have hX0 : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  have hXmem : (RatFunc.X : RatFunc K) ∈ u.toValuationSubring :=
    u.mem_of_ord_nonneg hX0 (by rw [huX]; omega)
  have htne : algebraMap (RatFunc K) F RatFunc.X ≠ 0 := by
    intro h
    rw [h, Place.ord_zero] at ht
    exact zero_ne_one ht

  letI instCOv : Algebra (integralClosureAt F u) v.toValuationSubring :=
    (toValuationSubringOfRestrictEq hu).toAlgebra
  have halgC : ∀ c : integralClosureAt F u,
      (algebraMap (integralClosureAt F u) v.toValuationSubring c : F)
        = algebraMap (integralClosureAt F u) F c := fun _ => rfl
  haveI hloc : IsLocalization (fiberCenter F u hu).asIdeal.primeCompl v.toValuationSubring :=
    isLocalization_valuationSubring v (fiberCenter F u hu) halgC
      (toValuationSubring_eq_of_restrict_eq hu)
      (fun {c} hc => mem_fiberCenter_iff_ord_pos hu hc)

  letI instOuOv : Algebra u.toValuationSubring v.toValuationSubring :=
    ((algebraMap (integralClosureAt F u) v.toValuationSubring).comp
      (algebraMap u.toValuationSubring (integralClosureAt F u))).toAlgebra
  haveI instTowOuCOv : IsScalarTower u.toValuationSubring (integralClosureAt F u)
      v.toValuationSubring := IsScalarTower.of_algebraMap_eq' rfl
  have halgOuOv : ∀ g : u.toValuationSubring,
      (algebraMap u.toValuationSubring v.toValuationSubring g : F)
        = algebraMap (RatFunc K) F (g : RatFunc K) := by
    intro g
    show (algebraMap (integralClosureAt F u) v.toValuationSubring
      (algebraMap u.toValuationSubring (integralClosureAt F u) g) : F) = _
    rw [halgC, ← IsScalarTower.algebraMap_apply u.toValuationSubring (integralClosureAt F u) F,
      IsScalarTower.algebraMap_apply u.toValuationSubring (RatFunc K) F]
    rfl
  have hcompOuF : (algebraMap v.toValuationSubring F).comp
      (algebraMap u.toValuationSubring v.toValuationSubring)
        = algebraMap u.toValuationSubring F := by
    apply RingHom.ext
    intro g
    show (algebraMap u.toValuationSubring v.toValuationSubring g : F) = _
    rw [halgOuOv g, IsScalarTower.algebraMap_apply u.toValuationSubring (RatFunc K) F]
    rfl

  haveI instEFT : Algebra.EssFiniteType u.toValuationSubring v.toValuationSubring := by
    haveI h2 : Algebra.EssFiniteType (integralClosureAt F u) v.toValuationSubring :=
      Algebra.EssFiniteType.of_isLocalization _ (fiberCenter F u hu).asIdeal.primeCompl
    exact Algebra.EssFiniteType.comp u.toValuationSubring (integralClosureAt F u)
      v.toValuationSubring

  haveI instLH : IsLocalHom (algebraMap u.toValuationSubring v.toValuationSubring) := by
    constructor
    intro a ha
    by_contra hnu
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [map_zero] at ha
      exact not_isUnit_zero ha
    have hposu : 0 < u.ord (algebraMap u.toValuationSubring (RatFunc K) a) :=
      (Place.mem_maximalIdeal_iff_ord_pos' ha0).mp ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
    have himg0 : v.ord ((algebraMap u.toValuationSubring v.toValuationSubring a : F)) = 0 := by
      have h := v.ord_coe_unit ha.unit
      rwa [ha.unit_spec] at h
    have himgpos : 0 < v.ord ((algebraMap u.toValuationSubring v.toValuationSubring a : F)) := by
      rw [halgOuOv a, v.ord_restrict, hu]
      exact mul_pos (by exact_mod_cast hepos) hposu
    omega

  have hpmem : ∀ p : Polynomial K,
      algebraMap (Polynomial K) (RatFunc K) p ∈ u.toValuationSubring := polyMem u hXmem
  letI instKXOu : Algebra (Polynomial K) u.toValuationSubring :=
    ((algebraMap (Polynomial K) (RatFunc K)).codRestrict
      u.toValuationSubring.toSubring hpmem).toAlgebra
  have halgKXOu : ∀ p : Polynomial K,
      (algebraMap (Polynomial K) u.toValuationSubring p : RatFunc K)
        = algebraMap (Polynomial K) (RatFunc K) p := fun _ => rfl
  haveI hlocKX : IsLocalization
      (centerHeightOneSpectrum (Polynomial K) u hpmem).asIdeal.primeCompl
        u.toValuationSubring :=
    isLocalization_valuationSubring u (centerHeightOneSpectrum (Polynomial K) u hpmem) halgKXOu
      (toValuationSubring_eq_of_forall_mem u hpmem)
      (fun {r} hr => by
        rw [centerHeightOneSpectrum_asIdeal]
        exact mem_center_iff_ord_pos u hpmem hr)

  have hXune : (⟨RatFunc.X, hXmem⟩ : u.toValuationSubring) ≠ 0 := by
    intro h
    exact hX0 (by simpa using congrArg Subtype.val h)
  have hXu_mm : (⟨RatFunc.X, hXmem⟩ : u.toValuationSubring)
      ∈ IsLocalRing.maximalIdeal u.toValuationSubring := by
    rw [Place.mem_maximalIdeal_iff_ord_pos' hXune]
    show 0 < u.ord (algebraMap u.toValuationSubring (RatFunc K) ⟨RatFunc.X, hXmem⟩)
    have hX : algebraMap u.toValuationSubring (RatFunc K) ⟨RatFunc.X, hXmem⟩
        = RatFunc.X := rfl
    rw [hX, huX]
    omega
  have hXKX_mm : algebraMap (Polynomial K) u.toValuationSubring Polynomial.X
      ∈ IsLocalRing.maximalIdeal u.toValuationSubring := by
    have h1 : algebraMap (Polynomial K) u.toValuationSubring Polynomial.X
        = ⟨RatFunc.X, hXmem⟩ := Subtype.ext (by rw [halgKXOu, RatFunc.algebraMap_X])
    rw [h1]
    exact hXu_mm

  haveI instAκu : Algebra.IsAlgebraic K (IsLocalRing.ResidueField u.toValuationSubring) :=
    isAlgebraic_residueField_of_X_mem u halgKXOu
      (centerHeightOneSpectrum (Polynomial K) u hpmem).asIdeal.primeCompl hXKX_mm
  haveI instPFκu : PerfectField (IsLocalRing.ResidueField u.toValuationSubring) :=
    Algebra.IsAlgebraic.perfectField (K := K)
  haveI instAκ : Algebra.IsAlgebraic (IsLocalRing.ResidueField u.toValuationSubring)
      (IsLocalRing.ResidueField v.toValuationSubring) := by
    constructor
    intro y
    obtain ⟨c, hc⟩ := surjective_residueOfCenter hu y
    rw [← hc, residueOfCenter_apply]
    apply isAlgebraic_residue
    obtain ⟨p, hpm, hpe⟩ := c.2
    refine ⟨p, hpm, ?_⟩
    have hinj : Function.Injective (algebraMap v.toValuationSubring F) :=
      IsFractionRing.injective _ _
    apply hinj
    rw [map_zero, Polynomial.hom_eval₂, hcompOuF]
    exact hpe

  have hmapmax : Ideal.map (algebraMap u.toValuationSubring v.toValuationSubring)
      (IsLocalRing.maximalIdeal u.toValuationSubring)
        = IsLocalRing.maximalIdeal v.toValuationSubring := by
    apply le_antisymm
    · exact ((IsLocalRing.local_hom_TFAE
        (algebraMap u.toValuationSubring v.toValuationSubring)).out 1 3 rfl rfl).mp instLH
    · intro z hz
      rcases eq_or_ne z 0 with rfl | hz0
      · exact zero_mem _
      have hposz : 0 < v.ord (algebraMap v.toValuationSubring F z) :=
        (Place.mem_maximalIdeal_iff_ord_pos' hz0).mp hz
      have hzF : (z : F) ≠ 0 := fun h => hz0 (ZeroMemClass.coe_eq_zero.mp h)
      have hyne : (z : F) * (algebraMap (RatFunc K) F RatFunc.X)⁻¹ ≠ 0 :=
        mul_ne_zero hzF (inv_ne_zero htne)
      have hyord : 0 ≤ v.ord ((z : F) * (algebraMap (RatFunc K) F RatFunc.X)⁻¹) := by
        rw [v.ord_mul hzF (inv_ne_zero htne), v.ord_inv, ht]
        have hposz' : 0 < v.ord (z : F) := hposz
        omega
      have hymem : (z : F) * (algebraMap (RatFunc K) F RatFunc.X)⁻¹ ∈ v.toValuationSubring :=
        v.mem_of_ord_nonneg hyne hyord
      have hfact : z = algebraMap u.toValuationSubring v.toValuationSubring ⟨RatFunc.X, hXmem⟩
          * ⟨(z : F) * (algebraMap (RatFunc K) F RatFunc.X)⁻¹, hymem⟩ := by
        apply Subtype.ext
        show (z : F) = (algebraMap u.toValuationSubring v.toValuationSubring
          ⟨RatFunc.X, hXmem⟩ : F) * ((z : F) * (algebraMap (RatFunc K) F RatFunc.X)⁻¹)
        rw [halgOuOv]
        show (z : F) = algebraMap (RatFunc K) F RatFunc.X
          * ((z : F) * (algebraMap (RatFunc K) F RatFunc.X)⁻¹)
        rw [mul_comm (z : F) _, ← mul_assoc, mul_inv_cancel₀ htne, one_mul]
      rw [hfact]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hXu_mm)

  haveI hFU1 : Algebra.FormallyUnramified u.toValuationSubring v.toValuationSubring :=
    Algebra.FormallyUnramified.of_map_maximalIdeal hmapmax
  haveI hFU0 : Algebra.FormallyUnramified (Polynomial K) u.toValuationSubring :=
    Algebra.FormallyUnramified.of_isLocalization
      (centerHeightOneSpectrum (Polynomial K) u hpmem).asIdeal.primeCompl
  letI instKXOv : Algebra (Polynomial K) v.toValuationSubring :=
    ((algebraMap u.toValuationSubring v.toValuationSubring).comp
      (algebraMap (Polynomial K) u.toValuationSubring)).toAlgebra
  haveI instTowKXOuOv : IsScalarTower (Polynomial K) u.toValuationSubring
      v.toValuationSubring := IsScalarTower.of_algebraMap_eq' rfl
  haveI hFU : Algebra.FormallyUnramified (Polynomial K) v.toValuationSubring :=
    Algebra.FormallyUnramified.comp (Polynomial K) u.toValuationSubring v.toValuationSubring

  haveI instTowKKXOv : IsScalarTower K (Polynomial K) v.toValuationSubring := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    apply Subtype.ext
    rw [Place.coe_algebraMap]
    show algebraMap K F a = (algebraMap u.toValuationSubring v.toValuationSubring
      (algebraMap (Polynomial K) u.toValuationSubring (algebraMap K (Polynomial K) a)) : F)
    rw [halgOuOv, halgKXOu, ← IsScalarTower.algebraMap_apply K (Polynomial K) (RatFunc K),
      ← IsScalarTower.algebraMap_apply K (RatFunc K) F]

  have hspan : ∀ ω : Ω[↥v.toValuationSubring⁄K], ω ∈ Submodule.span v.toValuationSubring
      {D K v.toValuationSubring (algebraMap (Polynomial K) v.toValuationSubring
        Polynomial.X)} := by
    intro ω
    have hexact := KaehlerDifferential.exact_mapBaseChange_map K (Polynomial K)
      v.toValuationSubring
    have h0 : KaehlerDifferential.map K (Polynomial K) v.toValuationSubring
        v.toValuationSubring ω = 0 := Subsingleton.elim _ _
    obtain ⟨ξ, hξ⟩ := (hexact ω).mp h0
    rw [← hξ]
    clear hξ
    induction ξ using TensorProduct.induction_on with
    | zero => simp
    | tmul b ω' =>
      rw [KaehlerDifferential.mapBaseChange_tmul]
      have hω' : ω' = ((KaehlerDifferential.polynomialEquiv K) ω')
          • D K (Polynomial K) Polynomial.X :=
        ((KaehlerDifferential.polynomialEquiv K).symm_apply_apply ω').symm
      rw [hω', map_smul, KaehlerDifferential.map_D]
      rw [show ((KaehlerDifferential.polynomialEquiv K) ω') • D K v.toValuationSubring
          (algebraMap (Polynomial K) v.toValuationSubring Polynomial.X)
        = (algebraMap (Polynomial K) v.toValuationSubring
            ((KaehlerDifferential.polynomialEquiv K) ω'))
            • D K v.toValuationSubring (algebraMap (Polynomial K) v.toValuationSubring
              Polynomial.X)
        from (algebraMap_smul _ _ _).symm, smul_smul]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    | add ξ₁ ξ₂ h₁ h₂ =>
      rw [map_add]
      exact Submodule.add_mem _ h₁ h₂

  obtain ⟨g, hg⟩ := Submodule.mem_span_singleton.mp
    (hspan (D K v.toValuationSubring ⟨f, hf⟩))
  have hpush := congrArg (KaehlerDifferential.map K K v.toValuationSubring F) hg
  rw [map_smul, KaehlerDifferential.map_D, KaehlerDifferential.map_D] at hpush
  have hXOvF : algebraMap v.toValuationSubring F
      (algebraMap (Polynomial K) v.toValuationSubring Polynomial.X)
        = algebraMap (RatFunc K) F RatFunc.X := by
    show (algebraMap u.toValuationSubring v.toValuationSubring
      (algebraMap (Polynomial K) u.toValuationSubring Polynomial.X) : F) = _
    rw [halgOuOv, halgKXOu, RatFunc.algebraMap_X]
  have hfOvF : algebraMap v.toValuationSubring F (⟨f, hf⟩ : v.toValuationSubring) = f := rfl
  rw [hXOvF, hfOvF] at hpush
  have hgsmul : ((g : F)) • D K F (algebraMap (RatFunc K) F RatFunc.X)
      = g • D K F (algebraMap (RatFunc K) F RatFunc.X) := algebraMap_smul F g _
  rw [← hgsmul] at hpush
  exact ⟨g, g.2, hpush.symm⟩

end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.Place.LocalDifferential
