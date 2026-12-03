/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
Source: TianyiPeng/fermats-last-theorem,
9e5f05a13048588eeef806e16f4cb2161801bc8a.
Exact original retained in verification/resume-work/hecke/upstream/.
-/
module

public import IntervalsTuran.OriginalProof.Section2.ConstantExtensionUnramified
public import Mathlib.RingTheory.Valuation.LocalSubring

/-! # Actual places above algebraic separable constant extensions

A dominating valuation is constructed by the local valuation-ring theorem.
Its restriction to each finite constant layer is unramified. A uniformizer
from the original place therefore generates every nonunit, which proves the
dominating ring is a genuine discrete place in the original place model.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 6400000
noncomputable section
open IntermediateField Polynomial

namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve

attribute [local instance 0] Place.valuationSubringAlgebra

namespace ConstantExtensionPlaces

open ConstantExtensionUnramified

section LayerInSquare

variable {K K' F F' : Type*} [Field K] [Field K'] [Field F] [Field F']
  [Algebra K K'] [Algebra K' F'] [Algebra K F'] [IsScalarTower K K' F']
  [Algebra K F] [Algebra F F'] [IsScalarTower K F F']
  [Algebra.IsAlgebraic K K'] [Algebra.IsIntegral F F']

theorem isIntegral_gen {b : F'} (hbint : IsIntegral K b) :
    IsIntegral K (IntermediateField.AdjoinSimple.gen F b) := by
  haveI : IsScalarTower K F⟮b⟯ F' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  refine (isIntegral_algHom_iff (IsScalarTower.toAlgHom K F⟮b⟯ F') (algebraMap F⟮b⟯ F').injective).mp ?_
  show IsIntegral K (algebraMap F⟮b⟯ F' (IntermediateField.AdjoinSimple.gen F b))
  rw [IntermediateField.AdjoinSimple.algebraMap_gen]; exact hbint

theorem minpoly_gen {b : F'} :
    minpoly K (IntermediateField.AdjoinSimple.gen F b) = minpoly K b := by
  haveI : IsScalarTower K F⟮b⟯ F' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h := minpoly.algebraMap_eq (A := K) (algebraMap F⟮b⟯ F').injective
    (IntermediateField.AdjoinSimple.gen F b)
  rw [IntermediateField.AdjoinSimple.algebraMap_gen] at h
  exact h.symm

theorem adjoin_gen_eq_top {b : F'} (hbint : IsIntegral K b) :
    Algebra.adjoin F ({IntermediateField.AdjoinSimple.gen F b} : Set F⟮b⟯) = ⊤ := by
  have := PowerBasis.adjoin_gen_eq_top (IntermediateField.adjoin.powerBasis (hbint.tower_top (A := F)))
  rwa [IntermediateField.adjoin.powerBasis_gen] at this

end LayerInSquare

section Main

variable {K K' F F' : Type*} [Field K] [Field K'] [Field F] [Field F']
  [Algebra K K'] [Algebra K' F'] [Algebra K F'] [IsScalarTower K K' F']
  [Algebra K F] [Algebra F F'] [IsScalarTower K F F']
  [Algebra.IsAlgebraic K K'] [Algebra.IsSeparable K K'] [Algebra.IsIntegral F F']

theorem adjoin_finset_eq_adjoin_simple {S : Finset K'}
    {β : IntermediateField.adjoin K (S : Set K')} (hβ : K⟮β⟯ = ⊤) :
    IntermediateField.adjoin K (S : Set K') = K⟮(β : K')⟯ :=
  calc IntermediateField.adjoin K (S : Set K')
      = IntermediateField.lift (⊤ : IntermediateField K (IntermediateField.adjoin K (S : Set K'))) :=
        (IntermediateField.lift_top K (IntermediateField.adjoin K (S : Set K'))).symm
    _ = IntermediateField.lift K⟮β⟯ := by rw [hβ]
    _ = K⟮(β : K')⟯ := IntermediateField.lift_adjoin_simple K (IntermediateField.adjoin K (S : Set K')) β

theorem image_subset_adjoin {S : Finset K'}
    {β : IntermediateField.adjoin K (S : Set K')} (hβ : K⟮β⟯ = ⊤) :
    (algebraMap K' F') '' (S : Set K') ⊆ (F⟮algebraMap K' F' (β : K')⟯ : Set F') := by
  rintro _ ⟨s, hs, rfl⟩
  have hs' : s ∈ K⟮(β : K')⟯ := by
    rw [← adjoin_finset_eq_adjoin_simple hβ]; exact IntermediateField.subset_adjoin K _ hs
  rw [← IntermediateField.mem_toSubalgebra, IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
    (Algebra.IsAlgebraic.isAlgebraic (β : K')), Algebra.adjoin_singleton_eq_range_aeval] at hs'
  obtain ⟨p, hp⟩ := hs'
  have h1 : algebraMap K' F' s = Polynomial.aeval (algebraMap K' F' (β : K')) p := by
    rw [← hp]
    exact (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom K K' F') (β : K') p).symm
  rw [h1]
  have h2 : Polynomial.aeval (algebraMap K' F' (β : K')) p
      = (F⟮algebraMap K' F' (β : K')⟯.val.restrictScalars K)
          (Polynomial.aeval (IntermediateField.AdjoinSimple.gen F (algebraMap K' F' (β : K'))) p) := by
    rw [← Polynomial.aeval_algHom_apply]; rfl
  rw [h2]
  exact Subtype.coe_prop _

theorem adjoin_image_le {S : Finset K'}
    {β : IntermediateField.adjoin K (S : Set K')} (hβ : K⟮β⟯ = ⊤) :
    Algebra.adjoin F ((algebraMap K' F') '' (S : Set K'))
      ≤ F⟮algebraMap K' F' (β : K')⟯.toSubalgebra :=
  Algebra.adjoin_le (image_subset_adjoin hβ)

end Main

section Extension

variable {K K' F F' : Type*} [Field K] [Field K'] [Field F] [Field F']
  [Algebra K K'] [Algebra K' F'] [Algebra K F'] [IsScalarTower K K' F']
  [Algebra K F] [Algebra F F'] [IsScalarTower K F F']
  [Algebra.IsAlgebraic K K'] [Algebra.IsSeparable K K'] [Algebra.IsIntegral F F']

theorem mem_valuationSubring_of_monic {R L : Type*} [CommRing R] [Field L] (O : ValuationSubring L)
    (φ : R →+* L) (hφ : ∀ r, φ r ∈ O) {x : L}
    (hx : ∃ p : Polynomial R, p.Monic ∧ p.eval₂ φ x = 0) : x ∈ O := by
  obtain ⟨p, hpm, hpx⟩ := hx
  set φ' : R →+* O := φ.codRestrict O.toSubring hφ with hφ'def
  have hcomp : (algebraMap O L).comp φ' = φ := RingHom.ext fun _ => rfl
  have hint : IsIntegral O x := ⟨p.map φ', hpm.map φ', by rw [Polynomial.eval₂_map, hcomp]; exact hpx⟩
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  rw [← hy]; exact y.2

theorem inv_mem_of_isUnit {L : Type*} [Field L] (O : ValuationSubring L) {z : L} (hz : z ∈ O)
    (h : IsUnit (⟨z, hz⟩ : O)) : z⁻¹ ∈ O := by
  obtain ⟨u, hu⟩ := h
  have h1 : z * ((u⁻¹ : Oˣ) : O) = 1 := by
    have := congrArg (fun t : O => (t : L)) u.mul_inv
    simpa [hu] using this
  rw [← eq_inv_of_mul_eq_one_right h1]
  exact ((u⁻¹ : Oˣ) : O).2

theorem exists_forgetConstants_restrict_eq
    (hgen : Algebra.adjoin F (Set.range (algebraMap K' F')) = ⊤)
    (hconst : ∀ y : F, IsAlgebraic K y → y ∈ (algebraMap K F).range)
    {M : Type*} [Field M] [Algebra F M] [Algebra M F'] [IsScalarTower F M F']
    [Algebra K M] [IsScalarTower K M F'] [Algebra.IsIntegral M F']
    (V : Place K M) :
    ∃ W : Place K' F', (W.forgetConstants (K := K)).restrict M = V := by
  classical
  haveI : IsScalarTower K F M := IsScalarTower.of_algebraMap_eq fun c =>
    (algebraMap M F').injective (by
      rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
        ← IsScalarTower.algebraMap_apply])
  haveI : Algebra.IsIntegral F M := ⟨fun x =>
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom F M F') (algebraMap M F').injective).mp
      (Algebra.IsIntegral.isIntegral _)⟩

  set f : V.toValuationSubring →+* F' :=
    (algebraMap M F').comp (algebraMap V.toValuationSubring M) with hfdef
  obtain ⟨A, hA, hloc⟩ := IsLocalRing.exists_factor_valuationRing f
  have hfA : ∀ x : V.toValuationSubring, f x ∈ A := hA
  have hnonunit : ∀ x : V.toValuationSubring, ¬ IsUnit x → ¬ IsUnit (⟨f x, hfA x⟩ : A) :=
    fun x hx hu => hx (hloc.map_nonunit x hu)

  set w : Place K F := V.restrict F with hwdef
  obtain ⟨π, hπ⟩ := exists_ord_eq_one w
  have hπ0 : π ≠ 0 := fun h => by rw [h, w.ord_zero] at hπ; exact zero_ne_one hπ
  have hπw : π ∈ w.toValuationSubring := mem_of_ord_nonneg w hπ0 (by rw [hπ]; exact zero_le_one)
  have hπV : algebraMap F M π ∈ V.toValuationSubring := (V.mem_restrict_iff (F := F)).mp hπw
  set πV : V.toValuationSubring := ⟨algebraMap F M π, hπV⟩ with hπVdef
  have hπVnu : ¬ IsUnit πV := by
    intro hu
    have h1 := V.ord_coe_unit hu.unit
    rw [IsUnit.unit_spec, show ((πV : V.toValuationSubring) : M) = algebraMap F M π from rfl] at h1
    have h2 := V.ord_restrict (F := F) π
    rw [h1, hπ, mul_one] at h2
    have h3 := V.ramificationIndex_pos (F := F)
    omega
  set πF : F' := algebraMap F F' π with hπFdef
  have hfπ : f πV = πF := by
    rw [hfdef, hπFdef, RingHom.comp_apply, IsScalarTower.algebraMap_apply F M F']; rfl
  have hπA : πF ∈ A := hfπ ▸ hfA πV
  have hπAnu : ¬ IsUnit (⟨πF, hπA⟩ : A) := by
    have := hnonunit πV hπVnu
    rwa [show (⟨f πV, hfA πV⟩ : A) = ⟨πF, hπA⟩ from Subtype.ext hfπ] at this
  have hπF0 : πF ≠ 0 := by rw [hπFdef]; exact (_root_.map_ne_zero _).mpr hπ0
  have hπinv : πF⁻¹ ∉ A := by
    intro h
    apply hπAnu
    have h1 : (⟨πF, hπA⟩ : A) * ⟨πF⁻¹, h⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hπF0)
    exact IsUnit.of_mul_eq_one _ h1

  have hwA : ∀ g : F, g ∈ w.toValuationSubring → algebraMap F F' g ∈ A := by
    intro g hg
    have h1 : algebraMap F M g ∈ V.toValuationSubring := (V.mem_restrict_iff (F := F)).mp hg
    have := hfA ⟨_, h1⟩
    rwa [hfdef, RingHom.comp_apply, show (algebraMap V.toValuationSubring M ⟨_, h1⟩ : M)
      = algebraMap F M g from rfl, ← IsScalarTower.algebraMap_apply] at this
  set p : A := ⟨πF, hπA⟩ with hpdef
  have hp0 : p ≠ 0 := fun h => hπF0 (congrArg Subtype.val h)

  have hfact : ∀ (x : F') (hxA : x ∈ A), x ≠ 0 → ∃ (n : ℕ) (U : Aˣ), (⟨x, hxA⟩ : A) = U * p ^ n := by
    intro x hxA hx0

    have hxmem : x ∈ Algebra.adjoin F (Set.range (algebraMap K' F')) := by rw [hgen]; trivial
    obtain ⟨S, hS⟩ := exists_finset_mem_adjoin (F := F) hxmem
    haveI : FiniteDimensional K (IntermediateField.adjoin K (S : Set K')) :=
      IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
    haveI : Algebra.IsSeparable K (IntermediateField.adjoin K (S : Set K')) :=
      Algebra.isSeparable_tower_bot_of_isSeparable K _ K'
    obtain ⟨β, hβ⟩ := Field.exists_primitive_element K (IntermediateField.adjoin K (S : Set K'))
    set b : F' := algebraMap K' F' (β : K') with hbdef
    have hβint : IsIntegral K (β : K') := Algebra.IsIntegral.isIntegral _
    have hbint : IsIntegral K b := hβint.map (IsScalarTower.toAlgHom K K' F')
    have hminb : minpoly K b = minpoly K (β : K') :=
      minpoly.algebraMap_eq (algebraMap K' F').injective (β : K')
    have hbsep : (minpoly K b).Separable := by
      rw [hminb]; exact Algebra.IsSeparable.isSeparable K (β : K')
    have hbintF : IsIntegral F b := hbint.tower_top
    haveI hfdL : FiniteDimensional F F⟮b⟯ := IntermediateField.adjoin.finiteDimensional hbintF
    haveI hsepL : Algebra.IsSeparable F F⟮b⟯ := by
      rw [IntermediateField.isSeparable_adjoin_simple_iff_isSeparable]
      show (minpoly F b).Separable
      exact (hbsep.map).of_dvd (minpoly.dvd_map_of_isScalarTower K F b)
    haveI : Algebra.IsIntegral F⟮b⟯ F' := Algebra.IsIntegral.tower_top (R := F)
    have hxL : x ∈ F⟮b⟯ := adjoin_image_le hβ hS

    set O₂ : ValuationSubring F⟮b⟯ := A.comap (algebraMap F⟮b⟯ F') with hO₂def
    have hmemO₂ : ∀ y : F⟮b⟯, y ∈ O₂ ↔ (y : F') ∈ A := fun y => ValuationSubring.mem_comap

    set C := Place.integralClosureAt F⟮b⟯ w with hCdef
    have hCA : ∀ c : C, ((c : F⟮b⟯) : F') ∈ A := by
      intro c
      obtain ⟨q, hqm, hqc⟩ := c.2
      refine mem_valuationSubring_of_monic A
        ((algebraMap F⟮b⟯ F').comp (algebraMap w.toValuationSubring F⟮b⟯))
        (fun r => ?_) ⟨q, hqm, ?_⟩
      · rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply w.toValuationSubring F F⟮b⟯,
          ← IsScalarTower.algebraMap_apply F F⟮b⟯ F']
        exact hwA _ r.2
      · show Polynomial.eval₂ _ (algebraMap F⟮b⟯ F' (c : F⟮b⟯)) q = 0
        rw [← Polynomial.hom_eval₂]
        exact (congrArg (algebraMap F⟮b⟯ F') hqc).trans (map_zero _)
    set ψ : C →+* A :=
      ((algebraMap F⟮b⟯ F').comp (algebraMap C F⟮b⟯)).codRestrict A.toSubring hCA with hψdef
    have hψ : ∀ c : C, (ψ c : F') = ((c : F⟮b⟯) : F') := fun c => rfl
    set P : Ideal C := (IsLocalRing.maximalIdeal A).comap ψ with hPdef
    haveI hPprime : P.IsPrime := Ideal.comap_isPrime ψ _
    set πL : F⟮b⟯ := algebraMap F F⟮b⟯ π with hπLdef
    have hπLF : ((πL : F⟮b⟯) : F') = πF := by
      rw [hπLdef, hπFdef, IsScalarTower.algebraMap_apply F F⟮b⟯ F']; rfl
    set πw : w.toValuationSubring := ⟨π, hπw⟩ with hπwdef
    have hπCval : ((algebraMap w.toValuationSubring C πw : C) : F⟮b⟯) = algebraMap F F⟮b⟯ π := rfl
    have hπC : algebraMap w.toValuationSubring C πw ∈ P := by
      rw [hPdef, Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      have : ψ (algebraMap w.toValuationSubring C πw) = p := Subtype.ext (by
        rw [hψ, hπCval]; exact hπLF)
      rw [this]; exact hπAnu
    have hPne : P ≠ ⊥ := by
      intro h
      have h1 : algebraMap w.toValuationSubring C πw = 0 := by
        rw [← Ideal.mem_bot, ← h]; exact hπC
      have h2 : πw = 0 := Place.algebraMap_integralClosureAt_injective w (by rw [h1, map_zero])
      exact hπ0 (congrArg Subtype.val h2)
    set Q : IsDedekindDomain.HeightOneSpectrum C := ⟨P, hPprime, hPne⟩ with hQdef
    set W₂ : Place K F⟮b⟯ := Place.placeOfPrime Q with hW₂def
    have hW₂w : W₂.restrict F = w := Place.restrict_placeOfPrime Q

    have hle : W₂.toValuationSubring ≤ O₂ := by
      rintro y ⟨a, s, hs, rfl⟩
      rw [hO₂def, ValuationSubring.mem_comap, map_mul, map_inv₀]
      refine mul_mem (hCA a) (inv_mem_of_isUnit A (hCA s) ?_)
      by_contra hsu
      exact hs (show s ∈ P by
        rw [hPdef, Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]; exact hsu)
    have hO₂ne : O₂ ≠ ⊤ := by
      intro h
      have hπL : πL⁻¹ ∈ O₂ := by rw [h]; exact ValuationSubring.mem_top _
      rw [hmemO₂] at hπL
      apply hπinv
      have : ((πL⁻¹ : F⟮b⟯) : F') = πF⁻¹ := by
        rw [← hπLF]; exact map_inv₀ (algebraMap F⟮b⟯ F') _
      rwa [this] at hπL
    have hO₂eq : O₂ = W₂.toValuationSubring :=
      (ValuationSubring.eq_of_le_of_ne_top _ hle hO₂ne).symm

    have he : W₂.ramificationIndex F = 1 :=
      ramificationIndex_eq_one_finiteLayer (L := F⟮b⟯) hconst (isIntegral_gen hbint)
        (by rw [minpoly_gen]; exact hbsep) (adjoin_gen_eq_top hbint) W₂
    have hordπ : W₂.ord πL = 1 := by
      have h := W₂.ord_restrict (F := F) π
      rw [he, hW₂w, hπ] at h
      exact_mod_cast h
    have hπL0 : πL ≠ 0 := (_root_.map_ne_zero _).mpr hπ0
    have hπLO : πL ∈ W₂.toValuationSubring := mem_of_ord_nonneg W₂ hπL0 (by rw [hordπ]; exact zero_le_one)
    set πo : W₂.toValuationSubring := ⟨πL, hπLO⟩ with hπodef
    have hπo0 : πo ≠ 0 := fun h => hπL0 (congrArg Subtype.val h)
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible W₂.toValuationSubring
    obtain ⟨m, u, hm⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hπo0 hϖ
    have hm1 : m = 1 := by
      have h1 := W₂.ord_unit_smul_zpow u hϖ (m : ℤ)
      rw [zpow_natCast] at h1
      have h2 : (πo : F⟮b⟯) = (u : W₂.toValuationSubring) * (ϖ : F⟮b⟯) ^ m := by
        have := congrArg Subtype.val hm; push_cast at this; exact this
      rw [← h2, show (πo : F⟮b⟯) = πL from rfl, hordπ] at h1
      exact_mod_cast h1.symm
    have hπoirr : Irreducible πo := by
      refine (Associated.irreducible ⟨u, ?_⟩ hϖ)
      rw [hm, hm1, pow_one, mul_comm]
    set xo : W₂.toValuationSubring := ⟨⟨x, hxL⟩, by rw [← hO₂eq, hmemO₂]; exact hxA⟩ with hxodef
    have hxo0 : xo ≠ 0 := fun h => hx0 (congrArg Subtype.val (congrArg Subtype.val h))
    obtain ⟨n, uo, hxo⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hxo0 hπoirr

    set θ : W₂.toValuationSubring →+* A :=
      ((algebraMap F⟮b⟯ F').comp (algebraMap W₂.toValuationSubring F⟮b⟯)).codRestrict A.toSubring
        (fun y => (hmemO₂ y).mp (by rw [hO₂eq]; exact y.2)) with hθdef
    have hθ : ∀ y : W₂.toValuationSubring, (θ y : F') = ((y : F⟮b⟯) : F') := fun y => rfl
    have hθx : θ xo = ⟨x, hxA⟩ := Subtype.ext (by rw [hθ])
    have hθπ : θ πo = p := Subtype.ext (by rw [hθ, hpdef]; exact hπLF)
    refine ⟨n, Units.map θ.toMonoidHom uo, ?_⟩
    rw [← hθx, hxo, map_mul, map_pow, hθπ]
    rfl

  have hdvd : ∀ y : A, ¬ IsUnit y → p ∣ y := by
    intro y hy
    rcases eq_or_ne y 0 with rfl | hy0
    · exact dvd_zero p
    obtain ⟨n, U, h⟩ := hfact y y.2 (fun h0 => hy0 (Subtype.ext h0))
    rw [Subtype.coe_eta] at h
    rcases Nat.eq_zero_or_pos n with hn | hn
    · exfalso; apply hy; rw [h, hn, pow_zero, mul_one]; exact Units.isUnit U
    · refine ⟨U * p ^ (n - 1), ?_⟩
      rw [h, mul_comm p, mul_assoc, ← pow_succ, Nat.sub_add_cancel hn]
  have hirr : Irreducible p := by
    refine irreducible_iff.mpr ⟨hπAnu, fun a c hac => ?_⟩
    by_contra h
    obtain ⟨ha, hc⟩ := not_or.mp h
    obtain ⟨a', ha'⟩ := hdvd a ha
    obtain ⟨c', hc'⟩ := hdvd c hc
    apply hπAnu
    have : p * 1 = p * (p * (a' * c')) := by
      rw [mul_one]; conv_lhs => rw [hac, ha', hc']
      ring
    exact IsUnit.of_mul_eq_one (a' * c') (mul_left_cancel₀ hp0 this).symm
  haveI hDVR : IsDiscreteValuationRing A :=
    IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization ⟨p, hirr, fun {y} hy => by
      obtain ⟨n, U, h⟩ := hfact y y.2 (fun h0 => hy (Subtype.ext h0))
      rw [Subtype.coe_eta] at h
      exact ⟨n, U, by rw [h, mul_comm]⟩⟩

  have hKA : ∀ k : K, algebraMap K F' k ∈ A := fun k => by
    have := hfA (algebraMap K V.toValuationSubring k)
    rwa [hfdef, RingHom.comp_apply, ← IsScalarTower.algebraMap_apply K V.toValuationSubring M,
      ← IsScalarTower.algebraMap_apply K M F'] at this
  have hK'A : ∀ c : K', algebraMap K' F' c ∈ A := fun c =>
    mem_valuationSubring_of_monic A (algebraMap K F') hKA
      ⟨minpoly K c, minpoly.monic (Algebra.IsIntegral.isIntegral c), by
        rw [← Polynomial.aeval_def, Polynomial.aeval_algebraMap_apply, minpoly.aeval, map_zero]⟩

  refine ⟨{ toValuationSubring := A, algebraMap_mem' := hK'A,
            ne_top' := fun h => hπinv (by rw [h]; exact ValuationSubring.mem_top _),
            isPrincipalIdealRing' := inferInstance }, Place.ext ?_⟩
  symm
  refine ValuationSubring.eq_of_le_of_ne_top _ (fun y hy => ?_) (Place.ne_top' _)
  rw [Place.restrict_toValuationSubring, ValuationSubring.mem_comap]
  exact hfA ⟨y, hy⟩

end Extension


end ConstantExtensionPlaces

theorem Place.exists_forgetConstants_restrict_eq_of_isConstantFieldExtension
    {K K' F F' : Type*} [Field K] [Field K'] [Field F] [Field F']
    [Algebra K K'] [Algebra K' F'] [Algebra K F'] [IsScalarTower K K' F']
    [Algebra K F] [Algebra F F'] [IsScalarTower K F F']
    [Algebra.IsAlgebraic K K'] [Algebra.IsSeparable K K'] [Algebra.IsIntegral F F']
    (hgen : Algebra.adjoin F (Set.range (algebraMap K' F')) = ⊤)
    (hconst : ∀ y : F, IsAlgebraic K y → y ∈ (algebraMap K F).range)
    {M : Type*} [Field M] [Algebra F M] [Algebra M F'] [IsScalarTower F M F']
    [Algebra K M] [IsScalarTower K M F'] [Algebra.IsIntegral M F']
    (V : Place K M) :
    ∃ W : Place K' F', (W.forgetConstants (K := K)).restrict M = V :=
  ConstantExtensionPlaces.exists_forgetConstants_restrict_eq hgen hconst V

end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve
