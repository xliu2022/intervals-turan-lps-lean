/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
Source: TianyiPeng/fermats-last-theorem,
9e5f05a13048588eeef806e16f4cb2161801bc8a.
Exact original retained in verification/resume-work/hecke/upstream/.
-/
module

public import IntervalsTuran.OriginalProof.Section2.ConstantExtensionPlaces
public import IntervalsTuran.OriginalProof.Section2.FiniteConstantPowerBasis
public import IntervalsTuran.OriginalProof.Section2.FiniteConstantFieldGenus

/-! # Native divisor spaces under algebraic separable constant extension

A function and its finitely many constants lie in a finite constant layer.
The proven trace-dual power basis descends all valuation inequalities of the
function to its coordinates. The true extended divisor space is therefore
exactly the span of the original divisor space.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Polynomial

namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve

namespace ConstantExtensionLSpace

section Basic

variable {k L : Type*} [Field k] [Field L] [Algebra k L] (w : Place k L)

theorem ord_nonneg_of_mem {f : L} (hf : f ∈ w.toValuationSubring) : 0 ≤ w.ord f := by
  exact ConstantExtensionUnramified.ord_nonneg_of_mem w hf

theorem mem_of_ord_nonneg {f : L} (hf : 0 ≤ w.ord f) : f ∈ w.toValuationSubring := by
  rcases eq_or_ne f 0 with rfl | hf0
  · exact zero_mem _
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible w.toValuationSubring
  obtain ⟨u, hu⟩ := w.exists_unit_mul_zpow hf0 hπ
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hf
  rw [hu, hn, zpow_natCast]
  exact mul_mem (u : w.toValuationSubring).2 (pow_mem π.2 n)

theorem ord_algebraMap (a : k) : w.ord (algebraMap k L a) = 0 := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have h1 := ord_nonneg_of_mem w (w.algebraMap_mem' a)
  have h2 := ord_nonneg_of_mem w (w.algebraMap_mem' a⁻¹)
  rw [map_inv₀, w.ord_inv] at h2
  omega

theorem exists_ord_eq (n : ℤ) : ∃ t : L, t ≠ 0 ∧ w.ord t = n := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible w.toValuationSubring
  have hπ0 : (π : L) ≠ 0 := by
    simpa [ne_eq, ZeroMemClass.coe_eq_zero] using hπ.ne_zero
  exact ⟨(π : L) ^ n, zpow_ne_zero n hπ0, by rw [w.ord_zpow, w.ord_coe_irreducible hπ, mul_one]⟩

end Basic

section RestrictRestrict

variable {k L M N : Type*} [Field k] [Field L] [Field M] [Field N]
  [Algebra k L] [Algebra k M] [Algebra k N]
  [Algebra L M] [Algebra M N] [Algebra L N] [IsScalarTower L M N]
  [IsScalarTower k M N] [IsScalarTower k L N] [IsScalarTower k L M]
  [Algebra.IsIntegral M N] [Algebra.IsIntegral L N] [Algebra.IsIntegral L M]

theorem restrict_restrict (W : Place k N) : (W.restrict M).restrict L = W.restrict L := by
  apply Place.ext
  simp only [Place.restrict_toValuationSubring]
  rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]

end RestrictRestrict

section Layer

variable {K K' F F' : Type*} [Field K] [Field K'] [Field F] [Field F']
    [Algebra K K'] [Algebra K' F'] [Algebra F F']

variable (F F') in

def layer (K₁ : IntermediateField K K') : IntermediateField F F' :=
  IntermediateField.adjoin F (algebraMap K' F' '' (K₁ : Set K'))

variable (K₁ : IntermediateField K K')

theorem algebraMap_mem_layer (x : K₁) : algebraMap K' F' (x : K') ∈ layer F F' K₁ :=
  IntermediateField.subset_adjoin F _ ⟨x, x.2, rfl⟩

def toLayer : K₁ →+* layer F F' K₁ where
  toFun x := ⟨algebraMap K' F' (x : K'), algebraMap_mem_layer K₁ x⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp)

scoped instance instAlgebraLayer : Algebra K₁ (layer F F' K₁) := (toLayer (F := F) (F' := F') K₁).toAlgebra

@[scoped simp]
theorem coe_algebraMap_layer (x : K₁) :
    ((algebraMap K₁ (layer F F' K₁) x : layer F F' K₁) : F') = algebraMap K' F' (x : K') :=
  rfl

variable [Algebra K F'] [IsScalarTower K K' F'] [Algebra K F] [IsScalarTower K F F']

scoped instance instIsScalarTowerLayer₁ : IsScalarTower K K₁ (layer F F' K₁) :=
  IsScalarTower.of_algebraMap_eq fun c => Subtype.ext (by
    rw [coe_algebraMap_layer, IntermediateField.coe_algebraMap_apply,
      ← IsScalarTower.algebraMap_apply K K' F' c]
    rfl)

omit [IsScalarTower K K' F'] in
scoped instance instIsScalarTowerLayer₂ : IsScalarTower K (layer F F' K₁) F' :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem adjoin_range_layer_eq_top [Algebra.IsAlgebraic K K'] :
    Algebra.adjoin F (Set.range (algebraMap K₁ (layer F F' K₁))) = ⊤ := by
  apply Subalgebra.map_injective (f := (layer F F' K₁).val) Subtype.val_injective
  rw [← Algebra.adjoin_image, Algebra.map_top, IntermediateField.range_val]
  unfold layer
  rw [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic]
  · congr 1
    ext y
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨x, x.2, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨algebraMap K₁ (layer F F' K₁) ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩, rfl⟩
  · rintro _ ⟨x, _, rfl⟩
    exact (((Algebra.IsIntegral.isIntegral (R := K) x).map
      (IsScalarTower.toAlgHom K K' F')).tower_top (A := F)).isAlgebraic

end Layer

section Main

variable {K K' F F' : Type*} [Field K] [Field K'] [Field F] [Field F']
    [Algebra K K'] [Algebra K' F'] [Algebra K F'] [IsScalarTower K K' F']
    [Algebra K F] [Algebra F F'] [IsScalarTower K F F']

theorem exists_finsupp_of_adjoin_eq_top
    (hgen : Algebra.adjoin F (Set.range (algebraMap K' F')) = ⊤) (z : F') :
    ∃ l : K' →₀ F, z = l.sum fun c a => algebraMap F F' a * algebraMap K' F' c := by
  have h1 : z ∈ Subalgebra.toSubmodule (Algebra.adjoin F (Set.range (algebraMap K' F'))) := by
    rw [Subalgebra.mem_toSubmodule, hgen]
    trivial
  have h2 : Submonoid.closure (Set.range (algebraMap K' F')) =
      MonoidHom.mrange (algebraMap K' F') := by
    rw [← MonoidHom.coe_mrange, Submonoid.closure_eq]
  rw [Algebra.adjoin_eq_span, h2, MonoidHom.coe_mrange] at h1
  obtain ⟨l, hl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h1
  refine ⟨l, ?_⟩
  rw [← hl]
  simp only [Algebra.smul_def]

variable [Algebra.IsIntegral F F'] [HasPrincipalDivisors K' F']

theorem span_le_lSpace_pullbackConstants (D : Divisor K F) :
    Submodule.span K' (algebraMap F F' '' (LSpace D : Set F)) ≤
      LSpace (Divisor.pullbackConstants K' F' D) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨f, hf, rfl⟩
  rw [SetLike.mem_coe, mem_lSpace_iff_ord] at hf ⊢
  rcases eq_or_ne f 0 with rfl | hf0
  · left
    simp
  right
  intro W
  rw [Divisor.pullbackConstants_apply, Place.ord_restrictConstants (K := K) W f, neg_mul_eq_mul_neg]
  exact mul_le_mul_of_nonneg_left ((hf.resolve_left hf0) _) (by positivity)

variable [Algebra.IsAlgebraic K K'] [Algebra.IsSeparable K K']

theorem mem_span_of_mem_lSpace_pullbackConstants
    (hgen : Algebra.adjoin F (Set.range (algebraMap K' F')) = ⊤)
    (hconst : ∀ y : F, IsAlgebraic K y → y ∈ (algebraMap K F).range)
    (D : Divisor K F) {z : F'} (hz : z ∈ LSpace (Divisor.pullbackConstants K' F' D)) :
    z ∈ Submodule.span K' (algebraMap F F' '' (LSpace D : Set F)) := by
  classical
  rcases eq_or_ne z 0 with rfl | hz0
  · exact zero_mem _
  obtain ⟨l, rfl⟩ := exists_finsupp_of_adjoin_eq_top hgen z

  let K₁ : IntermediateField K K' := IntermediateField.adjoin K (l.support : Set K')
  haveI : FiniteDimensional K K₁ :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  haveI : Algebra.IsSeparable K K₁ := Algebra.isSeparable_tower_bot_of_isSeparable K K₁ K'
  set z : F' := l.sum fun c a => algebraMap F F' a * algebraMap K' F' c with hzdef
  have hzmem : z ∈ layer F F' K₁ := by
    rw [hzdef, Finsupp.sum]
    refine sum_mem fun c hc => ?_
    exact mul_mem (IntermediateField.algebraMap_mem _ _)
      (algebraMap_mem_layer K₁ ⟨c, IntermediateField.subset_adjoin K _ hc⟩)
  let z₁ : layer F F' K₁ := ⟨z, hzmem⟩

  have hgen₁ := adjoin_range_layer_eq_top (F := F) (F' := F') K₁
  haveI : FiniteDimensional F (layer F F' K₁) := FiniteConstantPowerBasis.finiteDimensional' (K := K) hgen₁
  haveI : Algebra.IsSeparable F (layer F F' K₁) := FiniteConstantPowerBasis.isSeparable' hgen₁ hconst
  haveI : Algebra.IsIntegral (layer F F' K₁) F' := Algebra.IsIntegral.tower_top (R := F)
  let pb := Field.powerBasisOfFiniteOfSeparable K K₁
  let b := FiniteConstantPowerBasis.bF hgen₁ hconst pb

  have hcoord : ∀ i, b.repr z₁ i ∈ LSpace D := by
    intro i
    rw [mem_lSpace_iff_ord]
    refine or_iff_not_imp_left.mpr fun hy0 v => ?_
    obtain ⟨t, ht0, ht⟩ := exists_ord_eq v (D v)
    have hmem : t * b.repr z₁ i ∈ v.toValuationSubring := by
      have hrepr : b.repr (t • z₁) i = t * b.repr z₁ i := by
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
      rw [← hrepr]
      refine FiniteConstantFieldGenus.repr_mem_valuationSubring (K := K) b pb.basis (FiniteConstantPowerBasis.bF_apply hgen₁ hconst pb)
        (fun j => (Algebra.traceForm K K₁).dualBasis (traceForm_nondegenerate K K₁) pb.basis j)
        (FiniteConstantPowerBasis.dualBasis_bF_apply hgen₁ hconst pb)
        (fun k j => RingHom.mem_range.mpr ⟨_, (FiniteConstantPowerBasis.bF_repr_algebraMap hgen₁ hconst pb k j).symm⟩)
        v (t • z₁) (fun w hw => ?_) i

      obtain ⟨W, hW⟩ :=
        Place.exists_forgetConstants_restrict_eq_of_isConstantFieldExtension
          hgen hconst (M := layer F F' K₁) w
      rw [← hW, Place.mem_restrict_iff, IntermediateField.algebraMap_apply,
        Place.forgetConstants_toValuationSubring, IntermediateField.coe_smul, Algebra.smul_def]
      apply mem_of_ord_nonneg
      have hv : Place.restrictConstants F (K := K) W = v := by
        rw [← hw, ← hW, Place.restrictConstants, restrict_restrict]
      have htW : W.ord (algebraMap F F' t) =
          ((Place.forgetConstants (K := K) W).ramificationIndex F : ℤ) * D v := by
        rw [Place.ord_restrictConstants (K := K) W t, hv, ht]
      have hzW : -(((Place.forgetConstants (K := K) W).ramificationIndex F : ℤ) * D v) ≤
          W.ord z := by
        have := (mem_lSpace_iff_ord.mp hz).resolve_left hz0 W
        rwa [Divisor.pullbackConstants_apply, hv] at this
      have ht0' : algebraMap F F' t ≠ 0 := by simpa using ht0
      change 0 ≤ W.ord (algebraMap F F' t * (z₁ : F'))
      rw [W.ord_mul ht0' hz0, htW]
      linarith
    have h0 := ord_nonneg_of_mem v hmem
    rw [v.ord_mul ht0 hy0, ht] at h0
    linarith

  have hsum : z = ∑ i, ((pb.basis i : K₁) : K') • algebraMap F F' (b.repr z₁ i) := by
    have h1 : (z₁ : F') = z := rfl
    have h2 : (z₁ : F') = ((∑ i, b.repr z₁ i • b i : layer F F' K₁) : F') := by
      rw [b.sum_repr z₁]
    rw [← h1, h2, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [IntermediateField.coe_smul, FiniteConstantPowerBasis.bF_apply, coe_algebraMap_layer, Algebra.smul_def,
      Algebra.smul_def, mul_comm]
  rw [hsum]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_image_of_mem _ (hcoord i)))

theorem lSpace_pullbackConstants_eq_span
    (hgen : Algebra.adjoin F (Set.range (algebraMap K' F')) = ⊤)
    (hconst : ∀ y : F, IsAlgebraic K y → y ∈ (algebraMap K F).range)
    (D : Divisor K F) :
    LSpace (Divisor.pullbackConstants K' F' D) =
      Submodule.span K' (algebraMap F F' '' (LSpace D : Set F)) :=
  le_antisymm (fun _ hz => mem_span_of_mem_lSpace_pullbackConstants hgen hconst D hz)
    (span_le_lSpace_pullbackConstants D)

end Main


end ConstantExtensionLSpace

theorem lSpace_pullbackConstants_eq_span_of_isConstantFieldExtension
    {K K' F F' : Type*} [Field K] [Field K'] [Field F] [Field F']
    [Algebra K K'] [Algebra K' F'] [Algebra K F'] [IsScalarTower K K' F']
    [Algebra K F] [Algebra F F'] [IsScalarTower K F F']
    [Algebra.IsAlgebraic K K'] [Algebra.IsSeparable K K'] [Algebra.IsIntegral F F']
    [HasPrincipalDivisors K' F']
    (hgen : Algebra.adjoin F (Set.range (algebraMap K' F')) = ⊤)
    (hconst : ∀ y : F, IsAlgebraic K y → y ∈ (algebraMap K F).range)
    (D : Divisor K F) :
    LSpace (Divisor.pullbackConstants K' F' D) =
      Submodule.span K' (algebraMap F F' '' (LSpace D : Set F)) :=
  ConstantExtensionLSpace.lSpace_pullbackConstants_eq_span hgen hconst D

end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve
