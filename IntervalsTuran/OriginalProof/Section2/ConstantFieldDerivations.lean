/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in the file LICENSE.
Pinned source: TianyiPeng/fermats-last-theorem,
9e5f05a13048588eeef806e16f4cb2161801bc8a.
The complete derivation supplier is retained under
verification/jacobian-work/source/upstream/P2M/Sol/.
-/
module

public import IntervalsTuran.OriginalProof.Section2.ConstantFieldNewPlaces
public import IntervalsTuran.OriginalProof.Section2.ConstantFieldPrincipalDescent
public import IntervalsTuran.OriginalProof.Section2.TranscendentalKaehlerBasis
public import Mathlib.RingTheory.Derivation.MapCoeffs
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-! # Horizontal derivations on the genuine constant extension

A derivation of the larger constants is extended to the actual function field,
annihilating the original field. Its preservation of every target valuation
ring is proved, including new places restricting trivially to the original
field. The existing Kähler basis and Gauss-order/principal-descent toolkit are
reused. New-place preservation uses the proved centre dictionary and finite
pole clearing, followed by the actual regular-function span theorem.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve
namespace HorizDeriv
open ConstantFieldRegularFunctions ConstantFieldPrincipalDescent

section Toolkit

variable {K F : Type*} [Field K] [Field F] [Algebra K F] (v : Place K F)

theorem ord_nonneg_of_mem {f : F} (hf : f ∈ v.toValuationSubring) : 0 ≤ v.ord f := by
  rcases eq_or_ne f 0 with rfl | hf0
  · simp
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible v.toValuationSubring
  obtain ⟨n, u, hu⟩ :=
    IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
      (x := (⟨f, hf⟩ : v.toValuationSubring)) (by simpa [Subtype.ext_iff] using hf0) hπ
  have hcoe : f = ((u : v.toValuationSubring) : F) * ((π : F) ^ (n : ℤ)) := by
    have h := congrArg (Subtype.val) hu
    push_cast at h
    rw [zpow_natCast]
    exact h
  rw [hcoe, v.ord_unit_smul_zpow u hπ (n : ℤ)]
  exact Int.natCast_nonneg n

theorem one_le_ord_of_mem_of_inv_not_mem {f : F} (h1 : f ∈ v.toValuationSubring)
    (h2 : f⁻¹ ∉ v.toValuationSubring) : 1 ≤ v.ord f := by
  have hf0 : f ≠ 0 := by
    rintro rfl
    exact h2 (by simp)
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible v.toValuationSubring
  obtain ⟨u, hu⟩ := v.exists_unit_mul_zpow hf0 hπ
  have h0 := ord_nonneg_of_mem v h1
  by_contra hlt
  have hz : v.ord f = 0 := by omega
  apply h2
  have hmul : ((u : v.toValuationSubring) : F) *
      (((u⁻¹ : v.toValuationSubringˣ) : v.toValuationSubring) : F) = 1 := by
    rw [← MulMemClass.coe_mul, Units.mul_inv, OneMemClass.coe_one]
  rw [hu, hz, zpow_zero, mul_one, ← eq_inv_of_mul_eq_one_right hmul]
  exact SetLike.coe_mem _

theorem mem_iff_ord_nonneg (f : F) : f ∈ v.toValuationSubring ↔ 0 ≤ v.ord f := by
  refine ⟨ord_nonneg_of_mem v, fun h => ?_⟩
  by_contra hmem
  have hinv : f⁻¹ ∈ v.toValuationSubring :=
    (v.toValuationSubring.mem_or_inv_mem f).resolve_left hmem
  have := one_le_ord_of_mem_of_inv_not_mem v hinv (by simpa using hmem)
  rw [v.ord_inv] at this
  omega

theorem ord_algebraMap (a : K) : v.ord (algebraMap K F a) = 0 := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have h1 := ord_nonneg_of_mem v (v.algebraMap_mem' a)
  have h2 := ord_nonneg_of_mem v (v.algebraMap_mem' a⁻¹)
  rw [map_inv₀, v.ord_inv] at h2
  omega

theorem inv_mem_of_ord_eq_zero {f : F} (hf : v.ord f = 0) : f⁻¹ ∈ v.toValuationSubring := by
  rw [mem_iff_ord_nonneg, v.ord_inv, hf, neg_zero]

end Toolkit

open scoped Polynomial IntermediateField
open KaehlerDifferential

open scoped IntermediateField.algebraAdjoinAdjoin in

theorem finiteDimensional_adjoin_of_transcendental {L F : Type*} [Field L] [Field F] [Algebra L F]
    (hF : ∃ x : F, Transcendental L x ∧
      FiniteDimensional (IntermediateField.adjoin L ({x} : Set F)) F)
    {f : F} (hf : Transcendental L f) :
    FiniteDimensional (IntermediateField.adjoin L ({f} : Set F)) F := by
  classical
  obtain ⟨x, -, hxfin⟩ := hF
  set Ex := IntermediateField.adjoin L ({x} : Set F) with hEx
  set Ef := IntermediateField.adjoin L ({f} : Set F) with hEf
  have := hxfin
  have halgx : Algebra.IsAlgebraic (Algebra.adjoin L ({x} : Set F)) F := by
    have : Algebra.IsAlgebraic Ex F := Algebra.IsAlgebraic.of_finite Ex F
    exact Algebra.IsAlgebraic.trans (Algebra.adjoin L ({x} : Set F)) Ex F
  have htr : Algebra.trdeg L F ≤ 1 := by
    have h := Algebra.IsAlgebraic.trdeg_le_cardinalMk L ({x} : Set F)
    simpa using h
  have hind : AlgebraicIndependent L ((↑) : ({f} : Set F) → F) := by
    have : Subsingleton ({f} : Set F) := Set.subsingleton_coe _ |>.mpr (Set.subsingleton_singleton)
    exact (algebraicIndependent_singleton_iff (⟨f, Set.mem_singleton f⟩ : ({f} : Set F))).mpr hf
  have hB : IsTranscendenceBasis L ((↑) : ({f} : Set F) → F) :=
    hind.isTranscendenceBasis_of_trdeg_le_of_finite (by simpa using htr)
  have halg : Algebra.IsAlgebraic Ef F := by
    have h := hB.isAlgebraic_field
    rwa [Subtype.range_coe] at h
  let bx := Module.finBasis Ex F
  let T : Set F := insert x (Set.range bx)
  have : Finite T := ((Set.finite_range bx).insert x).to_subtype
  have hT : ∀ t ∈ T, IsIntegral Ef t := fun t _ => (Algebra.IsAlgebraic.isAlgebraic t).isIntegral
  have hfin : FiniteDimensional Ef (IntermediateField.adjoin Ef T) :=
    IntermediateField.finiteDimensional_adjoin hT
  have htop : IntermediateField.adjoin Ef T = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hyL : y ∈ IntermediateField.adjoin L T := by
      rw [← bx.sum_repr y]
      refine sum_mem fun i _ => ?_
      rw [Algebra.smul_def]
      refine mul_mem ?_ (IntermediateField.subset_adjoin L T (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
      exact IntermediateField.adjoin.mono L _ _
        (Set.singleton_subset_iff.mpr (Set.mem_insert x _)) (bx.repr y i).2
    have hle : IntermediateField.adjoin L T ≤ (IntermediateField.adjoin Ef T).restrictScalars L :=
      IntermediateField.adjoin_le_iff.mpr (IntermediateField.subset_adjoin Ef T)
    exact hle hyL
  rw [htop] at hfin
  exact LinearEquiv.finiteDimensional
    (IntermediateField.topEquiv (F := Ef) (E := F)).toLinearEquiv

theorem derivation_eq_zero_of_apply_transcendental
    (K F : Type*) [Field K] [Field F] [Algebra K F]
    [CharZero K] {M : Type*} [AddCommGroup M] [Module K M] [Module F M] [IsScalarTower K F M]
    (hfg : ∃ x : F, Transcendental K x ∧
      FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F)
    {t : F} (ht : Transcendental K t) (D' : Derivation K F M) (hD : D' t = 0) : D' = 0 := by
  have : FiniteDimensional K⟮t⟯ F := finiteDimensional_adjoin_of_transcendental hfg ht
  have : CharZero K⟮t⟯ := charZero_of_injective_algebraMap (algebraMap K K⟮t⟯).injective
  have : Algebra.IsSeparable K⟮t⟯ F := Algebra.IsSeparable.of_integral K⟮t⟯ F
  obtain ⟨b, hb⟩ := TranscendentalKaehler.exists_basis ht
  ext f
  have hc : b.repr (KaehlerDifferential.D K F f) () • b () = KaehlerDifferential.D K F f := by
    simpa only [Fintype.sum_unique] using b.sum_repr (KaehlerDifferential.D K F f)
  have h1 : D' f = D'.liftKaehlerDifferential (KaehlerDifferential.D K F f) :=
    (D'.liftKaehlerDifferential_comp_D f).symm
  have h2 : D'.liftKaehlerDifferential (b ()) = 0 := by
    rw [hb, Derivation.liftKaehlerDifferential_comp_D, hD]
  rw [Derivation.zero_apply, h1, ← hc, map_smul, h2, smul_zero]

section Construction

open scoped Polynomial IntermediateField
open KaehlerDifferential

theorem exists_derivation_of_transcendental
    {K E FE : Type*} [Field K] [Field E] [Field FE] [Algebra K E] [Algebra E FE] [Algebra K FE]
    [IsScalarTower K E FE] [CharZero K]
    (hfgE : ∃ x : FE, Transcendental E x ∧
      FiniteDimensional (IntermediateField.adjoin E ({x} : Set FE)) FE)
    {t : FE} (ht : Transcendental E t) (δ : Derivation K E E) :
    ∃ D : Derivation K FE FE, D t = 0 ∧ ∀ e : E, D (algebraMap E FE e) = algebraMap E FE (δ e) := by
  classical
  have hfin : FiniteDimensional E⟮t⟯ FE := finiteDimensional_adjoin_of_transcendental hfgE ht
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  have : CharZero E⟮t⟯ := charZero_of_injective_algebraMap (algebraMap E E⟮t⟯).injective
  have : Algebra.IsSeparable E⟮t⟯ FE := Algebra.IsSeparable.of_integral E⟮t⟯ FE
  let e : RatFunc E ≃ₐ[E] E⟮t⟯ := RatFunc.algEquivOfTranscendental t ht
  let iRF : Algebra (RatFunc E) FE :=
    ((algebraMap E⟮t⟯ FE).comp e.toAlgHom.toRingHom).toAlgebra
  have hsq : RingHom.comp (algebraMap (RatFunc E) FE)
        (e.symm.toRingEquiv : E⟮t⟯ →+* RatFunc E)
      = RingHom.comp (RingEquiv.refl FE : FE →+* FE) (algebraMap E⟮t⟯ FE) := by
    refine RingHom.ext fun a => ?_
    show algebraMap E⟮t⟯ FE (e (e.symm a)) = algebraMap E⟮t⟯ FE a
    rw [e.apply_symm_apply]
  have : Algebra.IsSeparable (RatFunc E) FE :=
    Algebra.IsSeparable.of_equiv_equiv e.symm.toRingEquiv (RingEquiv.refl FE) hsq
  let iPX : Algebra E[X] FE :=
    ((algebraMap (RatFunc E) FE).comp (algebraMap E[X] (RatFunc E))).toAlgebra
  have : IsScalarTower E[X] (RatFunc E) FE := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have halgX : ∀ g : E[X], algebraMap E[X] FE g = Polynomial.aeval t g := by
    intro g
    show algebraMap E⟮t⟯ FE (e (algebraMap E[X] (RatFunc E) g)) = _
    rw [RatFunc.algEquivOfTranscendental_algebraMap, ← Polynomial.aeval_algebraMap_apply,
      IntermediateField.AdjoinSimple.algebraMap_gen]
  have : IsScalarTower E E[X] FE := IsScalarTower.of_algebraMap_eq fun a => by
    rw [halgX, Polynomial.algebraMap_eq, Polynomial.aeval_C]
  have : IsScalarTower K E[X] FE := IsScalarTower.of_algebraMap_eq fun k => by
    rw [IsScalarTower.algebraMap_apply K E FE, IsScalarTower.algebraMap_apply K E E[X],
      ← IsScalarTower.algebraMap_apply E E[X] FE]
  have : Algebra.FormallyEtale E[X] (RatFunc E) :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := RatFunc E) (nonZeroDivisors E[X])
  have : Algebra.FormallyEtale (RatFunc E) FE := Algebra.FormallyEtale.of_isSeparable _ _
  have : Algebra.FormallyEtale E[X] FE := Algebra.FormallyEtale.comp E[X] (RatFunc E) FE

  let D₁ : Derivation K E[X] FE :=
    ((Algebra.linearMap E[X] FE).comp
        (PolynomialModule.equivPolynomialSelf :
          PolynomialModule E E ≃ₗ[E[X]] E[X]).toLinearMap).compDer
      (Derivation.mapCoeffs δ)
  have hD₁ : ∀ g : E[X], D₁ g = algebraMap E[X] FE
      (PolynomialModule.equivPolynomialSelf (Derivation.mapCoeffs δ g)) := fun _ => rfl
  have hD₁C : ∀ a : E, D₁ (Polynomial.C a) = algebraMap E FE (δ a) := by
    intro a
    rw [hD₁, Derivation.mapCoeffs_C, PolynomialModule.equivPolynomialSelf_apply_eq,
      PolynomialModule.equivPolynomial_single, halgX, Polynomial.monomial_zero_left,
      Polynomial.aeval_C]
  have hD₁X : D₁ Polynomial.X = 0 := by
    rw [hD₁, Derivation.mapCoeffs_X, map_zero, map_zero]

  have hBC := KaehlerDifferential.isBaseChange_of_formallyEtale K E[X] FE
  let Φ : Ω[FE⁄K] →ₗ[FE] FE := hBC.lift D₁.liftKaehlerDifferential
  have hΦ : ∀ g : E[X], Φ (KaehlerDifferential.D K FE (algebraMap E[X] FE g)) = D₁ g := by
    intro g
    rw [← KaehlerDifferential.map_D K K E[X] FE g]
    show hBC.lift D₁.liftKaehlerDifferential _ = _
    rw [hBC.lift_eq, Derivation.liftKaehlerDifferential_comp_D]
  let D : Derivation K FE FE := Φ.compDer (KaehlerDifferential.D K FE)
  have hDalg : ∀ g : E[X], D (algebraMap E[X] FE g) = D₁ g := fun g => hΦ g
  refine ⟨D, ?_, fun a => ?_⟩
  · have hX : algebraMap E[X] FE Polynomial.X = t := by rw [halgX, Polynomial.aeval_X]
    calc D t = D (algebraMap E[X] FE Polynomial.X) := by rw [hX]
      _ = 0 := by rw [hDalg, hD₁X]
  · have hC : algebraMap E[X] FE (Polynomial.C a) = algebraMap E FE a := by
      rw [halgX, Polynomial.aeval_C]
    calc D (algebraMap E FE a) = D (algebraMap E[X] FE (Polynomial.C a)) := by rw [hC]
      _ = algebraMap E FE (δ a) := by rw [hDalg, hD₁C]

theorem exists_derivation (K F E FE : Type*) [Field K] [Field F] [Field E] [Field FE]
    [Algebra K F] [Algebra K E] [Algebra E FE] [Algebra F FE] [Algebra K FE]
    [IsScalarTower K E FE] [IsScalarTower K F FE] [IsAlgClosed K] [CharZero K]
    (hfg : ∃ x : F, Transcendental K x ∧
      FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F)
    (hfgE : ∃ x : FE, Transcendental E x ∧
      FiniteDimensional (IntermediateField.adjoin E ({x} : Set FE)) FE)
    (hgen : IntermediateField.adjoin E (Set.range (algebraMap F FE)) = ⊤)
    (δ : Derivation K E E) :
    ∃ D : Derivation K FE FE,
      (∀ f : F, D (algebraMap F FE f) = 0) ∧
      (∀ e : E, D (algebraMap E FE e) = algebraMap E FE (δ e)) := by
  obtain ⟨x, hx, hxfin⟩ := hfg
  have hx' : Transcendental E (algebraMap F FE x) :=
    CentredPlaceRigidity.transcendental_algebraMap ⟨x, hx, hxfin⟩ hfgE hgen hx
  obtain ⟨D, hDx, hDE⟩ := exists_derivation_of_transcendental hfgE hx' δ
  refine ⟨D, fun f => ?_, hDE⟩
  have h := derivation_eq_zero_of_apply_transcendental K F ⟨x, hx, hxfin⟩ hx
    (D.compAlgebraMap F) (by rw [Derivation.compAlgebraMap_apply]; exact hDx)
  have := Derivation.congr_fun h f
  rwa [Derivation.compAlgebraMap_apply, Derivation.zero_apply] at this

end Construction

section Span

variable {K F E FE : Type*} [Field K] [Field F] [Field E] [Field FE]
    [Algebra K F] [Algebra K E] [Algebra E FE] [Algebra F FE] [Algebra K FE]
    [IsScalarTower K E FE] [IsScalarTower K F FE]

variable (F E FE) in

abbrev spanF : Submodule E FE := Submodule.span E (Set.range (algebraMap F FE))

theorem algebraMap_mem_spanF (f : F) : algebraMap F FE f ∈ spanF F E FE :=
  Submodule.subset_span ⟨f, rfl⟩

theorem algebraMap_left_mem_spanF (a : E) : algebraMap E FE a ∈ spanF F E FE := by
  have : algebraMap E FE a = a • algebraMap F FE 1 := by rw [map_one, Algebra.smul_def, mul_one]
  rw [this]
  exact Submodule.smul_mem _ _ (algebraMap_mem_spanF 1)

theorem mul_mem_spanF {a b : FE} (ha : a ∈ spanF F E FE) (hb : b ∈ spanF F E FE) :
    a * b ∈ spanF F E FE := by
  have h := Submodule.mul_mem_mul ha hb
  rw [Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨x, ⟨f, rfl⟩, y, ⟨g, rfl⟩, rfl⟩
  exact ⟨f * g, map_mul _ _ _⟩

variable (F E FE) in

def spanSubalgebra : Subalgebra E FE :=
  (spanF F E FE).toSubalgebra (Submodule.subset_span ⟨1, map_one _⟩)
    (fun _ _ ha hb => mul_mem_spanF ha hb)

theorem mem_spanSubalgebra {a : FE} : a ∈ spanSubalgebra F E FE ↔ a ∈ spanF F E FE :=
  Submodule.mem_toSubalgebra

theorem mem_spanF_of_mem_adjoin {a : FE} (ha : a ∈ Algebra.adjoin E (Set.range (algebraMap F FE))) :
    a ∈ spanF F E FE := by
  have h : Algebra.adjoin E (Set.range (algebraMap F FE)) ≤ spanSubalgebra F E FE :=
    Algebra.adjoin_le fun x hx => (mem_spanSubalgebra).2 (Submodule.subset_span hx)
  exact (mem_spanSubalgebra).1 (h ha)

theorem exists_eq_div_of_adjoin_eq_top
    (hgen : IntermediateField.adjoin E (Set.range (algebraMap F FE)) = ⊤) (z : FE) :
    ∃ r ∈ spanF F E FE, ∃ s ∈ spanF F E FE, z = r / s := by
  have hz : z ∈ IntermediateField.adjoin E (Set.range (algebraMap F FE)) := by
    rw [hgen]; exact IntermediateField.mem_top
  rw [IntermediateField.mem_adjoin_iff_div] at hz
  obtain ⟨r, hr, s, hs, hzrs⟩ := hz
  exact ⟨r, mem_spanF_of_mem_adjoin hr, s, mem_spanF_of_mem_adjoin hs, hzrs⟩

omit [Algebra K F] [Algebra K E] [IsScalarTower K E FE] [IsScalarTower K F FE] in

theorem map_mem_spanF (D : Derivation K FE FE) (hDF : ∀ f : F, D (algebraMap F FE f) = 0)
    (hDE : ∀ e : E, D (algebraMap E FE e) ∈ Set.range (algebraMap E FE))
    {a : FE} (ha : a ∈ spanF F E FE) : D a ∈ spanF F E FE := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, rfl⟩ := hx
    rw [hDF]
    exact zero_mem _
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x hxmem hx =>
    rw [Algebra.smul_def, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    obtain ⟨c, hc⟩ := hDE a
    refine add_mem ?_ ?_
    · rw [← Algebra.smul_def]
      exact Submodule.smul_mem _ _ hx
    · rw [← hc, mul_comm, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ hxmem

def placeSubmodule (P : Place E FE) : Submodule E FE where
  carrier := P.toValuationSubring
  add_mem' := fun ha hb => add_mem ha hb
  zero_mem' := zero_mem _
  smul_mem' := fun a y hy => by
    show a • y ∈ P.toValuationSubring
    rw [Algebra.smul_def]
    exact mul_mem (P.algebraMap_mem' a) hy

theorem mem_of_mem_spanF (P : Place E FE)
    (hP : ∀ f : F, algebraMap F FE f ∈ P.toValuationSubring)
    {a : FE} (ha : a ∈ spanF F E FE) : a ∈ P.toValuationSubring := by
  have h : spanF F E FE ≤ placeSubmodule P :=
    Submodule.span_le.2 (by rintro _ ⟨f, rfl⟩; exact hP f)
  exact h ha

end Span

section OldPlaces

variable {K F E FE : Type*} [Field K] [Field F] [Field E] [Field FE]
    [Algebra K F] [Algebra K E] [Algebra E FE] [Algebra F FE] [Algebra K FE]
    [IsScalarTower K E FE] [IsScalarTower K F FE]

theorem apply_mul_inv_mem [IsAlgClosed K] [IsCurveOver K F]
    (p : Place K F) (P : Place E FE)
    (hcomap : P.toValuationSubring.comap (algebraMap F FE) = p.toValuationSubring)
    (hord : ∀ f : F, P.ord (algebraMap F FE f) = p.ord f)
    (D : Derivation K FE FE) (hDF : ∀ f : F, D (algebraMap F FE f) = 0)
    (hDE : ∀ e : E, D (algebraMap E FE e) ∈ Set.range (algebraMap E FE))
    {r : FE} (hr : r ∈ spanF F E FE) (hr0 : r ≠ 0) :
    D r * r⁻¹ ∈ P.toValuationSubring := by
  classical
  obtain ⟨n, β, u, hβ, hru⟩ := ConstantFieldPrincipalDescent.exists_linearIndependent_repr K F E FE hr
  have hDr : D r = ∑ k, D (algebraMap E FE (β k)) * algebraMap F FE (u k) := by
    rw [hru, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Derivation.leibniz, hDF, smul_zero, zero_add, smul_eq_mul, mul_comm]
  rw [hDr, Finset.sum_mul]
  refine sum_mem fun k _ => ?_
  rw [mul_assoc]
  refine mul_mem ?_ ?_
  · obtain ⟨c, hc⟩ := hDE (β k)
    rw [← hc]
    exact P.algebraMap_mem' c
  · by_cases huk : u k = 0
    · rw [huk, map_zero, zero_mul]; exact zero_mem _
    apply mem_of_ord_nonneg
    have hle := ord_sum_le p P hcomap hord Finset.univ β hβ u (Finset.mem_univ k) huk
    rw [← hru] at hle
    rw [P.ord_mul ((map_ne_zero _).2 huk) (inv_ne_zero hr0), P.ord_inv, hord]
    linarith

theorem map_mem_of_comap_eq [IsAlgClosed K] [IsCurveOver K F]
    (p : Place K F) (P : Place E FE)
    (hcomap : P.toValuationSubring.comap (algebraMap F FE) = p.toValuationSubring)
    (hord : ∀ f : F, P.ord (algebraMap F FE f) = p.ord f)
    (D : Derivation K FE FE) (hDF : ∀ f : F, D (algebraMap F FE f) = 0)
    (hDE : ∀ e : E, D (algebraMap E FE e) ∈ Set.range (algebraMap E FE))
    (hgen : IntermediateField.adjoin E (Set.range (algebraMap F FE)) = ⊤)
    {z : FE} (hz : z ∈ P.toValuationSubring) : D z ∈ P.toValuationSubring := by
  obtain ⟨r, hr, s, hs, hzrs⟩ := exists_eq_div_of_adjoin_eq_top hgen z
  rcases eq_or_ne r 0 with rfl | hr0
  · rw [hzrs, zero_div, map_zero]; exact zero_mem _
  rcases eq_or_ne s 0 with rfl | hs0
  · rw [hzrs, div_zero, map_zero]; exact zero_mem _
  have hDz : D z = z * (D r * r⁻¹ - D s * s⁻¹) := by
    rw [hzrs, div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv, smul_eq_mul, smul_eq_mul,
      smul_eq_mul]
    field_simp
    ring
  rw [hDz]
  exact mul_mem hz (sub_mem (apply_mul_inv_mem p P hcomap hord D hDF hDE hr hr0)
    (apply_mul_inv_mem p P hcomap hord D hDF hDE hs hs0))

end OldPlaces

section NewPlaces

variable {K F E FE : Type*} [Field K] [Field F] [Field E] [Field FE]
    [Algebra K F] [Algebra K E] [Algebra E FE] [Algebra F FE] [Algebra K FE]
    [IsScalarTower K E FE] [IsScalarTower K F FE]

theorem exists_comap_eq_of_not_forall_mem [CharZero K]
    (hfg : ∃ x : F, Transcendental K x ∧
      FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F)
    (P : Place E FE) (hP : ¬ ∀ f : F, algebraMap F FE f ∈ P.toValuationSubring) :
    ∃ p : Place K F, P.toValuationSubring.comap (algebraMap F FE) = p.toValuationSubring := by
  obtain ⟨x, -, hxfin⟩ := hfg
  have := hxfin
  push Not at hP
  obtain ⟨f, hf⟩ := hP
  set A := P.toValuationSubring.comap (algebraMap F FE) with hA
  have hAK : ∀ a : K, algebraMap K F a ∈ A := by
    intro a
    show algebraMap F FE (algebraMap K F a) ∈ P.toValuationSubring
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply K E FE]
    exact P.algebraMap_mem' _
  have hAtop : A ≠ ⊤ := by
    intro h
    apply hf
    have : f ∈ A := by rw [h]; exact ValuationSubring.mem_top f
    exact this
  obtain ⟨p, hp⟩ := IntervalsTuran.OriginalProof.Section2.ConstantFieldValuationConstruction.exists_of_valuationSubring x A hAK hAtop
  exact ⟨p, hp.symm⟩

theorem forall_mem_of_forall_comap_ne [CharZero K]
    (hfg : ∃ x : F, Transcendental K x ∧
      FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F)
    (P : Place E FE)
    (hP : ∀ v : Place K F, P.toValuationSubring.comap (algebraMap F FE) ≠ v.toValuationSubring) :
    ∀ f : F, algebraMap F FE f ∈ P.toValuationSubring := by
  by_contra h
  obtain ⟨p, hp⟩ := exists_comap_eq_of_not_forall_mem hfg P h
  exact hP p hp

theorem map_mem_of_forall_mem [IsAlgClosed K] [CharZero K] [IsCurveOver K F]
    [IsAlgClosed E] [IsCurveOver E FE]
    (hfg : ∃ x : F, Transcendental K x ∧
      FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F)
    (hfgE : ∃ x : FE, Transcendental E x ∧
      FiniteDimensional (IntermediateField.adjoin E ({x} : Set FE)) FE)
    (hgen : IntermediateField.adjoin E (Set.range (algebraMap F FE)) = ⊤)
    (D : Derivation K FE FE) (hDF : ∀ f : F, D (algebraMap F FE f) = 0)
    (hDE : ∀ e : E, D (algebraMap E FE e) ∈ Set.range (algebraMap E FE))
    (P : Place E FE) (hP : ∀ f : F, algebraMap F FE f ∈ P.toValuationSubring)
    {z : FE} (hz : z ∈ P.toValuationSubring) : D z ∈ P.toValuationSubring := by
  classical
  rcases eq_or_ne z 0 with rfl | hz0
  · rw [map_zero]; exact zero_mem _
  obtain ⟨huniq, hexist⟩ :=
    Place.existsUnique_valuation_sub_lt_one_of_constantFieldExtension K F hfg E FE hfgE hgen

  have hcentre : ∀ Q : Place E FE, (∀ f : F, algebraMap F FE f ∈ Q.toValuationSubring) →
      ∃ e : F →ₐ[K] E, ∀ f : F, ∃ hm : algebraMap F FE f - algebraMap E FE (e f) ∈
        Q.toValuationSubring, (⟨_, hm⟩ : Q.toValuationSubring) ∈
          IsLocalRing.maximalIdeal Q.toValuationSubring := by
    intro Q hQ
    obtain ⟨e, he⟩ := hexist Q hQ
    refine ⟨e, fun f => ?_⟩
    have hm : algebraMap F FE f - algebraMap E FE (e f) ∈ Q.toValuationSubring :=
      (Q.toValuationSubring.valuation_le_one_iff _).1 (he f).le
    exact ⟨hm, (Q.toValuationSubring.valuation_lt_one_iff ⟨_, hm⟩).2 (he f)⟩
  obtain ⟨eP, heP⟩ := hcentre P hP

  have hsep : ∀ Q : Place E FE, Q ≠ P → (∀ f : F, algebraMap F FE f ∈ Q.toValuationSubring) →
      ∃ g : FE, g ∈ spanF F E FE ∧ 1 ≤ Q.ord g ∧ g ≠ 0 ∧ g⁻¹ ∈ P.toValuationSubring := by
    intro Q hQP hQ
    obtain ⟨eQ, heQ⟩ := hcentre Q hQ

    have hne : eP ≠ eQ := by
      intro h
      apply hQP
      have hPval : ∀ f : F, P.toValuationSubring.valuation
          (algebraMap F FE f - algebraMap E FE (eP f)) < 1 := fun f => by
        obtain ⟨hm, hmax⟩ := heP f
        exact (P.toValuationSubring.valuation_lt_one_iff ⟨_, hm⟩).1 hmax
      have hQval : ∀ f : F, Q.toValuationSubring.valuation
          (algebraMap F FE f - algebraMap E FE (eP f)) < 1 := fun f => by
        obtain ⟨hm, hmax⟩ := heQ f
        rw [h]
        exact (Q.toValuationSubring.valuation_lt_one_iff ⟨_, hm⟩).1 hmax
      exact (huniq eP).unique hQval hPval
    obtain ⟨f₀, hf₀⟩ : ∃ f₀ : F, eP f₀ ≠ eQ f₀ := by
      by_contra h
      push Not at h
      exact hne (AlgHom.ext h)
    set g := algebraMap F FE f₀ - algebraMap E FE (eQ f₀) with hg
    obtain ⟨hmQ, hmaxQ⟩ := heQ f₀
    obtain ⟨hmP, hmaxP⟩ := heP f₀

    set c : E := eP f₀ - eQ f₀ with hc
    have hc0 : c ≠ 0 := sub_ne_zero.2 hf₀
    have hcunit : IsUnit (⟨algebraMap E FE c, P.algebraMap_mem' c⟩ : P.toValuationSubring) := by
      apply isUnit_of_ord_eq_zero P
      · intro h
        have : algebraMap E FE c = 0 := by simpa using congrArg Subtype.val h
        exact hc0 ((map_eq_zero _).1 this)
      · exact ord_algebraMap P c
    have hunit := isUnit_add_of_mem_maximalIdeal P hcunit hmaxP
    have hcoe : (((⟨algebraMap E FE c, P.algebraMap_mem' c⟩ : P.toValuationSubring) +
        ⟨_, hmP⟩ : P.toValuationSubring) : FE) = g := by
      push_cast
      rw [hg, hc, map_sub]
      ring
    have hg0 : g ≠ 0 := by
      rw [← hcoe]
      exact_mod_cast hunit.ne_zero
    refine ⟨g, ?_, ?_, hg0, ?_⟩
    · exact sub_mem (algebraMap_mem_spanF f₀) (algebraMap_left_mem_spanF _)
    · have hgQ0 : (⟨g, hmQ⟩ : Q.toValuationSubring) ≠ 0 := by
        intro h
        exact hg0 (by simpa using congrArg Subtype.val h)
      have := ord_pos_of_mem_maximalIdeal Q hmaxQ hgQ0
      exact this
    · apply inv_mem_of_ord_eq_zero
      rw [← hcoe]
      exact ord_coe_isUnit P hunit

  obtain ⟨Dv, hDv, -⟩ := HasPrincipalDivisors.exists_divisor (K := E) z hz0
  set T := Dv.support.filter
    (fun Q => Q ≠ P ∧ ∀ f : F, algebraMap F FE f ∈ Q.toValuationSubring) with hT
  have hg : ∀ Q ∈ T, ∃ g : FE, g ∈ spanF F E FE ∧ 1 ≤ Q.ord g ∧ g ≠ 0 ∧
      g⁻¹ ∈ P.toValuationSubring := by
    intro Q hQ
    obtain ⟨hQP, hQnew⟩ := (Finset.mem_filter.1 hQ).2
    exact hsep Q hQP hQnew
  choose! g hgspan hgord hg0 hginv using hg
  set n : Place E FE → ℕ := fun Q => (-(Dv Q)).toNat with hn
  set h : FE := ∏ Q ∈ T, g Q ^ n Q with hh
  have hhspan : h ∈ spanF F E FE := by
    rw [← mem_spanSubalgebra]
    exact Subalgebra.prod_mem _ fun Q hQ =>
      Subalgebra.pow_mem _ ((mem_spanSubalgebra).2 (hgspan Q hQ)) _
  have hh0 : h ≠ 0 := Finset.prod_ne_zero_iff.2 fun Q hQ => pow_ne_zero _ (hg0 Q hQ)
  have hhinv : h⁻¹ ∈ P.toValuationSubring := by
    rw [hh, ← Finset.prod_inv_distrib]
    exact prod_mem fun Q hQ => by rw [← inv_pow]; exact pow_mem (hginv Q hQ) _

  have hw : ∀ Q : Place E FE, (∀ f : F, algebraMap F FE f ∈ Q.toValuationSubring) →
      h * z ∈ Q.toValuationSubring := by
    intro Q hQnew
    by_cases hQP : Q = P
    · subst hQP
      exact mul_mem (mem_of_mem_spanF Q hQnew hhspan) hz
    by_cases hQT : Q ∈ T
    · rw [hh, ← Finset.mul_prod_erase T (fun Q => g Q ^ n Q) hQT, mul_comm, ← mul_assoc]
      refine mul_mem ?_ (prod_mem fun Q' hQ' =>
        pow_mem (mem_of_mem_spanF Q hQnew (hgspan Q' (Finset.mem_of_mem_erase hQ'))) _)
      apply mem_of_ord_nonneg
      rw [Q.ord_mul hz0 (pow_ne_zero _ (hg0 Q hQT)), ← zpow_natCast, Q.ord_zpow, ← hDv Q]
      have h1 := hgord Q hQT
      have h2 : (-(Dv Q)) ≤ ((n Q : ℕ) : ℤ) := Int.self_le_toNat _
      nlinarith
    · have hDvQ : Dv Q = 0 := by
        by_contra hne
        exact hQT (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 hne, hQP, hQnew⟩)
      refine mul_mem (mem_of_mem_spanF Q hQnew hhspan) (mem_of_ord_nonneg Q ?_)
      rw [← hDv Q, hDvQ]

  have hwspan : h * z ∈ spanF F E FE :=
    AlgebraicCurve.mem_span_range_algebraMap_of_constantFieldExtension K F E FE hfg hfgE hgen
      (h * z) fun Q hQ => hw Q (forall_mem_of_forall_comap_ne hfg Q hQ)

  have hDz : D z = h⁻¹ * (D (h * z) - D h * z) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [hDz]
  exact mul_mem hhinv (sub_mem (mem_of_mem_spanF P hP (map_mem_spanF D hDF hDE hwspan))
    (mul_mem (mem_of_mem_spanF P hP (map_mem_spanF D hDF hDE hhspan)) hz))

end NewPlaces

section Assembly

theorem exists_derivation_map_mem (K F E FE : Type*) [Field K] [Field F] [Field E] [Field FE]
    [Algebra K F] [Algebra K E] [Algebra E FE] [Algebra F FE] [Algebra K FE]
    [IsScalarTower K E FE] [IsScalarTower K F FE]
    [IsAlgClosed K] [CharZero K] [IsAlgClosed E]
    (hfg : ∃ x : F, Transcendental K x ∧
      FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F)
    (hfgE : ∃ x : FE, Transcendental E x ∧
      FiniteDimensional (IntermediateField.adjoin E ({x} : Set FE)) FE)
    [IsCurveOver K F] [IsCurveOver E FE]
    (hgen : IntermediateField.adjoin E (Set.range (algebraMap F FE)) = ⊤)
    (δ : Derivation K E E) :
    ∃ D : Derivation K FE FE,
      (∀ f : F, D (algebraMap F FE f) = 0) ∧
      (∀ e : E, D (algebraMap E FE e) = algebraMap E FE (δ e)) ∧
      ∀ (P : Place E FE) (z : FE), z ∈ P.toValuationSubring → D z ∈ P.toValuationSubring := by
  obtain ⟨D, hDF, hDE⟩ := exists_derivation K F E FE hfg hfgE hgen δ
  have hDE' : ∀ e : E, D (algebraMap E FE e) ∈ Set.range (algebraMap E FE) :=
    fun e => ⟨δ e, (hDE e).symm⟩
  refine ⟨D, hDF, hDE, fun P z hz => ?_⟩
  by_cases hP : ∀ f : F, algebraMap F FE f ∈ P.toValuationSubring
  · exact map_mem_of_forall_mem hfg hfgE hgen D hDF hDE' P hP hz
  · obtain ⟨p, hp⟩ := exists_comap_eq_of_not_forall_mem hfg P hP
    obtain ⟨P', hP'comap, hP'ord, hP'uniq⟩ :=
      Place.exists_comap_algebraMap_eq_of_constantFieldExtension K F E FE hfg hfgE hgen p
    have hPP' : P = P' := hP'uniq P hp
    subst hPP'
    exact map_mem_of_comap_eq p P hp hP'ord D hDF hDE' hgen hz

end Assembly

end HorizDeriv

theorem exists_derivation_constantFieldExtension_map_mem
    (K F E FE : Type*) [Field K] [Field F] [Field E] [Field FE]
    [Algebra K F] [Algebra K E] [Algebra E FE] [Algebra F FE] [Algebra K FE]
    [IsScalarTower K E FE] [IsScalarTower K F FE]
    [IsAlgClosed K] [CharZero K] [IsAlgClosed E]
    (hfg : ∃ x : F, Transcendental K x ∧
      FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F)
    (hfgE : ∃ x : FE, Transcendental E x ∧
      FiniteDimensional (IntermediateField.adjoin E ({x} : Set FE)) FE)
    [IsCurveOver K F] [IsCurveOver E FE]
    (hgen : IntermediateField.adjoin E (Set.range (algebraMap F FE)) = ⊤)
    (δ : Derivation K E E) :
    ∃ D : Derivation K FE FE,
      (∀ f : F, D (algebraMap F FE f) = 0) ∧
      (∀ e : E, D (algebraMap E FE e) = algebraMap E FE (δ e)) ∧
      ∀ (P : Place E FE) (z : FE), z ∈ P.toValuationSubring → D z ∈ P.toValuationSubring :=
  HorizDeriv.exists_derivation_map_mem K F E FE hfg hfgE hgen δ

end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve
