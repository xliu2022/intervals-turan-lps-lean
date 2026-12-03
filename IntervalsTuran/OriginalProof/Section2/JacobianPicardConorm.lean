/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in the file LICENSE.
Source: TianyiPeng/fermats-last-theorem,
9e5f05a13048588eeef806e16f4cb2161801bc8a.
Exact source retained under verification/jacobian-work/source/upstream/.
-/
module

public import IntervalsTuran.OriginalProof.Section2.JacobianCurveModels
public import IntervalsTuran.OriginalProof.Section2.ConstantFieldPlaceLift

/-! # The actual conorm from arithmetic to complex divisor classes

The unique order-preserving place lift defines an injective divisor map.
It preserves degree and sends each principal divisor to that of the actual
coefficientwise image of its function. Thus it descends to the original Pic0.
Injectivity on divisor classes is proved in the separate descent module.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace ModularCurve.JacobianBaseChange
open IntervalsTuran.OriginalProof.Section2.AlgebraicCurve

local notation "Qb" => AlgebraicClosure ℚ
local notation "FQ" F₀:max => laurentBaseChange Qb F₀
local notation "FC" F₀:max => laurentBaseChange ℂ F₀

section PlaceHelpers

variable {K F : Type*} [Field K] [Field F] [Algebra K F] (v : Place K F)

theorem ord_nonneg_of_mem {f : F} (hf : f ∈ v.toValuationSubring) : 0 ≤ v.ord f := by
  rcases eq_or_ne f 0 with rfl | hf0
  · simp
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible v.toValuationSubring
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
      (x := (⟨f, hf⟩ : v.toValuationSubring)) (by simpa [Subtype.ext_iff] using hf0) hπ
  have hcoe : f = ((u : v.toValuationSubring) : F) * ((π : F) ^ (n : ℤ)) := by
    have h := congrArg (Subtype.val) hu
    push_cast at h
    rw [zpow_natCast]
    exact h
  rw [hcoe, v.ord_unit_smul_zpow u hπ (n : ℤ)]
  exact Int.natCast_nonneg n

theorem ord_eq_zero_of_mem_of_inv_mem {f : F} (hf : f ∈ v.toValuationSubring)
    (hfi : f⁻¹ ∈ v.toValuationSubring) : v.ord f = 0 := by
  have h1 := ord_nonneg_of_mem v hf
  have h2 := ord_nonneg_of_mem v hfi
  rw [Place.ord_inv] at h2
  omega

theorem exists_not_mem : ∃ g : F, g ∉ v.toValuationSubring := by
  by_contra h
  push Not at h
  exact v.ne_top' (SetLike.ext fun x => ⟨fun _ => ValuationSubring.mem_top x, fun _ => h x⟩)

theorem exists_ord_eq_one : ∃ f : F, v.ord f = 1 := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible v.toValuationSubring
  exact ⟨π, v.ord_coe_irreducible hπ⟩

theorem degree_eq_sum [IsAlgClosed K] [IsCurveOver K F] (D : Divisor K F) :
    Divisor.degree D = D.sum fun _ n => n := by
  simp only [Divisor.degree, Finsupp.liftAddHom_apply, IsCurveOver.deg_eq_one_of_isAlgClosed, Nat.cast_one]
  refine Finsupp.sum_congr fun v _ => ?_
  simp

end PlaceHelpers

section Field2

variable (F₀ : IntermediateField ℚ (LaurentSeries ℚ)) [Fact (HFG Qb F₀)] [Fact (HFG ℂ F₀)]

attribute [local instance] algQbC algF algQbFC isScalarTower_Qb_C_FC isScalarTower_Qb_FQ_FC
  isCurveOverQ isCurveOverC

theorem exists_liftPlace (v : Place Qb (FQ F₀)) :
    ∃ P' : Place ℂ (FC F₀),
      P'.toValuationSubring.comap (phi F₀) = v.toValuationSubring ∧
      (∀ f, P'.ord (phi F₀ f) = v.ord f) ∧
      ∀ Q' : Place ℂ (FC F₀), Q'.toValuationSubring.comap (phi F₀) = v.toValuationSubring → Q' = P' :=
  Place.exists_comap_algebraMap_eq_of_constantFieldExtension Qb (FQ F₀) ℂ (FC F₀)
    (hfgQ F₀) (hfgC F₀) (adjoin_range_algebraMap F₀) v

def liftPlace (v : Place Qb (FQ F₀)) : Place ℂ (FC F₀) := (exists_liftPlace F₀ v).choose

theorem liftPlace_comap (v : Place Qb (FQ F₀)) :
    (liftPlace F₀ v).toValuationSubring.comap (phi F₀) = v.toValuationSubring :=
  (exists_liftPlace F₀ v).choose_spec.1

theorem mem_liftPlace_iff (v : Place Qb (FQ F₀)) (f : FQ F₀) :
    phi F₀ f ∈ (liftPlace F₀ v).toValuationSubring ↔ f ∈ v.toValuationSubring := by
  rw [← liftPlace_comap F₀ v]
  exact Iff.rfl

theorem ord_liftPlace (v : Place Qb (FQ F₀)) (f : FQ F₀) : (liftPlace F₀ v).ord (phi F₀ f) = v.ord f :=
  (exists_liftPlace F₀ v).choose_spec.2.1 f

theorem liftPlace_unique {v : Place Qb (FQ F₀)} {Q' : Place ℂ (FC F₀)}
    (h : Q'.toValuationSubring.comap (phi F₀) = v.toValuationSubring) : Q' = liftPlace F₀ v :=
  (exists_liftPlace F₀ v).choose_spec.2.2 Q' h

theorem liftPlace_injective : Function.Injective (liftPlace F₀) := fun v w h =>
  Place.ext (by rw [← liftPlace_comap F₀ v, ← liftPlace_comap F₀ w, h])

theorem exists_eq_liftPlace {w' : Place ℂ (FC F₀)} (hwx : ∃ y : FQ F₀, phi F₀ y ∉ w'.toValuationSubring) :
    ∃ v, w' = liftPlace F₀ v := by
  obtain ⟨x, _, hfd⟩ := hfgQ F₀
  have := hfd
  obtain ⟨v, hv⟩ := IntervalsTuran.OriginalProof.Section2.ConstantFieldValuationConstruction.exists_toValuationSubring_eq_comap_ringHom (K := Qb) x (phi F₀)
    w'.toValuationSubring (fun a => by rw [phi_algebraMap]; exact w'.algebraMap_mem' _) hwx
  exact ⟨v, liftPlace_unique F₀ hv.symm⟩

theorem ord_phi_of_forall_ne {w' : Place ℂ (FC F₀)} (hoff : ∀ v, w' ≠ liftPlace F₀ v) (f : FQ F₀) :
    w'.ord (phi F₀ f) = 0 := by
  have hall : ∀ y : FQ F₀, phi F₀ y ∈ w'.toValuationSubring := by
    by_contra h
    push Not at h
    obtain ⟨v, hv⟩ := exists_eq_liftPlace F₀ h
    exact hoff v hv
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  exact ord_eq_zero_of_mem_of_inv_mem w' (hall f) (by rw [← map_inv₀]; exact hall f⁻¹)

theorem forall_ne_liftPlace_of_comap_ne {w' : Place ℂ (FC F₀)}
    (h : ∀ v : Place Qb (FQ F₀), w'.toValuationSubring.comap (algebraMap (FQ F₀) (FC F₀)) ≠ v.toValuationSubring) :
    ∀ v, w' ≠ liftPlace F₀ v := fun v hv =>
  h v (by rw [hv]; exact liftPlace_comap F₀ v)

theorem forall_comap_ne_of_ne_liftPlace {w' : Place ℂ (FC F₀)} (h : ∀ v, w' ≠ liftPlace F₀ v)
    (v : Place Qb (FQ F₀)) :
    w'.toValuationSubring.comap (algebraMap (FQ F₀) (FC F₀)) ≠ v.toValuationSubring := fun hv =>
  h v (liftPlace_unique F₀ hv)

def conorm : Divisor Qb (FQ F₀) →+ Divisor ℂ (FC F₀) :=
  Finsupp.mapDomain.addMonoidHom (liftPlace F₀)

theorem conorm_apply (D : Divisor Qb (FQ F₀)) : conorm F₀ D = Finsupp.mapDomain (liftPlace F₀) D := rfl

@[scoped simp] theorem conorm_apply_liftPlace (D : Divisor Qb (FQ F₀)) (v : Place Qb (FQ F₀)) :
    conorm F₀ D (liftPlace F₀ v) = D v := by
  rw [conorm_apply]
  exact Finsupp.mapDomain_apply_of_injective (liftPlace_injective F₀) D v

theorem conorm_apply_of_forall_ne (D : Divisor Qb (FQ F₀)) {w' : Place ℂ (FC F₀)}
    (h : ∀ v, w' ≠ liftPlace F₀ v) : conorm F₀ D w' = 0 := by
  rw [conorm_apply]
  exact Finsupp.mapDomain_of_notMem_range D w' (by rintro ⟨v, rfl⟩; exact h v rfl)

@[scoped simp] theorem conorm_single (v : Place Qb (FQ F₀)) (n : ℤ) :
    conorm F₀ (Finsupp.single v n) = Finsupp.single (liftPlace F₀ v) n := by
  rw [conorm_apply, Finsupp.mapDomain_single]

theorem degree_conorm (D : Divisor Qb (FQ F₀)) : Divisor.degree (conorm F₀ D) = Divisor.degree D := by
  rw [degree_eq_sum, degree_eq_sum, conorm_apply]
  exact Finsupp.sum_mapDomain_index_inj (liftPlace_injective F₀)

theorem isPrincipal_conorm {D : Divisor Qb (FQ F₀)} (hD : D.IsPrincipal) : (conorm F₀ D).IsPrincipal := by
  obtain ⟨f, hf, hDf⟩ := hD
  refine ⟨phi F₀ f, phi_ne_zero F₀ hf, fun w' => ?_⟩
  by_cases h : ∃ v, w' = liftPlace F₀ v
  · obtain ⟨v, rfl⟩ := h
    rw [conorm_apply_liftPlace, ord_liftPlace, hDf]
  · push Not at h
    rw [conorm_apply_of_forall_ne F₀ D h, ord_phi_of_forall_ne F₀ h]

theorem conorm_mem_degZero {D : Divisor Qb (FQ F₀)} (hD : D ∈ Divisor.degZero (K := Qb) (F := FQ F₀)) :
    conorm F₀ D ∈ Divisor.degZero (K := ℂ) (F := FC F₀) := by
  rw [Divisor.mem_degZero] at hD ⊢
  rw [degree_conorm, hD]

def conormDegZero : Divisor.degZero (K := Qb) (F := FQ F₀) →+ Divisor.degZero (K := ℂ) (F := FC F₀) :=
  ((conorm F₀).domRestrict _).codRestrict _ fun D => conorm_mem_degZero F₀ D.2

@[scoped simp] theorem coe_conormDegZero (D : Divisor.degZero (K := Qb) (F := FQ F₀)) :
    (conormDegZero F₀ D : Divisor ℂ (FC F₀)) = conorm F₀ D := rfl

def iota : Pic0 Qb (FQ F₀) →+ Pic0 ℂ (FC F₀) :=
  QuotientAddGroup.map _ _ (conormDegZero F₀) (by
    rintro ⟨D, hD0⟩ hD
    simp only [AddSubgroup.mem_addSubgroupOf] at hD ⊢
    exact isPrincipal_conorm F₀ hD)

theorem iota_mk (D : Divisor.degZero (K := Qb) (F := FQ F₀)) : iota F₀ (Pic0.mk D) = Pic0.mk (conormDegZero F₀ D) :=
  rfl

theorem mk_eq_zero_iff {K' F' : Type*} [Field K'] [Field F'] [Algebra K' F']
    (D : Divisor.degZero (K := K') (F := F')) : Pic0.mk D = 0 ↔ (D : Divisor K' F').IsPrincipal := by
  rw [Pic0.mk, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf, Divisor.mem_principal]

theorem mk_eq_mk_of_add_eq {K' F' : Type*} [Field K'] [Field F'] [Algebra K' F']
    (A B C : Divisor.degZero (K := K') (F := F')) (hC : Pic0.mk C = 0) (h : A + C = B) :
    Pic0.mk A = Pic0.mk B := by
  rw [← h, Pic0.mk_add, hC, add_zero]

end Field2

end ModularCurve.JacobianBaseChange
