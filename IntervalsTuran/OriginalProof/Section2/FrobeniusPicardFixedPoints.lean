/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
Source: TianyiPeng/fermats-last-theorem,
9e5f05a13048588eeef806e16f4cb2161801bc8a.
Exact original retained in verification/resume-work/hecke/upstream/.
-/
module

public import IntervalsTuran.OriginalProof.Section2.FrobeniusSemilinearAction
public import IntervalsTuran.OriginalProof.Section2.FrobeniusInvariantDivisor
public import IntervalsTuran.OriginalProof.Section2.GaloisDivisorDescent
public import IntervalsTuran.OriginalProof.Section2.GeometricConstantDegree
public import IntervalsTuran.OriginalProof.Section2.ConstantExtensionPrincipal
public import IntervalsTuran.OriginalProof.Section2.FrobeniusClosedPointCount
public import IntervalsTuran.OriginalProof.Section2.FiniteConstantPicard
public import IntervalsTuran.OriginalProof.Section2.ConstantFieldConstants

/-! # Fixed Picard classes of the actual q-power Frobenius

Hilbert 90 supplies invariant representatives, Galois descent supplies genuine
base-field divisors, and reflection of principal divisors proves injectivity.
The resulting bijection identifies fixed classes with the native finite-field
Picard group. Both finite generation inputs are actual transcendental parameters.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 6400000
noncomputable section
open IntermediateField

namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve
namespace FrobeniusPicardFixedPoints

open FrobFix FrobeniusSemilinearAction GaloisDivisorDescent

section Constants
variable {k K : Type*} [Field k] [Finite k] [Field K] [Algebra k K]

theorem isAlgebraic_of_halg (halg : ∀ a : K, ∃ n : ℕ, 0 < n ∧ a ^ Nat.card k ^ n = a) :
    Algebra.IsAlgebraic k K := by
  letI : Fintype k := Fintype.ofFinite k
  have hq : 1 < Nat.card k := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  refine ⟨fun a => ?_⟩
  obtain ⟨n, hn, ha⟩ := halg a
  refine ⟨Polynomial.X ^ Nat.card k ^ n - Polynomial.X,
    FiniteField.X_pow_card_pow_sub_X_ne_zero _ hn.ne' hq, ?_⟩
  simp only [map_sub, map_pow, Polynomial.aeval_X, ha, sub_self]

end Constants

section Algebraic

variable {k K F₀ F : Type*} [Field k] [Field K] [Field F₀] [Field F]
  [Algebra k F₀] [Algebra K F] [Algebra F₀ F] [Algebra k K] [Algebra k F]
  [IsScalarTower k K F] [IsScalarTower k F₀ F]

theorem isIntegral_of_hgen [Algebra.IsAlgebraic k K]
    (hgen : IntermediateField.adjoin K (Set.range (algebraMap F₀ F)) = ⊤) :
    Algebra.IsIntegral F₀ F := by

  let T : IntermediateField K F :=
    { carrier := {x | IsIntegral F₀ x}
      mul_mem' := fun ha hb => IsIntegral.mul ha hb
      one_mem' := isIntegral_one
      add_mem' := fun ha hb => IsIntegral.add ha hb
      zero_mem' := isIntegral_zero
      algebraMap_mem' := fun a => by
        have h1 : IsAlgebraic k (algebraMap K F a) :=
          (Algebra.IsAlgebraic.isAlgebraic (R := k) a).algebraMap
        exact (h1.tower_top (L := F₀)).isIntegral
      inv_mem' := fun x hx => IsIntegral.inv hx }
  have hle : IntermediateField.adjoin K (Set.range (algebraMap F₀ F)) ≤ T := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨x, rfl⟩
    exact isIntegral_algebraMap
  rw [hgen, top_le_iff] at hle
  refine ⟨fun x => ?_⟩
  have : x ∈ T := by rw [hle]; exact IntermediateField.mem_top
  exact this

end Algebraic

section Glue

variable {K F₀ F : Type*} [Field K] [Field F₀] [Field F] [Algebra K F] [Algebra F₀ F]

theorem pow_smul_eq_self {M α : Type*} [Monoid M] [MulAction M α] {g : M} {x : α}
    (h : g • x = x) (n : ℕ) : g ^ n • x = x := by
  induction n with
  | zero => rw [pow_zero, one_smul]
  | succ n ih => rw [pow_succ, mul_smul, h, ih]

theorem pow_mul_smul_eq_self {M α : Type*} [Monoid M] [MulAction M α] {g : M} {x : α} {a : ℕ}
    (h : g ^ a • x = x) (b : ℕ) : g ^ (a * b) • x = x := by
  rw [pow_mul]
  exact pow_smul_eq_self h b

theorem pow_smul_algebraMap (β : SemilinearAut K F) {q : ℕ}
    (hβK : ∀ a : K, SemilinearAut.baseAut β a = a ^ q)
    (n : ℕ) (a : K) : β ^ n • algebraMap K F a = algebraMap K F (a ^ q ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_smul, ih, SemilinearAut.smul_algebraMap, hβK, ← pow_mul, ← pow_succ]

def finiteOrbit (β : SemilinearAut K F)
    (hK : ∀ a : K, ∃ n : ℕ, 0 < n ∧ β ^ n • algebraMap K F a = algebraMap K F a) :
    IntermediateField K F where
  carrier := {x | ∃ n : ℕ, 0 < n ∧ β ^ n • x = x}
  mul_mem' := by
    rintro x y ⟨m, hm, hx⟩ ⟨n, hn, hy⟩
    refine ⟨m * n, Nat.mul_pos hm hn, ?_⟩
    rw [smul_mul', pow_mul_smul_eq_self hx, mul_comm m n, pow_mul_smul_eq_self hy]
  one_mem' := ⟨1, one_pos, smul_one _⟩
  add_mem' := by
    rintro x y ⟨m, hm, hx⟩ ⟨n, hn, hy⟩
    refine ⟨m * n, Nat.mul_pos hm hn, ?_⟩
    rw [smul_add, pow_mul_smul_eq_self hx, mul_comm m n, pow_mul_smul_eq_self hy]
  zero_mem' := ⟨1, one_pos, smul_zero _⟩
  algebraMap_mem' := hK
  inv_mem' := by
    rintro x ⟨n, hn, hx⟩
    exact ⟨n, hn, by rw [smul_inv'', hx]⟩

theorem forall_exists_pow_smul_eq (q : ℕ) (β : SemilinearAut K F)
    (hβ₀ : ∀ x : F₀, β • algebraMap F₀ F x = algebraMap F₀ F x)
    (hβK : ∀ a : K, SemilinearAut.baseAut β a = a ^ q)
    (halg : ∀ a : K, ∃ n : ℕ, 0 < n ∧ a ^ q ^ n = a)
    (hgen : IntermediateField.adjoin K (Set.range (algebraMap F₀ F)) = ⊤) :
    ∀ x : F, ∃ n : ℕ, 0 < n ∧ β ^ n • x = x := by
  have hK : ∀ a : K, ∃ n : ℕ, 0 < n ∧ β ^ n • algebraMap K F a = algebraMap K F a := by
    intro a
    obtain ⟨n, hn, ha⟩ := halg a
    exact ⟨n, hn, by rw [pow_smul_algebraMap β hβK, ha]⟩
  intro x
  have hle : IntermediateField.adjoin K (Set.range (algebraMap F₀ F)) ≤ finiteOrbit β hK := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨y, rfl⟩
    exact ⟨1, one_pos, by rw [pow_one]; exact hβ₀ y⟩
  have hx : x ∈ finiteOrbit β hK := hle (hgen ▸ IntermediateField.mem_top)
  exact hx

end Glue

section Assembly

open scoped Pointwise

theorem fixedPoints_finite_and_natCard
    (k K F₀ F : Type*) [Field k] [Finite k] [Field K] [IsAlgClosed K] [Field F₀] [Field F]
    [Algebra k F₀] [Algebra K F] [Algebra F₀ F]
    [IsCurveOver k F₀] [IsCurveOver K F]
    (hfg₀ : ∃ x : F₀, Transcendental k x ∧ FiniteDimensional k⟮x⟯ F₀)
    (hfg : ∃ x : F, Transcendental K x ∧ FiniteDimensional K⟮x⟯ F)
    (hC : ConstantsAreBase k F₀)
    (hgen : IntermediateField.adjoin K (Set.range (algebraMap F₀ F)) = ⊤)
    (halg : ∀ a : K, ∃ n : ℕ, 0 < n ∧ a ^ Nat.card k ^ n = a)
    (φ : F →ₐ[K] F) (hφi : φ.toRingHom.IsIntegral)
    (hφ : ∀ x : F₀, φ (algebraMap F₀ F x) = algebraMap F₀ F (x ^ Nat.card k))
    (T : Pic0 K F →+ Pic0 K F)
    (hT : ∀ D : Divisor.degZero (K := K) (F := F),
      T (Pic0.mk D) = Pic0.mk ⟨Divisor.pushforwardAlong φ hφi D,
        Divisor.pushforwardAlong_mem_degZero φ hφi D.2⟩) :
    (Function.fixedPoints T).Finite ∧
      Nat.card (Function.fixedPoints T) = Nat.card (Pic0 k F₀) := by
  classical

  obtain ⟨j, hj⟩ := exists_constantEmbedding (k := k) (K := K) (F₀ := F₀) (F := F)
  letI : Algebra k K := j.toAlgebra
  letI : Algebra k F := ((algebraMap K F).comp j).toAlgebra
  haveI : IsScalarTower k K F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower k F₀ F := IsScalarTower.of_algebraMap_eq fun a => hj a
  haveI : Algebra.IsAlgebraic k K := isAlgebraic_of_halg halg
  haveI : Algebra.IsSeparable k K := Algebra.IsAlgebraic.isSeparable_of_perfectField
  haveI : Algebra.IsIntegral F₀ F := isIntegral_of_hgen (k := k) hgen
  have hLD := linearDisjoint (k := k) (K := K) (F₀ := F₀) (F := F) φ hφ
  have hconst := hconst_of_hLD (k := k) (K := K) (F₀ := F₀) (F := F) hLD
  have hgen' := adjoin_range_eq_top (K := K) (F₀ := F₀) (F := F) hgen
  haveI : ConstantFieldDegreeFormula k K F₀ F :=
    AlgebraicCurve.constantFieldDegreeFormula_of_geometric_constantExtension
      hfg hgen hLD
  have he : ∀ W : Place K F, (W.forgetConstants (K := k)).ramificationIndex F₀ = 1 := fun W =>
    AlgebraicCurve.Place.ramificationIndex_forgetConstants_eq_one_of_isConstantFieldExtension
      hgen' hconst W

  obtain ⟨β, hβ₀, hβK, hTβ⟩ := exists_semilinearAut hgen φ hφi hφ T hT

  have hres : ∀ W : Place K F, Place.restrictConstants F₀ (K := k) (β⁻¹ • W)
      = Place.restrictConstants F₀ (K := k) W := by
    intro W
    apply Place.ext
    ext f
    simp only [Place.restrictConstants_toValuationSubring, ValuationSubring.mem_comap,
      SemilinearAut.smul_toValuationSubring]
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, inv_inv, hβ₀]
  have hCon : ∀ D₀ : Divisor k F₀,
      β • Divisor.pullbackConstants K F D₀ = Divisor.pullbackConstants K F D₀ := by
    intro D₀
    ext W
    rw [SemilinearAut.divisor_smul_apply, Divisor.pullbackConstants_apply,
      Divisor.pullbackConstants_apply, he, he, hres]

  let conDZ : Divisor.degZero (K := k) (F := F₀) →+ Divisor.degZero (K := K) (F := F) :=
    ((Divisor.pullbackConstants K F).domRestrict (Divisor.degZero (K := k) (F := F₀))).codRestrict _
      (fun D => Divisor.pullbackConstants_mem_degZero D.2)
  have hconDZ : ∀ D : Divisor.degZero (K := k) (F := F₀),
      (conDZ D : Divisor K F) = Divisor.pullbackConstants K F (D : Divisor k F₀) :=
    fun D => rfl
  let Ψ : Pic0 k F₀ →+ Pic0 K F := QuotientAddGroup.map _ _ conDZ (by
    intro D hD
    rw [AddSubgroup.mem_addSubgroupOf] at hD
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf, hconDZ]
    exact Divisor.pullbackConstants_mem_principal hD)
  have hΨ : ∀ D : Divisor.degZero (K := k) (F := F₀), Ψ (Pic0.mk D) = Pic0.mk (conDZ D) :=
    fun _ => rfl

  have hΨfix : ∀ x, Ψ x ∈ Function.fixedPoints T := by
    intro x
    obtain ⟨D, rfl⟩ := Pic0.mk_surjective x
    rw [Function.mem_fixedPoints, Function.IsFixedPt, hTβ, hΨ, SemilinearAut.pic0_smul_mk]
    congr 1
    apply Subtype.ext
    rw [SemilinearAut.coe_degZeroSMulHom, hconDZ, hCon]

  have hΨinj : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨D, rfl⟩ := Pic0.mk_surjective x
    rw [hΨ] at hx
    have h1 : (conDZ D) ∈ (Divisor.principal (K := K) (F := F)).addSubgroupOf
        (Divisor.degZero (K := K) (F := F)) := (QuotientAddGroup.eq_zero_iff _).mp hx
    rw [AddSubgroup.mem_addSubgroupOf, hconDZ] at h1
    have h2 : (D : Divisor k F₀).IsPrincipal :=
      AlgebraicCurve.Divisor.isPrincipal_of_isPrincipal_pullbackConstants_of_isConstantFieldExtension
        hgen' hC h1
    exact (QuotientAddGroup.eq_zero_iff _).mpr (by
      rw [AddSubgroup.mem_addSubgroupOf]; exact h2)

  have hΨsurj : ∀ c ∈ Function.fixedPoints T, ∃ x, Ψ x = c := by
    intro c hc
    rcases isEmpty_or_nonempty (Place K F) with hE | ⟨⟨v₀⟩⟩
    ·
      obtain ⟨D, rfl⟩ := Pic0.mk_surjective c
      have hD : D = 0 := Subtype.ext (Subsingleton.elim _ _)
      exact ⟨0, by rw [map_zero, hD, Pic0.mk_zero]⟩
    letI : Nonempty (Place K F) := ⟨v₀⟩
    have hKF : ConstantsAreBase K F := constantsAreBase_of_nonempty
    have hc' : β • c = c := by
      rw [Function.mem_fixedPoints, Function.IsFixedPt, hTβ] at hc
      exact hc
    have hβF := forall_exists_pow_smul_eq (Nat.card k) β hβ₀ hβK halg hgen
    obtain ⟨D, hDβ, rfl⟩ := Pic0.exists_invariant_representative_of_frobeniusSemilinear hKF (Nat.card k) β hβK hβF c hc'

    set G : Subgroup (SemilinearAut K F) := Subgroup.zpowers β with hG
    have hG₀ : ∀ g ∈ G, ∀ x : F₀, g • algebraMap F₀ F x = algebraMap F₀ F x := by
      intro g hg x
      have hstab : g ∈ MulAction.stabilizer (SemilinearAut K F) (algebraMap F₀ F x) := by
        rw [hG] at hg
        refine (Subgroup.zpowers_le.mpr ?_) hg
        exact hβ₀ x
      exact hstab
    have hGK : ∀ a : K, (∀ g ∈ G, SemilinearAut.baseAut g a = a) →
        a ∈ Set.range (algebraMap k K) := by
      intro a ha
      apply mem_range_algebraMap_of_pow_card_eq
      rw [← hβK]
      exact ha β (Subgroup.mem_zpowers β)
    have hDG : ∀ g ∈ G, g • (D : Divisor K F) = D := by
      intro g hg
      have hstab : g ∈ MulAction.stabilizer (SemilinearAut K F) (D : Divisor K F) := by
        rw [hG] at hg
        refine (Subgroup.zpowers_le.mpr ?_) hg
        exact hDβ
      exact hstab
    obtain ⟨D₀, hD₀, -⟩ :=
      AlgebraicCurve.Divisor.existsUnique_pullbackConstants_eq_of_forall_smul_eq
        hfg hgen hLD G hG₀ hGK (D : Divisor K F) hDG
    have hD₀deg : D₀ ∈ Divisor.degZero (K := k) (F := F₀) := by
      rw [Divisor.mem_degZero, ← ConstantFieldDegreeFormula.degree_pullbackConstants (K := k)
        (K' := K) (F := F₀) (F' := F) D₀, hD₀]
      exact D.2
    refine ⟨Pic0.mk ⟨D₀, hD₀deg⟩, ?_⟩
    rw [hΨ]
    congr 1
    exact Subtype.ext hD₀

  let e : Pic0 k F₀ ≃ Function.fixedPoints T :=
    Equiv.ofBijective (fun x => ⟨Ψ x, hΨfix x⟩)
      ⟨fun x y hxy => hΨinj (congrArg Subtype.val hxy),
        fun ⟨c, hc⟩ => by
          obtain ⟨x, hx⟩ := hΨsurj c hc
          exact ⟨x, Subtype.ext hx⟩⟩
  haveI : Finite (Pic0 k F₀) := AlgebraicCurve.Pic0.finite_of_exists_transcendental k F₀ hfg₀
  haveI : Finite (Function.fixedPoints T) := Finite.of_equiv _ e
  exact ⟨Set.toFinite _, (Nat.card_congr e).symm⟩

end Assembly

end FrobeniusPicardFixedPoints
end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve
