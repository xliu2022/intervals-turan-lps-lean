/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in the file LICENSE.
Source: TianyiPeng/fermats-last-theorem,
9e5f05a13048588eeef806e16f4cb2161801bc8a.
Exact source retained under verification/torsion-work/root/upstream/.
-/
module

public import IntervalsTuran.OriginalProof.Section2.ConstantFieldPlaceLift
public import IntervalsTuran.OriginalProof.Section2.TranscendentalKaehlerBasis
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-! # Derivations and local orders for genuine torsion descent

A transcendental constant admits a derivation taking value one. A derivation
preserving a valuation ring lowers arbitrary orders by at most its uniformizer
bound. A nonzero positive-order eigenfunction forces the derivation to preserve
positive orders. These are proved on the original discrete place structure.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.TorsionDescentDeriv

section DerivationExistence

open scoped IntermediateField
open KaehlerDifferential MvPolynomial

theorem exists_derivation_apply_eq_one (K K' : Type*) [Field K] [Field K'] [Algebra K K']
    [CharZero K] (t : K') (ht : Transcendental K t) :
    ∃ δ : Derivation K K' K', δ t = 1 := by
  classical

  have hind : AlgebraicIndepOn K id ({t} : Set K') :=
    (algebraicIndependent_singleton_iff (R := K) (x := fun i : ({t} : Set K') => (id (i : K')))
      ⟨t, Set.mem_singleton t⟩).mpr ht
  obtain ⟨B, htB, hB⟩ := exists_isTranscendenceBasis_superset hind
  set L : IntermediateField K K' := IntermediateField.adjoin K (Set.range ((↑) : B → K')) with hL
  have : Algebra.IsAlgebraic L K' := hB.isAlgebraic_field
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have : CharZero K' := charZero_of_injective_algebraMap (algebraMap K K').injective
  have : Algebra.IsSeparable L K' := inferInstance

  let R := MvPolynomial B K
  let e : FractionRing R ≃ₐ[K] L := hB.1.aevalEquivField
  let iRL : Algebra R L := (e.toAlgHom.toRingHom.comp (algebraMap R (FractionRing R))).toAlgebra
  let iRK' : Algebra R K' := ((algebraMap L K').comp (algebraMap R L)).toAlgebra
  have : IsScalarTower R L K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have halgL : ∀ p : R, algebraMap R L p = e (algebraMap R (FractionRing R) p) := fun _ => rfl
  have halgK' : ∀ p : R, algebraMap R K' p = ((e (algebraMap R (FractionRing R) p) : L) : K') :=
    fun _ => rfl
  have halgK'' : ∀ p : R, algebraMap R K' p = MvPolynomial.aeval ((↑) : B → K') p := by
    intro p
    rw [halgK', AlgebraicIndependent.aevalEquivField_algebraMap_apply_coe]
  have : IsScalarTower K R K' := IsScalarTower.of_algebraMap_eq fun k => by
    rw [halgK'', MvPolynomial.algebraMap_eq, MvPolynomial.aeval_C]
  have : IsScalarTower K R L := IsScalarTower.of_algebraMap_eq fun k => by
    apply Subtype.ext
    rw [show ((algebraMap K L k : L) : K') = algebraMap K K' k from rfl,
      show ((algebraMap R L (algebraMap K R k) : L) : K')
      = algebraMap R K' (algebraMap K R k) from rfl, halgK'', MvPolynomial.algebraMap_eq,
      MvPolynomial.aeval_C]

  let e' : FractionRing R ≃ₐ[R] L :=
    AlgEquiv.ofRingEquiv (f := e.toRingEquiv) (fun p => rfl)
  have : IsFractionRing R L :=
    IsLocalization.isLocalization_of_algEquiv (nonZeroDivisors R) e'
  have : Algebra.FormallyEtale R L :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := L) (nonZeroDivisors R)
  have : Algebra.FormallyEtale L K' := Algebra.FormallyEtale.of_isSeparable _ _
  have : Algebra.FormallyEtale R K' := Algebra.FormallyEtale.comp R L K'

  let t₀ : B := ⟨t, htB (Set.mem_singleton t)⟩
  let D₁ : Derivation K R K' := (Algebra.linearMap R K').compDer (MvPolynomial.pderiv t₀)
  have hD₁ : ∀ p : R, D₁ p = algebraMap R K' (MvPolynomial.pderiv t₀ p) := fun _ => rfl

  have hBC := KaehlerDifferential.isBaseChange_of_formallyEtale K R K'
  let Φ : Ω[K'⁄K] →ₗ[K'] K' := hBC.lift D₁.liftKaehlerDifferential
  have hΦ : ∀ p : R, Φ (KaehlerDifferential.D K K' (algebraMap R K' p)) = D₁ p := by
    intro p
    rw [← KaehlerDifferential.map_D K K R K' p]
    show hBC.lift D₁.liftKaehlerDifferential _ = _
    rw [hBC.lift_eq, Derivation.liftKaehlerDifferential_comp_D]
  let δ : Derivation K K' K' := Φ.compDer (KaehlerDifferential.D K K')
  have hδalg : ∀ p : R, δ (algebraMap R K' p) = D₁ p := fun p => hΦ p
  refine ⟨δ, ?_⟩
  have hX : algebraMap R K' (MvPolynomial.X t₀) = t := by
    rw [halgK'', MvPolynomial.aeval_X]
  calc δ t = δ (algebraMap R K' (MvPolynomial.X t₀)) := by rw [hX]
    _ = D₁ (MvPolynomial.X t₀) := hδalg _
    _ = 1 := by rw [hD₁, MvPolynomial.pderiv_X_self, map_one]

end DerivationExistence

section LocalCalc

variable {R K F : Type*} [CommRing R] [Field K] [Field F] [Algebra K F] [Algebra R F]

theorem leibniz_zpow (D : Derivation R F F) {a : F} (ha : a ≠ 0) (k : ℤ) :
    D (a ^ k) = (k : F) * a ^ (k - 1) * D a := by
  rcases k with n | n
  ·
    rw [Int.ofNat_eq_natCast, zpow_natCast, D.leibniz_pow, nsmul_eq_mul, smul_eq_mul, Int.cast_natCast]
    rcases n with _ | n
    · simp
    · rw [Nat.add_sub_cancel, show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by push_cast; ring, zpow_natCast]
      ring
  · rw [zpow_negSucc, D.leibniz_inv, D.leibniz_pow, Int.negSucc_sub_one, zpow_negSucc,
      Int.cast_negSucc, Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul, smul_eq_mul]
    have hp : a ^ (n + 1) ≠ 0 := pow_ne_zero _ ha
    have hp' : a ^ (n + 1 + 1) ≠ 0 := pow_ne_zero _ ha
    field_simp
    push_cast
    ring

variable (w : Place K F)

theorem ne_zero_of_ord_ne_zero {f : F} (hf : w.ord f ≠ 0) : f ≠ 0 := by
  rintro rfl
  exact hf (Place.ord_zero w)

theorem mem_of_ord_eq_zero {u : F} (hu0 : u ≠ 0) (hu : w.ord u = 0) : u ∈ w.toValuationSubring :=
  (Place.mem_iff_ord_nonneg w hu0).mpr hu.ge

theorem ord_nonneg_of_mem {f : F} (hf : f ∈ w.toValuationSubring) : 0 ≤ w.ord f := by
  rcases eq_or_ne f 0 with rfl | hf0
  · simp
  · exact (Place.mem_iff_ord_nonneg w hf0).mp hf

theorem ord_intCast (k : ℤ) : w.ord (k : F) = 0 := by
  rw [show (k : F) = algebraMap K F (k : K) by rw [map_intCast]]
  exact Place.ord_algebraMap w _

theorem ord_natCast (k : ℕ) : w.ord (k : F) = 0 := by
  rw [show (k : F) = algebraMap K F (k : K) by rw [map_natCast]]
  exact Place.ord_algebraMap w _

theorem le_ord_add {a b : F} {m : ℤ} (ha : a = 0 ∨ m ≤ w.ord a) (hb : b = 0 ∨ m ≤ w.ord b)
    (hab : a + b ≠ 0) : m ≤ w.ord (a + b) := by
  rcases ha with rfl | ha
  · rw [zero_add] at hab ⊢
    exact hb.resolve_left hab
  rcases hb with rfl | hb
  · rw [add_zero]
    exact ha
  by_cases ha0 : a = 0
  · rw [ha0, zero_add] at hab ⊢; exact hb
  by_cases hb0 : b = 0
  · rw [hb0, add_zero]; exact ha
  exact (le_min ha hb).trans (Place.min_ord_le_ord_add w ha0 hb0 hab)

theorem ord_sub_le_ord_apply (D : Derivation R F F)
    (hD : ∀ z ∈ w.toValuationSubring, D z ∈ w.toValuationSubring)
    {π : F} (hπ : w.ord π = 1) {c : ℤ} (hc : 0 ≤ c) (hπD : D π = 0 ∨ 1 - c ≤ w.ord (D π))
    {f : F} (hf : f ≠ 0) (hDf : D f ≠ 0) : w.ord f - c ≤ w.ord (D f) := by
  have hπ0 : π ≠ 0 := ne_zero_of_ord_ne_zero w (by rw [hπ]; exact one_ne_zero)
  set k : ℤ := w.ord f with hk
  have hπk : π ^ k ≠ 0 := zpow_ne_zero k hπ0
  have hπk1 : π ^ (k - 1) ≠ 0 := zpow_ne_zero _ hπ0
  set u : F := f * (π ^ k)⁻¹ with hu
  have hu0 : u ≠ 0 := mul_ne_zero hf (inv_ne_zero hπk)
  have hordu : w.ord u = 0 := by
    rw [hu, Place.ord_mul _ hf (inv_ne_zero hπk), Place.ord_inv, Place.ord_zpow, hπ, mul_one, ← hk]
    ring
  have humem : u ∈ w.toValuationSubring := mem_of_ord_eq_zero w hu0 hordu
  have hDu : D u ∈ w.toValuationSubring := hD u humem
  have hfu : f = u * π ^ k := by
    rw [hu, inv_mul_cancel_right₀ hπk]

  have hDf_eq : D f = π ^ k * D u + u * ((k : F) * π ^ (k - 1) * D π) := by
    conv_lhs => rw [hfu]
    rw [D.leibniz, leibniz_zpow D hπ0 k, smul_eq_mul, smul_eq_mul, add_comm]

  have hT1 : π ^ k * D u = 0 ∨ k - c ≤ w.ord (π ^ k * D u) := by
    by_cases hDu0 : D u = 0
    · left; rw [hDu0, mul_zero]
    · right
      rw [Place.ord_mul _ hπk hDu0, Place.ord_zpow, hπ, mul_one]
      have := ord_nonneg_of_mem w hDu
      linarith
  have hT2 : u * ((k : F) * π ^ (k - 1) * D π) = 0 ∨
      k - c ≤ w.ord (u * ((k : F) * π ^ (k - 1) * D π)) := by
    by_cases hz : (k : F) * π ^ (k - 1) * D π = 0
    · left; rw [hz, mul_zero]
    · right
      have hDπ0 : D π ≠ 0 := fun h => hz (by rw [h, mul_zero])
      have hk0 : (k : F) ≠ 0 := fun h => hz (by rw [h, zero_mul, zero_mul])
      have hbound : 1 - c ≤ w.ord (D π) := hπD.resolve_left hDπ0
      rw [Place.ord_mul _ hu0 hz, Place.ord_mul _ (mul_ne_zero hk0 hπk1) hDπ0,
        Place.ord_mul _ hk0 hπk1, hordu, ord_intCast, Place.ord_zpow, hπ, mul_one]
      linarith
  rw [hDf_eq] at hDf ⊢
  exact le_ord_add w hT1 hT2 hDf

theorem exists_ord_eq_one : ∃ π : F, w.ord π = 1 := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible w.toValuationSubring
  exact ⟨π, w.ord_coe_irreducible hπ⟩

theorem ord_le_ord_apply_of_eigen [CharZero F] (D : Derivation R F F)
    (hD : ∀ z ∈ w.toValuationSubring, D z ∈ w.toValuationSubring)
    {φ : F} (hφ0 : φ ≠ 0) (hφ : 0 < w.ord φ) {a : F} (ha : a ∈ w.toValuationSubring)
    (hDφ : D φ = a * φ)
    {z : F} (hz0 : z ≠ 0) (hz : 0 < w.ord z) (hDz : D z ≠ 0) : w.ord z ≤ w.ord (D z) := by

  set k : ℕ := (w.ord φ).toNat with hk
  set m : ℕ := (w.ord z).toNat with hm
  have hkz : (k : ℤ) = w.ord φ := Int.toNat_of_nonneg hφ.le
  have hmz : (m : ℤ) = w.ord z := Int.toNat_of_nonneg hz.le
  have hk1 : 1 ≤ k := by
    have : (1 : ℤ) ≤ k := by rw [hkz]; exact hφ
    exact_mod_cast this
  have hm1 : 1 ≤ m := by
    have : (1 : ℤ) ≤ m := by rw [hmz]; exact hz
    exact_mod_cast this
  have hφm : φ ^ m ≠ 0 := pow_ne_zero _ hφ0
  have hzk : z ^ k ≠ 0 := pow_ne_zero _ hz0

  set u : F := z ^ k * (φ ^ m)⁻¹ with hu
  have hu0 : u ≠ 0 := mul_ne_zero hzk (inv_ne_zero hφm)
  have hordu : w.ord u = 0 := by
    rw [hu, Place.ord_mul _ hzk (inv_ne_zero hφm), Place.ord_inv, ← zpow_natCast, ← zpow_natCast,
      Place.ord_zpow, Place.ord_zpow, ← hkz, ← hmz]
    ring
  have humem : u ∈ w.toValuationSubring := mem_of_ord_eq_zero w hu0 hordu
  have hDu : D u ∈ w.toValuationSubring := hD u humem
  have hzu : z ^ k = u * φ ^ m := by rw [hu, inv_mul_cancel_right₀ hφm]

  have hL : D (z ^ k) = (k : F) * z ^ (k - 1) * D z := by
    rw [D.leibniz_pow, nsmul_eq_mul, smul_eq_mul, mul_assoc]
  have hR : D (u * φ ^ m) = ((m : F) * a * u + D u) * φ ^ m := by
    rw [D.leibniz, D.leibniz_pow, hDφ, smul_eq_mul, smul_eq_mul, nsmul_eq_mul, smul_eq_mul]
    have hpow : φ ^ (m - 1) * φ = φ ^ m := by
      rw [← pow_succ, Nat.sub_add_cancel hm1]
    calc u * ((m : F) * (φ ^ (m - 1) * (a * φ))) + φ ^ m * D u
        = (m : F) * a * u * (φ ^ (m - 1) * φ) + D u * φ ^ m := by ring
      _ = ((m : F) * a * u + D u) * φ ^ m := by rw [hpow]; ring
  have hEq : (k : F) * z ^ (k - 1) * D z = ((m : F) * a * u + D u) * φ ^ m := by
    rw [← hL, ← hR, hzu]

  have hk0 : (k : F) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hzk1 : z ^ (k - 1) ≠ 0 := pow_ne_zero _ hz0
  have hLne : (k : F) * z ^ (k - 1) * D z ≠ 0 := mul_ne_zero (mul_ne_zero hk0 hzk1) hDz
  have hcoef : (m : F) * a * u + D u ≠ 0 := by
    intro h
    rw [h, zero_mul] at hEq
    exact hLne hEq
  have hcoef_mem : (m : F) * a * u + D u ∈ w.toValuationSubring :=
    add_mem (mul_mem (mul_mem (by
      rw [show ((m : ℕ) : F) = algebraMap K F (m : K) by rw [map_natCast]]
      exact w.algebraMap_mem' _) ha) humem) hDu
  have hcoef_ord : 0 ≤ w.ord ((m : F) * a * u + D u) := ord_nonneg_of_mem w hcoef_mem

  have hordL : w.ord ((k : F) * z ^ (k - 1) * D z) = ((k : ℤ) - 1) * w.ord z + w.ord (D z) := by
    rw [Place.ord_mul _ (mul_ne_zero hk0 hzk1) hDz, Place.ord_mul _ hk0 hzk1, ord_natCast,
      ← zpow_natCast, Place.ord_zpow, Nat.cast_sub hk1]
    push_cast
    ring
  have hordR : w.ord (((m : F) * a * u + D u) * φ ^ m) =
      w.ord ((m : F) * a * u + D u) + (m : ℤ) * w.ord φ := by
    rw [Place.ord_mul _ hcoef hφm, ← zpow_natCast, Place.ord_zpow]
  have key : ((k : ℤ) - 1) * w.ord z + w.ord (D z) = w.ord ((m : F) * a * u + D u) + (m : ℤ) * w.ord φ := by
    rw [← hordL, ← hordR, hEq]
  rw [← hkz, ← hmz] at key
  rw [← hmz]
  nlinarith [key, hcoef_ord, hk1, hm1]

end LocalCalc

end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.TorsionDescentDeriv
