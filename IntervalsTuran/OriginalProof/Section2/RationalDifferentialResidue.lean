/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.RationalFunctionPartialFractions
public import Mathlib.RingTheory.Kaehler.Basic

/-! # Rational differential vanishing from exact and logarithmic terms
A linear functional that annihilates all exact differentials and all logarithmic
differentials annihilates r(t) dt for every rational function r over an
algebraically closed characteristic-zero field. The statement uses native
Kähler differentials and Mathlib's actual polynomial partial fractions.
-/
@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.RationalDifferentialResidue
open KaehlerDifferential Polynomial
open scoped IntermediateField
variable {K F V : Type*} [Field K] [CharZero K] [IsAlgClosed K]
variable [Field F] [Algebra K F] [AddCommGroup V] [Module K V]

def coefficientDifferential (t : F) : F →ₗ[K] Ω[F⁄K] where
  toFun f := f • D K F t
  map_add' f g := add_smul f g _
  map_smul' c f := smul_assoc c f _

@[simp]
theorem coefficientDifferential_apply (t f : F) :
    coefficientDifferential (K := K) t f = f • D K F t := rfl

theorem vanish_zpow_smul_D (T : Ω[F⁄K] →ₗ[K] V)
    (hD : ∀ f : F, T (D K F f) = 0) (t : F) (n : ℤ) (hn : n ≠ -1) :
    T (t ^ n • D K F t) = 0 := by
  have h := hD (t ^ (n + 1))
  rw [Derivation.leibniz_zpow, map_zsmul, add_sub_cancel_right] at h
  have hn' : ((n + 1 : ℤ) : K) ≠ 0 := by
    exact_mod_cast (show n + 1 ≠ 0 by omega)
  have hsmul : ((n + 1 : ℤ) : K) • T (t ^ n • D K F t) = 0 := by
    simpa only [Int.cast_smul_eq_zsmul] using h
  exact (smul_eq_zero.mp hsmul).resolve_left hn'

theorem vanish_of_mem_adjoin (t : F) (ht : Transcendental K t)
    (T : Ω[F⁄K] →ₗ[K] V) (hD : ∀ f : F, T (D K F f) = 0)
    (hlog : ∀ f : F, f ≠ 0 → T (f⁻¹ • D K F f) = 0)
    {f : F} (hf : f ∈ K⟮t⟯) : T (f • D K F t) = 0 := by
  let S : Submodule K F := LinearMap.ker (T.comp (coefficientDifferential t))
  change f ∈ S
  apply RationalFunctionPartialFractions.mem_submodule_of_mem_adjoin t ht S ?_ ?_ hf
  · intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simpa only [map_add] using S.add_mem hp hq
    | monomial n c =>
      have hpow : t ^ n ∈ S := by
        change T (t ^ n • D K F t) = 0
        simpa only [zpow_natCast] using vanish_zpow_smul_D T hD t (n : ℤ) (by omega)
      simpa only [aeval_monomial, Algebra.smul_def] using S.smul_mem c hpow
  · intro a n
    have ht0 : t - algebraMap K F a ≠ 0 := by
      intro h
      apply ht
      rw [sub_eq_zero.mp h]
      exact isAlgebraic_algebraMap a
    have hDt : D K F (t - algebraMap K F a) = D K F t := by simp
    change T ((t - algebraMap K F a)⁻¹ ^ (n + 1) • D K F t) = 0
    rcases n with _ | n
    · simpa only [zero_add, pow_one, hDt] using hlog _ ht0
    · have h := vanish_zpow_smul_D T hD (t - algebraMap K F a)
        (-((n + 2 : ℕ) : ℤ)) (by omega)
      simpa only [zpow_neg, zpow_natCast, inv_pow, hDt] using h

end IntervalsTuran.OriginalProof.Section2.RationalDifferentialResidue
