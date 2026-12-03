/-
Copyright 2026 Anthropic, PBC. Retained upstream notices apply.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
Source: TianyiPeng/fermats-last-theorem, fixed commit
9e5f05a13048588eeef806e16f4cb2161801bc8a,
S_ModularCurve_reductionQExpModL_gammaH_heckeOperatorHAlong.
-/
module
public import IntervalsTuran.OriginalProof.Section2.ModularPolynomialSlots
public import IntervalsTuran.OriginalProof.Section2.QExpansionFrobeniusPushPull

/-! # Integral Laurent series in the actual Hecke reduction

Coefficient maps commute with twisting and substitution. Primitive p-th
roots become 1 in residue characteristic p, and the relative Frobenius
norm is computed in the original q-expansion field.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open IntervalsTuran.OriginalProof.Section2.AlgebraicCurve ModularCurve HahnSeries
namespace ModularCurve.HeckeReduction
local notation "Qb" => AlgebraicClosure ℚ

section Along

variable {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']

theorem pullbackAlong_apply_eq_ord [HasPrincipalDivisors K F'] (φ : F →ₐ[K] F')
    (hφ : φ.toRingHom.IsIntegral) {f : F} {D : Divisor K F} (hD : ∀ v, D v = v.ord f)
    (w : Place K F') : Divisor.pullbackAlong φ hφ D w = w.ord (φ f) := by
  letI := algebraAlong φ
  haveI := isScalarTower_along φ
  haveI := isIntegral_along φ hφ
  exact Divisor.pullback_apply_eq_ord hD w

theorem pushforwardAlong_apply_eq_ord (φ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral)
    (hfin : FiniteAlong K φ) (hN : NormFormulaAlong K φ hfin) {g : F'} (hg : g ≠ 0)
    {D : Divisor K F'} (hD : ∀ w, D w = w.ord g) (v : Place K F) :
    Divisor.pushforwardAlong φ hφ D v = v.ord (letI := algebraAlong φ; Algebra.norm F g) := by
  letI := algebraAlong φ
  haveI := isScalarTower_along φ
  haveI := isIntegral_along φ hφ
  haveI : Module.Finite F F' := hfin
  exact hN g hg D hD v

end Along

section Series

variable {R S : Type*} [CommRing R] [CommRing S]

theorem coeffMap_qTwist (f : R →+* S) (c : Rˣ) (x : LaurentSeries R) :
    coeffMap f (qTwist c x) = qTwist (Units.map (f : R →* S) c) (coeffMap f x) := by
  ext n
  rw [coeffMap_coeff, qTwist_coeff, qTwist_coeff, coeffMap_coeff, map_mul, ← map_zpow, Units.coe_map]
  rfl

theorem coeffMap_qExpand' (f : R →+* S) (n : ℕ) [NeZero n] (x : LaurentSeries R) :
    coeffMap f (qExpand R n x) = qExpand S n (coeffMap f x) := by
  ext k
  by_cases hk : (n : ℤ) ∣ k
  · obtain ⟨m, rfl⟩ := hk
    rw [coeffMap_coeff, qExpand_coeff_mul, qExpand_coeff_mul, coeffMap_coeff]
  · rw [coeffMap_coeff, qExpand_coeff_of_not_dvd n _ hk, qExpand_coeff_of_not_dvd n _ hk,
      map_zero]

def unexpand (ℓ : ℕ) [NeZero ℓ] (P : LaurentSeries R) : LaurentSeries R where
  coeff k := P.coeff ((ℓ : ℤ) * k)
  isPWO_support' := by
    have hℓ : (0 : ℤ) < ℓ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ℓ)
    refine (P.isPWO_support.image_of_monotone (f := fun n : ℤ => n / (ℓ : ℤ))
      (fun a b h => Int.ediv_le_ediv hℓ h)).mono ?_
    intro k hk
    refine ⟨(ℓ : ℤ) * k, hk, ?_⟩
    show (ℓ : ℤ) * k / (ℓ : ℤ) = k
    exact Int.mul_ediv_cancel_left k hℓ.ne'

theorem unexpand_coeff (ℓ : ℕ) [NeZero ℓ] (P : LaurentSeries R) (k : ℤ) :
    (unexpand ℓ P).coeff k = P.coeff ((ℓ : ℤ) * k) := rfl

theorem qExpand_unexpand (ℓ : ℕ) [NeZero ℓ] (P : LaurentSeries R)
    (hP : ∀ n : ℤ, ¬ (ℓ : ℤ) ∣ n → P.coeff n = 0) : qExpand R ℓ (unexpand ℓ P) = P := by
  ext n
  by_cases h : (ℓ : ℤ) ∣ n
  · obtain ⟨k, rfl⟩ := h
    rw [qExpand_coeff_mul, unexpand_coeff]
  · rw [qExpand_coeff_of_not_dvd ℓ _ h, hP n h]

theorem coeffMap_injective {f : R →+* S} (hf : Function.Injective f) :
    Function.Injective (coeffMap f : LaurentSeries R → LaurentSeries S) := by
  intro x y h
  ext n
  have := congrArg (fun s : LaurentSeries S => s.coeff n) h
  simp only [coeffMap_coeff] at this
  exact hf this

end Series

section RootsOfUnity

variable {ℓ : ℕ} [Fact ℓ.Prime] (A : ValuationSubring Qb)

theorem zeta_mem {ζ : Qb} (hζ : IsPrimitiveRoot ζ ℓ) : ζ ∈ A := by
  have hprime : ℓ.Prime := Fact.out
  rcases A.mem_or_inv_mem ζ with h | h
  · exact h
  · have h2 : (ζ⁻¹) ^ (ℓ - 1) = ζ := by
      rw [inv_pow]
      refine inv_eq_of_mul_eq_one_right ?_
      rw [← pow_succ, Nat.sub_add_cancel hprime.one_le, hζ.pow_eq_one]
    rw [← h2]
    exact pow_mem h _

def zetaUnit {ζ : Qb} (hζ : IsPrimitiveRoot ζ ℓ) : Aˣ :=
  Units.ofPowEqOne (⟨ζ, zeta_mem A hζ⟩ : A) ℓ
    (Subtype.ext (by
      simp only [SubmonoidClass.coe_pow, OneMemClass.coe_one]
      exact hζ.pow_eq_one)) (NeZero.ne ℓ)

def zu {ζ : Qb} (hζ : IsPrimitiveRoot ζ ℓ) : Qbˣ := Units.mk0 ζ (hζ.ne_zero (NeZero.ne ℓ))

theorem map_subtype_zetaUnit {ζ : Qb} (hζ : IsPrimitiveRoot ζ ℓ) :
    Units.map (A.subtype : A →* Qb) (zetaUnit A hζ) = zu hζ :=
  Units.ext rfl

theorem isPrimitiveRoot_zu {ζ : Qb} (hζ : IsPrimitiveRoot ζ ℓ) : IsPrimitiveRoot (zu hζ) ℓ :=
  IsPrimitiveRoot.coe_units_iff.mp hζ

theorem map_residue_zetaUnit [CharP (IsLocalRing.ResidueField A) ℓ]
    {ζ : Qb} (hζ : IsPrimitiveRoot ζ ℓ) :
    Units.map (IsLocalRing.residue A : A →* IsLocalRing.ResidueField A) (zetaUnit A hζ) = 1 := by
  have hzℓ : (Units.map (IsLocalRing.residue A : A →* IsLocalRing.ResidueField A)
      (zetaUnit A hζ)) ^ ℓ = 1 := by
    rw [← map_pow, zetaUnit, Units.pow_ofPowEqOne, map_one]
  apply Units.ext
  have h0 : ((Units.map (IsLocalRing.residue A : A →* IsLocalRing.ResidueField A)
      (zetaUnit A hζ) : IsLocalRing.ResidueField A) - 1) ^ ℓ = 0 := by
    rw [sub_pow_char, ← Units.val_pow_eq_pow_val, hzℓ, Units.val_one, one_pow, sub_self]
  rw [Units.val_one]
  exact sub_eq_zero.mp ((pow_eq_zero_iff (NeZero.ne ℓ)).mp h0)

end RootsOfUnity

section CharL
variable {k : Type*} [Field k] {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)}
variable {ℓ : ℕ} [Fact ℓ.Prime] [CharP k ℓ]

theorem norm_frobenius_eq (hrank : finrankAlong k (qExpFrobeniusModL k Γ ℓ) = ℓ)
    {f g : qExpFunctionFieldC k Γ} (hg : qExpFrobeniusModL k Γ ℓ g = f ^ ℓ) :
    (letI := algebraAlong (qExpFrobeniusModL k Γ ℓ);
      Algebra.norm (qExpFunctionFieldC k Γ) f) = g := by
  letI := algebraAlong (qExpFrobeniusModL k Γ ℓ)
  haveI : CharP (qExpFunctionFieldC k Γ) ℓ :=
    charP_of_injective_algebraMap (algebraMap k (qExpFunctionFieldC k Γ)).injective ℓ
  have hpow : (Algebra.norm (qExpFunctionFieldC k Γ) f) ^ ℓ = g ^ ℓ := by
    have h3 : Algebra.norm (qExpFunctionFieldC k Γ)
        (algebraMap (qExpFunctionFieldC k Γ) (qExpFunctionFieldC k Γ) g) =
          g ^ finrankAlong k (qExpFrobeniusModL k Γ ℓ) :=
      Algebra.norm_algebraMap g
    calc (Algebra.norm (qExpFunctionFieldC k Γ) f) ^ ℓ
        = Algebra.norm (qExpFunctionFieldC k Γ) (f ^ ℓ) := (map_pow (Algebra.norm (qExpFunctionFieldC k Γ)) f ℓ).symm
      _ = Algebra.norm (qExpFunctionFieldC k Γ)
            (algebraMap (qExpFunctionFieldC k Γ) (qExpFunctionFieldC k Γ) g) := by
          rw [show algebraMap (qExpFunctionFieldC k Γ) (qExpFunctionFieldC k Γ) g =
            qExpFrobeniusModL k Γ ℓ g from rfl, hg]
      _ = g ^ finrankAlong k (qExpFrobeniusModL k Γ ℓ) := h3
      _ = g ^ ℓ := by rw [hrank]
  exact frobenius_inj (qExpFunctionFieldC k Γ) ℓ hpow

theorem coe_eq_coeffMap_frobenius_of_eq_pow {f g : qExpFunctionFieldC k Γ}
    (hg : qExpFrobeniusModL k Γ ℓ g = f ^ ℓ) :
    (g : LaurentSeries k) = coeffMap (frobenius k ℓ) (f : LaurentSeries k) := by
  haveI := charP_laurentSeriesC k ℓ
  apply qExpand_injective ℓ
  have h := congrArg (fun z : qExpFunctionFieldC k Γ => (z : LaurentSeries k)) hg
  simp only [coe_qExpFrobeniusModL] at h
  rw [h, show ((f ^ ℓ : qExpFunctionFieldC k Γ) : LaurentSeries k) = (f : LaurentSeries k) ^ ℓ from rfl,
    pow_char_eq_coeffMap_frobenius_qExpand ℓ (f : LaurentSeries k), coeffMap_qExpand']

end CharL

end ModularCurve.HeckeReduction

#print axioms ModularCurve.HeckeReduction.qExpand_unexpand
#print axioms ModularCurve.HeckeReduction.map_residue_zetaUnit
#print axioms ModularCurve.HeckeReduction.norm_frobenius_eq
