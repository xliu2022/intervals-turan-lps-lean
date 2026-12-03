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

/-! # Actual iterates of the native divisor pushforward

For the geometric curve all inertia degrees are one. Restriction composes on
the actual valuation rings, so its divisor pushforward composes and iterates.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.FrobeniusIterates

section Iterates

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
  [IsAlgClosed K] [IsCurveOver K F]

theorem restrictAlong_id (hid : (AlgHom.id K F).toRingHom.IsIntegral) (w : Place K F) :
    w.restrictAlong (AlgHom.id K F) hid = w :=
  Place.ext (SetLike.ext fun _ => Iff.rfl)

theorem restrictAlong_comp {F' F'' : Type*} [Field F'] [Field F''] [Algebra K F'] [Algebra K F'']
    (φ : F →ₐ[K] F') (χ : F' →ₐ[K] F'') (hφ : φ.toRingHom.IsIntegral)
    (hχ : χ.toRingHom.IsIntegral) (hχφ : (χ.comp φ).toRingHom.IsIntegral) (w : Place K F'') :
    w.restrictAlong (χ.comp φ) hχφ = (w.restrictAlong χ hχ).restrictAlong φ hφ :=
  Place.ext (SetLike.ext fun _ => Iff.rfl)

theorem isIntegral_id : (AlgHom.id K F).toRingHom.IsIntegral := fun x =>
  ⟨Polynomial.X - Polynomial.C x, Polynomial.monic_X_sub_C x, by simp⟩

theorem toRingHom_pow_succ (φ : F →ₐ[K] F) (n : ℕ) :
    (φ ^ (n + 1)).toRingHom = (φ ^ n).toRingHom.comp φ.toRingHom := by
  ext x; rw [pow_succ]; rfl

theorem isIntegral_pow {φ : F →ₐ[K] F} (hφ : φ.toRingHom.IsIntegral) (n : ℕ) :
    (φ ^ n).toRingHom.IsIntegral := by
  induction n with
  | zero => exact isIntegral_id
  | succ n ih =>
    rw [toRingHom_pow_succ]
    exact RingHom.IsIntegral.trans _ _ hφ ih

theorem pushforwardAlong_congr {φ φ' : F →ₐ[K] F} (h : φ = φ')
    (hφ : φ.toRingHom.IsIntegral) (hφ' : φ'.toRingHom.IsIntegral) :
    Divisor.pushforwardAlong φ hφ = Divisor.pushforwardAlong φ' hφ' := by
  subst h; rfl

theorem pushforwardAlong_id (hid : (AlgHom.id K F).toRingHom.IsIntegral) (D : Divisor K F) :
    Divisor.pushforwardAlong (AlgHom.id K F) hid D = D := by
  induction D using Finsupp.induction with
  | zero => simp
  | single_add w m D _ _ ih =>
    rw [map_add, ih, Divisor.pushforwardAlong_single, restrictAlong_id, FrobeniusSemilinearAction.inertiaDegAlong_eq_one]
    simp

theorem pushforwardAlong_pushforwardAlong
    (φ χ : F →ₐ[K] F) (hφ : φ.toRingHom.IsIntegral) (hχ : χ.toRingHom.IsIntegral)
    (hχφ : (χ.comp φ).toRingHom.IsIntegral) (D : Divisor K F) :
    Divisor.pushforwardAlong φ hφ (Divisor.pushforwardAlong χ hχ D) =
      Divisor.pushforwardAlong (χ.comp φ) hχφ D := by
  have key : (Divisor.pushforwardAlong φ hφ).comp (Divisor.pushforwardAlong χ hχ)
      = Divisor.pushforwardAlong (χ.comp φ) hχφ := by
    refine Finsupp.addHom_ext fun W n => ?_
    show Divisor.pushforwardAlong φ hφ (Divisor.pushforwardAlong χ hχ (Finsupp.single W n))
        = Divisor.pushforwardAlong (χ.comp φ) hχφ (Finsupp.single W n)
    simp only [Divisor.pushforwardAlong_single,
      FrobeniusSemilinearAction.inertiaDegAlong_eq_one, Nat.cast_one, mul_one]
    rw [restrictAlong_comp]
  exact DFunLike.congr_fun key D

theorem pushforwardAlong_pow (φ : F →ₐ[K] F) (hφ : φ.toRingHom.IsIntegral) (n : ℕ)
    (hφn : (φ ^ n).toRingHom.IsIntegral) (D : Divisor K F) :
    Divisor.pushforwardAlong (φ ^ n) hφn D = (Divisor.pushforwardAlong φ hφ)^[n] D := by
  induction n generalizing D with
  | zero =>
    rw [Function.iterate_zero, id_eq, pushforwardAlong_congr (pow_zero φ) hφn isIntegral_id]
    exact pushforwardAlong_id isIntegral_id D
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih (isIntegral_pow hφ n),
      pushforwardAlong_pushforwardAlong φ (φ ^ n) hφ (isIntegral_pow hφ n)
        (by change ((φ ^ n) * φ).toRingHom.IsIntegral; rw [← pow_succ]; exact hφn)]
    exact congrFun (congrArg _ (pushforwardAlong_congr (pow_succ φ n) hφn _)) D

theorem restrictAlong_pow (φ : F →ₐ[K] F) (hφ : φ.toRingHom.IsIntegral) (n : ℕ)
    (hφn : (φ ^ n).toRingHom.IsIntegral) :
    Place.restrictAlong (φ ^ n) hφn = (Place.restrictAlong φ hφ)^[n] := by
  induction n with
  | zero =>
    funext w
    rw [Function.iterate_zero, id_eq, Place.restrictAlong_congr (pow_zero φ) hφn isIntegral_id]
    exact restrictAlong_id isIntegral_id w
  | succ n ih =>
    funext w
    rw [Function.iterate_succ_apply, ← ih (isIntegral_pow hφ n),
      Place.restrictAlong_congr (pow_succ' φ n) hφn
        (by rw [← pow_succ']; exact hφn)]
    exact restrictAlong_comp (φ ^ n) φ (isIntegral_pow hφ n) hφ _ w

end Iterates

end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.FrobeniusIterates
