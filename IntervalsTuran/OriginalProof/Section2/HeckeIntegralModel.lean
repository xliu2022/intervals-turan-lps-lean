/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import IntervalsTuran.OriginalProof.Section2.HeckePureRoots

@[expose] public section

/-!
# From an integral finite free model to the sharp complex root bound

The arithmetic comparison may initially live on a finite free module over
a coefficient ring, for example the ring of `r`-adic integers. This file
proves that the Frobenius annihilation, quadratic relation and characteristic
polynomial comparison survive extension to a characteristic-zero field.

All polynomial data are supplied over the integers. Their maps through the
coefficient ring and through the rationals agree in the field realization.
The sharp root theorem is then obtained from `HeckePureRoots`; none of the
base-change identities is an additional assumption. Zero-rank modules are
included, and no field embedding into the complex numbers is required.
-/

noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.HeckeIntegralModel

open Polynomial Module
open scoped TensorProduct

section Coefficients

variable {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]

/-- Integer coefficients are unchanged whether mapped directly or through
an intermediate coefficient ring. This also applies to `ℤ → ℚ → K`. -/
theorem map_int_through_algebra (P : ℤ[X]) :
    (P.map (algebraMap ℤ R)).map (algebraMap R K) =
      P.map (algebraMap ℤ K) := by
  ext n
  simp

end Coefficients

section BaseChange

variable {R K M : Type*} [CommRing R] [CommRing K] [Algebra R K]
  [AddCommGroup M] [Module R M]

/-- Polynomial annihilation is preserved by actual scalar extension. -/
theorem aeval_baseChange_map_eq_zero (P : R[X]) (F : Module.End R M)
    (hP : aeval F P = 0) :
    aeval (F.baseChange K) (P.map (algebraMap R K)) = 0 := by
  rw [aeval_map_algebraMap]
  change aeval ((Module.End.baseChangeHom R K M) F) P = 0
  rw [aeval_algHom_apply, hP, map_zero]

/-- The Frobenius--Hecke quadratic identity is preserved, with its scalar
coefficient mapped to the extension ring. -/
theorem quadratic_baseChange (r : R) (F T : Module.End R M)
    (hrel : F * F - T * F + r • (1 : Module.End R M) = 0) :
    F.baseChange K * F.baseChange K - T.baseChange K * F.baseChange K +
      algebraMap R K r • (1 : Module.End K (K ⊗[R] M)) = 0 := by
  have h := congrArg (Module.End.baseChangeHom R K M) hrel
  simp only [map_add, map_sub, map_mul, map_smul, map_one, map_zero] at h
  rw [IsScalarTower.algebraMap_smul]
  exact h

variable [Module.Free R M] [Module.Finite R M]

/-- The same integral polynomial squares to the characteristic polynomial
after base change of the actual linear operator. -/
theorem charpoly_baseChange_eq_int_map_sq (Q : ℤ[X]) (T : Module.End R M)
    (hchar : T.charpoly = (Q ^ 2).map (algebraMap ℤ R)) :
    (T.baseChange K).charpoly = (Q ^ 2).map (algebraMap ℤ K) := by
  rw [LinearMap.charpoly_baseChange, hchar, map_int_through_algebra]

end BaseChange

section SharpBound

variable {R K M : Type*} [CommRing R] [Field K] [CharZero K] [Algebra R K]
  [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]

include K in
/-- A finite free integral Frobenius/Hecke model gives the sharp complex
root bound after actual base change. In particular this accepts an integral
Tate-module model and its fraction field, without asking for any of the
resulting field identities as extra inputs. -/
theorem norm_root_le_of_integral_model
    (P Q : ℤ[X]) (hP : P.Monic) (hQ : Q.Monic)
    (p : ℕ) (hp : 0 < p) (F T : Module.End R M)
    (hPF : aeval F (P.map (algebraMap ℤ R)) = 0)
    (hquad : F * F - T * F + (p : R) • (1 : Module.End R M) = 0)
    (hchar : T.charpoly = (Q ^ 2).map (algebraMap ℤ R))
    (hpure : ∀ α : ℂ, (P.map (algebraMap ℤ ℂ)).IsRoot α →
      ‖α‖ = Real.sqrt (p : ℝ))
    {μ : ℂ} (hμ : (Q.map (algebraMap ℤ ℂ)).IsRoot μ) :
    ‖μ‖ ≤ 2 * Real.sqrt (p : ℝ) := by
  have hPFK : aeval (F.baseChange K) (P.map (algebraMap ℤ K)) = 0 := by
    simpa only [map_int_through_algebra] using
      aeval_baseChange_map_eq_zero (K := K) (P.map (algebraMap ℤ R)) F hPF
  have hquadK : F.baseChange K * F.baseChange K -
      T.baseChange K * F.baseChange K +
      (p : K) • (1 : Module.End K (K ⊗[R] M)) = 0 := by
    simpa only [map_natCast] using quadratic_baseChange (K := K) (p : R) F T hquad
  have hcharK := charpoly_baseChange_eq_int_map_sq (K := K) Q T hchar
  have hpRat : 0 < ((p : ℚ) : ℝ) := by exact_mod_cast hp
  have hPFQ : aeval (F.baseChange K)
      ((P.map (algebraMap ℤ ℚ)).map (algebraMap ℚ K)) = 0 := by
    rwa [map_int_through_algebra]
  have hcharQ : (T.baseChange K).charpoly =
      ((Q.map (algebraMap ℤ ℚ)) ^ 2).map (algebraMap ℚ K) := by
    rw [← Polynomial.map_pow, map_int_through_algebra]
    exact hcharK
  have hpureQ : ∀ α : ℂ,
      ((P.map (algebraMap ℤ ℚ)).map (algebraMap ℚ ℂ)).IsRoot α →
      ‖α‖ = Real.sqrt ((p : ℚ) : ℝ) := by
    intro α hα
    rw [map_int_through_algebra] at hα
    simpa using hpure α hα
  have hμQ : ((Q.map (algebraMap ℤ ℚ)).map (algebraMap ℚ ℂ)).IsRoot μ := by
    rwa [map_int_through_algebra]
  have hbound := HeckePureRoots.norm_root_le_of_charpoly_sq_of_pure_annihilator
    (P.map (algebraMap ℤ ℚ)) (Q.map (algebraMap ℤ ℚ))
    (hP.map (algebraMap ℤ ℚ)) (hQ.map (algebraMap ℤ ℚ))
    (p : ℚ) hpRat (F.baseChange K) (T.baseChange K) hPFQ
    (by simpa using hquadK) hcharQ hpureQ hμQ
  simpa using hbound

end SharpBound

end IntervalsTuran.OriginalProof.Section2.HeckeIntegralModel
