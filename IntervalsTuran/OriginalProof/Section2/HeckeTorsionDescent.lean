/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Data.Nat.Prime.Basic
public import IntervalsTuran.OriginalProof.Vendor.TianyiTate.TateModule

/-!
# Descending a pure polynomial through torsion reduction

An additive reduction map intertwines integer polynomials in endomorphisms.
If its kernel is zero on a torsion layer, an annihilator on the reduced
torsion layer therefore annihilates the original layer. Jointly injective
coordinate maps then give annihilation of the actual coefficient-ring
endomorphism of a Tate-style sequence module.

Coordinate maps are only additive. The torsion groups do not need a module
structure over the Tate coefficient ring. No geometric reduction,
Frobenius, or pure polynomial is constructed in this file.
-/

@[expose] public section

namespace IntervalsTuran.OriginalProof.Section2.HeckeTorsionDescent

open Polynomial

section Intertwining

variable {R S M N : Type*} [CommRing R] [CommRing S]
  [AddCommGroup M] [AddCommGroup N] [Module R M] [Module S N]

/-- Additive intertwining suffices for every integer polynomial, even when
the two modules have different coefficient rings. -/
theorem map_aeval_int_apply (ρ : M →+ N) (F : Module.End R M) (G : Module.End S N)
    (hFG : ∀ x, ρ (F x) = G (ρ x)) (P : ℤ[X]) (x : M) :
    ρ ((aeval F (P.map (algebraMap ℤ R))) x) =
      (aeval G (P.map (algebraMap ℤ S))) (ρ x) := by
  induction P using Polynomial.induction_on generalizing x with
  | C a => simp
  | add P Q hP hQ =>
      simp only [Polynomial.map_add, map_add, LinearMap.add_apply, hP, hQ]
  | monomial n a h =>
      rw [pow_succ, ← mul_assoc]
      simp only [Polynomial.map_mul, Polynomial.map_X, map_mul, aeval_X,
        Module.End.mul_apply]
      simpa only [Polynomial.map_mul, map_mul, Module.End.mul_apply, hFG] using h (F x)

end Intertwining

section Torsion

variable {M N : Type*} [AddCommGroup M] [AddCommGroup N]

/-- The polynomial in an integral endomorphism preserves each torsion layer. -/
theorem torsion_aeval (F : Module.End ℤ M) (P : ℤ[X]) (m : ℕ) (x : M)
    (hx : (m : ℤ) • x = 0) : (m : ℤ) • ((aeval F P) x) = 0 := by
  rw [← map_smul, hx, map_zero]

/-- A torsion-injective reduction and actual intertwining lift a polynomial
annihilator from the reduced torsion layer. -/
theorem aeval_eq_zero_on_torsion_of_reduction
    (ρ : M →+ N) (F : Module.End ℤ M) (G : Module.End ℤ N)
    (hFG : ∀ x, ρ (F x) = G (ρ x)) (P : ℤ[X]) (m : ℕ)
    (hker : ∀ x : M, (m : ℤ) • x = 0 → ρ x = 0 → x = 0)
    (hkill : ∀ y : N, (m : ℤ) • y = 0 → (aeval G P) y = 0)
    (x : M) (hx : (m : ℤ) • x = 0) : (aeval F P) x = 0 := by
  apply hker _ (torsion_aeval F P m x hx)
  have hred : (m : ℤ) • ρ x = 0 := by rw [← map_zsmul, hx, map_zero]
  have hcomm := map_aeval_int_apply ρ F G hFG P x
  simpa only [Algebra.algebraMap_self, Polynomial.map_id, hkill _ hred] using hcomm

end Torsion

section Coordinates

variable {R V M N : Type*} [CommRing R]
  [AddCommGroup V] [Module R V] [AddCommGroup M] [AddCommGroup N]

/-- Jointly injective additive coordinates turn annihilation on all
coordinate torsion layers into annihilation of the coefficient-ring operator. -/
theorem aeval_eq_zero_of_torsion_coordinates
    (r : ℕ) (π : ℕ → V →+ M)
    (hπ : Function.Injective (fun v : V => fun n : ℕ => π n v))
    (htor : ∀ (n : ℕ) (v : V), ((r ^ n : ℕ) : ℤ) • π n v = 0)
    (FR : Module.End R V) (F : Module.End ℤ M)
    (hcoord : ∀ (n : ℕ) (v : V), π n (FR v) = F (π n v))
    (P : ℤ[X])
    (hkill : ∀ (n : ℕ) (x : M), ((r ^ n : ℕ) : ℤ) • x = 0 →
      (aeval F P) x = 0) :
    aeval FR (P.map (algebraMap ℤ R)) = 0 := by
  ext v
  apply hπ
  funext n
  have h := map_aeval_int_apply (π n) FR F (hcoord n) P v
  simpa only [Algebra.algebraMap_self, Polynomial.map_id,
    hkill n _ (htor n v), LinearMap.zero_apply, map_zero] using h

/-- Prime-to-characteristic torsion reduction supplies all coordinate
annihilators. The resulting conclusion is an operator equality on `V`. -/
theorem aeval_eq_zero_of_prime_to_torsion_reduction
    (p r : ℕ) (hp : p.Prime) (hpr : ¬ p ∣ r)
    (ρ : M →+ N) (F : Module.End ℤ M) (G : Module.End ℤ N)
    (hFG : ∀ x, ρ (F x) = G (ρ x))
    (hker : ∀ (m : ℕ), ¬ p ∣ m → ∀ x : M,
      (m : ℤ) • x = 0 → ρ x = 0 → x = 0)
    (P : ℤ[X])
    (hkill : ∀ (n : ℕ) (y : N), ((r ^ n : ℕ) : ℤ) • y = 0 →
      (aeval G P) y = 0)
    (π : ℕ → V →+ M)
    (hπ : Function.Injective (fun v : V => fun n : ℕ => π n v))
    (htor : ∀ (n : ℕ) (v : V), ((r ^ n : ℕ) : ℤ) • π n v = 0)
    (FR : Module.End R V)
    (hcoord : ∀ (n : ℕ) (v : V), π n (FR v) = F (π n v)) :
    aeval FR (P.map (algebraMap ℤ R)) = 0 := by
  apply aeval_eq_zero_of_torsion_coordinates r π hπ htor FR F hcoord P
  intro n x hx
  have hpn : ¬ p ∣ r ^ n := fun h => hpr (hp.dvd_of_dvd_pow h)
  exact aeval_eq_zero_on_torsion_of_reduction ρ F G hFG P (r ^ n)
    (hker _ hpn) (hkill n) x hx

end Coordinates

section ActualTateModule

variable {M N : Type} [AddCommGroup M] [AddCommGroup N]

/-- The coordinatewise Tate action of a monoid element agrees with the
Tate action of its underlying additive endomorphism. In particular, this
identifies a Galois representation with the endomorphism used in descent. -/
theorem tate_rep_eq_rep_toAddMonoidHom
    (r : ℕ) [Fact r.Prime] {G : Type} [Monoid G] [DistribMulAction G M]
    (g : G) :
    TateModule.rep r M G g =
      TateModule.rep r M (AddMonoid.End M) (DistribSMul.toAddMonoidHom M g) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  funext n
  rfl

/-- The actual compatible-sequence Tate module has jointly injective
coordinate projections; no separate injectivity assumption is needed. -/
theorem tate_projections_jointly_injective (r : ℕ) :
    Function.Injective (fun v : TateModule r M => fun n : ℕ => TateModule.proj r M n v) := by
  intro x y h
  apply Subtype.ext
  funext n
  exact congrFun h n

/-- An integer annihilator on the reduced prime-to-characteristic torsion
annihilates the genuine coordinatewise representation on the actual Tate
module over the p-adic integers.

The reduction map is only additive. All coordinate injectivity, torsion
and intertwining properties of `TateModule.rep` are supplied here from its
actual compatible-sequence construction. -/
theorem aeval_rep_eq_zero_of_torsion_reduction
    (p r : ℕ) [Fact r.Prime] (hp : p.Prime) (hpr : p ≠ r)
    (ρ : M →+ N) (f : AddMonoid.End M) (g : AddMonoid.End N)
    (hFG : ∀ x, ρ (f x) = g (ρ x))
    (hker : ∀ (m : ℕ), ¬ p ∣ m → ∀ x : M,
      (m : ℤ) • x = 0 → ρ x = 0 → x = 0)
    (P : ℤ[X])
    (hkill : ∀ (n : ℕ) (y : N), ((r ^ n : ℕ) : ℤ) • y = 0 →
      (aeval g.toIntLinearMap P) y = 0) :
    aeval (TateModule.rep r M (AddMonoid.End M) f)
      (P.map (algebraMap ℤ ℤ_[r])) = 0 := by
  have hnot : ¬ p ∣ r := by
    intro h
    rcases (Nat.dvd_prime (Fact.out : r.Prime)).mp h with h | h
    · exact hp.ne_one h
    · exact hpr h
  apply aeval_eq_zero_of_prime_to_torsion_reduction p r hp hnot
    ρ f.toIntLinearMap g.toIntLinearMap hFG hker P hkill
    (TateModule.proj r M) (tate_projections_jointly_injective r)
    (fun n v => TateModule.torsion v n)
  intro n v
  rfl

end ActualTateModule

end IntervalsTuran.OriginalProof.Section2.HeckeTorsionDescent
