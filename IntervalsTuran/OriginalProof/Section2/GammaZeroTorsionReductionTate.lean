/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
-/
module
public import IntervalsTuran.OriginalProof.Section2.GammaZeroTorsionReduction
public import IntervalsTuran.OriginalProof.Section2.TateTorusComparison

/-! # Injectivity of actual Gamma-zero specialization on Tate modules -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000

open IntervalsTuran.OriginalProof.Section2
open IntervalsTuran.OriginalProof.Section2.AlgebraicCurve
open IntervalsTuran.OriginalProof.Section2.TateTorusComparison

namespace ModularCurve.GammaZeroGoodReduction

local notation "Qb" => AlgebraicClosure ℚ
variable (A : ValuationSubring Qb) (M : ℕ) [NeZero M]
local notation "Γ" => CongruenceSubgroup.Gamma0 M
local notation "kk" => IsLocalRing.ResidueField A
local notation "FF" => laurentBaseChange Qb (qExpFunctionFieldC ℚ Γ)
local notation "Fb" => qExpFunctionFieldC kk Γ

local instance originalTateAlgebra : Algebra Qb FF :=
  (laurentBaseChange Qb (qExpFunctionFieldC ℚ Γ)).toSubalgebra.algebra

theorem reduction_tateMap_injective
    (p : ℕ) [Fact p.Prime] [CharP kk p]
    (hp : 5 ≤ p) (hpM : ¬ p ∣ M) (h4M : 4 ∣ M)
    (h : ReductionInputsQExpModL A Γ)
    (q : ℕ) [Fact q.Prime] (hq : (q : kk) ≠ 0) :
    Function.Injective (tateMap q (reductionQExpModL A Γ h)) := by
  intro x y hxy
  apply Subtype.ext
  funext n
  apply reduction_injOn_torsion A M p hp hpM h4M h (q ^ n)
    (by simpa only [Nat.cast_pow] using pow_ne_zero n hq)
  · change q ^ n • ((x : ℕ → Pic0 Qb FF) n) = 0
    rw [← Nat.cast_smul_eq_nsmul ℤ]
    exact TateModule.torsion x n
  · change q ^ n • ((y : ℕ → Pic0 Qb FF) n) = 0
    rw [← Nat.cast_smul_eq_nsmul ℤ]
    exact TateModule.torsion y n
  · exact congrArg (fun z : TateModule q (Pic0 kk Fb) => (z : ℕ → Pic0 kk Fb) n) hxy

theorem canonical_reduction_tateMap_injective
    (p : ℕ) [Fact p.Prime] [CharP kk p]
    (hp : 5 ≤ p) (hpM : ¬ p ∣ M) (h4M : 4 ∣ M)
    (q : ℕ) [Fact q.Prime] (hq : (q : kk) ≠ 0) :
    Function.Injective
      (tateMap q (reductionQExpModL A Γ (reductionInputs A M p hp hpM h4M))) :=
  reduction_tateMap_injective A M p hp hpM h4M (reductionInputs A M p hp hpM h4M) q hq

end ModularCurve.GammaZeroGoodReduction
