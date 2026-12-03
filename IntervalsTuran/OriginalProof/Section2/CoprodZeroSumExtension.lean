/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu

Ported from TianyiPeng/fermats-last-theorem, fixed commit
9e5f05a13048588eeef806e16f4cb2161801bc8a. Complete source, original attribution,
licenses and the exact adaptation are retained in
external-audit/adapter-v0.9/coprod-zero-sum-extension/.
-/
module

public import IntervalsTuran.OriginalProof.Section2.CoprodCuspEvaluation
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Int.Cast.Lemmas

/-!
# Extend every zero-sum cusp assignment to an actual character

For a finite-index subgroup of C2 * C3 and an arbitrary additive
commutative target, construct a group character with all prescribed
cusp values whenever their finite sum vanishes. The construction uses
the actual integral edge characters proved in the preceding modules.
No torsion-free target, Kurosh basis, or PSL2(Z) comparison is required.
Transport to SL2(Z) and the parabolic rank inequality remain later steps.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Subgroup Monoid Monoid.CoprodI MulAction

noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.BassSerreCusp

open scoped IntervalsTuran.OriginalProof.Section2.BassSerreCusp

theorem engine (H : Subgroup Gp) [H.FiniteIndex] (R : Type*) [AddCommGroup R]
    (a : Cu H → R) (ha : ∑ᶠ c, a c = 0) :
    ∃ φ : Additive H →+ R, ∀ g : Gp, φ (Additive.ofMul (genAt H g)) = a (cusp H (g : X H)) := by
  classical
  haveI : Fintype (Cu H) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype] at ha
  have c₀ : Cu H := cusp H ((1 : Gp) : X H)

  have hreal : ∀ c : Cu H, ∃ φ : Additive H →+ ℤ,
      ∀ g : Gp, φ (Additive.ofMul (genAt H g))
        = (Pi.single c 1 - Pi.single c₀ 1 : Cu H → ℤ) (cusp H (g : X H)) :=
    fun c => exists_addChar_of_mem_span H (single_sub_single_mem_span_cuspDiffAt H c₀ c)
  choose φ hφ using hreal
  refine ⟨∑ c, (zmultiplesHom R (a c)).comp (φ c), fun g => ?_⟩
  rw [AddMonoidHom.finsetSum_apply]
  have hterm : ∀ c, ((zmultiplesHom R (a c)).comp (φ c)) (Additive.ofMul (genAt H g))
      = (if cusp H (g : X H) = c then a c else 0)
        - (if cusp H (g : X H) = c₀ then a c else 0) := by
    intro c
    rw [AddMonoidHom.comp_apply, hφ, zmultiplesHom_apply, Pi.sub_apply, Pi.single_apply,
      Pi.single_apply, sub_smul, ite_smul, ite_smul, one_smul, zero_smul]
  rw [Finset.sum_congr rfl fun c _ => hterm c, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    if_pos (Finset.mem_univ _)]
  by_cases h : cusp H (g : X H) = c₀
  · have h2 : (∑ c, if cusp H (g : X H) = c₀ then a c else 0) = ∑ c, a c :=
      Finset.sum_congr rfl fun c _ => if_pos h
    rw [h2, ha, sub_zero]
  · have h2 : (∑ c, if cusp H (g : X H) = c₀ then a c else 0) = 0 :=
      Finset.sum_eq_zero fun c _ => if_neg h
    rw [h2, sub_zero]

end IntervalsTuran.OriginalProof.Section2.BassSerreCusp

namespace IntervalsTuran.OriginalProof.Section2.CoprodZeroSumExtension

theorem exists_addMonoidHom_conj_pow_minimalPeriod_eq_of_finsum_eq_zero
    (t : Monoid.CoprodI (fun i : Fin 2 => Multiplicative (ZMod (i.val + 2))))
    (ht : t = Monoid.CoprodI.of (M := fun i : Fin 2 => Multiplicative (ZMod (i.val + 2))) (i := 0)
                (Multiplicative.ofAdd 1) *
              Monoid.CoprodI.of (M := fun i : Fin 2 => Multiplicative (ZMod (i.val + 2))) (i := 1)
                (Multiplicative.ofAdd 1))
    (H : Subgroup (Monoid.CoprodI (fun i : Fin 2 => Multiplicative (ZMod (i.val + 2)))))
    [H.FiniteIndex] (R : Type) [AddCommGroup R]
    (a : MulAction.orbitRel.Quotient (Subgroup.zpowers t)
          (Monoid.CoprodI (fun i : Fin 2 => Multiplicative (ZMod (i.val + 2))) ⧸ H) → R)
    (ha : ∑ᶠ c, a c = 0) :
    ∃ φ : Additive H →+ R,
      ∀ (g : Monoid.CoprodI (fun i : Fin 2 => Multiplicative (ZMod (i.val + 2))))
        (hg : g⁻¹ * t ^ Function.minimalPeriod (fun x => t • x)
                (g : Monoid.CoprodI (fun i : Fin 2 => Multiplicative (ZMod (i.val + 2))) ⧸ H) * g ∈ H),
        φ (Additive.ofMul ⟨_, hg⟩)
          = a (Quotient.mk (MulAction.orbitRel (Subgroup.zpowers t) _)
              (g : Monoid.CoprodI (fun i : Fin 2 => Multiplicative (ZMod (i.val + 2))) ⧸ H)) := by
  subst ht
  obtain ⟨φ, hφ⟩ := BassSerreCusp.engine H R a ha
  exact ⟨φ, fun g hg => hφ g⟩

end IntervalsTuran.OriginalProof.Section2.CoprodZeroSumExtension
