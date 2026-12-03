/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.PadicResultantDivisibility
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

open Polynomial
open IntervalsTuran.OriginalProof.Section2.TateModuleCharpolyFromKernelCounts.Source

namespace IntervalsTuran.OriginalProof.Section2.TateAnnihilatorFromKernelBounds

variable {p : ℕ} [Fact p.Prime] {M : Type} [AddCommGroup M] {r : ℕ}

/-- Kernel upper bounds give the correctly oriented resultant norm inequality.
The zero-resultant case needs no information about its kernel. -/
theorem norm_resultant_le_charpoly
    (hcard : ∀ n : ℕ, Nat.card (Submodule.torsionBy ℤ M ((p ^ n : ℕ) : ℤ)) = (p ^ n) ^ r)
    (α : M →+ M) (P : ℤ[X]) (hP : P.Monic)
    (hker : ∀ G : ℤ[X], G.Monic → G.resultant P ≠ 0 →
      Finite (AddCommGroup.primaryComponent
        (aeval (R := ℤ) α.toIntLinearMap G).toAddMonoidHom.ker p) ∧
      Nat.card (AddCommGroup.primaryComponent
        (aeval (R := ℤ) α.toIntLinearMap G).toAddMonoidHom.ker p) ≤
        p ^ ((G.resultant P).natAbs.factorization p))
    (b : Module.Basis (Fin r) ℤ_[p] (TateModule p M)) (G : ℤ[X]) (hG : G.Monic) :
    ‖resultant (G.map (Int.castRingHom ℤ_[p])) (P.map (Int.castRingHom ℤ_[p]))‖ ≤
      ‖resultant (G.map (Int.castRingHom ℤ_[p]))
        (LinearMap.toMatrix b b (TateModule.rep p M (Module.End ℤ M) α.toIntLinearMap)).charpoly‖ := by
  classical
  set A := TateModule.rep p M (Module.End ℤ M) α.toIntLinearMap with hA
  set B := LinearMap.toMatrix b b A with hB
  set Ĝ := G.map (Int.castRingHom ℤ_[p]) with hĜ
  set β : M →+ M := (aeval (R := ℤ) α.toIntLinearMap G).toAddMonoidHom with hβ
  have hβlin : β.toIntLinearMap = aeval (R := ℤ) α.toIntLinearMap G :=
    LinearMap.ext fun _ => rfl
  set d := LinearMap.det (TateModule.rep p M (Module.End ℤ M) β.toIntLinearMap) with hd
  have hrepβ : TateModule.rep p M (Module.End ℤ M) β.toIntLinearMap = aeval A Ĝ := by
    rw [hβlin, P2mKerCharpoly.rep_aeval]
  have hmat : LinearMap.toMatrix b b (aeval A Ĝ) = aeval B Ĝ := by
    have hh := Polynomial.aeval_algHom_apply
      ((LinearMap.toMatrixAlgEquiv b).toAlgHom :
        Module.End ℤ_[p] (TateModule p M) →ₐ[ℤ_[p]] Matrix (Fin r) (Fin r) ℤ_[p]) A Ĝ
    exact hh.symm
  have hdres : d = (-1) ^ (r * Ĝ.natDegree) * resultant Ĝ B.charpoly := by
    rw [hd, hrepβ, ← LinearMap.det_toMatrix b, hmat,
      P2mKerCharpoly.det_aeval_eq B Ĝ (hG.map _)]
  have hnormd : ‖d‖ = ‖resultant Ĝ B.charpoly‖ := by
    rw [hdres, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have hresP : resultant Ĝ (P.map (Int.castRingHom ℤ_[p])) = ((G.resultant P : ℤ) : ℤ_[p]) := by
    show resultant Ĝ (P.map (Int.castRingHom ℤ_[p])) Ĝ.natDegree
      (P.map (Int.castRingHom ℤ_[p])).natDegree = _
    rw [hĜ, hG.natDegree_map, hP.natDegree_map, resultant_map_map, eq_intCast]
  rw [← hnormd, hresP]
  by_cases hres : G.resultant P = 0
  · rw [hres, Int.cast_zero, norm_zero]
    exact norm_nonneg d
  obtain ⟨hfin, hbound⟩ := hker G hG hres
  have hd0 : d ≠ 0 := by
    intro hd0
    exact P2mKerCharpoly.not_finite_primaryComponent_of_det_eq_zero b β hd0 hfin
  have hcardk := TateModule.natCard_primaryComponent_ker_eq_pow_valuation_det p r hcard β hd0
  rw [hcardk] at hbound
  have hval : d.valuation ≤ (G.resultant P).natAbs.factorization p :=
    (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp hbound
  rw [PadicInt.norm_eq_zpow_neg_valuation hd0, P2mKerCharpoly.norm_intCast_eq _ hres]
  apply zpow_le_zpow_right₀
  · exact_mod_cast (Fact.out : p.Prime).one_lt.le
  · exact neg_le_neg (by exact_mod_cast hval)

/-- The characteristic polynomial divides any monic integer polynomial
whose primary kernel counts bound those of the original endomorphism. -/
theorem charpoly_dvd_of_primary_kernel_bounds
    (hcard : ∀ n : ℕ, Nat.card (Submodule.torsionBy ℤ M ((p ^ n : ℕ) : ℤ)) = (p ^ n) ^ r)
    (α : M →+ M) (P : ℤ[X]) (hP : P.Monic)
    (hker : ∀ G : ℤ[X], G.Monic → G.resultant P ≠ 0 →
      Finite (AddCommGroup.primaryComponent
        (aeval (R := ℤ) α.toIntLinearMap G).toAddMonoidHom.ker p) ∧
      Nat.card (AddCommGroup.primaryComponent
        (aeval (R := ℤ) α.toIntLinearMap G).toAddMonoidHom.ker p) ≤
        p ^ ((G.resultant P).natAbs.factorization p))
    (b : Module.Basis (Fin r) ℤ_[p] (TateModule p M)) :
    (LinearMap.toMatrix b b (TateModule.rep p M (Module.End ℤ M) α.toIntLinearMap)).charpoly ∣
      P.map (Int.castRingHom ℤ_[p]) :=
  PadicResultantDivisibility.dvd_of_forall_norm_resultant_le _ _
    (Matrix.charpoly_monic _) (hP.map _)
    (norm_resultant_le_charpoly hcard α P hP hker b)

/-- A one-sided comparison of finite primary kernels proves annihilation on
the actual compatible-sequence Tate module, without a residual rank theorem. -/
theorem aeval_rep_eq_zero_of_primary_kernel_bounds
    (hcard : ∀ n : ℕ, Nat.card (Submodule.torsionBy ℤ M ((p ^ n : ℕ) : ℤ)) = (p ^ n) ^ r)
    (α : M →+ M) (P : ℤ[X]) (hP : P.Monic)
    (hker : ∀ G : ℤ[X], G.Monic → G.resultant P ≠ 0 →
      Finite (AddCommGroup.primaryComponent
        (aeval (R := ℤ) α.toIntLinearMap G).toAddMonoidHom.ker p) ∧
      Nat.card (AddCommGroup.primaryComponent
        (aeval (R := ℤ) α.toIntLinearMap G).toAddMonoidHom.ker p) ≤
        p ^ ((G.resultant P).natAbs.factorization p))
    (b : Module.Basis (Fin r) ℤ_[p] (TateModule p M)) :
    aeval (TateModule.rep p M (Module.End ℤ M) α.toIntLinearMap)
      (P.map (Int.castRingHom ℤ_[p])) = 0 := by
  letI : Module.Free ℤ_[p] (TateModule p M) := Module.Free.of_basis b
  letI : Module.Finite ℤ_[p] (TateModule p M) := Module.Finite.of_basis b
  have hdiv := charpoly_dvd_of_primary_kernel_bounds hcard α P hP hker b
  rw [LinearMap.charpoly_toMatrix] at hdiv
  exact aeval_eq_zero_of_dvd_aeval_eq_zero hdiv (LinearMap.aeval_self_charpoly _)

end IntervalsTuran.OriginalProof.Section2.TateAnnihilatorFromKernelBounds

#print axioms IntervalsTuran.OriginalProof.Section2.TateAnnihilatorFromKernelBounds.charpoly_dvd_of_primary_kernel_bounds
#print axioms IntervalsTuran.OriginalProof.Section2.TateAnnihilatorFromKernelBounds.aeval_rep_eq_zero_of_primary_kernel_bounds
