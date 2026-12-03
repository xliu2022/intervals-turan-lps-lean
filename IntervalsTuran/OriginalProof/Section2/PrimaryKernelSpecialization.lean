/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.TateAnnihilatorFromKernelBounds

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

open Polynomial

namespace IntervalsTuran.OriginalProof.Section2.PrimaryKernelSpecialization

variable {M N : Type} [AddCommGroup M] [AddCommGroup N]
variable (p : ℕ) (f : M →+ N) (α : M →+ M) (β : N →+ N)

theorem injOn_primary_of_injOn_torsion
    (hf : ∀ n : ℕ, Set.InjOn f {x : M | p ^ n • x = 0}) :
    Set.InjOn f (AddCommGroup.primaryComponent M p) := by
  intro x hx y hy hxy
  obtain ⟨n, hn⟩ := AddCommGroup.mem_primaryComponent.mp hx
  obtain ⟨m, hm⟩ := AddCommGroup.mem_primaryComponent.mp hy
  apply hf (n + m) ?_ ?_ hxy
  · change p ^ (n + m) • x = 0
    rw [pow_add, mul_nsmul, hn, smul_zero]
  · change p ^ (n + m) • y = 0
    rw [pow_add, mul_comm, mul_nsmul, hm, smul_zero]

/-- Polynomial actions intertwine on each torsion layer as soon as the
endomorphisms intertwine on that layer. Global intertwining is not needed. -/
theorem map_aeval_of_torsion
    (hcomm : ∀ n : ℕ, ∀ x : M, p ^ n • x = 0 → f (α x) = β (f x))
    (G : ℤ[X]) (n : ℕ) (x : M) (hx : p ^ n • x = 0) :
    f ((aeval α.toIntLinearMap G) x) = (aeval β.toIntLinearMap G) (f x) := by
  have hpow : ∀ k : ℕ,
      f ((α.toIntLinearMap ^ k) x) = (β.toIntLinearMap ^ k) (f x) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
      have ht : p ^ n • ((α.toIntLinearMap ^ k) x) = 0 := by
        rw [← map_nsmul, hx, map_zero]
      exact (hcomm n _ ht).trans (congrArg β ih)
  induction G using Polynomial.induction_on' with
  | add G H ihG ihH =>
    simp only [map_add, LinearMap.add_apply, ihG, ihH]
  | monomial k a =>
    simp only [aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply,
      map_zsmul, hpow]

/-- The original torsion specialization restricts to the primary kernel of
every integer polynomial in the endomorphism. -/
def primaryKernelMap
    (hcomm : ∀ n : ℕ, ∀ x : M, p ^ n • x = 0 → f (α x) = β (f x)) (G : ℤ[X]) :
    AddCommGroup.primaryComponent (aeval α.toIntLinearMap G).toAddMonoidHom.ker p →
      AddCommGroup.primaryComponent (aeval β.toIntLinearMap G).toAddMonoidHom.ker p := by
  intro x
  let n := (AddCommGroup.mem_primaryComponent.mp x.2).choose
  have hn : p ^ n • x.val = 0 := (AddCommGroup.mem_primaryComponent.mp x.2).choose_spec
  have hxn : p ^ n • ((x.val : (aeval α.toIntLinearMap G).toAddMonoidHom.ker) : M) = 0 :=
    congrArg Subtype.val hn
  have hxker : (aeval α.toIntLinearMap G) (x.val : M) = 0 := x.val.2
  have hfker : f (x.val : M) ∈ (aeval β.toIntLinearMap G).toAddMonoidHom.ker := by
    change (aeval β.toIntLinearMap G) (f (x.val : M)) = 0
    rw [← map_aeval_of_torsion p f α β hcomm G n _ hxn, hxker, map_zero]
  refine ⟨⟨f (x.val : M), hfker⟩, ?_⟩
  apply AddCommGroup.mem_primaryComponent.mpr
  refine ⟨n, Subtype.ext ?_⟩
  change p ^ n • f (x.val : M) = 0
  rw [← map_nsmul, hxn, map_zero]

theorem primaryKernelMap_injective
    (hf : ∀ n : ℕ, Set.InjOn f {x : M | p ^ n • x = 0})
    (hcomm : ∀ n : ℕ, ∀ x : M, p ^ n • x = 0 → f (α x) = β (f x)) (G : ℤ[X]) :
    Function.Injective (primaryKernelMap p f α β hcomm G) := by
  intro x y hxy
  apply Subtype.ext
  apply Subtype.ext
  apply injOn_primary_of_injOn_torsion p f hf
  · obtain ⟨n, hn⟩ := AddCommGroup.mem_primaryComponent.mp x.2
    exact AddCommGroup.mem_primaryComponent.mpr ⟨n, congrArg Subtype.val hn⟩
  · obtain ⟨n, hn⟩ := AddCommGroup.mem_primaryComponent.mp y.2
    exact AddCommGroup.mem_primaryComponent.mpr ⟨n, congrArg Subtype.val hn⟩
  · exact congrArg (fun z => ((z.val : (aeval β.toIntLinearMap G).toAddMonoidHom.ker) : N)) hxy

/-- Finiteness and the exact count on the residual primary kernel supply the
finite upper bound on the source kernel required by the Tate determinant. -/
theorem finite_and_card_le_of_residual_kernel
    (hf : ∀ n : ℕ, Set.InjOn f {x : M | p ^ n • x = 0})
    (hcomm : ∀ n : ℕ, ∀ x : M, p ^ n • x = 0 → f (α x) = β (f x))
    (G : ℤ[X]) [Finite (AddCommGroup.primaryComponent
      (aeval β.toIntLinearMap G).toAddMonoidHom.ker p)] :
    Finite (AddCommGroup.primaryComponent
      (aeval α.toIntLinearMap G).toAddMonoidHom.ker p) ∧
    Nat.card (AddCommGroup.primaryComponent
      (aeval α.toIntLinearMap G).toAddMonoidHom.ker p) ≤
      Nat.card (AddCommGroup.primaryComponent
        (aeval β.toIntLinearMap G).toAddMonoidHom.ker p) := by
  let g := primaryKernelMap p f α β hcomm G
  have hg : Function.Injective g := primaryKernelMap_injective p f α β hf hcomm G
  exact ⟨Finite.of_injective g hg, Nat.card_le_card_of_injective g hg⟩

end IntervalsTuran.OriginalProof.Section2.PrimaryKernelSpecialization

#print axioms IntervalsTuran.OriginalProof.Section2.PrimaryKernelSpecialization.map_aeval_of_torsion
#print axioms IntervalsTuran.OriginalProof.Section2.PrimaryKernelSpecialization.finite_and_card_le_of_residual_kernel
