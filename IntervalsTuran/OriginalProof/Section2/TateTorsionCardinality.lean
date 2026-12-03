/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.TateTorusComparison
public import IntervalsTuran.OriginalProof.Section2.TateModulePrimaryKernelDeterminant

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.TateTorsionCardinality

open TateModule Submodule
open TateModulePrimaryKernelDeterminant.Source.PDAux2K3

variable {p : ℕ} [Fact p.Prime]

/-- A finite Tate basis gives each torsion-layer cardinality when projection
onto that layer is surjective. This direction needs no prior torsion count. -/
theorem natCard_torsionBy_of_basis_and_projection
    {M : Type} [AddCommGroup M] {r : ℕ}
    (b : Module.Basis (Fin r) ℤ_[p] (TateModule p M))
    (hsurj : ∀ n : ℕ, ∀ y ∈ torsionBy ℤ M ((p ^ n : ℕ) : ℤ),
      ∃ x : TateModule p M, proj p M n x = y) (n : ℕ) :
    Nat.card (torsionBy ℤ M ((p ^ n : ℕ) : ℤ)) = (p ^ n) ^ r := by
  have hrange : (proj p M n).range =
      (torsionBy ℤ M ((p ^ n : ℕ) : ℤ)).toAddSubgroup := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact proj_mem_torsionBy n x
    · exact hsurj n y
  have hker : (proj p M n).ker =
      ((IsLocalRing.maximalIdeal ℤ_[p] ^ n) •
        (⊤ : Submodule ℤ_[p] (TateModule p M))).toAddSubgroup := by
    ext x
    rw [AddMonoidHom.mem_ker, proj_eq_zero_iff]
    rfl
  have hcard_range : Nat.card (proj p M n).range = (p ^ n) ^ r := by
    have e := (QuotientAddGroup.quotientKerEquivRange (proj p M n)).toEquiv
    rw [← Nat.card_congr e, hker]
    have e2 : (TateModule p M ⧸ ((IsLocalRing.maximalIdeal ℤ_[p] ^ n) •
          (⊤ : Submodule ℤ_[p] (TateModule p M))).toAddSubgroup) ≃
        (TateModule p M ⧸ ((IsLocalRing.maximalIdeal ℤ_[p] ^ n) •
          (⊤ : Submodule ℤ_[p] (TateModule p M)))) :=
      (QuotientAddGroup.quotientAddEquivOfEq rfl).toEquiv
    rw [Nat.card_congr e2]
    exact natCard_tate_quot_pn b n
  rw [hrange] at hcard_range
  exact hcard_range

section Torus

variable (K : Type) [Field K] [CharZero K]
variable {V : Type} [AddCommGroup V] [Module K V] (Λ : Submodule ℤ V)

include K in
/-- Division in the ambient characteristic-zero vector space supplies
a compatible Tate sequence above every torsion point of the quotient. -/
theorem exists_proj_eq_torus (n : ℕ) (y : V ⧸ Λ)
    (hy : y ∈ torsionBy ℤ (V ⧸ Λ) ((p ^ n : ℕ) : ℤ)) :
    ∃ x : TateModule p (V ⧸ Λ), proj p (V ⧸ Λ) n x = y := by
  obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective Λ y
  have hΛ : (((p ^ n : ℕ) : ℤ) • v) ∈ Λ := by
    rw [← Submodule.Quotient.mk_eq_zero]
    change Submodule.mkQ Λ (((p ^ n : ℕ) : ℤ) • v) = 0
    rw [map_zsmul, Submodule.mkQ_apply, hv]
    simpa only [mem_torsionBy_iff] using hy
  refine ⟨TateTorusComparison.iota K p Λ ⟨_, hΛ⟩, ?_⟩
  change TateTorusComparison.divLevel K p Λ n (((p ^ n : ℕ) : ℤ) • v) = y
  rw [TateTorusComparison.divLevel_natCast_pow_smul, hv]

include K in
/-- Torsion coverage by an injective period map transfers projection
surjectivity back to the original algebraic group. -/
theorem exists_proj_eq_of_periodMap
    {M : Type} [AddCommGroup M] (f : M →+ V ⧸ Λ) (hf : Function.Injective f)
    (hcover : ∀ y : V ⧸ Λ, IsOfFinAddOrder y → y ∈ f.range)
    (n : ℕ) (y : M) (hy : y ∈ torsionBy ℤ M ((p ^ n : ℕ) : ℤ)) :
    ∃ x : TateModule p M, proj p M n x = y := by
  have hfy : f y ∈ torsionBy ℤ (V ⧸ Λ) ((p ^ n : ℕ) : ℤ) := by
    rw [mem_torsionBy_iff] at hy ⊢
    rw [← map_zsmul, hy, map_zero]
  obtain ⟨z, hz⟩ := exists_proj_eq_torus K Λ n (f y) hfy
  let e := TateTorusComparison.tateEquivOfInjective (p := p) f hf hcover
  refine ⟨e.symm z, hf ?_⟩
  calc
    f (proj p M n (e.symm z)) = proj p (V ⧸ Λ) n (e (e.symm z)) := rfl
    _ = proj p (V ⧸ Λ) n z := by rw [e.apply_symm_apply]
    _ = f y := hz

end Torus

end IntervalsTuran.OriginalProof.Section2.TateTorsionCardinality

#print axioms IntervalsTuran.OriginalProof.Section2.TateTorsionCardinality.natCard_torsionBy_of_basis_and_projection
#print axioms IntervalsTuran.OriginalProof.Section2.TateTorsionCardinality.exists_proj_eq_of_periodMap
