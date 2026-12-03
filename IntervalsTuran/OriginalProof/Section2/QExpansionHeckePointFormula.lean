/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.HeckePointAction
public import IntervalsTuran.OriginalProof.Section2.PrimeModularPolynomial

/-! # The actual algebraic Hecke operator on analytic points

The proved prime modular polynomial supplies the last integrality input in
the fiber calculation. The theorem concerns the original q-expansion field,
its canonical discrete places and its actual pull-push correspondence.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open IntervalsTuran.OriginalProof.Section2
open AlgebraicCurve UpperHalfPlane
open scoped MatrixGroups

namespace ModularCurve.HeckeCorrespondence

theorem divisorHecke_single_pt
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (D : ComplexPlaceDictionaryOf (CohCarrier.GammaH M H) (xHFunctionField M H))
    (ℓ : ℕ) [Fact ℓ.Prime] (τ : ℍ) :
    (∀ (hℓM : ¬ ℓ ∣ M) (ρ : CongruenceSubgroup.Gamma0 M),
      (((ρ : SL(2, ℤ)) 1 1 : ℤ) : ZMod M) = ℓ →
        divisorHecke ℂ M H ℓ (Finsupp.single (D.pt τ) 1) =
          ∑ j ∈ Finset.range ℓ, Finsupp.single (D.pt (ModularForm.heckeMatrix ℓ j • τ)) 1 +
            Finsupp.single (D.pt ((Matrix.SpecialLinearGroup.mapGL ℝ (ρ : SL(2, ℤ)) *
              ModularForm.heckeDiagMatrix ℓ) • τ)) 1) ∧
    (ℓ ∣ M →
      divisorHecke ℂ M H ℓ (Finsupp.single (D.pt τ) 1) =
        ∑ j ∈ Finset.range ℓ, Finsupp.single (D.pt (ModularForm.heckeMatrix ℓ j • τ)) 1) := by
  obtain ⟨data, -, hsymm⟩ := exists_phiIrreducible_evalSymm ℓ
  exact HeckePointAction.divisorHecke_single_of_modularPolynomial M H D ℓ
    (Fact.out : ℓ.Prime) data hsymm τ

/-- At Gamma0 level and a good prime, the extra lift acts trivially on the
actual point, giving the literal p+1 determinant-p representatives. -/
theorem divisorHecke_single_pt_top
    (M : ℕ) [NeZero M] (p : ℕ) [Fact p.Prime] (hMp : p.Coprime M)
    (D : ComplexPlaceDictionaryOf (CohCarrier.GammaH M ⊤) (xHFunctionField M ⊤))
    (τ : ℍ) :
    divisorHecke ℂ M ⊤ p (Finsupp.single (D.pt τ) 1) =
      ∑ j ∈ Finset.range p, Finsupp.single (D.pt (ModularForm.heckeMatrix p j • τ)) 1 +
        Finsupp.single (D.pt (ModularForm.heckeDiagMatrix p • τ)) 1 := by
  have hpM : ¬ p ∣ M := (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).mp hMp
  let ρ := HeckePointCosets.gPrime M p
  have hρ : (ρ : SL(2, ℤ)) ∈ CohCarrier.GammaH M ⊤ := by
    simpa only [CohCarrier.GammaH_top] using ρ.property
  have hρpt : D.pt ((Matrix.SpecialLinearGroup.mapGL ℝ (ρ : SL(2, ℤ)) *
        ModularForm.heckeDiagMatrix p) • τ) = D.pt (ModularForm.heckeDiagMatrix p • τ) := by
    rw [mul_smul]
    exact D.pt_smul_of_mem hρ _
  exact ((divisorHecke_single_pt M ⊤ D p τ).1 hpM ρ
    (HeckePointCosets.gPrime_apply_11_mod M p hpM)).trans
      (congrArg (fun v =>
        (∑ j ∈ Finset.range p, Finsupp.single (D.pt (ModularForm.heckeMatrix p j • τ)) 1) +
          Finsupp.single v (1 : ℤ)) hρpt)

end ModularCurve.HeckeCorrespondence
