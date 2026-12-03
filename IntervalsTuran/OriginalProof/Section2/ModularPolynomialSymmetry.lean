/-
Complete proof adapted from TianyiPeng/fermats-last-theorem at
9e5f05a13048588eeef806e16f4cb2161801bc8a. Exact source bytes and
Git blob identity are retained in verification/resume-work/arithmetic/upstream.
-/
module

public import IntervalsTuran.OriginalProof.Section2.ModularPolynomialPoleBounds
public import IntervalsTuran.OriginalProof.Section2.ModularPolynomialConjugateCoefficients
public import IntervalsTuran.OriginalProof.Section2.ModularPolynomialIrreducibility
public import IntervalsTuran.OriginalProof.Section2.ModularPolynomialSplitting
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic

@[expose] public section
namespace ModularCurve
end ModularCurve
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
namespace IntervalsTuran.OriginalProof.Section2.ModularPolynomialSymmetry.Source.ModularCurve
end IntervalsTuran.OriginalProof.Section2.ModularPolynomialSymmetry.Source.ModularCurve
namespace IntervalsTuran.OriginalProof.Section2.ModularPolynomialSymmetry.Source
open _root_.ModularCurve

noncomputable section

open Polynomial

namespace ModularCurve
export _root_.ModularCurve (qExpand qExpand_coeff_mul dedekindPsi evalAtJ ModularPolynomialData EvalSymm coeffEmb coeffEmb_coeff dedekindPsi_prime)
open _root_.ModularCurve
namespace PhiGen
export _root_.ModularCurve.PhiGen (conj phiProd PhiGenDescends phiProd_conj_coeff_zero_lead phiProd_conj_coeff_eq_zero_of_le splits_of_coeff_evalAtJ_eq evalSymm_of_splits)
open _root_.ModularCurve.PhiGen

section Seam

variable {K : Type*} [Field K] [Algebra ℚ K] {ℓ : ℕ} [hℓ : Fact (Nat.Prime ℓ)] {ζ : Kˣ}
variable {c : ℕ → LaurentSeries ℚ}

namespace PhiGenDescends export _root_.ModularCurve.PhiGen.PhiGenDescends (poleOrderLE) end PhiGenDescends
namespace PhiGenDescends
open scoped ModularCurve.PhiGen.PhiGenDescends in

private theorem _root_.ModularCurve.PhiGen.PhiGenDescends.coeff_phiProd_coeff (hc : PhiGenDescends ℓ ζ c) (k : ℕ) (m : ℤ) :
    ((phiProd ℓ (conj ℓ ζ)).coeff k).coeff ((ℓ : ℤ) * m) = algebraMap ℚ K ((c k).coeff m) := by
  rw [hc k, coeffEmb_coeff, qExpand_coeff_mul]

end PhiGenDescends
export _root_.ModularCurve.PhiGen (PhiGenDescends.coeff_phiProd_coeff)
namespace PhiGenDescends
open scoped ModularCurve.PhiGen.PhiGenDescends in

private theorem _root_.ModularCurve.PhiGen.PhiGenDescends.c_zero_coeff_lead (hc : PhiGenDescends ℓ ζ c)
    (hζ : IsPrimitiveRoot (ζ : K) ℓ) :
    (c 0).coeff (-((ℓ + 1 : ℕ) : ℤ)) = 1 := by
  refine (algebraMap ℚ K).injective ?_
  rw [← hc.coeff_phiProd_coeff 0 (-((ℓ + 1 : ℕ) : ℤ)), map_one]
  have hidx : (ℓ : ℤ) * (-((ℓ + 1 : ℕ) : ℤ)) = -((ℓ * ℓ + ℓ : ℕ) : ℤ) := by push_cast; ring
  rw [hidx]
  exact phiProd_conj_coeff_zero_lead ℓ ζ hζ

end PhiGenDescends
export _root_.ModularCurve.PhiGen (PhiGenDescends.c_zero_coeff_lead)
namespace PhiGenDescends
open scoped ModularCurve.PhiGen.PhiGenDescends in

private theorem _root_.ModularCurve.PhiGen.PhiGenDescends.c_coeff_eq_zero_of_ne_zero (hc : PhiGenDescends ℓ ζ c)
    (k : ℕ) (hk : k ≠ 0) (m : ℕ) (hm : ℓ + 1 ≤ m) :
    (c k).coeff (-(m : ℤ)) = 0 := by
  refine (algebraMap ℚ K).injective ?_
  rw [← hc.coeff_phiProd_coeff k (-(m : ℤ)), map_zero]
  have hidx : (ℓ : ℤ) * (-(m : ℤ)) = -((ℓ * m : ℕ) : ℤ) := by push_cast; ring
  rw [hidx]
  exact phiProd_conj_coeff_eq_zero_of_le ℓ ζ k hk (ℓ * m) (by nlinarith [hℓ.out.two_le])

end PhiGenDescends
export _root_.ModularCurve.PhiGen (PhiGenDescends.c_coeff_eq_zero_of_ne_zero)
namespace PhiGenDescends
open scoped ModularCurve.PhiGen.PhiGenDescends in

private theorem _root_.ModularCurve.PhiGen.PhiGenDescends.c_zero_coeff_eq_zero_of_lt (hc : PhiGenDescends ℓ ζ c)
    (m : ℕ) (hm : ℓ + 1 < m) :
    (c 0).coeff (-(m : ℤ)) = 0 :=
  hc.poleOrderLE 0 (-(m : ℤ)) (by push_cast; omega)

end PhiGenDescends
export _root_.ModularCurve.PhiGen (PhiGenDescends.c_zero_coeff_eq_zero_of_lt)
end Seam

section Symmetry

variable {K : Type*} [Field K] [Algebra ℚ K] {ℓ : ℕ} [hℓ : Fact (Nat.Prime ℓ)] {ζ : Kˣ}
variable {c : ℕ → LaurentSeries ℚ}

private theorem evalSymm_of_coeff_evalAtJ_eq (hζ : IsPrimitiveRoot (ζ : K) ℓ)
    (hc : PhiGenDescends ℓ ζ c) (data : ModularPolynomialData ℓ)
    (hcoeff : ∀ k, evalAtJ (data.Φ.coeff k) = c k) :
    EvalSymm data.Φ := by

  have hsplit : data.Φ.map (((coeffEmb K).comp (qExpand ℚ ℓ)).comp evalAtJ) = phiProd ℓ (conj ℓ ζ) :=
    splits_of_coeff_evalAtJ_eq ζ hc data hcoeff

  have h0top : (evalAtJ (data.Φ.coeff 0)).coeff (-((dedekindPsi ℓ : ℕ) : ℤ)) = 1 := by
    rw [hcoeff 0, dedekindPsi_prime ℓ]
    exact hc.c_zero_coeff_lead hζ
  have h0le : ∀ m : ℕ, dedekindPsi ℓ < m →
      (evalAtJ (data.Φ.coeff 0)).coeff (-(m : ℤ)) = 0 := by
    intro m hm
    rw [hcoeff 0]
    exact hc.c_zero_coeff_eq_zero_of_lt m (by rwa [dedekindPsi_prime ℓ] at hm)
  have hk : ∀ k, k ≠ 0 → ∀ m : ℕ, dedekindPsi ℓ ≤ m →
      (evalAtJ (data.Φ.coeff k)).coeff (-(m : ℤ)) = 0 := by
    intro k hk0 m hm
    rw [hcoeff k]
    exact hc.c_coeff_eq_zero_of_ne_zero k hk0 m (by rwa [dedekindPsi_prime ℓ] at hm)

  obtain ⟨hTmonic, hTdeg⟩ := data.transposeToAdjoin_monic_of_qExpansion h0top h0le hk

  exact evalSymm_of_splits ℓ ζ hζ data hsplit hTmonic hTdeg.le

end Symmetry

end PhiGen
end ModularCurve

end

open _root_.ModularCurve _root_.IntervalsTuran.OriginalProof.Section2.ModularPolynomialSymmetry.Source.ModularCurve _root_.ModularCurve.PhiGen _root_.IntervalsTuran.OriginalProof.Section2.ModularPolynomialSymmetry.Source.ModularCurve.PhiGen in

theorem sourceTheorem {K : Type*} [Field K] [Algebra ℚ K] {ℓ : ℕ} [hℓ : Fact (Nat.Prime ℓ)] {ζ : Kˣ} {c : ℕ → LaurentSeries ℚ} (hζ : IsPrimitiveRoot (ζ : K) ℓ) (hc : PhiGenDescends ℓ ζ c) (data : ModularPolynomialData ℓ) (hcoeff : ∀ k, evalAtJ (data.Φ.coeff k) = c k) : EvalSymm data.Φ :=
  ModularCurve.PhiGen.evalSymm_of_coeff_evalAtJ_eq hζ hc data hcoeff

#print axioms sourceTheorem

alias _root_.ModularCurve.PhiGen.evalSymm_of_coeff_evalAtJ_eq := sourceTheorem
#print axioms _root_.ModularCurve.PhiGen.evalSymm_of_coeff_evalAtJ_eq

