/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction, adaptations and integration copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in the file LICENSE.

The comparison construction is adapted from the Comparison section of
P2M/Sol/S_AlgebraicCurve_finite_and_finrank_regularDifferentials_eq_genus.lean,
TianyiPeng/fermats-last-theorem, 9e5f05a13048588eeef806e16f4cb2161801bc8a.
-/
module

public import IntervalsTuran.OriginalProof.Section2.DivisorFunctionSpace
public import IntervalsTuran.OriginalProof.Section2.FunctionFieldCanonicalDivisors

/-! # Canonical divisor spaces and the actual regular differential space

Multiplication by any nonzero native differential identifies its canonical
divisor function space with the unchanged regular differential submodule of
the actual Fricke field. Neither Riemann--Roch nor finite dimensionality is a
premise of this comparison.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.FunctionFieldRegularComparison

open AlgebraicCurve LevelNFunctionField FunctionFieldDifferentials
open FunctionFieldCanonicalDivisors KaehlerDifferential
open scoped LevelNFunctionField LevelNFunctionAction LevelNFixedField FunctionFieldCurve
open scoped FunctionFieldDifferentialCoordinates FunctionFieldCanonicalDivisors

variable (N : ℕ) [NeZero N]

theorem exists_smul_eq {ω₀ : Ω[FunctionField N⁄ℂ]} (hω₀ : ω₀ ≠ 0)
    (ω : Ω[FunctionField N⁄ℂ]) : ∃ f : FunctionField N, f • ω₀ = ω :=
  (finrank_eq_one_iff_of_nonzero' ω₀ hω₀).mp (finrank_eq_one N) ω

theorem smul_mem_regularDifferentials_iff {ω₀ : Ω[FunctionField N⁄ℂ]}
    (hω₀ : ω₀ ≠ 0) (f : FunctionField N) :
    f • ω₀ ∈ regularDifferentials ℂ (FunctionField N) ↔
      f ∈ LSpace (canonicalDivisorOf hω₀) := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp only [zero_smul, Submodule.zero_mem]
  rw [FunctionFieldDifferentialCoordinates.mem_regularDifferentials_iff_ord_nonneg,
    mem_lSpace_iff_ord, or_iff_right hf]
  refine forall_congr' fun P => ?_
  rw [FunctionFieldDifferentialCoordinates.ordDifferential_smul N P hf hω₀,
    canonicalDivisorOf_apply]
  omega

def toRegular {ω₀ : Ω[FunctionField N⁄ℂ]} (hω₀ : ω₀ ≠ 0) :
    LSpace (canonicalDivisorOf hω₀) →ₗ[ℂ] regularDifferentials ℂ (FunctionField N) where
  toFun f := ⟨(f : FunctionField N) • ω₀,
    (smul_mem_regularDifferentials_iff N hω₀ (f : FunctionField N)).mpr f.2⟩
  map_add' f g := by
    ext
    simp [add_smul]
  map_smul' c f := by
    ext
    simp [smul_assoc]

@[simp]
theorem toRegular_apply {ω₀ : Ω[FunctionField N⁄ℂ]} (hω₀ : ω₀ ≠ 0)
    (f : LSpace (canonicalDivisorOf hω₀)) :
    ((toRegular N hω₀ f : regularDifferentials ℂ (FunctionField N)) :
      Ω[FunctionField N⁄ℂ]) = (f : FunctionField N) • ω₀ := rfl

theorem toRegular_bijective {ω₀ : Ω[FunctionField N⁄ℂ]} (hω₀ : ω₀ ≠ 0) :
    Function.Bijective (toRegular N hω₀) := by
  constructor
  · intro f g hfg
    have hzero : ((f : FunctionField N) - (g : FunctionField N)) • ω₀ = 0 := by
      have h := congrArg (fun x : regularDifferentials ℂ (FunctionField N) =>
        (x : Ω[FunctionField N⁄ℂ])) hfg
      simp only [toRegular_apply] at h
      rw [sub_smul, h, sub_self]
    rcases smul_eq_zero.mp hzero with h | h
    · exact Subtype.ext (sub_eq_zero.mp h)
    · exact absurd h hω₀
  · rintro ⟨ω, hω⟩
    obtain ⟨f, rfl⟩ := exists_smul_eq N hω₀ ω
    exact ⟨⟨f, (smul_mem_regularDifferentials_iff N hω₀ f).mp hω⟩, rfl⟩

def lSpaceCanonicalEquivRegular {ω₀ : Ω[FunctionField N⁄ℂ]} (hω₀ : ω₀ ≠ 0) :
    LSpace (canonicalDivisorOf hω₀) ≃ₗ[ℂ] regularDifferentials ℂ (FunctionField N) :=
  LinearEquiv.ofBijective (toRegular N hω₀) (toRegular_bijective N hω₀)

@[simp]
theorem lSpaceCanonicalEquivRegular_apply {ω₀ : Ω[FunctionField N⁄ℂ]}
    (hω₀ : ω₀ ≠ 0) (f : LSpace (canonicalDivisorOf hω₀)) :
    ((lSpaceCanonicalEquivRegular N hω₀ f : regularDifferentials ℂ (FunctionField N)) :
      Ω[FunctionField N⁄ℂ]) = (f : FunctionField N) • ω₀ := rfl

theorem finrank_lSpaceCanonical_eq {ω₀ : Ω[FunctionField N⁄ℂ]} (hω₀ : ω₀ ≠ 0) :
    ell (canonicalDivisorOf hω₀) =
      Module.finrank ℂ (regularDifferentials ℂ (FunctionField N)) :=
  (lSpaceCanonicalEquivRegular N hω₀).finrank_eq

end IntervalsTuran.OriginalProof.Section2.FunctionFieldRegularComparison
