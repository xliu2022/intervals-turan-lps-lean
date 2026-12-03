/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.HeckeFrobenius
public import IntervalsTuran.OriginalProof.Section2.LPSCuspHeckeBound

/-!
# A precise ambient-space interface for the remaining geometric comparison

Frobenius naturally acts on cohomology, not on the holomorphic cusp space.
This file therefore retains an arbitrary finite-dimensional complex ambient
space and requires an injective Hecke-equivariant map from the actual cusp
space. Purity and the quadratic relation on that ambient space then imply
the actual cusp Hecke bound.

The implication is proved. No geometric comparison map, good reduction,
Frobenius correspondence, or purity theorem for a particular curve is
constructed or asserted here.
-/

@[expose] public section

namespace IntervalsTuran.OriginalProof.Section2.LPS

open QEC.Coding.TannerLiftedProduct
open scoped MatrixGroups UpperHalfPlane ModularForm

/-- A genuine injective Hecke intertwiner transfers the ambient pure
Frobenius bound to the actual weight-two Hecke operator. -/
theorem cuspHeckeEigenvalueBound_of_pure_intertwining (N p : ℕ)
    [NeZero N] [Fact p.Prime] (hNp : p.Coprime N)
    {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (F T : Module.End ℂ E)
    (e : CuspForm (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2 →ₗ[ℂ] E)
    (he : Function.Injective e)
    (hintertwine : T.comp e = e.comp (lpsCuspHeckeLinearMap N p hNp))
    (hcomm : Commute F T)
    (hrel : F*F - T*F + (p : ℂ) • (1 : Module.End ℂ E) = 0)
    (hpure : ∀ α : ℂ, F.HasEigenvalue α → ‖α‖ = Real.sqrt p) :
    CuspHeckeEigenvalueBound N p hNp := by
  intro x f hf heig
  have hef : e f ≠ 0 := by
    intro hz
    apply hf
    apply he
    simpa only [map_zero] using hz
  have hT : T (e f) = (x : ℂ) • e f := by
    calc
      _ = e (lpsCuspHeckeLinearMap N p hNp f) :=
        LinearMap.congr_fun hintertwine f
      _ = _ := by rw [heig, map_smul]
  have hx : T.HasEigenvalue (x : ℂ) :=
    Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr hT, hef⟩
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  exact HeckeFrobenius.real_eigenvalue_abs_le_two_mul_sqrt
    F T hcomm hp (by simpa only [Complex.ofReal_natCast] using hrel) hpure hx

end IntervalsTuran.OriginalProof.Section2.LPS
