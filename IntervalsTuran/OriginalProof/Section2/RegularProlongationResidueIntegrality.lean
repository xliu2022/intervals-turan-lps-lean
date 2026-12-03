/-
Complete proof adapted from TianyiPeng/fermats-last-theorem at
9e5f05a13048588eeef806e16f4cb2161801bc8a. Exact source bytes and
Git blob identity are retained in verification/resume-work/arithmetic/upstream.
-/
module

public import IntervalsTuran.OriginalProof.Section2.RegularProlongationPolynomial
public import Mathlib.Tactic

@[expose] public section
open IntervalsTuran.OriginalProof.Section2
namespace ModularCurve
end ModularCurve
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
namespace IntervalsTuran.OriginalProof.Section2.RegularProlongationResidueIntegrality.Source.ModularCurve
end IntervalsTuran.OriginalProof.Section2.RegularProlongationResidueIntegrality.Source.ModularCurve
namespace IntervalsTuran.OriginalProof.Section2.RegularProlongationResidueIntegrality.Source
open _root_.ModularCurve

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

open AlgebraicCurve IsLocalRing Polynomial

namespace W10XK3Eb

variable {L : Type*} [Field L] {A : ValuationSubring L}
variable {F : Type*} [Field F] [Algebra L F]
variable {Fbar : Type*} [Field Fbar] [Algebra (ResidueField A) Fbar]

def constHom (R : RegularProlongation A F Fbar) : A →+* R.integers where
  toFun a := ⟨algebraMap L F a, (R.algebraMap_mem_iff a).mpr a.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' a b := Subtype.ext (by simp)

@[scoped simp] theorem coe_constHom (R : RegularProlongation A F Fbar) (a : A) :
    ((constHom R a : R.integers) : F) = algebraMap L F a := rfl

theorem residue_constHom (R : RegularProlongation A F Fbar) (a : A) :
    R.residue (constHom R a) = algebraMap (ResidueField A) Fbar (IsLocalRing.residue A a) :=
  R.residue_algebraMap a

theorem residue_comp_eval₂_constHom (R : RegularProlongation A F Fbar) (f : R.integers) :
    (R.residue : R.integers →+* Fbar).comp (eval₂RingHom (constHom R) f) =
      (eval₂RingHom (algebraMap (ResidueField A) Fbar) (R.residue f)).comp
        (Polynomial.mapRingHom (IsLocalRing.residue A)) := by
  refine Polynomial.ringHom_ext (fun a => ?_) ?_
  · simp only [RingHom.comp_apply, coe_eval₂RingHom, eval₂_C, coe_mapRingHom, map_C]
    exact residue_constHom R a
  · simp only [RingHom.comp_apply, coe_eval₂RingHom, eval₂_X, coe_mapRingHom,
      Polynomial.map_X]

theorem subtype_comp_eval₂_constHom (R : RegularProlongation A F Fbar) (f : R.integers) :
    (R.integers.subtype : R.integers →+* F).comp (eval₂RingHom (constHom R) f) =
      eval₂RingHom ((algebraMap L F).comp A.subtype) (f : F) := by
  refine Polynomial.ringHom_ext (fun a => ?_) ?_
  · simp only [RingHom.comp_apply, coe_eval₂RingHom, eval₂_C]
    exact coe_constHom R a
  · simp

end W10XK3Eb
open IntervalsTuran.OriginalProof.Section2.RegularProlongationResidueIntegrality.Source.W10XK3Eb

open W10XK3Eb

theorem sourceTheorem
    {L : Type*} [Field L] (A : ValuationSubring L)
    {F : Type*} [Field F] [Algebra L F]
    {Fbar : Type*} [Field Fbar] [Algebra (IsLocalRing.ResidueField A) Fbar]
    (R : RegularProlongation A F Fbar) (f u : R.integers)
    (hu : ∃ p : Polynomial (Polynomial A), p.Monic ∧
      p.eval₂ (Polynomial.eval₂RingHom ((algebraMap L F).comp A.subtype) (f : F)) (u : F) = 0) :
    IsIntegral (Algebra.adjoin (IsLocalRing.ResidueField A) {R.residue f}) (R.residue u) := by
  classical
  set k := IsLocalRing.ResidueField A
  obtain ⟨p, hmon, heq⟩ := hu
  let Φ : Polynomial A →+* R.integers := eval₂RingHom (constHom R) f
  have heqO : p.eval₂ Φ u = 0 := by
    have h := Polynomial.hom_eval₂ p Φ R.integers.subtype u
    rw [subtype_comp_eval₂_constHom] at h
    exact Subtype.ext (h.trans heq)
  let ψ : Polynomial k →+* Fbar := eval₂RingHom (algebraMap k Fbar) (R.residue f)
  have heqbar :
      (p.map (Polynomial.mapRingHom (IsLocalRing.residue A))).eval₂ ψ (R.residue u) = 0 := by
    have h2 := Polynomial.hom_eval₂ p Φ R.residue u
    rw [residue_comp_eval₂_constHom] at h2
    rw [Polynomial.eval₂_map, ← h2, heqO, map_zero]
  set S : Subalgebra k Fbar := Algebra.adjoin k {R.residue f}
  have hfS : R.residue f ∈ S := Algebra.self_mem_adjoin_singleton k (R.residue f)
  let η : Polynomial k →+* S := eval₂RingHom (algebraMap k S) ⟨R.residue f, hfS⟩
  have hψη : (algebraMap S Fbar).comp η = ψ := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · simp [η, ψ]
    · simp [η, ψ]
  refine ⟨(p.map (Polynomial.mapRingHom (IsLocalRing.residue A))).map η,
    (hmon.map _).map η, ?_⟩
  rw [Polynomial.eval₂_map, hψη]
  exact heqbar

alias _root_.IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.RegularProlongation.isIntegral_adjoin_residue_of_exists_monic_bivariate_eval_eq_zero := sourceTheorem
#print axioms _root_.IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.RegularProlongation.isIntegral_adjoin_residue_of_exists_monic_bivariate_eval_eq_zero

