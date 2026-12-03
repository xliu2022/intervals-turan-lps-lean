/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.AlgebraicCurveFrobenius
public import IntervalsTuran.OriginalProof.Section2.FrobeniusFieldRank

/-! # The actual field degree of relative Frobenius

The image of a Frobenius endomorphism is identified with the absolute
Frobenius subfield. The proved degree p over that subfield is transported
to the actual scalar structure used by divisor pushforward and pullback.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve

theorem finrankAlong_eq_finrank_fieldRange
    {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
    (φ : F →ₐ[K] F') :
    finrankAlong K φ = Module.finrank φ.toRingHom.fieldRange F' := by
  let := algebraAlong φ
  have h := lift_rank_eq_of_equiv_equiv (M := F') (M' := F')
    (R := F) (R' := ↥φ.toRingHom.fieldRange)
    (fun a => φ.toRingHom.rangeRestrictFieldEquiv a) (AddEquiv.refl F')
    φ.toRingHom.rangeRestrictFieldEquiv.bijective
    (fun a b => by
      show a • b = (φ.toRingHom.rangeRestrictFieldEquiv a) • b
      rw [Algebra.smul_def, Subfield.smul_def]
      rfl)
  simp only [Cardinal.lift_id] at h
  exact congrArg Cardinal.toNat h

theorem finiteAlong_of_finrankAlong_pos
    {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
    (φ : F →ₐ[K] F') (h : 0 < finrankAlong K φ) : FiniteAlong K φ := by
  let := algebraAlong φ
  change Module.Finite F F'
  change 0 < Module.finrank F F' at h
  exact FiniteDimensional.of_finrank_pos h

namespace IsFrobeniusEndo

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {p : ℕ} [Fact p.Prime] [CharP F p] {φ : F →ₐ[K] F}

theorem fieldRange_eq_frobenius (h : IsFrobeniusEndo p φ) :
    φ.toRingHom.fieldRange = (frobenius F p).fieldRange := by
  ext x
  simp only [RingHom.mem_fieldRange, frobenius_def]
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨a, ha⟩ := h.mem_range_pow y
    exact ⟨a, ha.symm⟩
  · rintro ⟨y, rfl⟩
    exact h.pow_mem_range y

theorem finrankAlong_eq_prime [PerfectField K] [CharP K p]
    (h : IsFrobeniusEndo p φ) {t : F} (ht : Transcendental K t)
    [FiniteDimensional (IntermediateField.adjoin K ({t} : Set F)) F] :
    finrankAlong K φ = p := by
  rw [finrankAlong_eq_finrank_fieldRange, h.fieldRange_eq_frobenius]
  exact finrank_frobeniusSubfield_eq_of_transcendental p t ht

theorem finiteAlong [PerfectField K] [CharP K p]
    (h : IsFrobeniusEndo p φ) {t : F} (ht : Transcendental K t)
    [FiniteDimensional (IntermediateField.adjoin K ({t} : Set F)) F] :
    FiniteAlong K φ := by
  apply finiteAlong_of_finrankAlong_pos
  rw [h.finrankAlong_eq_prime ht]
  exact (Fact.out : p.Prime).pos

end IsFrobeniusEndo

end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve
