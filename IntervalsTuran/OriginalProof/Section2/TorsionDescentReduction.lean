/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in the file LICENSE.
Source: TianyiPeng/fermats-last-theorem,
9e5f05a13048588eeef806e16f4cb2161801bc8a.
Exact source retained under verification/torsion-work/root/upstream/.
-/
module

public import IntervalsTuran.OriginalProof.Section2.FiniteTranscendentalRiemannGenus
public import IntervalsTuran.OriginalProof.Section2.AlgebraicCurvePicard
public import IntervalsTuran.OriginalProof.Section2.ConstantFieldConstants

/-! # One-dimensional reduced divisor spaces

The proved Riemann inequality on the same finite transcendental extension
supplies a least pole order for which a degree-zero divisor class has a
nonzero section. The genuine one-place dimension increment proves that this
space is exactly one dimensional. No Riemann or genus conclusion is assumed.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.TorsionDescentDeriv

section General

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

open Classical in

noncomputable def divOf [HasPrincipalDivisors K F] (f : F) : Divisor K F :=
  if hf : f = 0 then 0 else (HasPrincipalDivisors.exists_divisor (K := K) f hf).choose

theorem divOf_apply [HasPrincipalDivisors K F] {f : F} (hf : f ≠ 0) (v : Place K F) :
    divOf f v = v.ord f := by
  rw [divOf, dite_eq_right hf]
  exact (HasPrincipalDivisors.exists_divisor (K := K) f hf).choose_spec.1 v

@[simp] theorem divOf_zero [HasPrincipalDivisors K F] : divOf (K := K) (0 : F) = 0 := by
  rw [divOf, dite_eq_left rfl]

theorem degree_divOf [HasPrincipalDivisors K F] (f : F) :
    Divisor.degree (divOf (K := K) f) = 0 := by
  by_cases hf : f = 0
  · subst hf; simp
  · rw [divOf, dite_eq_right hf]
    exact (HasPrincipalDivisors.exists_divisor (K := K) f hf).choose_spec.2

theorem divOf_mem_principal [HasPrincipalDivisors K F] {f : F} (hf : f ≠ 0) :
    divOf (K := K) f ∈ Divisor.principal :=
  ⟨f, hf, fun v => divOf_apply hf v⟩

theorem isPrincipal_iff_eq_divOf [HasPrincipalDivisors K F] {D : Divisor K F} :
    D.IsPrincipal ↔ ∃ f : F, f ≠ 0 ∧ D = divOf f := by
  constructor
  · rintro ⟨f, hf, hD⟩
    exact ⟨f, hf, Finsupp.ext fun v => by rw [hD v, divOf_apply hf]⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨f, hf, fun v => divOf_apply hf v⟩

theorem mem_principal_iff_eq_divOf [HasPrincipalDivisors K F] {D : Divisor K F} :
    D ∈ Divisor.principal ↔ ∃ f : F, f ≠ 0 ∧ D = divOf f :=
  isPrincipal_iff_eq_divOf

theorem divOf_mul [HasPrincipalDivisors K F] {f g : F} (hf : f ≠ 0) (hg : g ≠ 0) :
    divOf (K := K) (f * g) = divOf f + divOf g := by
  ext v
  rw [Finsupp.add_apply, divOf_apply (mul_ne_zero hf hg), divOf_apply hf, divOf_apply hg,
    Place.ord_mul _ hf hg]

theorem divOf_inv [HasPrincipalDivisors K F] (f : F) :
    divOf (K := K) f⁻¹ = -divOf f := by
  by_cases hf : f = 0
  · subst hf; simp
  ext v
  rw [Finsupp.neg_apply, divOf_apply (inv_ne_zero hf), divOf_apply hf, Place.ord_inv]

theorem divOf_pow [HasPrincipalDivisors K F] (f : F) (n : ℕ) :
    divOf (K := K) (f ^ n) = (n : ℤ) • divOf f := by
  by_cases hf : f = 0
  · subst hf
    cases n with
    | zero =>
      ext v
      simp only [pow_zero, Nat.cast_zero, zero_smul, Finsupp.coe_zero, Pi.zero_apply]
      rw [divOf_apply one_ne_zero, Place.ord_one]
    | succ n => simp
  induction n with
  | zero =>
    ext v
    simp only [pow_zero, Nat.cast_zero, zero_smul, Finsupp.coe_zero, Pi.zero_apply]
    rw [divOf_apply one_ne_zero, Place.ord_one]
  | succ n ih =>
    rw [pow_succ, divOf_mul (pow_ne_zero _ hf) hf, ih]
    simp [add_smul]

theorem divOf_smul_const [HasPrincipalDivisors K F] {c : K} (hc : c ≠ 0) (f : F) :
    divOf (K := K) (c • f) = divOf f := by
  by_cases hf : f = 0
  · subst hf; simp
  ext v
  rw [divOf_apply (smul_ne_zero hc hf), divOf_apply hf, Algebra.smul_def,
    v.ord_mul (by simpa using hc) hf, v.ord_algebraMap, zero_add]

theorem divOf_algebraMap [HasPrincipalDivisors K F] (c : K) :
    divOf (K := K) (algebraMap K F c) = 0 := by
  by_cases hc : c = 0
  · subst hc; simp
  ext v
  rw [divOf_apply (by simpa using hc), Place.ord_algebraMap]
  rfl

theorem mem_lSpace_add_divOf_iff [HasPrincipalDivisors K F] {D : Divisor K F} {u : F}
    (hu : u ≠ 0) {y : F} :
    y ∈ LSpace (D + divOf u) ↔ y * u ∈ LSpace D := by
  rw [mem_lSpace_iff_ord, mem_lSpace_iff_ord]
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  simp only [hy, mul_ne_zero hy hu, false_or, Finsupp.add_apply]
  constructor
  · intro h v
    have := h v
    rw [divOf_apply hu] at this
    rw [Place.ord_mul _ hy hu]
    linarith
  · intro h v
    have := h v
    rw [Place.ord_mul _ hy hu] at this
    rw [divOf_apply hu]
    linarith

theorem divOf_add_mem_lSpace [HasPrincipalDivisors K F] {D : Divisor K F} {f : F} (hf0 : f ≠ 0)
    (hf : f ∈ LSpace D) : 0 ≤ D + divOf f := by
  intro v
  have := ((mem_lSpace_iff_ord.mp hf).resolve_left hf0) v
  simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply, divOf_apply hf0]
  linarith

theorem constantsAreBase_of_isAlgClosed [IsAlgClosed K] [CharZero K] [IsCurveOver K F]
    (j : F) (hj : Transcendental K j)
    [FiniteDimensional (IntermediateField.adjoin K ({j} : Set F)) F] :
    ConstantsAreBase K F := by
  have : Nonempty (Place K F) := exists_place_of_finite_transcendental j hj
  exact constantsAreBase_of_nonempty

theorem exists_riemann_inequality [IsAlgClosed K] [CharZero K]
    (j : F) (hj : Transcendental K j)
    [FiniteDimensional (IntermediateField.adjoin K ({j} : Set F)) F] :
    ∃ γ : ℤ, ∀ D : Divisor K F, Divisor.degree D + 1 - γ ≤ (ell D : ℤ) :=
  exists_riemann_inequality_of_finite_transcendental j hj

theorem exists_reduced [IsAlgClosed K] [CharZero K] [IsCurveOver K F]
    (j : F) (hj : Transcendental K j)
    [FiniteDimensional (IntermediateField.adjoin K ({j} : Set F)) F]
    (c : Divisor K F) (hc : Divisor.degree c = 0) (P : Place K F) :
    ∃ (r : ℕ) (f : F), f ≠ 0 ∧ f ∈ LSpace (c + (r : ℤ) • Finsupp.single P 1) ∧
      ∀ h ∈ LSpace (c + (r : ℤ) • Finsupp.single P 1), ∃ a : K, a • f = h := by
  classical
  obtain ⟨γ, hγ⟩ := exists_riemann_inequality (K := K) (F := F) j hj
  have : Nonempty (Place K F) := exists_place_of_finite_transcendental j hj
  have : Module.Finite K P.ResidueField := IsCurveOver.finiteResidue P
  let Dk : ℕ → Divisor K F := fun k => c + (k : ℤ) • Finsupp.single P 1
  have hdeg1 : P.deg = 1 := IsCurveOver.deg_eq_one_of_isAlgClosed P
  have hdegk : ∀ k : ℕ, Divisor.degree (Dk k) = k := by
    intro k
    simp only [Dk, map_add, map_zsmul, hc, Divisor.degree_single, hdeg1, Nat.cast_one, mul_one,
      smul_eq_mul, zero_add]
  have hex : ∃ k : ℕ, LSpace (Dk k) ≠ ⊥ := by
    refine ⟨γ.toNat, fun hbot => ?_⟩
    have h1 := hγ (Dk γ.toNat)
    have h2 : ell (Dk γ.toNat) = 0 := by
      rw [ell, hbot, finrank_bot]
    rw [hdegk, h2] at h1
    have := Int.self_le_toNat γ
    push_cast at h1
    linarith
  set r := Nat.find hex with hr_def
  have hr : LSpace (Dk r) ≠ ⊥ := Nat.find_spec hex
  obtain ⟨f, hfmem, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hr
  refine ⟨r, f, hf0, hfmem, ?_⟩
  have hprev : LSpace (Dk r - Finsupp.single P 1) = ⊥ := by
    rcases Nat.eq_zero_or_pos r with h0 | hpos
    · apply lSpace_eq_bot_of_degree_neg
      rw [map_sub, hdegk, h0, Divisor.degree_single, hdeg1]
      norm_num
    · have heq : Dk r - Finsupp.single P 1 = Dk (r - 1) := by
        simp only [Dk]
        rw [Nat.cast_sub hpos, sub_smul, Nat.cast_one, one_smul]
        abel
      rw [heq]
      by_contra hne
      exact Nat.find_min hex (Nat.sub_lt hpos one_pos) hne
  have hle : ell (Dk r) ≤ 1 := by
    have : Module.Finite K (LSpace (Dk r - Finsupp.single P 1)) :=
      finiteDimensional_lSpace _
    have := (finite_and_ell_le_of_sub_single (Dk r) P).2
    have h0 : ell (Dk r - Finsupp.single P 1) = 0 := by
      rw [ell, hprev, finrank_bot]
    rw [h0, hdeg1, zero_add] at this
    exact this
  have : FiniteDimensional K (LSpace (Dk r)) := finiteDimensional_lSpace (Dk r)
  have hfne : (⟨f, hfmem⟩ : LSpace (Dk r)) ≠ 0 := by
    intro h
    apply hf0
    simpa using congrArg Subtype.val h
  have hone : Module.finrank K (LSpace (Dk r)) = 1 := by
    refine le_antisymm hle ?_
    exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨f, hfmem⟩, hfne⟩
  intro h hh
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' (⟨f, hfmem⟩ : LSpace (Dk r)) hfne).mp hone
    ⟨h, hh⟩
  exact ⟨a, by simpa using congrArg Subtype.val ha⟩

end General


end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.TorsionDescentDeriv
