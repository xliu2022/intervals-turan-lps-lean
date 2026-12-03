/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
Source: TianyiPeng/fermats-last-theorem@9e5f05a13048588eeef806e16f4cb2161801bc8a,
full pole-space multiplication and dimension-step suppliers in
verification/resume-work/abel/upstream/.
-/
module
public import IntervalsTuran.OriginalProof.Section2.DivisorFunctionSpaceFinite
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 30000
noncomputable section
namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve
theorem mul_mem_lSpace_nsmul_succ_and_reflects_of_poleDivisor
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    (x : F) (D : Divisor K F) (hD : ∀ v : Place K F, D v = max 0 (-v.ord x))
    (m : ℕ) :
    (∀ g ∈ LSpace ((m : ℕ) • D), x * g ∈ LSpace ((m + 1) • D)) ∧
    (∀ g ∈ LSpace ((m + 1) • D), x * g ∈ LSpace ((m + 1) • D) → g ∈ LSpace (m • D)) := by
  have hDnn : ∀ v, 0 ≤ D v := fun v => (hD v).symm ▸ le_max_left 0 _
  have hDmin : ∀ v, -D v = min 0 (v.ord x) := fun v => by
    rw [hD v]; omega
  have hsm : ∀ (n : ℕ) (v : Place K F),
      -((n • D : Divisor K F) v) = (n : ℤ) * min 0 (v.ord x) := fun n v => by
    simp only [Finsupp.coe_smul, Pi.smul_apply, nsmul_eq_mul]
    rw [neg_mul_eq_mul_neg, hDmin v]
  constructor
  ·
    intro g hg
    rw [mem_lSpace_iff_ord] at hg ⊢
    rcases eq_or_ne (x * g) 0 with h0 | hne
    · exact Or.inl h0
    refine Or.inr fun v => ?_
    obtain ⟨hx0, hg0⟩ := mul_ne_zero_iff.mp hne
    rcases hg with rfl | hg
    · exact absurd rfl hg0
    rw [hsm (m + 1), Place.ord_mul v hx0 hg0]
    have hgv := hg v; rw [hsm m] at hgv
    rcases le_or_gt 0 (v.ord x) with hxp | hxn
    ·
      have : min 0 (v.ord x) = 0 := min_eq_left hxp
      rw [this, mul_zero] at hgv ⊢
      linarith [hxp]
    ·
      have : min 0 (v.ord x) = v.ord x := min_eq_right (le_of_lt hxn)
      rw [this] at hgv ⊢
      push_cast; linarith
  ·
    intro g hg hxg
    rw [mem_lSpace_iff_ord] at hg hxg ⊢
    rcases eq_or_ne g 0 with rfl | hg0
    · exact Or.inl rfl
    refine Or.inr fun v => ?_
    rcases hg with rfl | hg; · exact absurd rfl hg0
    rw [hsm m]
    have hgv := hg v; rw [hsm (m+1)] at hgv
    rcases le_or_gt 0 (v.ord x) with hxp | hxn
    ·
      have hmin0 : min 0 (v.ord x) = 0 := min_eq_left hxp
      rw [hmin0, mul_zero] at hgv ⊢; exact hgv
    ·
      have hx0 : x ≠ 0 := fun h => absurd (h ▸ hxn) (lt_irrefl _ ∘ (Place.ord_zero v ▸ ·))
      rcases hxg with hxg0 | hxg
      · exact absurd hxg0 (mul_ne_zero hx0 hg0)
      have hxgv := hxg v; rw [hsm (m+1), Place.ord_mul v hx0 hg0] at hxgv
      have hmin : min 0 (v.ord x) = v.ord x := min_eq_right (le_of_lt hxn)
      rw [hmin] at hxgv ⊢
      push_cast at hxgv ⊢; linarith


theorem lSpace_nsmul_succ_poleDivisor_le_sup_map_mulLeft_of_ell_eq
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    (x : F) (D : Divisor K F) (hD : ∀ v : Place K F, D v = max 0 (-v.ord x))
    (hFD : ∀ M : ℕ, FiniteDimensional K ↥(LSpace (M • D)))
    (M₀ d g₀ : ℕ)
    (hell : ∀ N, M₀ ≤ N → (ell (N • D) : ℤ) = N * d + 1 - g₀)
    (m : ℕ) (hm : M₀ + 1 ≤ m) :
    (LSpace ((m + 1) • D) : Submodule K F)
      ≤ LSpace (m • D) ⊔ (LSpace (m • D)).map (LinearMap.mulLeft K x) := by
  set φ : F →ₗ[K] F := LinearMap.mulLeft K x with hφdef

  rcases eq_or_ne x 0 with hx0 | hx0
  · intro g hg
    refine Submodule.mem_sup_left
      ((mul_mem_lSpace_nsmul_succ_and_reflects_of_poleDivisor x D hD m).2 g hg ?_)
    simp [hx0]

  have hφinj : Function.Injective φ := fun a b h =>
    mul_left_cancel₀ hx0 (by simpa [hφdef, LinearMap.mulLeft_apply] using h)

  obtain ⟨hsh1m, _⟩ := mul_mem_lSpace_nsmul_succ_and_reflects_of_poleDivisor x D hD m
  have hm1 : m - 1 + 1 = m := by omega
  obtain ⟨hsh1p, hsh2p⟩ := mul_mem_lSpace_nsmul_succ_and_reflects_of_poleDivisor x D hD (m - 1)
  rw [hm1] at hsh1p hsh2p

  have hD0 : 0 ≤ D := fun v => by simp [hD v]
  have hmono : ∀ {a b : ℕ}, a ≤ b → (LSpace (a • D) : Submodule K F) ≤ LSpace (b • D) := by
    intro a b hab
    refine lSpace_mono ?_
    intro v
    have : a • (D v) ≤ b • (D v) := nsmul_le_nsmul_left (hD0 v) hab
    simpa using this

  have hW_le : (LSpace (m • D) : Submodule K F) ⊔ (LSpace (m • D)).map φ ≤ LSpace ((m + 1) • D) :=
    sup_le (hmono m.le_succ)
      (Submodule.map_le_iff_le_comap.2 fun g hg => hsh1m g hg)

  haveI := hFD m; haveI := hFD (m + 1); haveI := hFD (m - 1)
  haveI : FiniteDimensional K ↥((LSpace (m • D) : Submodule K F).map φ) :=
    (Submodule.equivMapOfInjective φ hφinj _).symm.finiteDimensional

  have hinf : (LSpace (m • D) : Submodule K F) ⊓ (LSpace (m • D)).map φ
            = (LSpace ((m - 1) • D)).map φ := by
    apply le_antisymm
    · rintro z ⟨hzVm, g, hgVm, rfl⟩
      exact ⟨g, hsh2p g hgVm hzVm, rfl⟩
    · rintro z ⟨g, hgVp, rfl⟩
      exact ⟨hsh1p g hgVp, g, hmono (Nat.sub_le _ _) hgVp, rfl⟩

  have hfr_map : ∀ (V : Submodule K F), FiniteDimensional K ↥V →
      Module.finrank K ↥(V.map φ) = Module.finrank K ↥V := fun V _ =>
    (Submodule.equivMapOfInjective φ hφinj V).symm.finrank_eq

  have h1m : 1 ≤ m := by omega
  have hfr_m  : (Module.finrank K ↥(LSpace (m • D) : Submodule K F) : ℤ) = m * d + 1 - g₀ :=
    by have := hell m (by omega); exact_mod_cast this
  have hfr_m1 : (Module.finrank K ↥(LSpace ((m + 1) • D) : Submodule K F) : ℤ)
              = (m + 1) * d + 1 - g₀ :=
    by have := hell (m + 1) (by omega); exact_mod_cast this
  have hfr_p  : (Module.finrank K ↥(LSpace ((m - 1) • D) : Submodule K F) : ℤ)
              = (m - 1 : ℕ) * d + 1 - g₀ :=
    by have := hell (m - 1) (by omega); exact_mod_cast this
  have hsi := Submodule.finrank_sup_add_finrank_inf_eq
    (LSpace (m • D) : Submodule K F) ((LSpace (m • D)).map φ)
  rw [hinf] at hsi
  have hfr_W : (Module.finrank K ↥((LSpace (m • D) : Submodule K F) ⊔ (LSpace (m • D)).map φ) : ℤ)
             = Module.finrank K ↥(LSpace ((m + 1) • D) : Submodule K F) := by
    rw [hfr_map _ (hFD (m - 1)), hfr_map _ (hFD m)] at hsi
    have hsiZ : (Module.finrank K ↥((LSpace (m • D) : Submodule K F) ⊔ (LSpace (m • D)).map φ) : ℤ)
              + Module.finrank K ↥(LSpace ((m - 1) • D) : Submodule K F)
              = Module.finrank K ↥(LSpace (m • D) : Submodule K F)
              + Module.finrank K ↥(LSpace (m • D) : Submodule K F) := by
      exact_mod_cast hsi
    have hmnat : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by
      have : ((m - 1 : ℕ) : ℤ) + 1 = (m : ℤ) := by exact_mod_cast hm1
      linarith
    have hpZ : ((m - 1 : ℕ) : ℤ) * d = (m : ℤ) * d - d := by
      rw [hmnat]; ring
    rw [hfr_m1]
    have h1 := hfr_m; have h2 := hfr_p
    rw [hpZ] at h2
    linarith [h1, h2, hsiZ]

  have heq := Submodule.eq_of_le_of_finrank_le hW_le (by exact_mod_cast hfr_W.ge)
  exact heq.ge


end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve
