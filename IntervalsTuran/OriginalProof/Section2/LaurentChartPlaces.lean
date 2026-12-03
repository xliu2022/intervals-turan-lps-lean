/- A genuine normalized place from any nontrivial Laurent-series chart. -/
module
public import IntervalsTuran.OriginalProof.Section2.PlaceOfOrderMap
public import IntervalsTuran.OriginalProof.Section2.PlaceRamificationSum
public import IntervalsTuran.OriginalProof.Section2.RationalFunctionPlaces
public import IntervalsTuran.OriginalProof.Section2.LaurentQExpansion
public import Mathlib.Tactic

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve

theorem Place.exists_ord_mul_eq_order_of_algHom_laurentSeries
    (K : Type*) [Field K] {F : Type*} [Field F] [Algebra K F]
    (ι : F →ₐ[K] LaurentSeries K) (h : ∃ x : F, (ι x).order ≠ 0) :
    ∃ (w : Place K F) (e : ℕ), 0 < e ∧ ∀ x : F, w.ord x * (e : ℤ) = (ι x).order := by
  let μ : F → WithTop ℤ := fun x => (ι x).orderTop
  have htop : ∀ x, μ x = ⊤ ↔ x = 0 := fun x => by
    simp only [μ, HahnSeries.orderTop_eq_top]
    exact ⟨fun hx => ι.injective (hx.trans (map_zero ι).symm),
      fun hx => by rw [hx, map_zero]⟩
  have hmul : ∀ x y, μ (x * y) = μ x + μ y := fun x y => by
    simp only [μ, map_mul, HahnSeries.orderTop_mul]
  have hadd : ∀ x y, min (μ x) (μ y) ≤ μ (x + y) := fun x y => by
    simpa only [μ, map_add] using (HahnSeries.min_orderTop_le_orderTop_add (x := ι x) (y := ι y))
  have hc : ∀ c : K, c ≠ 0 → μ (algebraMap K F c) = 0 := by
    intro c hc
    dsimp only [μ]
    rw [ι.commutes, ModularCurve.algebraMap_laurentSeries_eq_single, HahnSeries.orderTop_single hc]
    rfl
  have hnon : ∃ x, 0 < μ x ∧ μ x ≠ ⊤ := by
    obtain ⟨x, hx⟩ := h
    have hx0 : ι x ≠ 0 := by intro he; simp [he] at hx
    have hxF : x ≠ 0 := fun he => hx0 (by rw [he, map_zero])
    have horder : μ x = ((ι x).order : WithTop ℤ) :=
      (HahnSeries.order_eq_orderTop_of_ne_zero hx0).symm
    rcases lt_or_gt_of_ne hx with hneg | hpos
    · refine ⟨x⁻¹, ?_, (htop _).not.mpr (inv_ne_zero hxF)⟩
      have hh := hmul x x⁻¹
      rw [mul_inv_cancel₀ hxF] at hh
      have hone : μ 1 = 0 := by simp [μ]
      rw [hone, horder] at hh
      have hn := (htop (x⁻¹)).not.mpr (inv_ne_zero hxF)
      obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hn
      rw [← hn] at hh ⊢
      have hi : (0 : ℤ) = (ι x).order + n := WithTop.coe_injective hh
      exact WithTop.coe_lt_coe.mpr (by omega)
    · exact ⟨x, by rw [horder]; exact WithTop.coe_lt_coe.mpr hpos,
        (htop x).not.mpr hxF⟩
  obtain ⟨w, e, he, _, hw⟩ := Place.exists_of_orderMap μ htop hmul hadd hc hnon
  refine ⟨w, e, he, fun x => ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  · have h1 := hw x hx
    have hx0 : ι x ≠ 0 := fun he => hx (ι.injective (he.trans (map_zero ι).symm))
    rw [show μ x = ((ι x).order : WithTop ℤ) from
      (HahnSeries.order_eq_orderTop_of_ne_zero hx0).symm] at h1
    have h2 := WithTop.coe_injective h1
    simpa only [mul_comm] using h2.symm

theorem Place.sum_ramificationIndex_mul_inertiaDeg_le_finrank
    {K F F' : Type*} [Field K] [Field F] [Field F']
    [Algebra K F] [Algebra K F'] [Algebra F F'] [IsScalarTower K F F']
    [FiniteDimensional F F'] [Algebra.IsSeparable F F']
    (v : Place K F) (S : Finset (Place K F')) (hS : ∀ w ∈ S, w.restrict F = v) :
    ∑ w ∈ S, (w.ramificationIndex F : ℤ) * (w.inertiaDeg F : ℤ) ≤
      (Module.finrank F F' : ℤ) := by
  classical
  rw [← Place.sum_ramificationIndex_mul_inertiaDeg_fiberOver v]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro w hw
    exact (Place.mem_fiberOver v).mpr (hS w hw)
  · intro w _ _
    positivity

theorem RationalFunctionField.subsingleton_setOf_forall_ne_ofHeightOneSpectrum
    {K : Type*} [Field K] {v w : Place K (RatFunc K)}
    (hv : ∀ p : IsDedekindDomain.HeightOneSpectrum (Polynomial K), v ≠ Place.ofHeightOneSpectrum p)
    (hw : ∀ p : IsDedekindDomain.HeightOneSpectrum (Polynomial K), w ≠ Place.ofHeightOneSpectrum p) :
    v = w := by
  classical
  have h (u : Place K (RatFunc K))
      (hu : ∀ p : IsDedekindDomain.HeightOneSpectrum (Polynomial K), u ≠ Place.ofHeightOneSpectrum p) :
      u = RationalFunctionField.placeInfty K := by
    rcases RationalFunctionField.eq_ofHeightOneSpectrum_or_eq_placeInfty u with ⟨p, hp⟩ | h
    · exact False.elim (hu p hp)
    · exact h
  exact (h v hv).trans (h w hw).symm

end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve
#print axioms IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.Place.exists_ord_mul_eq_order_of_algHom_laurentSeries
