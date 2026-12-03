/- Pull back a nontrivial discrete order along a constant-preserving field map.
The positive-order witness supplies nontriviality; no finiteness hypothesis is needed. -/
module
public import IntervalsTuran.OriginalProof.Section2.PlaceOfOrderMap
public import IntervalsTuran.OriginalProof.Section2.PlaceOrderBasics
public import Mathlib.Tactic
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.Place
variable {K F E : Type*} [Field K] [Field F] [Field E]
  [Algebra K F] [Algebra K E]

theorem exists_pullback_of_ord_pos (ι : F →ₐ[K] E) (v : Place K E) (x₀ : F)
    (hpos : 0 < v.ord (ι x₀)) :
    ∃ (w : Place K F) (e : ℕ), 0 < e ∧ ∀ x : F, v.ord (ι x) = (e : ℤ) * w.ord x := by
  classical
  let μ : F → WithTop ℤ := fun x => if x = 0 then ⊤ else (v.ord (ι x) : WithTop ℤ)
  have hμ (x : F) (hx : x ≠ 0) : μ x = (v.ord (ι x) : WithTop ℤ) := if_neg hx
  have hne (x : F) (hx : x ≠ 0) : ι x ≠ 0 := (map_ne_zero ι).mpr hx
  have htop : ∀ x, μ x = ⊤ ↔ x = 0 := by
    intro x
    by_cases hx : x = 0 <;> simp [μ, hx]
  have hmul : ∀ x y, μ (x * y) = μ x + μ y := by
    intro x y
    by_cases hx : x = 0
    · simp [μ, hx]
    by_cases hy : y = 0
    · simp [μ, hy]
    rw [hμ _ (mul_ne_zero hx hy), hμ _ hx, hμ _ hy, map_mul,
      v.ord_mul (hne _ hx) (hne _ hy), WithTop.coe_add]
  have hadd : ∀ x y, min (μ x) (μ y) ≤ μ (x + y) := by
    intro x y
    by_cases hx : x = 0
    · simp [μ, hx]
    by_cases hy : y = 0
    · simp [μ, hy]
    by_cases hxy : x + y = 0
    · simp [μ, hxy]
    rw [hμ _ hx, hμ _ hy, hμ _ hxy, ← WithTop.coe_min, WithTop.coe_le_coe]
    rw [map_add]
    exact v.min_ord_le_ord_add (hne _ hx) (hne _ hy)
      (by rw [← map_add]; exact hne _ hxy)
  have hc : ∀ c : K, c ≠ 0 → μ (algebraMap K F c) = 0 := by
    intro c hc
    rw [hμ _ ((map_ne_zero _).mpr hc), ι.commutes, v.ord_algebraMap]
    rfl
  have hx₀ : x₀ ≠ 0 := by
    rintro rfl
    simpa using hpos
  have hn : ∃ x, 0 < μ x ∧ μ x ≠ ⊤ := by
    refine ⟨x₀, ?_, (htop x₀).not.mpr hx₀⟩
    rw [hμ _ hx₀]
    exact WithTop.coe_lt_coe.mpr hpos
  obtain ⟨w, e, he, -, hw⟩ := exists_of_orderMap μ htop hmul hadd hc hn
  refine ⟨w, e, he, fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have h := hw x hx
    rw [hμ _ hx] at h
    exact WithTop.coe_injective h

theorem dvd_ord_map_of_dvd_ord_pos (ι : F →ₐ[K] E) (v : Place K E) (x : F) (m : ℤ)
    (hpos : 0 < v.ord (ι x))
    (hdiv : ∀ w : Place K F, 0 < w.ord x → m ∣ w.ord x) :
    m ∣ v.ord (ι x) := by
  obtain ⟨w, e, he, hw⟩ := exists_pullback_of_ord_pos ι v x hpos
  have he' : (0 : ℤ) < e := by exact_mod_cast he
  have hwp : 0 < w.ord x := by
    rw [hw x] at hpos
    exact (mul_pos_iff_of_pos_left he').mp hpos
  rw [hw x]
  exact dvd_mul_of_dvd_right (hdiv w hwp) _

end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.Place
#print axioms IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.Place.exists_pullback_of_ord_pos
#print axioms IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.Place.dvd_ord_map_of_dvd_ord_pos
