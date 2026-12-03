/- Exact coefficient and prime-level identities for the modular polynomial construction. -/
module
public import IntervalsTuran.OriginalProof.Section2.ModularPolynomialSlots
@[expose] public section
noncomputable section
namespace ModularCurve

theorem coeffMap_injective {K L : Type*} [Field K] [Field L] (φ : K →+* L) :
    Function.Injective (coeffMap φ) := by
  intro x y h
  ext n
  exact φ.injective (congrArg (fun f : LaurentSeries L => f.coeff n) h)

theorem coeffEmb_injective (K : Type*) [Field K] [Algebra ℚ K] :
    Function.Injective (coeffEmb K) := coeffMap_injective _

theorem coeffEmb_qExpand (K : Type*) [Field K] [Algebra ℚ K]
    (N : ℕ) [NeZero N] (x : LaurentSeries ℚ) :
    coeffEmb K (qExpand ℚ N x) = qExpand K N (coeffEmb K x) :=
  coeffMap_qExpand _ N x

theorem algebraMap_apply_eq_single {K : Type*} [Field K] (c : K) :
    algebraMap K (LaurentSeries K) c = HahnSeries.single 0 c :=
  algebraMap_laurentSeries_eq_single K c

theorem transcendental_jq : Transcendental ℚ jq := transcendental_jqModC ℚ

theorem dedekindPsi_prime (p : ℕ) [hp : Fact p.Prime] : dedekindPsi p = p + 1 := by
  simpa using dedekindPsi_prime_pow p 1 hp.out (by decide)

end ModularCurve
end
