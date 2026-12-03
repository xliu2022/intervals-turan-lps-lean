/- Explicit rational identities for the degree-six level-four model. -/
module
public import IntervalsTuran.OriginalProof.Section2.ModularLevelFourPolynomials
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace ModularCurve.LevelFour
open Polynomial

section Polynomial
variable {R S : Type*} [CommRing R] [CommRing S]

theorem fourPolynomial_monic (x : R) : (fourPolynomial x).Monic := by
  unfold fourPolynomial
  monicity!

theorem fourPolynomial_natDegree [Nontrivial R] (x : R) :
    (fourPolynomial x).natDegree = 6 := by
  unfold fourPolynomial
  compute_degree!

theorem map_fourPolynomial (f : R →+* S) (x : R) :
    (fourPolynomial x).map f = fourPolynomial (f x) := by
  simp [fourPolynomial, coeff0, coeff1, coeff2, coeff3, coeff4, coeff5, map_ofNat]

theorem fourPolynomial_aeval [Algebra R S] (x : R) (z : S) :
    aeval z (fourPolynomial x) = fourValue (algebraMap R S x) z := by
  simp [fourPolynomial, fourValue, coeff0, coeff1, coeff2, coeff3, coeff4, coeff5, map_ofNat]

end Polynomial

section Model
variable {K : Type*} [Field K]

def jZero (t : K) : K := 16 * (t ^ 2 + 14 * t + 1) ^ 3 / (t * (t - 1) ^ 4)
def jOne (t : K) : K := 256 * (t ^ 2 - t + 1) ^ 3 / (t ^ 2 * (t - 1) ^ 2)
def jTwo (t : K) : K := 16 * (t ^ 2 - 16 * t + 16) ^ 3 / (t ^ 4 * (1 - t))

theorem twoValue_jZero_jOne (t : K) (ht : t ≠ 0) (ht1 : t - 1 ≠ 0) :
    twoValue (jZero t) (jOne t) = 0 := by
  unfold twoValue jZero jOne
  field_simp
  ring

theorem twoValue_jOne_jTwo (t : K) (ht : t ≠ 0) (ht1 : t - 1 ≠ 0) :
    twoValue (jOne t) (jTwo t) = 0 := by
  have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp ht1).symm
  unfold twoValue jOne jTwo
  field_simp
  ring

theorem nonbacktrack_jZero_jOne_jTwo (t : K) (ht : t ≠ 0) (ht1 : t - 1 ≠ 0) :
    nonbacktrack (jZero t) (jOne t) (jTwo t) = 0 := by
  have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp ht1).symm
  unfold nonbacktrack jZero jOne jTwo
  field_simp
  ring

theorem fourValue_jZero_jTwo (t : K) (ht : t ≠ 0) (ht1 : t - 1 ≠ 0) :
    fourValue (jZero t) (jTwo t) = 0 := by
  rw [elimination_identity (b := jOne t), twoValue_jZero_jOne t ht ht1,
    nonbacktrack_jZero_jOne_jTwo t ht ht1, mul_zero, mul_zero, add_zero]

theorem jZero_sub_1728 (t : K) (ht : t ≠ 0) (ht1 : t - 1 ≠ 0) :
    jZero t - 1728 =
      16 * (t + 1) ^ 2 * (t ^ 2 - 34 * t + 1) ^ 2 / (t * (t - 1) ^ 4) := by
  unfold jZero
  field_simp
  ring

end Model
end ModularCurve.LevelFour
#print axioms ModularCurve.LevelFour.fourValue_jZero_jTwo
#print axioms ModularCurve.LevelFour.jZero_sub_1728
