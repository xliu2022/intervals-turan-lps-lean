/- Generic upper degree bound and transcendence for explicit rational functions. -/
module
public import Mathlib.FieldTheory.RatFunc.IntermediateField
public import Mathlib.Tactic
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RatFunc
open Polynomial _root_.IntermediateField
variable {K : Type*} [Field K]

theorem transcendental_div_of_natDegree_lt (p q : K[X]) (hq : q ≠ 0)
    (hpq : q.natDegree < p.natDegree) :
    Transcendental K (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) := by
  apply transcendental_of_ne_C
  rintro ⟨c, hc⟩
  have hq' : algebraMap K[X] (RatFunc K) q ≠ 0 := RatFunc.algebraMap_ne_zero hq
  have h : p = Polynomial.C c * q := by
    apply (IsFractionRing.injective K[X] (RatFunc K))
    rw [map_mul, RatFunc.algebraMap_C]
    exact (div_eq_iff hq').mp hc
  have hb : p.natDegree ≤ q.natDegree := by
    rw [h]
    exact natDegree_C_mul_le c q
  omega

theorem finrank_div_le_max_natDegree (p q : K[X]) (hp : p ≠ 0) (hq : q ≠ 0) :
    Module.finrank K⟮algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q⟯
      (RatFunc K) ≤ max p.natDegree q.natDegree := by
  rw [finrank_eq_max_natDegree]
  exact max_le_max
    (natDegree_le_of_dvd (num_div_dvd p hq) hp)
    (natDegree_le_of_dvd (denom_div_dvd p q) hq)

end RatFunc
#print axioms RatFunc.transcendental_div_of_natDegree_lt
#print axioms RatFunc.finrank_div_le_max_natDegree
