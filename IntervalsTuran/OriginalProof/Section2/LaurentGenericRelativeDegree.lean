/-
Generic constant-field extension of the checked Laurent relative degree proof.
The original proof is retained in LaurentBaseChangeRelativeDegree; the field
of constants is generalized without changing any linear independence input.
-/
module
public import IntervalsTuran.OriginalProof.Section2.QExpansionCoefficientDimension
public import Mathlib.FieldTheory.Relrank
public import Mathlib.RingTheory.AlgebraTower

@[expose] public section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1600000
open ModularCurve IntermediateField Polynomial
attribute [local instance 2000] Algebra.toSMul Algebra.toModule
namespace ModularCurve.LaurentConstantExtension
variable {KBase : Type*} [Field KBase]
noncomputable section

def coeffEmb (L : Type*) [Field L] [Algebra KBase L] : LaurentSeries KBase →+* LaurentSeries L :=
  ModularCurve.coeffMap (algebraMap KBase L)

def laurentBaseChange (L : Type*) [Field L] [Algebra KBase L]
    (F₀ : IntermediateField KBase (LaurentSeries KBase)) : IntermediateField L (LaurentSeries L) :=
  IntermediateField.adjoin L (coeffEmb L '' (F₀ : Set (LaurentSeries KBase)))

theorem coeffEmb_mem_laurentBaseChange (L : Type*) [Field L] [Algebra KBase L]
    {F₀ : IntermediateField KBase (LaurentSeries KBase)} {x : LaurentSeries KBase} (hx : x ∈ F₀) :
    coeffEmb L x ∈ laurentBaseChange L F₀ :=
  IntermediateField.subset_adjoin L _ ⟨x, hx, rfl⟩

theorem linearIndependent_coeffEmb
    {L : Type*} [Field L] [Algebra KBase L] {ι : Type*} {v : ι → LaurentSeries KBase}
    (hv : LinearIndependent KBase v) :
    LinearIndependent L (fun i => coeffEmb L (v i)) :=
  QExpDegTransfer.linearIndependent_coeffMap (algebraMap KBase L) hv

namespace TransportDev

variable (L : Type*) [Field L] [Algebra KBase L]
variable (F₀ : IntermediateField KBase (LaurentSeries KBase)) (t : LaurentSeries KBase)

abbrev K₀ : IntermediateField KBase (LaurentSeries KBase) := IntermediateField.adjoin KBase ({t} : Set (LaurentSeries KBase))

abbrev K : IntermediateField L (LaurentSeries L) :=
  IntermediateField.adjoin L ({coeffEmb L t} : Set (LaurentSeries L))

variable {F₀ t}

theorem K₀_le (ht : t ∈ F₀) : K₀ t ≤ F₀ :=
  adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr ht)

theorem K_le (ht : t ∈ F₀) : K L t ≤ laurentBaseChange L F₀ :=
  adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr (coeffEmb_mem_laurentBaseChange L ht))

theorem coeffEmb_aeval (r : KBase[X]) :
    coeffEmb L (aeval t r) = aeval (coeffEmb L t) (r.map (algebraMap KBase L)) := by
  simp only [aeval_def, eval₂_map, hom_eval₂]
  congr 1
  apply RingHom.ext
  intro c
  change ModularCurve.coeffMap (algebraMap KBase L) (algebraMap KBase (LaurentSeries KBase) c) = algebraMap L (LaurentSeries L) (algebraMap KBase L c)
  rw [algebraMap_laurentSeries_eq_single, coeffMap_single, algebraMap_laurentSeries_eq_single]

theorem coeffEmb_mem_K {x : LaurentSeries KBase} (hx : x ∈ K₀ t) : coeffEmb L x ∈ K L t := by
  rw [mem_adjoin_simple_iff] at hx ⊢
  obtain ⟨r, s, rfl⟩ := hx
  exact ⟨r.map (algebraMap KBase L), s.map (algebraMap KBase L), by rw [map_div₀, coeffEmb_aeval, coeffEmb_aeval]⟩

variable (F₀ t) in

abbrev E₀ (ht : t ∈ F₀) : IntermediateField (K₀ t) (LaurentSeries KBase) := extendScalars (K₀_le ht)

variable (F₀ t) in

abbrev E (ht : t ∈ F₀) : IntermediateField (K L t) (LaurentSeries L) := extendScalars (K_le L ht)

def φ : K₀ t →+* K L t := (coeffEmb L).restrict _ _ fun _ hx => coeffEmb_mem_K L hx

def ψ (ht : t ∈ F₀) : E₀ F₀ t ht →+* E L F₀ t ht :=
  (coeffEmb L).restrict _ _ fun _ hx => coeffEmb_mem_laurentBaseChange L ((mem_extendScalars _).mp hx)

theorem coe_φ (x : K₀ t) : (φ L x : LaurentSeries L) = coeffEmb L (x : LaurentSeries KBase) := rfl
theorem coe_ψ (ht : t ∈ F₀) (x : E₀ F₀ t ht) : (ψ L ht x : LaurentSeries L) = coeffEmb L (x : LaurentSeries KBase) := rfl

theorem ψ_compat (ht : t ∈ F₀) :
    (algebraMap (K L t) (E L F₀ t ht)).comp (φ L) = (ψ L ht).comp (algebraMap (K₀ t) (E₀ F₀ t ht)) := by
  apply RingHom.ext
  intro x
  apply Subtype.ext
  rfl

theorem isAlgebraic_coeffEmb (ht : t ∈ F₀) [FiniteDimensional (K₀ t) (E₀ F₀ t ht)] (f : LaurentSeries KBase) (hf : f ∈ F₀) :
    IsAlgebraic (K L t) (coeffEmb L f) := by
  have h1 : IsIntegral (K₀ t) (⟨f, (mem_extendScalars _).mpr hf⟩ : E₀ F₀ t ht) := Algebra.IsIntegral.isIntegral _
  have h2 := h1.map_of_comp_eq (φ L) (ψ L ht) (ψ_compat L ht)
  have h3 : IsIntegral (K L t) ((ψ L ht ⟨f, (mem_extendScalars _).mpr hf⟩ : E L F₀ t ht) : LaurentSeries L) := h2.algebraMap
  exact h3.isAlgebraic

theorem laurentBaseChange_eq_adjoin : laurentBaseChange L F₀ = IntermediateField.adjoin L (coeffEmb L '' (F₀ : Set (LaurentSeries KBase))) := rfl

theorem restrictScalars_adjoin_K (ht : t ∈ F₀) :
    (IntermediateField.adjoin (K L t) (coeffEmb L '' (F₀ : Set (LaurentSeries KBase)))).restrictScalars L
      = laurentBaseChange L F₀ := by
  have h1 : IntermediateField.adjoin (K L t) (coeffEmb L '' (F₀ : Set (LaurentSeries KBase))) ≤ E L F₀ t ht :=
    adjoin_le_iff.mpr (subset_adjoin L _)
  have h2 : laurentBaseChange L F₀ ≤
      (IntermediateField.adjoin (K L t) (coeffEmb L '' (F₀ : Set (LaurentSeries KBase)))).restrictScalars L :=
    adjoin_le_iff.mpr (subset_adjoin (K L t) _)
  exact le_antisymm (fun x hx => h1 hx) h2

theorem closure_image_eq :
    (Submonoid.closure (coeffEmb L '' (F₀ : Set (LaurentSeries KBase))) : Set (LaurentSeries L))
      = coeffEmb L '' (F₀ : Set (LaurentSeries KBase)) := by
  have : (coeffEmb L '' (F₀ : Set (LaurentSeries KBase))) = ((F₀.toSubfield.map (coeffEmb L)).toSubmonoid : Set (LaurentSeries L)) := by
    ext x; simp
  rw [this, Submonoid.closure_eq]

section Finite

variable (ht : t ∈ F₀) [FiniteDimensional (K₀ t) (E₀ F₀ t ht)]
include ht

theorem mem_span_image (x : LaurentSeries L) (hx : x ∈ laurentBaseChange L F₀) :
    x ∈ Submodule.span (K L t) (coeffEmb L '' (F₀ : Set (LaurentSeries KBase))) := by
  have hx' : x ∈ IntermediateField.adjoin (K L t) (coeffEmb L '' (F₀ : Set (LaurentSeries KBase))) := by
    rw [← mem_restrictScalars L, restrictScalars_adjoin_K L ht]; exact hx
  have halg : ∀ y ∈ coeffEmb L '' (F₀ : Set (LaurentSeries KBase)), IsAlgebraic (K L t) y := by
    rintro _ ⟨f, hf, rfl⟩; exact isAlgebraic_coeffEmb L ht f hf
  rw [← mem_toSubalgebra, adjoin_toSubalgebra_of_isAlgebraic halg] at hx'
  have hx'' : x ∈ Subalgebra.toSubmodule (Algebra.adjoin (K L t) (coeffEmb L '' (F₀ : Set (LaurentSeries KBase)))) := hx'
  rw [Algebra.adjoin_eq_span] at hx''
  rwa [closure_image_eq] at hx''

theorem mem_span_range {ι : Type*} (b : Module.Basis ι (K₀ t) (E₀ F₀ t ht)) (x : LaurentSeries L)
    (hx : x ∈ laurentBaseChange L F₀) :
    x ∈ Submodule.span (K L t) (Set.range fun i => ((ψ L ht (b i) : E L F₀ t ht) : LaurentSeries L)) := by
  refine Submodule.span_le.mpr ?_ (mem_span_image L ht x hx)
  rintro _ ⟨f, hf, rfl⟩
  have hrepr := b.linearCombination_repr ⟨f, (mem_extendScalars _).mpr hf⟩
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at hrepr
  have : coeffEmb L f = ∑ i ∈ (b.repr ⟨f, (mem_extendScalars _).mpr hf⟩).support,
      (φ L (b.repr ⟨f, (mem_extendScalars _).mpr hf⟩ i)) • ((ψ L ht (b i) : E L F₀ t ht) : LaurentSeries L) := by
    have h2 := congrArg (fun z : E₀ F₀ t ht => coeffEmb L (z : LaurentSeries KBase)) hrepr
    dsimp only at h2
    rw [← h2, AddSubmonoidClass.coe_finsetSum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [IntermediateField.coe_smul, Algebra.smul_def, map_mul, Algebra.smul_def]
    rfl
  rw [this]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem finite_and_finrank_le :
    Module.Finite (K L t) (E L F₀ t ht) ∧
      Module.finrank (K L t) (E L F₀ t ht) ≤ Module.finrank (K₀ t) (E₀ F₀ t ht) := by
  classical
  let b := Module.Free.chooseBasis (K₀ t) (E₀ F₀ t ht)
  let y : Module.Free.ChooseBasisIndex (K₀ t) (E₀ F₀ t ht) → E L F₀ t ht := fun i => ψ L ht (b i)
  have htop : ∀ x : E L F₀ t ht, x ∈ Submodule.span (K L t) (Set.range y) := fun x => by
    have hx := mem_span_range L ht b (x : LaurentSeries L) ((mem_extendScalars _).mp x.2)
    have hr : (Set.range fun i => ((ψ L ht (b i) : E L F₀ t ht) : LaurentSeries L))
        = (E L F₀ t ht).val.toLinearMap '' (Set.range y) := by
      rw [← Set.range_comp]; rfl
    rw [hr, Submodule.span_image] at hx
    obtain ⟨z, hz, hzx⟩ := Submodule.mem_map.mp hx
    have hzx' : z = x := Subtype.ext hzx
    exact hzx' ▸ hz
  have hspan : Submodule.span (K L t) (Set.range y) = ⊤ := eq_top_iff.mpr fun x _ => htop x
  have hfin : Module.Finite (K L t) (E L F₀ t ht) :=
    ⟨by rw [← hspan]; exact Submodule.fg_span (Set.finite_range y)⟩
  refine ⟨hfin, ?_⟩
  conv_rhs => rw [Module.finrank_eq_card_chooseBasisIndex]
  conv_lhs => rw [← finrank_top, ← hspan]
  calc Module.finrank (K L t) (Submodule.span (K L t) (Set.range y))
        ≤ (Set.range y).toFinset.card := finrank_span_le_card _
    _ ≤ Fintype.card (Module.Free.ChooseBasisIndex (K₀ t) (E₀ F₀ t ht)) := by
        rw [Set.toFinset_range]; exact Finset.card_image_le.trans (by rw [Finset.card_univ])

end Finite

theorem linearIndependent_pow_mul (ht : t ∈ F₀) (htr : Transcendental KBase t) {ι : Type*}
    {v : ι → E₀ F₀ t ht} (hv : LinearIndependent (K₀ t) v) :
    LinearIndependent KBase fun p : ℕ × ι => t ^ p.1 * ((v p.2 : E₀ F₀ t ht) : LaurentSeries KBase) := by
  classical
  rw [linearIndependent_iff'] at hv ⊢
  intro S μ hS p hp
  let c : ι → LaurentSeries KBase := fun i =>
    ∑ q ∈ S, if q.2 = i then algebraMap KBase (LaurentSeries KBase) (μ q) * t ^ q.1 else 0
  have hcmem : ∀ i, c i ∈ K₀ t := fun i => by
    refine sum_mem fun q _ => ?_
    split_ifs
    · exact mul_mem ((K₀ t).algebraMap_mem _) (pow_mem (mem_adjoin_simple_self KBase t) _)
    · exact zero_mem _
  have hrel : ∑ i ∈ S.image Prod.snd, (⟨c i, hcmem i⟩ : K₀ t) • v i = 0 := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum, ZeroMemClass.coe_zero]
    have h1 : ∀ i, ((((⟨c i, hcmem i⟩ : K₀ t) • v i : E₀ F₀ t ht)) : LaurentSeries KBase)
        = ∑ q ∈ S, if q.2 = i then
            algebraMap KBase (LaurentSeries KBase) (μ q) * t ^ q.1 * ((v i : E₀ F₀ t ht) : LaurentSeries KBase) else 0 := by
      intro i
      show c i * ((v i : E₀ F₀ t ht) : LaurentSeries KBase) = _
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun q _ => by by_cases h : q.2 = i <;> simp [h]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Eq.trans (Finset.sum_congr rfl fun q hq => ?_) hS
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_image_of_mem Prod.snd hq),
      Algebra.smul_def, mul_assoc]
  have hci : (⟨c p.2, hcmem p.2⟩ : K₀ t) = 0 := hv _ _ hrel p.2 (Finset.mem_image_of_mem Prod.snd hp)
  have hc0 : c p.2 = 0 := congrArg Subtype.val hci
  have hQ : aeval t (∑ q ∈ S, if q.2 = p.2 then monomial q.1 (μ q) else 0) = 0 := by
    rw [map_sum, ← hc0]
    exact Finset.sum_congr rfl fun q _ => by by_cases h : q.2 = p.2 <;> simp [h, aeval_monomial]
  have hQ0 : (∑ q ∈ S, if q.2 = p.2 then monomial q.1 (μ q) else 0 : KBase[X]) = 0 :=
    transcendental_iff_injective.mp htr (by rw [map_zero]; exact hQ)
  have hco := congrArg (fun P : KBase[X] => P.coeff p.1) hQ0
  beta_reduce at hco
  rw [finsetSum_coeff, coeff_zero, Finset.sum_eq_single p] at hco
  · simpa using hco
  · intro q _ hqp
    by_cases h2 : q.2 = p.2
    · rw [if_pos h2, coeff_monomial, if_neg]
      intro h1
      exact hqp (Prod.ext h1 h2)
    · rw [if_neg h2, coeff_zero]
  · intro hpS
    exact absurd hp hpS

theorem exists_common_denom {ι : Type*} (s : Finset ι) (g : ι → K L t) :
    ∃ d : L[X], aeval (coeffEmb L t) d ≠ 0 ∧
      ∀ i ∈ s, ∃ p : L[X], aeval (coeffEmb L t) d * (g i : LaurentSeries L) = aeval (coeffEmb L t) p := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp, by simp⟩
  | insert a s has ih =>
    obtain ⟨d, hd, hs⟩ := ih
    obtain ⟨r, q, hrq⟩ := (mem_adjoin_simple_iff L _).mp (g a).2
    by_cases hq : aeval (coeffEmb L t) q = 0
    · refine ⟨d, hd, ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact ⟨0, by rw [hrq, hq, div_zero, mul_zero, map_zero]⟩
      · exact hs i hi
    · refine ⟨d * q, by rw [map_mul]; exact mul_ne_zero hd hq, ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · refine ⟨d * r, ?_⟩
        rw [hrq, map_mul, map_mul, mul_assoc, mul_div_cancel₀ _ hq]
      · obtain ⟨p, hp⟩ := hs i hi
        exact ⟨p * q, by rw [map_mul, map_mul, mul_right_comm, hp]⟩

theorem linearIndependent_ψ (ht : t ∈ F₀) (htr : Transcendental KBase t) {ι : Type*} [Fintype ι]
    {v : ι → E₀ F₀ t ht} (hv : LinearIndependent (K₀ t) v) :
    LinearIndependent (K L t) fun i => ψ L ht (v i) := by
  classical
  have hw := linearIndependent_coeffEmb (L := L) (linearIndependent_pow_mul ht htr hv)
  rw [linearIndependent_iff'] at hw ⊢
  intro s g hg i hi
  obtain ⟨d, hd, hs⟩ := exists_common_denom L Finset.univ g
  choose! P hP using hs

  have hg' : ∑ j ∈ s, aeval (coeffEmb L t) (P j) * coeffEmb L ((v j : E₀ F₀ t ht) : LaurentSeries KBase) = 0 := by
    have := congrArg (fun z : E L F₀ t ht => aeval (coeffEmb L t) d * (z : LaurentSeries L)) hg
    beta_reduce at this
    rw [ZeroMemClass.coe_zero, mul_zero, AddSubmonoidClass.coe_finsetSum, Finset.mul_sum] at this
    rw [← this]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [IntermediateField.coe_smul]
    show _ = aeval (coeffEmb L t) d * (((g j : K L t) : LaurentSeries L) * ((ψ L ht (v j) : E L F₀ t ht) : LaurentSeries L))
    rw [← mul_assoc, hP j (Finset.mem_univ j)]
    rfl

  let n : ℕ := (s.sup fun j => (P j).natDegree) + 1
  have hdeg : ∀ j ∈ s, (P j).natDegree < n := fun j hj =>
    Nat.lt_succ_of_le (Finset.le_sup (f := fun j => (P j).natDegree) hj)
  have hrel : ∑ p ∈ (Finset.range n) ×ˢ s,
      (P p.2).coeff p.1 • coeffEmb L (t ^ p.1 * ((v p.2 : E₀ F₀ t ht) : LaurentSeries KBase)) = 0 := by
    rw [Finset.sum_product_right, ← hg']
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [aeval_eq_sum_range' (hdeg j hj), Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_pow, smul_mul_assoc]
  have hcoeff : ∀ j ∈ s, ∀ k ∈ Finset.range n, (P j).coeff k = 0 := fun j hj k hk =>
    hw ((Finset.range n) ×ˢ s) (fun p => (P p.2).coeff p.1) hrel (k, j) (Finset.mem_product.mpr ⟨hk, hj⟩)
  have hP0 : P i = 0 := by
    ext k
    by_cases hk : k < n
    · rw [hcoeff i hi k (Finset.mem_range.mpr hk), coeff_zero]
    · rw [coeff_zero, coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (hdeg i hi) (not_lt.mp hk))]
  have h3 : aeval (coeffEmb L t) d * (g i : LaurentSeries L) = 0 := by
    rw [hP i (Finset.mem_univ i), hP0, map_zero]
  exact Subtype.ext ((mul_eq_zero.mp h3).resolve_left hd)

theorem relfinrank_eq (ht : t ∈ F₀) (htr : Transcendental KBase t) :
    relfinrank (K L t) (laurentBaseChange L F₀) = relfinrank (K₀ t) F₀ := by
  classical
  rw [relfinrank_eq_finrank_of_le (K_le L ht), relfinrank_eq_finrank_of_le (K₀_le ht)]
  change Module.finrank (K L t) (E L F₀ t ht) = Module.finrank (K₀ t) (E₀ F₀ t ht)
  by_cases hfin : FiniteDimensional (K₀ t) (E₀ F₀ t ht)
  · obtain ⟨hfinE, hle⟩ := finite_and_finrank_le L ht
    haveI := hfinE
    refine le_antisymm hle ?_
    let b := Module.Free.chooseBasis (K₀ t) (E₀ F₀ t ht)
    have hind := linearIndependent_ψ L ht htr b.linearIndependent
    rw [Module.finrank_eq_card_chooseBasisIndex]
    exact hind.fintype_card_le_finrank
  · rw [Module.finrank_of_not_finite hfin]
    by_contra hE
    have hE' : 0 < Module.finrank (K L t) (E L F₀ t ht) := Nat.pos_of_ne_zero hE
    haveI : Module.Finite (K L t) (E L F₀ t ht) := Module.finite_of_finrank_pos hE'
    apply hfin

    have hrank : Module.rank (K₀ t) (E₀ F₀ t ht) ≤ Module.finrank (K L t) (E L F₀ t ht) := by
      refine _root_.rank_le fun s hs => ?_
      have hind := linearIndependent_ψ L ht htr hs
      simpa using hind.fintype_card_le_finrank
    exact Module.rank_lt_aleph0_iff.mp (lt_of_le_of_lt hrank (Cardinal.natCast_lt_aleph0))

end TransportDev

end

theorem relfinrank_baseChange (L : Type*) [Field L] [Algebra KBase L]
    (F₀ : IntermediateField KBase (LaurentSeries KBase)) (t : LaurentSeries KBase)
    (ht : t ∈ F₀) (htr : Transcendental KBase t) :
    IntermediateField.relfinrank
        (IntermediateField.adjoin L ({coeffEmb L t} : Set (LaurentSeries L)))
        (laurentBaseChange L F₀) =
      IntermediateField.relfinrank
        (IntermediateField.adjoin KBase ({t} : Set (LaurentSeries KBase))) F₀ :=
  TransportDev.relfinrank_eq L ht htr


end ModularCurve.LaurentConstantExtension
#print axioms ModularCurve.LaurentConstantExtension.relfinrank_baseChange
