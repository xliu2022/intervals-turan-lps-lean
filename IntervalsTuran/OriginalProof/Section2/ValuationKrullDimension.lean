/- Complete valuation dimension and algebraic value-group proofs from the pinned source. -/
module
public import IntervalsTuran.OriginalProof.Section2.ResidueValuationSubring
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.Tactic
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace AbhFinSol

open ValuationSubring

lemma finite_of_krullDim_lt_top (P : Type*) [LinearOrder P] (h : Order.krullDim P < ⊤) :
    Finite P := by
  by_contra hinf
  rw [not_finite_iff_infinite] at hinf
  have hn : ∀ n : ℕ, (n : WithBot ℕ∞) ≤ Order.krullDim P := by
    intro n
    rw [Order.le_krullDim_iff]
    obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq P (n + 1)
    refine ⟨⟨n, fun i => s.orderEmbOfFin hs i, fun i => ?_⟩, rfl⟩
    exact (s.orderEmbOfFin hs).strictMono (Fin.castSucc_lt_succ)
  have htop : Order.krullDim P = ⊤ := by
    have hne : Order.krullDim P ≠ ⊥ := Order.krullDim_ne_bot_iff.mpr inferInstance
    obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.mp hne
    rw [← hd] at hn ⊢
    have hd' : d = ⊤ := ENat.eq_top_iff_forall_ge.mpr (fun m => by exact_mod_cast hn m)
    rw [hd']; rfl
  exact h.ne htop

end AbhFinSol

open AbhFinSol in
theorem ValuationSubring.finite_primeSpectrum_of_ringKrullDim_lt_top {L : Type*} [Field L] (A : ValuationSubring L) (h : ringKrullDim A < ⊤) :
    Finite (PrimeSpectrum A) := by
  have e := ValuationSubring.primeSpectrumOrderEquiv A
  have hdim : Order.krullDim {S // A ≤ S} < ⊤ := by
    rw [← Order.krullDim_eq_of_orderIso e, Order.krullDim_orderDual]; exact h
  have hfin : Finite {S // A ≤ S} := finite_of_krullDim_lt_top _ hdim
  exact Finite.of_equiv _ e.toEquiv.symm


open IsLocalRing

namespace CompVIccSol

variable {L : Type*} [Field L] (A S : ValuationSubring L) (h : A ≤ S)

def subtypeIso {α β : Type*} [LE α] [LE β] (f : α ≃o β) {p : α → Prop} {q : β → Prop}
    (hpq : ∀ a, p a ↔ q (f a)) : {a // p a} ≃o {b // q b} where
  toEquiv := f.toEquiv.subtypeEquiv hpq
  map_rel_iff' {a b} := by
    change f a ≤ f b ↔ (a : α) ≤ b
    exact f.map_rel_iff

abbrev Ω (A : ValuationSubring L) := {T : ValuationSubring L // A ≤ T}

def σ : Ω A := ⟨S, h⟩

noncomputable def isoIic :
    {P : (PrimeSpectrum A)ᵒᵈ // OrderDual.ofDual P ∈
        PrimeSpectrum.zeroLocus ((A.idealOfLE S h : Ideal A) : Set A)} ≃o Set.Iic (σ A S h) :=
  subtypeIso (ValuationSubring.primeSpectrumOrderEquiv A) fun P => by
    change (A.idealOfLE S h : Set A) ⊆ (OrderDual.ofDual P).asIdeal ↔
      (⟨A.ofPrime (OrderDual.ofDual P).asIdeal, _⟩ : Ω A) ≤ ⟨S, h⟩
    rw [SetLike.coe_subset_coe]
    constructor
    · intro hle
      change A.ofPrime (OrderDual.ofDual P).asIdeal ≤ S
      conv_rhs => rw [← ValuationSubring.ofPrime_idealOfLE A S h]
      exact ValuationSubring.ofPrime_le_of_le A _ _ hle
    · intro hle
      change A.ofPrime (OrderDual.ofDual P).asIdeal ≤ S at hle
      have := ValuationSubring.idealOfLE_le_of_le A _ _ (A.le_ofPrime _) h hle
      rwa [ValuationSubring.idealOfLE_ofPrime] at this

theorem krullDim_zeroLocus_eq :
    Order.krullDim (PrimeSpectrum.zeroLocus ((A.idealOfLE S h : Ideal A) : Set A)) =
      Order.krullDim (Set.Iic (σ A S h)) := by
  rw [← Order.krullDim_eq_of_orderIso (isoIic A S h), ← Order.krullDim_orderDual]
  exact Order.krullDim_eq_of_orderIso
    { toEquiv := Equiv.refl _
      map_rel_iff' := Iff.rfl }

theorem ringKrullDim_residueValuationSubring :
    ringKrullDim (A.residueValuationSubring S h) =
      Order.krullDim (PrimeSpectrum.zeroLocus ((A.idealOfLE S h : Ideal A) : Set A)) :=
  Order.krullDim_eq_of_orderIso
    (Ideal.primeSpectrumOrderIsoZeroLocusOfSurj (A.toResidueValuationSubring S h)
      (A.toResidueValuationSubring_surjective S h) (A.ker_toResidueValuationSubring S h))

theorem ringKrullDim_ofPrime_pair (Q P : Ideal A) [Q.IsPrime] [P.IsPrime] (hQP : Q ≤ P) :
    ringKrullDim ((A.ofPrime P).residueValuationSubring (A.ofPrime Q)
        (ValuationSubring.ofPrime_le_of_le A Q P hQP)) =
      Order.krullDim (Set.Icc (⟨Q, inferInstance⟩ : PrimeSpectrum A) ⟨P, inferInstance⟩) := by
  have h' : A.ofPrime P ≤ A.ofPrime Q := ValuationSubring.ofPrime_le_of_le A Q P hQP
  rw [ringKrullDim_residueValuationSubring (A.ofPrime P) (A.ofPrime Q) h',
    krullDim_zeroLocus_eq (A.ofPrime P) (A.ofPrime Q) h']

  let e₁ : Set.Iic (σ (A.ofPrime P) (A.ofPrime Q) h') ≃o
      {T : Ω A // A.ofPrime P ≤ T.1 ∧ T.1 ≤ A.ofPrime Q} :=
    { toFun := fun T => ⟨⟨T.1.1, (A.le_ofPrime P).trans T.1.2⟩, T.1.2, T.2⟩
      invFun := fun T => ⟨⟨T.1.1, T.2.1⟩, T.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  let e₂ : {q : (PrimeSpectrum A)ᵒᵈ // OrderDual.ofDual q ∈
      Set.Icc (⟨Q, inferInstance⟩ : PrimeSpectrum A) ⟨P, inferInstance⟩} ≃o
      {T : Ω A // A.ofPrime P ≤ T.1 ∧ T.1 ≤ A.ofPrime Q} :=
    subtypeIso (ValuationSubring.primeSpectrumOrderEquiv A) fun q => by
      change Q ≤ (OrderDual.ofDual q).asIdeal ∧ (OrderDual.ofDual q).asIdeal ≤ P ↔
        A.ofPrime P ≤ A.ofPrime (OrderDual.ofDual q).asIdeal ∧
          A.ofPrime (OrderDual.ofDual q).asIdeal ≤ A.ofPrime Q
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨ValuationSubring.ofPrime_le_of_le A _ _ h2,
          ValuationSubring.ofPrime_le_of_le A _ _ h1⟩
      · rintro ⟨h1, h2⟩
        constructor
        · have := ValuationSubring.idealOfLE_le_of_le A _ _ (A.le_ofPrime _) (A.le_ofPrime _) h2
          rwa [ValuationSubring.idealOfLE_ofPrime, ValuationSubring.idealOfLE_ofPrime] at this
        · have := ValuationSubring.idealOfLE_le_of_le A _ _ (A.le_ofPrime _) (A.le_ofPrime _) h1
          rwa [ValuationSubring.idealOfLE_ofPrime, ValuationSubring.idealOfLE_ofPrime] at this
  rw [Order.krullDim_eq_of_orderIso e₁, ← Order.krullDim_eq_of_orderIso e₂,
    ← Order.krullDim_orderDual (α := Set.Icc _ _)]
  exact Order.krullDim_eq_of_orderIso
    { toEquiv := Equiv.refl _
      map_rel_iff' := Iff.rfl }

end CompVIccSol

theorem ValuationSubring.ringKrullDim_residueValuationSubring_ofPrime_eq_krullDim_Icc
    {L : Type*} [Field L] (A : ValuationSubring L) (Q P : Ideal A) [Q.IsPrime] [P.IsPrime]
    (hQP : Q ≤ P) :
    ringKrullDim ((A.ofPrime P).residueValuationSubring (A.ofPrime Q)
        (ValuationSubring.ofPrime_le_of_le A Q P hQP)) =
      Order.krullDim (Set.Icc (⟨Q, inferInstance⟩ : PrimeSpectrum A) ⟨P, inferInstance⟩) :=
  CompVIccSol.ringKrullDim_ofPrime_pair A Q P hQP


namespace AbhSol

open ValuationSubring

section General

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

lemma zpow_eq_one_imp {γ : Γ₀} (h1 : γ < 1) {m : ℤ} (hm : γ ^ m = 1) : m = 0 := by
  have key : ∀ n : ℕ, γ ^ (n : ℤ) = 1 → n = 0 := by
    intro n hn
    by_contra hne
    rw [zpow_natCast] at hn
    exact absurd hn (pow_lt_one₀ (zero_le') h1 hne).ne
  rcases le_or_gt 0 m with hpos | hneg
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hpos
    have := key n hm
    simp [this]
  · have hm' : γ ^ (-m) = 1 := by rw [zpow_neg, hm, inv_one]
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hneg.le)
    rw [hn] at hm'
    have := key n hm'
    omega

lemma exists_ne_map_eq_of_sum_eq_zero {R : Type*} [CommRing R] (v : Valuation R Γ₀)
    {ι : Type*} (s : Finset ι) (t : ι → R) (hs : s.Nonempty) (ht : ∀ i ∈ s, v (t i) ≠ 0)
    (hsum : ∑ i ∈ s, t i = 0) : ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ v (t i) = v (t j) := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨i₀, hi₀, hmax⟩ := s.exists_max_image (fun i => v (t i)) hs
  have hlt : ∀ j ∈ s.erase i₀, v (t j) < v (t i₀) := by
    intro j hj
    obtain ⟨hji, hjs⟩ := Finset.mem_erase.mp hj
    exact lt_of_le_of_ne (hmax j hjs) (hcon j hjs i₀ hi₀ hji)
  have hrest : v (∑ j ∈ s.erase i₀, t j) < v (t i₀) := v.map_sum_lt (ht i₀ hi₀) hlt
  have hsplit : ∑ i ∈ s, t i = t i₀ + ∑ j ∈ s.erase i₀, t j := (Finset.add_sum_erase s t hi₀).symm
  have h : v (∑ i ∈ s, t i) = v (t i₀) := by rw [hsplit, v.map_add_eq_of_lt_left hrest]
  rw [hsum, map_zero] at h
  exact ht i₀ hi₀ h.symm

end General

section Main

variable (K : Type*) {L : Type*} [Field K] [Field L] [Algebra K L] (A : ValuationSubring L)

def resHom : A.comap (algebraMap K L) →+* A :=
  (algebraMap K L).restrict (A.comap (algebraMap K L)).toSubring A.toSubring (fun _ hx => hx)

@[scoped simp] lemma coe_resHom_apply (c : A.comap (algebraMap K L)) :
    ((resHom K A c : A) : L) = algebraMap K L c := rfl

def ValIndep {b : ℕ} (x : Fin b → L) : Prop :=
  ∀ (c : K) (m : Fin b → ℤ), A.valuation (algebraMap K L c * ∏ k, x k ^ m k) = 1 → m = 0

variable {K A}

lemma valuation_eq_one_of_le {S : ValuationSubring L} (h : A ≤ S) {y : L}
    (hy : A.valuation y = 1) : S.valuation y = 1 := by
  rw [← mapOfLE_valuation_apply A S h, hy, map_one]

lemma dagger {P Q : Ideal A} [P.IsPrime] [Q.IsPrime]
    (hinv : Ideal.comap (resHom K A) P = Ideal.comap (resHom K A) Q) (c : K)
    (h0 : (ofPrime A P).valuation (algebraMap K L c) = 1) :
    (ofPrime A Q).valuation (algebraMap K L c) = 1 := by
  have key : ∀ c : K, ∀ hc : algebraMap K L c ∈ A,
      (ofPrime A P).valuation (algebraMap K L c) = 1 →
      (ofPrime A Q).valuation (algebraMap K L c) = 1 := by
    intro c hc hP
    have hP' : (⟨algebraMap K L c, hc⟩ : A) ∈ P.primeCompl :=
      (ofPrime_valuation_eq_one_iff_mem_primeCompl A P ⟨_, hc⟩).mp hP
    have hQ' : (⟨algebraMap K L c, hc⟩ : A) ∈ Q.primeCompl := by
      rw [Ideal.mem_primeCompl_iff] at hP' ⊢
      intro hQ
      apply hP'
      have h1 : (⟨c, hc⟩ : A.comap (algebraMap K L)) ∈ Ideal.comap (resHom K A) Q := hQ
      rw [← hinv] at h1
      exact h1
    exact (ofPrime_valuation_eq_one_iff_mem_primeCompl A Q ⟨_, hc⟩).mpr hQ'
  rcases A.mem_or_inv_mem (algebraMap K L c) with hc | hc
  · exact key c hc h0
  · have hc' : algebraMap K L c⁻¹ ∈ A := by rwa [map_inv₀]
    have h0' : (ofPrime A P).valuation (algebraMap K L c⁻¹) = 1 := by
      rw [map_inv₀, map_inv₀, h0, inv_one]
    have h1 := key c⁻¹ hc' h0'
    rwa [map_inv₀, map_inv₀, inv_eq_one] at h1

lemma valIndep_cons {P Q : Ideal A} [P.IsPrime] [Q.IsPrime] (hPQ : P ≤ Q)
    (hinv : Ideal.comap (resHom K A) P = Ideal.comap (resHom K A) Q)
    (f : A) (hfQ : f ∈ Q) (hfP : f ∉ P) {b : ℕ} (x : Fin b → A) (hx : ∀ k, x k ∉ Q)
    (hVI : ValIndep K A (fun k => (x k : L))) :
    ValIndep K A (Fin.cons (f : L) (fun k => (x k : L)) : Fin (b + 1) → L) := by
  intro c m hm
  set O₀ := ofPrime A P
  set O₁ := ofPrime A Q
  have hA0 : A ≤ O₀ := le_ofPrime A P
  have hA1 : A ≤ O₁ := le_ofPrime A Q
  rw [Fin.prod_univ_succ] at hm
  simp only [Fin.cons_zero, Fin.cons_succ] at hm
  have hf0 : O₀.valuation (f : L) = 1 :=
    (ofPrime_valuation_eq_one_iff_mem_primeCompl A P f).mpr hfP
  have hx0 : ∀ k, O₀.valuation (x k : L) = 1 := fun k =>
    (ofPrime_valuation_eq_one_iff_mem_primeCompl A P (x k)).mpr (fun h => hx k (hPQ h))
  have hx1 : ∀ k, O₁.valuation (x k : L) = 1 := fun k =>
    (ofPrime_valuation_eq_one_iff_mem_primeCompl A Q (x k)).mpr (hx k)
  have hf1 : O₁.valuation (f : L) < 1 := by
    have hle : O₁.valuation (f : L) ≤ 1 := (O₁.valuation_le_one_iff _).mpr (hA1 f.2)
    have hne : O₁.valuation (f : L) ≠ 1 := fun h =>
      (Ideal.mem_primeCompl_iff.mp
        ((ofPrime_valuation_eq_one_iff_mem_primeCompl A Q f).mp h)) hfQ
    exact lt_of_le_of_ne hle hne

  have h0 : O₀.valuation (algebraMap K L c) = 1 := by
    have h := valuation_eq_one_of_le hA0 hm
    rw [map_mul, map_mul, map_prod, map_zpow₀, hf0, one_zpow, one_mul] at h
    simp_rw [map_zpow₀, hx0, one_zpow, Finset.prod_const_one, mul_one] at h
    exact h

  have h1 : O₁.valuation (algebraMap K L c) = 1 := dagger hinv c h0

  have hm0 : m 0 = 0 := by
    have h := valuation_eq_one_of_le hA1 hm
    rw [map_mul, map_mul, map_prod, map_zpow₀, h1, one_mul] at h
    simp_rw [map_zpow₀, hx1, one_zpow, Finset.prod_const_one, mul_one] at h
    exact zpow_eq_one_imp hf1 h

  have hrest : (fun k : Fin b => m k.succ) = 0 := by
    apply hVI c
    rw [hm0, zpow_zero, one_mul] at hm
    exact hm
  funext i
  refine Fin.cases ?_ ?_ i
  · exact hm0
  · intro j; exact congr_fun hrest j

variable (K A)

lemma extraction (s : LTSeries (PrimeSpectrum A)) :
    ∃ (s₀ : LTSeries (PrimeSpectrum (A.comap (algebraMap K L)))) (b : ℕ) (x : Fin b → A),
      s₀.head = PrimeSpectrum.comap (resHom K A) s.head ∧
      (∀ k, x k ∉ s.head.asIdeal) ∧
      ValIndep K A (fun k => (x k : L)) ∧
      s.length ≤ s₀.length + b := by
  induction s using RelSeries.inductionOn with
  | singleton P =>
    refine ⟨RelSeries.singleton _ (PrimeSpectrum.comap (resHom K A) P), 0, Fin.elim0, ?_, ?_, ?_, ?_⟩
    · simp
    · intro k; exact k.elim0
    · intro c m _; funext k; exact k.elim0
    · simp
  | cons p P hP ih =>
    obtain ⟨s₀, b, x, hhead, hx, hVI, hlen⟩ := ih
    have hlt : P < p.head := hP
    have hle : P.asIdeal ≤ p.head.asIdeal := (PrimeSpectrum.asIdeal_le_asIdeal _ _).mpr hlt.le
    have hcomap_le :
        PrimeSpectrum.comap (resHom K A) P ≤ PrimeSpectrum.comap (resHom K A) p.head :=
      (PrimeSpectrum.asIdeal_le_asIdeal _ _).mp (Ideal.comap_mono hle)
    by_cases hvis : PrimeSpectrum.comap (resHom K A) P < PrimeSpectrum.comap (resHom K A) p.head
    ·
      have hrel : PrimeSpectrum.comap (resHom K A) P < s₀.head := by rwa [hhead]
      refine ⟨s₀.cons _ hrel, b, x, ?_, ?_, hVI, ?_⟩
      · simp only [RelSeries.head_cons]
      · intro k hk
        rw [RelSeries.head_cons] at hk
        exact hx k (hle hk)
      · simp only [RelSeries.cons_length]; omega
    ·
      have heq : PrimeSpectrum.comap (resHom K A) P = PrimeSpectrum.comap (resHom K A) p.head :=
        eq_of_le_of_not_lt hcomap_le hvis
      have hne : P.asIdeal ≠ p.head.asIdeal := fun h => hlt.ne (PrimeSpectrum.ext h)
      obtain ⟨f, hfQ, hfP⟩ : ∃ f, f ∈ p.head.asIdeal ∧ f ∉ P.asIdeal :=
        SetLike.exists_of_lt (hle.lt_of_ne hne)
      have hinv : Ideal.comap (resHom K A) P.asIdeal = Ideal.comap (resHom K A) p.head.asIdeal := by
        have h := congrArg PrimeSpectrum.asIdeal heq
        simpa using h
      refine ⟨s₀, b + 1, Fin.cons f x, ?_, ?_, ?_, ?_⟩
      · rw [RelSeries.head_cons, heq]; exact hhead
      · intro k
        rw [RelSeries.head_cons]
        refine Fin.cases ?_ ?_ k
        · simpa using hfP
        · intro j; simp only [Fin.cons_succ]; exact fun h => hx j (hle h)
      · have h := valIndep_cons hle hinv f hfQ hfP x hx hVI
        have hfun : (fun k => ((Fin.cons f x : Fin (b + 1) → A) k : L)) =
            (Fin.cons (f : L) (fun k => (x k : L)) : Fin (b + 1) → L) := by
          funext k
          refine Fin.cases ?_ ?_ k
          · simp
          · intro j; simp
        rw [hfun]; exact h
      · simp only [RelSeries.cons_length]; omega

variable {K A}

lemma algebraicIndependent_of_valIndep {b : ℕ} (x : Fin b → L) (hx0 : ∀ k, x k ≠ 0)
    (hVI : ValIndep K A x) : AlgebraicIndependent K x := by
  classical
  rw [algebraicIndependent_iff]
  intro p hp
  by_contra hp0
  set t : (Fin b →₀ ℕ) → L := fun μ => algebraMap K L (p.coeff μ) * ∏ k, x k ^ (μ k) with ht
  have hsum : ∑ μ ∈ p.support, t μ = 0 := by
    have h := hp
    rw [p.as_sum, map_sum] at h
    simp_rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero (x i))] at h
    exact h
  have hsupp : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp0
  have htne : ∀ μ ∈ p.support, A.valuation (t μ) ≠ 0 := by
    intro μ hμ
    rw [Valuation.ne_zero_iff]
    refine mul_ne_zero ?_ ?_
    · exact (map_ne_zero (algebraMap K L)).mpr (MvPolynomial.mem_support_iff.mp hμ)
    · exact Finset.prod_ne_zero_iff.mpr (fun k _ => pow_ne_zero _ (hx0 k))
  obtain ⟨μ, hμ, ν, hν, hμν, hval⟩ :=
    exists_ne_map_eq_of_sum_eq_zero A.valuation p.support t hsupp htne hsum
  have htν : t ν ≠ 0 := (Valuation.ne_zero_iff _).mp (htne ν hν)
  set c : K := p.coeff μ / p.coeff ν with hc
  set m : Fin b → ℤ := fun k => (μ k : ℤ) - (ν k : ℤ) with hm_def
  have hquot : algebraMap K L c * ∏ k, x k ^ m k = t μ / t ν := by
    simp only [ht, hc, hm_def, map_div₀]
    rw [Finset.prod_congr rfl (fun k _ => zpow_sub₀ (hx0 k) _ _), Finset.prod_div_distrib]
    simp_rw [zpow_natCast]
    rw [div_mul_div_comm]
  have hone : A.valuation (algebraMap K L c * ∏ k, x k ^ m k) = 1 := by
    rw [hquot, map_div₀, hval, div_self (htne ν hν)]
  have hm := hVI c m hone
  apply hμν
  ext k
  have h := congr_fun hm k
  simp only [hm_def, Pi.zero_apply, sub_eq_zero, Nat.cast_inj] at h
  exact h

end Main

end AbhSol

open AbhSol in
theorem ValuationSubring.ringKrullDim_le_ringKrullDim_comap_add_trdeg
    {K L : Type*} [Field K] [Field L] [Algebra K L] (A : ValuationSubring L) :
    ringKrullDim A ≤ ringKrullDim (A.comap (algebraMap K L)) +
      (Cardinal.toENat (Algebra.trdeg K L) : WithBot ℕ∞) := by
  classical
  change Order.krullDim (PrimeSpectrum A) ≤
    Order.krullDim (PrimeSpectrum (A.comap (algebraMap K L))) + _
  refine iSup_le fun s => ?_
  obtain ⟨s₀, b, x, -, hx, hVI, hlen⟩ := extraction K A s
  have hx0 : ∀ k, ((x k : A) : L) ≠ 0 := by
    intro k h
    apply hx k
    have h' : x k = 0 := Subtype.ext h
    rw [h']; exact Ideal.zero_mem _
  have hind : AlgebraicIndependent K (fun k => (x k : L)) :=
    algebraicIndependent_of_valIndep _ hx0 hVI
  have hcard : (b : ℕ∞) ≤ Cardinal.toENat (Algebra.trdeg K L) := by
    have h := OrderHomClass.mono Cardinal.toENat hind.lift_cardinalMk_le_trdeg
    simpa using h
  have h1 : (s₀.length : WithBot ℕ∞) ≤ Order.krullDim (PrimeSpectrum (A.comap (algebraMap K L))) :=
    Order.LTSeries.length_le_krullDim s₀
  have h2 : ((b : ℕ∞) : WithBot ℕ∞) ≤ (Cardinal.toENat (Algebra.trdeg K L) : WithBot ℕ∞) := by
    exact_mod_cast hcard
  calc (s.length : WithBot ℕ∞) ≤ ((s₀.length + b : ℕ) : WithBot ℕ∞) := by exact_mod_cast hlen
    _ = (s₀.length : WithBot ℕ∞) + ((b : ℕ∞) : WithBot ℕ∞) := by push_cast; rfl
    _ ≤ _ := add_le_add h1 h2


namespace AbhRatSol

open ValuationSubring

def unitInts (B : ValuationSubring ℚ) : Submonoid ℤ :=
  (IsUnit.submonoid B).comap (algebraMap ℤ B)

lemma mem_unitInts {B : ValuationSubring ℚ} {n : ℤ} :
    n ∈ unitInts B ↔ IsUnit (algebraMap ℤ B n) := Iff.rfl

lemma unitInts_le_nonZeroDivisors (B : ValuationSubring ℚ) : unitInts B ≤ nonZeroDivisors ℤ := by
  intro n hn
  rw [mem_nonZeroDivisors_iff_ne_zero]
  rintro rfl
  rw [mem_unitInts, map_zero] at hn
  exact not_isUnit_zero hn

lemma isUnit_den (B : ValuationSubring ℚ) (x : B) : IsUnit (algebraMap ℤ B ((x : ℚ).den : ℤ)) := by
  set r : ℚ := (x : ℚ) with hr
  have hcop : IsCoprime r.num (r.den : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs, Int.natAbs_natCast]
    exact r.reduced
  obtain ⟨u, v, huv⟩ := hcop
  have hden0 : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_ne_zero

  have hinv : ((r.den : ℚ))⁻¹ = u * r + v := by
    have h1 : (u : ℚ) * r.num + v * r.den = 1 := by exact_mod_cast huv
    have h2 : (r.num : ℚ) = r * r.den := by rw [Rat.mul_den_eq_num]
    rw [h2] at h1
    field_simp
    linarith [h1]
  have hmem : ((r.den : ℚ))⁻¹ ∈ B := by
    rw [hinv]
    exact B.add_mem _ _ (B.mul_mem _ _ (intCast_mem B u) x.2) (intCast_mem B v)
  refine ⟨⟨algebraMap ℤ B (r.den : ℤ), ⟨_, hmem⟩, ?_, ?_⟩, rfl⟩
  · apply Subtype.ext
    simp [hden0]
  · apply Subtype.ext
    simp [hden0]

scoped instance isLocalization (B : ValuationSubring ℚ) : IsLocalization (unitInts B) B := by
  rw [isLocalization_iff]
  refine ⟨fun n => n.2, fun z => ?_, fun {a b} h => ⟨1, by
    have : (a : ℚ) = b := by
      have h' := congrArg (fun t : B => (t : ℚ)) h
      simpa using h'
    exact_mod_cast congrArg (fun t => 1 * t) (show a = b by exact_mod_cast this)⟩⟩
  refine ⟨⟨(z : ℚ).num, ⟨((z : ℚ).den : ℤ), isUnit_den B z⟩⟩, ?_⟩
  apply Subtype.ext
  simp [Rat.mul_den_eq_num]

theorem ringKrullDim_le_one (B : ValuationSubring ℚ) : ringKrullDim B ≤ 1 := by
  have h : Ring.DimensionLEOne B :=
    Ring.DimensionLEOne.localization B (unitInts_le_nonZeroDivisors B)
  have : Ring.KrullDimLE 1 B := inferInstance
  exact (Ring.krullDimLE_iff).mp this

end AbhRatSol

open AbhRatSol in
theorem ValuationSubring.ringKrullDim_le_toENat_trdeg_rat_add_one
    {L : Type*} [Field L] [Algebra ℚ L] (A : ValuationSubring L) :
    ringKrullDim A ≤ (Cardinal.toENat (Algebra.trdeg ℚ L) : WithBot ℕ∞) + 1 := by
  have h := ValuationSubring.ringKrullDim_le_ringKrullDim_comap_add_trdeg (K := ℚ) A
  have h0 := ringKrullDim_le_one (A.comap (algebraMap ℚ L))
  calc ringKrullDim A ≤ ringKrullDim (A.comap (algebraMap ℚ L)) +
        (Cardinal.toENat (Algebra.trdeg ℚ L) : WithBot ℕ∞) := h
    _ ≤ 1 + (Cardinal.toENat (Algebra.trdeg ℚ L) : WithBot ℕ∞) := add_le_add h0 le_rfl
    _ = _ := add_comm _ _


namespace TorSol

lemma exists_ne_map_eq_of_sum_eq_zero {R : Type*} [CommRing R]
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation R Γ₀)
    {ι : Type*} (s : Finset ι) (t : ι → R) (hs : s.Nonempty) (ht : ∀ i ∈ s, v (t i) ≠ 0)
    (hsum : ∑ i ∈ s, t i = 0) : ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ v (t i) = v (t j) := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨i₀, hi₀, hmax⟩ := s.exists_max_image (fun i => v (t i)) hs
  have hlt : ∀ j ∈ s.erase i₀, v (t j) < v (t i₀) := by
    intro j hj
    obtain ⟨hji, hjs⟩ := Finset.mem_erase.mp hj
    exact lt_of_le_of_ne (hmax j hjs) (hcon j hjs i₀ hi₀ hji)
  have hrest : v (∑ j ∈ s.erase i₀, t j) < v (t i₀) := v.map_sum_lt (ht i₀ hi₀) hlt
  have hsplit : ∑ i ∈ s, t i = t i₀ + ∑ j ∈ s.erase i₀, t j := (Finset.add_sum_erase s t hi₀).symm
  have h : v (∑ i ∈ s, t i) = v (t i₀) := by rw [hsplit, v.map_add_eq_of_lt_left hrest]
  rw [hsum, map_zero] at h
  exact ht i₀ hi₀ h.symm

lemma exists_lt_valuation_eq {E F : Type*} [Field E] [Field F] [Algebra E F]
    (O : ValuationSubring F) {g : F} (hg : g ≠ 0) {p : Polynomial E} (hp : p ≠ 0)
    (hpg : Polynomial.aeval g p = 0) :
    ∃ i j : ℕ, i < j ∧ p.coeff i ≠ 0 ∧ p.coeff j ≠ 0 ∧
      O.valuation (algebraMap E F (p.coeff i) * g ^ i) =
        O.valuation (algebraMap E F (p.coeff j) * g ^ j) := by
  classical
  set t : ℕ → F := fun i => algebraMap E F (p.coeff i) * g ^ i with ht
  have hsum : ∑ i ∈ p.support, t i = 0 := by
    have h := hpg
    rw [Polynomial.aeval_eq_sum_range] at h

    have h' : ∑ i ∈ Finset.range (p.natDegree + 1), t i = ∑ i ∈ p.support, t i := by
      symm
      refine Finset.sum_subset (fun i hi => ?_) (fun i _ hi => ?_)
      · exact Finset.mem_range_succ_iff.mpr (Polynomial.le_natDegree_of_mem_supp i hi)
      · have h0 : p.coeff i = 0 := by simpa [Polynomial.mem_support_iff] using hi
        simp [ht, h0]
    rw [← h']
    simpa [ht, Algebra.smul_def] using h
  have hsupp : p.support.Nonempty := Polynomial.support_nonempty.mpr hp
  have htne : ∀ i ∈ p.support, O.valuation (t i) ≠ 0 := by
    intro i hi
    rw [Valuation.ne_zero_iff]
    refine mul_ne_zero ?_ (pow_ne_zero _ hg)
    exact (map_ne_zero (algebraMap E F)).mpr (Polynomial.mem_support_iff.mp hi)
  obtain ⟨i, hi, j, hj, hij, hval⟩ :=
    exists_ne_map_eq_of_sum_eq_zero O.valuation p.support t hsupp htne hsum
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact ⟨i, j, hlt, Polynomial.mem_support_iff.mp hi, Polynomial.mem_support_iff.mp hj, hval⟩
  · exact ⟨j, i, hlt, Polynomial.mem_support_iff.mp hj, Polynomial.mem_support_iff.mp hi,
      hval.symm⟩

end TorSol

open TorSol in
theorem ValuationSubring.exists_pow_valuation_eq_valuation_algebraMap_of_isAlgebraic
    {E F : Type*} [Field E] [Field F] [Algebra E F] [Algebra.IsAlgebraic E F]
    (O : ValuationSubring F) {g : F} (hg : g ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ ∃ c : E, c ≠ 0 ∧ O.valuation (g ^ n) = O.valuation (algebraMap E F c) := by
  obtain ⟨p, hp, hpg⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := E) g)
  obtain ⟨i, j, hij, hi, hj, hval⟩ := exists_lt_valuation_eq O hg hp hpg
  refine ⟨j - i, Nat.sub_pos_of_lt hij, p.coeff i / p.coeff j, div_ne_zero hi hj, ?_⟩
  set v := O.valuation with hv
  have hgi : v g ^ i ≠ 0 := pow_ne_zero _ ((Valuation.ne_zero_iff v).mpr hg)
  have haj : v (algebraMap E F (p.coeff j)) ≠ 0 :=
    (Valuation.ne_zero_iff v).mpr ((map_ne_zero (algebraMap E F)).mpr hj)
  rw [map_mul, map_mul, map_pow, map_pow] at hval

  have hsplit : v g ^ j = v g ^ i * v g ^ (j - i) := by
    rw [← pow_add, Nat.add_sub_cancel' hij.le]
  rw [hsplit] at hval

  have hkey : v (algebraMap E F (p.coeff i)) = v (algebraMap E F (p.coeff j)) * v g ^ (j - i) := by
    have h1 : v (algebraMap E F (p.coeff i)) * v g ^ i =
        (v (algebraMap E F (p.coeff j)) * v g ^ (j - i)) * v g ^ i := by
      rw [hval, mul_assoc, mul_comm (v g ^ i) (v g ^ (j - i))]
    exact mul_right_cancel₀ hgi h1
  rw [map_pow, map_div₀ (algebraMap E F),
    map_div₀ v (algebraMap E F (p.coeff i)) (algebraMap E F (p.coeff j)), hkey,
    mul_div_cancel_left₀ _ haj]
