/- Complete proofs from TianyiPeng/fermats-last-theorem,
9e5f05a13048588eeef806e16f4cb2161801bc8a; exact sources retained in
verification/resume-work/torsion/reduction-upstream. -/
module
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.Tactic

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Submodule

theorem ValuationRing.exists_ne_zero_forall_smul_eq_zero_of_module_finite
    {R : Type*} [CommRing R] [IsDomain R] [ValuationRing R]
    {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M] :
    ∃ a : R, a ≠ 0 ∧ ∀ m : M, (∃ c : R, c ≠ 0 ∧ c • m = 0) → a • m = 0 := by
  classical

  set T : Submodule R M := torsion R M with hT
  haveI : Module.Finite R (M ⧸ T) := inferInstance
  haveI : Module.Flat R (M ⧸ T) :=
    (Module.Flat.flat_iff_torsion_eq_bot_of_isBezout).mpr (Submodule.QuotientTorsion.torsion_eq_bot)
  haveI : Module.Free R (M ⧸ T) := Module.free_of_flat_of_isLocalRing
  haveI : Module.Projective R (M ⧸ T) := Module.Projective.of_free

  obtain ⟨s, hs⟩ := Module.projective_lifting_property T.mkQ (LinearMap.id : M ⧸ T →ₗ[R] M ⧸ T)
    (Submodule.mkQ_surjective T)

  set φ : M →ₗ[R] M := LinearMap.id - s ∘ₗ T.mkQ with hφ
  have hrange : LinearMap.range φ = T := by
    apply le_antisymm
    · rintro _ ⟨m, rfl⟩
      have : T.mkQ (φ m) = 0 := by
        have h1 : T.mkQ (s (T.mkQ m)) = T.mkQ m := by
          have := LinearMap.congr_fun hs (T.mkQ m)
          simpa using this
        simp only [Submodule.mkQ_apply] at h1
        simp only [hφ, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
          Submodule.mkQ_apply, Submodule.Quotient.mk_sub, h1, sub_self]
      simpa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] using this
    · intro t ht
      refine ⟨t, ?_⟩
      have : T.mkQ t = 0 := by simpa [Submodule.Quotient.mk_eq_zero] using ht
      simp [hφ, this]
  haveI hTfin : Module.Finite R T := by
    rw [← hrange]
    exact Module.Finite.range φ

  have hTtors : Module.IsTorsion R T := by
    intro t
    obtain ⟨c, hc⟩ := (mem_torsion_iff (t : M)).mp t.2
    exact ⟨c, Subtype.ext (by simpa using hc)⟩
  obtain ⟨a, ha, ha0⟩ := Submodule.annihilator_top_inter_nonZeroDivisors hTtors
  refine ⟨a, nonZeroDivisors.ne_zero ha0, fun m hm => ?_⟩
  obtain ⟨c, hc0, hcm⟩ := hm
  have hmT : m ∈ T := (mem_torsion_iff m).mpr ⟨⟨c, mem_nonZeroDivisors_of_ne_zero hc0⟩, hcm⟩
  have := Submodule.mem_annihilator.mp ha ⟨m, hmT⟩ Submodule.mem_top
  simpa using congrArg Subtype.val this



open IsLocalRing

namespace EngineCoreSol

variable {R : Type*} [CommRing R]

section dimOne

variable [IsLocalRing R]

theorem isNilpotent_mk_of_mem_map {P : Type*} [CommRing P] [Algebra R P]
    {b : R} (hnil : ∀ c ∈ maximalIdeal R, ∃ n : ℕ, b ∣ c ^ n)
    {x : P} (hx : x ∈ (maximalIdeal R).map (algebraMap R P)) :
    IsNilpotent (Ideal.Quotient.mk (Ideal.span {algebraMap R P b}) x) := by
  have hle : (maximalIdeal R).map (algebraMap R P) ≤
      (nilradical (P ⧸ Ideal.span {algebraMap R P b})).comap
        (Ideal.Quotient.mk (Ideal.span {algebraMap R P b})) := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    obtain ⟨n, c, hc⟩ := hnil a ha
    simp only [Ideal.mem_comap, mem_nilradical]
    refine ⟨n, ?_⟩
    rw [← map_pow, ← map_pow, hc, map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  exact hle hx

theorem exists_mul_self_sub_mem_span_and_sub_mem {P : Type*} [CommRing P] [Algebra R P]
    {b : R} (hb : b ∈ maximalIdeal R) (hnil : ∀ c ∈ maximalIdeal R, ∃ n : ℕ, b ∣ c ^ n)
    (e : P) (he : e * e - e ∈ (maximalIdeal R).map (algebraMap R P)) :
    ∃ x : P, x * x - x ∈ Ideal.span {algebraMap R P b} ∧
      x - e ∈ (maximalIdeal R).map (algebraMap R P) := by
  set I : Ideal P := Ideal.span {algebraMap R P b} with hI
  set J : Ideal P := (maximalIdeal R).map (algebraMap R P) with hJ
  have hIJ : I ≤ J := by
    rw [hI, Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_map_of_mem _ hb
  let f : P ⧸ I →+* P ⧸ J := Ideal.Quotient.factor hIJ
  have hf : ∀ z : P, f (Ideal.Quotient.mk I z) = Ideal.Quotient.mk J z := fun z => by
    simp [f]
  have hker : ∀ y ∈ RingHom.ker f, IsNilpotent y := by
    intro y hy
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hz : z ∈ J := by
      rw [RingHom.mem_ker, hf, Ideal.Quotient.eq_zero_iff_mem] at hy
      exact hy
    exact isNilpotent_mk_of_mem_map hnil hz
  have hidem : IsIdempotentElem (Ideal.Quotient.mk J e) := by
    rw [IsIdempotentElem, ← map_mul, ← sub_eq_zero, ← map_sub,
      Ideal.Quotient.eq_zero_iff_mem]
    exact he
  obtain ⟨y, hy, hyf⟩ := exists_isIdempotentElem_eq_of_ker_isNilpotent f hker
    (Ideal.Quotient.mk J e) ⟨Ideal.Quotient.mk I e, hf e⟩ hidem
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨x, ?_, ?_⟩
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, sub_eq_zero]
    exact hy.eq
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero, ← hf]
    exact hyf

theorem sub_mem_span_of_mul_self_sub_mem {P : Type*} [CommRing P] [Algebra R P]
    {b : R} (hnil : ∀ c ∈ maximalIdeal R, ∃ n : ℕ, b ∣ c ^ n)
    {y y' : P} (hy : y * y - y ∈ Ideal.span {algebraMap R P b})
    (hy' : y' * y' - y' ∈ Ideal.span {algebraMap R P b})
    (hyy' : y - y' ∈ (maximalIdeal R).map (algebraMap R P)) :
    y - y' ∈ Ideal.span {algebraMap R P b} := by
  set I : Ideal P := Ideal.span {algebraMap R P b} with hI
  have h1 : IsIdempotentElem (Ideal.Quotient.mk I y) := by
    rw [IsIdempotentElem, ← map_mul, ← sub_eq_zero, ← map_sub,
      Ideal.Quotient.eq_zero_iff_mem]
    exact hy
  have h2 : IsIdempotentElem (Ideal.Quotient.mk I y') := by
    rw [IsIdempotentElem, ← map_mul, ← sub_eq_zero, ← map_sub,
      Ideal.Quotient.eq_zero_iff_mem]
    exact hy'
  have h3 : IsNilpotent (Ideal.Quotient.mk I y - Ideal.Quotient.mk I y') := by
    rw [← map_sub]
    exact isNilpotent_mk_of_mem_map hnil hyy'
  have := eq_of_isNilpotent_sub_of_isIdempotentElem h1 h2 h3
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
  exact this

end dimOne

theorem map_mul_self_sub_mem_span {P P'' : Type*} [CommRing P] [CommRing P'']
    [Algebra R P] [Algebra R P''] (u : P →ₐ[R] P'') {b : R} {x : P}
    (hx : x * x - x ∈ Ideal.span {algebraMap R P b}) :
    u x * u x - u x ∈ Ideal.span {algebraMap R P'' b} := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hx
  rw [Ideal.mem_span_singleton']
  refine ⟨u c, ?_⟩
  have := congrArg u hc
  simpa [map_mul, map_sub, AlgHom.commutes] using this

theorem map_mem_map_maximalIdeal [IsLocalRing R] {P P'' : Type*} [CommRing P] [CommRing P'']
    [Algebra R P] [Algebra R P''] (u : P →ₐ[R] P'') {x : P}
    (hx : x ∈ (maximalIdeal R).map (algebraMap R P)) :
    u x ∈ (maximalIdeal R).map (algebraMap R P'') := by
  have h := Ideal.mem_map_of_mem u.toRingHom hx
  rw [Ideal.map_map, u.toRingHom_eq_coe, u.comp_algebraMap] at h
  exact h

end EngineCoreSol

open EngineCoreSol in
theorem IsLocalRing.exists_sub_algebraMap_mem_map_maximalIdeal_of_mul_self_sub_mem_of_smul_eq_add
    {R : Type*} [CommRing R] [IsLocalRing R]
    {P P' P'' : Type*} [CommRing P] [CommRing P'] [CommRing P'']
    [Algebra R P] [Algebra R P'] [Algebra R P'']
    (u : P →ₐ[R] P'') (u' : P' →ₐ[R] P'')
    (h0 : ∀ (x : P) (x' : P'), u x = u' x' →
      ∃ r : R, x = algebraMap R P r ∧ x' = algebraMap R P' r)
    (a π : R) (hπ : π ∈ maximalIdeal R)
    (hnil : ∀ c ∈ maximalIdeal R, ∃ n : ℕ, a * π ∣ c ^ n)
    (htor : ∀ y : P'', (∃ (p : P) (p' : P'), (a * π) • y = u p + u' p') →
      ∃ (p : P) (p' : P'), a • y = u p + u' p')
    (e : P) (e' : P')
    (he : e * e - e ∈ (maximalIdeal R).map (algebraMap R P))
    (he' : e' * e' - e' ∈ (maximalIdeal R).map (algebraMap R P'))
    (hu : u e - u' e' ∈ (maximalIdeal R).map (algebraMap R P'')) :
    ∃ r : R, e - algebraMap R P r ∈ (maximalIdeal R).map (algebraMap R P) ∧
      e' - algebraMap R P' r ∈ (maximalIdeal R).map (algebraMap R P') := by
  set b : R := a * π with hb_def
  have hb : b ∈ maximalIdeal R := Ideal.mul_mem_left _ a hπ

  obtain ⟨x, hx, hxe⟩ := exists_mul_self_sub_mem_span_and_sub_mem hb hnil e he
  obtain ⟨x', hx', hxe'⟩ := exists_mul_self_sub_mem_span_and_sub_mem hb hnil e' he'

  have hux : u x * u x - u x ∈ Ideal.span {algebraMap R P'' b} := map_mul_self_sub_mem_span u hx
  have hux' : u' x' * u' x' - u' x' ∈ Ideal.span {algebraMap R P'' b} :=
    map_mul_self_sub_mem_span u' hx'
  have hdiff : u x - u' x' ∈ (maximalIdeal R).map (algebraMap R P'') := by
    have e1 : u x - u' x' = u (x - e) + (u e - u' e') - u' (x' - e') := by
      simp only [map_sub]; ring
    rw [e1]
    exact Ideal.sub_mem _ (Ideal.add_mem _ (map_mem_map_maximalIdeal u hxe) hu)
      (map_mem_map_maximalIdeal u' hxe')
  have hsub := sub_mem_span_of_mul_self_sub_mem hnil hux hux' hdiff
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp hsub

  have hN : ∃ (p : P) (p' : P'), b • y = u p + u' p' := by
    refine ⟨x, -x', ?_⟩
    rw [map_neg, ← sub_eq_add_neg, ← hy, Algebra.smul_def, mul_comm]
  obtain ⟨p, q, hpq⟩ := htor y hN

  have hzero : u (x - π • p) = u' (x' + π • q) := by
    have hy' : u x - u' x' = (a * π) • y := by
      rw [← hy, Algebra.smul_def, mul_comm]
    have : u x - u' x' = π • (u p + u' q) := by
      rw [hy', ← hpq, smul_smul, mul_comm]
    rw [map_sub, map_add, map_smul, map_smul, sub_eq_iff_eq_add]
    rw [sub_eq_iff_eq_add] at this
    rw [this, smul_add]
    abel
  obtain ⟨r, hr, hr'⟩ := h0 _ _ hzero
  refine ⟨r, ?_, ?_⟩
  · have e2 : e - algebraMap R P r = π • p - (x - e) := by
      rw [← hr]; abel
    rw [e2]
    refine Ideal.sub_mem _ ?_ hxe
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hπ)
  · have e3 : e' - algebraMap R P' r = -(π • q) - (x' - e') := by
      rw [← hr']; abel
    rw [e3]
    refine Ideal.sub_mem _ ((Submodule.neg_mem_iff _).mpr ?_) hxe'
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hπ)



open IsLocalRing

namespace RankOneNilSol

theorem exists_dvd_pow {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R] [Ring.KrullDimLE 1 R]
    {b : R} (hb : b ≠ 0) {c : R} (hc : c ∈ maximalIdeal R) : ∃ n : ℕ, b ∣ c ^ n := by
  by_cases hu : IsUnit b
  · exact ⟨0, hu.dvd⟩
  · have hne : Ideal.span {b} ≠ ⊤ := by
      rwa [Ne, Ideal.span_singleton_eq_top]
    have hrad : (Ideal.span {b}).radical = maximalIdeal R := by
      rw [Ideal.radical_eq_sInf]
      refine le_antisymm (sInf_le ⟨IsLocalRing.le_maximalIdeal hne, inferInstance⟩) (le_sInf ?_)
      rintro J ⟨hJ, hJp⟩
      have hJ0 : J ≠ ⊥ := by
        intro h0
        rw [h0, Ideal.span_singleton_le_iff_mem, Ideal.mem_bot] at hJ
        exact hb hJ
      exact (IsLocalRing.eq_maximalIdeal (hJp.isMaximal_of_ne_bot hJ0)).ge
    have hc' : c ∈ (Ideal.span {b}).radical := hrad ▸ hc
    obtain ⟨n, hn⟩ := hc'
    exact ⟨n, Ideal.mem_span_singleton.mp hn⟩

end RankOneNilSol

theorem IsLocalRing.exists_dvd_pow_of_krullDimLE_one
    {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R] [Ring.KrullDimLE 1 R]
    {b : R} (hb : b ≠ 0) {c : R} (hc : c ∈ IsLocalRing.maximalIdeal R) : ∃ n : ℕ, b ∣ c ^ n :=
  RankOneNilSol.exists_dvd_pow hb hc

