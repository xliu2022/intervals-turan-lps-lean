/-
Frobenius factorization on the actual scheme and the induced zero cotangent map.
Adapted from the pinned FLT proof of the Picard Frobenius differential,
9e5f05a13048588eeef806e16f4cb2161801bc8a (Apache-2.0).
-/
module
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_SchemeFrobenius
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_NeronModelEndomorphismExtension

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
universe u
namespace IntervalsTuran.OriginalProof.PicardFrobenius

theorem map_maximalIdeal_le_sq_of_forall_exists_pow {A B : Type*} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] (f : A →+* B) [IsLocalHom f] (q : ℕ) (hq : 2 ≤ q)
    (hf : ∀ a : A, ∃ b : B, f a = b ^ q) :
    (IsLocalRing.maximalIdeal A).map f ≤ IsLocalRing.maximalIdeal B ^ 2 := by
  rw [Ideal.map_le_iff_le_comap]
  intro a ha
  obtain ⟨b, hb⟩ := hf a
  rw [Ideal.mem_comap, hb]
  have hbmem : b ∈ IsLocalRing.maximalIdeal B := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hbu
    have hfa : IsUnit (f a) := by rw [hb]; exact hbu.pow q
    exact (IsLocalRing.mem_maximalIdeal _ |>.mp ha) ((isUnit_map_iff f a).mp hfa)
  exact Ideal.pow_le_pow_right hq (Ideal.pow_mem_pow hbmem q)

theorem char_data (k K F₀ F : Type*) [Field k] [Finite k] [Field K] [Field F₀] [Field F]
    [Algebra k F₀] [Algebra K F] [Algebra F₀ F] :
    ∃ p r : ℕ, p.Prime ∧ Nat.card k = p ^ r ∧ (p : K) = 0 := by
  letI := Fintype.ofFinite k
  obtain ⟨n, hp, hcard⟩ := FiniteField.card k (ringChar k)
  haveI : CharP F₀ (ringChar k) := charP_of_injective_algebraMap (algebraMap k F₀).injective _
  haveI hF : CharP F (ringChar k) := charP_of_injective_algebraMap (algebraMap F₀ F).injective _
  haveI : CharP K (ringChar k) := ((algebraMap K F).charP_iff_charP (ringChar k)).mpr hF
  exact ⟨ringChar k, n, hp, by rw [Nat.card_eq_fintype_card, hcard], CharP.cast_eq_zero K (ringChar k)⟩

theorem exists_stalkMap_comp_frobenius_eq_pow {X Y : Scheme.{u}} (p n : ℕ) (hp : p.Prime)
    (hY : (p : Γ(Y, ⊤)) = 0) (ι : X ⟶ Y) (x : X)
    (g : Y.presheaf.stalk ((ι ≫ Y.frobenius p n hp hY).base x)) :
    ∃ g' : X.presheaf.stalk x, ((ι ≫ Y.frobenius p n hp hY).stalkMap x).hom g = g' ^ p ^ n := by
  refine ⟨(ι.stalkMap x).hom g, ?_⟩
  rw [Scheme.Hom.stalkMap_comp]
  change (ι.stalkMap x).hom (((Y.frobenius p n hp hY).stalkMap (ι.base x)).hom g) = _
  rw [Scheme.frobenius_stalkMap_apply, map_pow]

theorem exists_frobenius_endomorphism {K : Type u} [Field K] {p r : ℕ} (hp : p.Prime) (hKp : (p : K) = 0)
    (σ : K →+* K) (hσ : ∀ c : K, σ c = c ^ p ^ r)
    {J : Scheme.{u}} (f : J ⟶ Spec (CommRingCat.of K)) (NB : J ⟶ J)
    (hNB : NB ≫ f ≫ Spec.map (CommRingCat.ofHom σ) = f)
    {A : Type*} (P : A → (Spec (CommRingCat.of K) ⟶ J)) (T : A → A)
    (hP : ∀ a : A, P (T a) = Spec.map (CommRingCat.ofHom σ) ≫ P a ≫ NB) :
    ∃ N' : SchemeHomOver f f, (∀ a : A, P (T a) = P a ≫ N'.1) ∧
      ∀ (x : J) (g : J.presheaf.stalk (N'.1.base x)),
        ∃ g' : J.presheaf.stalk x, (N'.1.stalkMap x).hom g = g' ^ p ^ r := by
  have hK : (p : Γ(Spec (CommRingCat.of K), ⊤)) = 0 := Scheme.natCast_eq_zero_ΓSpec hKp
  have hJ : (p : Γ(J, ⊤)) = 0 := by
    have := congrArg f.appTop hK
    simpa using this

  have hσeq : CommRingCat.ofHom σ = CommRingCat.ofHom (powCharRingHom K p r hp hKp) := by
    congr 1
    ext c
    rw [hσ, powCharRingHom_apply]
  have hFrK : (Spec (CommRingCat.of K)).frobenius p r hp hK = Spec.map (CommRingCat.ofHom σ) := by
    rw [hσeq]
    exact Scheme.frobenius_Spec p r hp hKp
  refine ⟨⟨NB ≫ J.frobenius p r hp hJ, ?_⟩, ?_, ?_⟩
  ·
    rw [Category.assoc, Scheme.frobenius_comp f p r hp hJ hK, hFrK]
    exact hNB
  ·
    intro a
    rw [hP a]
    change _ = P a ≫ NB ≫ J.frobenius p r hp hJ
    rw [← Category.assoc (P a) NB, ← Scheme.frobenius_comp (P a ≫ NB) p r hp hK hJ, hFrK]
  ·
    intro x g
    exact exists_stalkMap_comp_frobenius_eq_pow p r hp hJ NB x g

end IntervalsTuran.OriginalProof.PicardFrobenius
end
#print axioms IntervalsTuran.OriginalProof.PicardFrobenius.exists_frobenius_endomorphism
#print axioms IntervalsTuran.OriginalProof.PicardFrobenius.map_maximalIdeal_le_sq_of_forall_exists_pow
