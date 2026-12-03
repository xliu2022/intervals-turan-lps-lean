/-
Copyright 2026 Anthropic, PBC. Apache-2.0.
Adapted from the chart-section construction in `P2M/Sol/S_AlgebraicGeometry_RelPicard_exists_representsRelSubPic_algEquivZeroCut_of_isAlgClosed.lean`, commit 9e5f05a13048588eeef806e16f4cb2161801bc8a.
-/
module
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_RelPicardChartSections
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicCurve_RROpens_exists_injective_ell_sub_sum_single_eq_one_of_le_card
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicCurve_CurveModel_infinite_place
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicGeometry_SmoothProperCurve_exists_curveModel_riemannRoch_of_isAlgClosed
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicGeometry_SmoothProperCurve_exists_genus_forall_geometricFibre_riemannRoch_imp_eq_of_twoAffineOpenCover
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicCurve_isCurveOver_of_isIntegral_of_smoothOfRelativeDimension_one
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.PicardSheafOverAlgebraicallyClosedField

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
p2m_native_aliases
universe u
p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.RelPicard NeronModelInfra GoodReductionJacobian AlgebraicCurve~genus"
namespace AlgebraicGeometry.RelPicard.ChartSectionsOverClosedField

variable (k : Type u) [Field k] [IsAlgClosed k] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of k))
  [IsProper c] [SmoothOfRelativeDimension 1 c] [IsIntegral C]

omit [SmoothOfRelativeDimension 1 c] [IsIntegral C] in

theorem point_ext_of_comp_eq {K : Type u} [Field K]
    (s : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k))
    (x y : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) c) (h : s ≫ x.1 = s ≫ y.1) : x = y := by
  apply Subtype.ext
  refine ext_of_apply_closedPoint_eq c x.2 y.2 ?_
  have hs : s (IsLocalRing.closedPoint K) = IsLocalRing.closedPoint k := Subsingleton.elim _ _
  have := congrArg (fun φ : Spec (CommRingCat.of K) ⟶ C => φ (IsLocalRing.closedPoint K)) h
  simpa [Scheme.Hom.comp_apply, hs] using this

omit [SmoothOfRelativeDimension 1 c] [IsIntegral C] in

theorem sectionFibrePoint_injective {K : Type u} [Field K]
    (s : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k)) :
    Function.Injective (fun x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) c =>
      (sectionFibrePoint x s).1) := by
  intro x y hxy
  apply point_ext_of_comp_eq k c s
  have := congrArg (· ≫ pullback.fst c s) hxy
  simpa [sectionFibrePoint, pullback.lift_fst] using this

theorem exists_model_self :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra k L) (M : CurveModel k L) (Φ : M.C ≅ C),
      Φ.hom ≫ c = M.toBase := by
  haveI := geometricallyIntegral_of_isAlgClosed c
  obtain ⟨L, _, _, M, e, he, -, -, -⟩ :=
    SmoothProperCurve.exists_curveModel_riemannRoch_of_isAlgClosed k c k (𝟙 _)
  refine ⟨L, inferInstance, inferInstance, M, e ≪≫ asIso (pullback.fst c (𝟙 _)), ?_⟩
  simp only [Iso.trans_hom, asIso_hom, Category.assoc, pullback.condition, Category.comp_id]
  exact he

theorem infinite_points : Infinite (SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) c) := by
  obtain ⟨L, _, _, M, Φ, hΦ⟩ := exists_model_self k c
  haveI : Infinite (Place k L) := CurveModel.infinite_place M
  let ι : Place k L → SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) c := fun v =>
    ⟨(M.pointEquivPlace.symm v).1 ≫ Φ.hom, by rw [Category.assoc, hΦ]; exact (M.pointEquivPlace.symm v).2⟩
  refine Infinite.of_injective ι fun v w hvw => ?_
  have h1 : (M.pointEquivPlace.symm v).1 = (M.pointEquivPlace.symm w).1 := by
    have := congrArg Subtype.val hvw
    simpa [ι, cancel_mono] using this
  exact M.pointEquivPlace.symm.injective (Subtype.ext h1)

theorem exists_genus :
    ∃ g : ℕ, ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k))
      (L : Type u) [Field L] [Algebra K L] (M : CurveModel K L) (e : M.C ≅ pullback c s)
      (_ : e.hom ≫ pullback.snd c s = M.toBase) (Kc : Divisor K L) (g' : ℕ),
      (∀ D : Divisor K L, (ell D : ℤ) - ell (Kc - D) = Divisor.degree D + 1 - g') → g' = g := by
  haveI := geometricallyIntegral_of_isAlgClosed c
  obtain ⟨U, V, hU, hV, hUV, htop⟩ := AlgebraicCurve.exists_isAffineOpen_sup_eq_top c
    (AlgebraicCurve.exists_isAffineOpen_forall_mem_of_finset c)
  let 𝒱 : C.TwoAffineOpenCover := ⟨U, V, hU, hV, htop, hUV⟩
  exact SmoothProperCurve.exists_genus_forall_geometricFibre_riemannRoch_imp_eq_of_twoAffineOpenCover k c 𝒱

noncomputable def placeAt {K : Type u} [Field K] [IsAlgClosed K]
    (s : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k))
    {L : Type u} [Field L] [Algebra K L] (M : CurveModel K L)
    (e : M.C ≅ pullback c s) (he : e.hom ≫ pullback.snd c s = M.toBase)
    (x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) c) : Place K L :=
  M.pointEquivPlace ⟨(sectionFibrePoint x s).1 ≫ e.inv, by
    rw [Category.assoc, ← he, e.inv_hom_id_assoc]; exact (sectionFibrePoint x s).2⟩

omit [SmoothOfRelativeDimension 1 c] [IsIntegral C] in
theorem placeAt_injective {K : Type u} [Field K] [IsAlgClosed K]
    (s : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k))
    {L : Type u} [Field L] [Algebra K L] (M : CurveModel K L)
    (e : M.C ≅ pullback c s) (he : e.hom ≫ pullback.snd c s = M.toBase) :
    Function.Injective (placeAt k c s M e he) := by
  intro x y hxy
  have h1 := M.pointEquivPlace.injective hxy
  have h2 : (sectionFibrePoint x s).1 ≫ e.inv = (sectionFibrePoint y s).1 ≫ e.inv := congrArg Subtype.val h1
  rw [cancel_mono] at h2
  exact sectionFibrePoint_injective k c s h2

theorem exists_hasChartSections :
    ∃ (n g r : ℕ) (_ : 2 * g < r)
      (γ : Fin n → Fin (r - g) → SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) c),
      HasChartSections c γ := by
  classical
  obtain ⟨g, hg⟩ := exists_genus k c
  haveI := infinite_points k c

  set r : ℕ := 2 * g + 1 with hr
  let pool : Fin (r + 1) ↪ SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) c :=
    Fin.valEmbedding.trans (Infinite.natEmbedding _)

  let enum : Fin (Fintype.card (Fin (r - g) → Fin (r + 1))) ≃ (Fin (r - g) → Fin (r + 1)) :=
    (Fintype.equivFin _).symm
  refine ⟨Fintype.card (Fin (r - g) → Fin (r + 1)), g, r, by omega,
    fun i j => pool (enum i j), ?_⟩
  intro K _ _ s
  obtain ⟨L, _, _, M, e, he, Kc, g', hRR'⟩ :=
    haveI := geometricallyIntegral_of_isAlgClosed c
    SmoothProperCurve.exists_curveModel_riemannRoch_of_isAlgClosed k c K s
  have hgg : g' = g := hg K s L M e he Kc g' hRR'
  subst hgg
  haveI : IsCurveOver K L :=
    isCurveOver_of_isIntegral_of_smoothOfRelativeDimension_one M.toBase M.ffEquiv M.ffEquiv_algebraMap
  refine ⟨L, inferInstance, inferInstance, M, e, he, ⟨Kc, hRR'⟩, ?_⟩
  intro D hD hdeg

  let S : Finset (Place K L) := Finset.univ.image (fun a : Fin (r + 1) => placeAt k c s M e he (pool a))
  have hinj : Function.Injective (fun a : Fin (r + 1) => placeAt k c s M e he (pool a)) :=
    (placeAt_injective k c s M e he).comp pool.injective
  have hcard : r + 1 ≤ S.card := by
    simp only [S, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin, le_refl]
  have hS : ∀ v ∈ S, v.deg = 1 := fun v _ => IsCurveOver.deg_eq_one_of_isAlgClosed v
  obtain ⟨f, -, hfS, hell⟩ :=
    RROpens.exists_injective_ell_sub_sum_single_eq_one_of_le_card hRR' (by omega) S hS hcard D hdeg
  have hf : ∀ j, ∃ a : Fin (r + 1), placeAt k c s M e he (pool a) = f j := fun j => by
    simpa [S] using hfS j
  choose a ha using hf
  refine ⟨enum.symm a, ?_⟩
  have hγ : ∀ j, pool (enum (enum.symm a) j) = pool (a j) := fun j => by rw [Equiv.apply_symm_apply]
  convert hell using 4 with j
  rw [← ha j, ← hγ j]
  rfl

end AlgebraicGeometry.RelPicard.ChartSectionsOverClosedField

#print axioms AlgebraicGeometry.RelPicard.ChartSectionsOverClosedField.exists_hasChartSections
