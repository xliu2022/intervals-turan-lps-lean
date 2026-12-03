/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
From TianyiPeng/fermats-last-theorem at
9e5f05a13048588eeef806e16f4cb2161801bc8a,
S_AlgebraicCurve_tateChainRule (Git blob 0a05526b...).
-/
module

public import IntervalsTuran.OriginalProof.Section2.TateProjectorIndependence

/-! # The Tate commutator trace is a derivation in its second argument

The finite-rank trace Leibniz rule gives an actual derivation valued in the
completion dual. The universal property of Kaehler differentials then gives
the local change-of-coordinate formula.
-/

@[expose] public section
noncomputable section
namespace IntervalsTuran.OriginalProof.Section2

set_option autoImplicit false
set_option maxHeartbeats 12800000
set_option synthInstance.maxHeartbeats 6400000
set_option linter.unusedSectionVars false

open AlgebraicCurve AlgebraicCurve.Place LinearMap Submodule

namespace AlgebraicCurve
variable {K F E : Type*} [Field K] [Field F] [Field E]
  [Algebra K F] [Algebra K E] [Algebra E F] [IsScalarTower K E F]
@[scoped simp] theorem kaehlerPullback_D (e : E) :
    kaehlerPullback K F E (KaehlerDifferential.D K E e)
      = KaehlerDifferential.D K F (algebraMap E F e) :=
  KaehlerDifferential.map_D K K E F e
end AlgebraicCurve

namespace ModularCurve.KwF4gRRTate

section TateResAddFst

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (u : Place K L)

theorem tateRes_add_fst (fh₁ fh₂ gh : u.adicCompletion)
    [FiniteDimensional K (LinearMap.range
      (tateCommRestrict (tateProj u) (lmulK u fh₁) (lmulK u gh)))]
    [FiniteDimensional K (LinearMap.range
      (tateCommRestrict (tateProj u) (lmulK u fh₂) (lmulK u gh)))] :
    haveI : FiniteDimensional K (LinearMap.range
        (tateCommRestrict (tateProj u) (lmulK u (fh₁ + fh₂)) (lmulK u gh))) := by
      have heq : lmulK u (fh₁ + fh₂) = lmulK u fh₁ + lmulK u fh₂ := map_add _ _ _
      rw [heq, tateCommRestrict_add_fst]; exact instFinDimRangeAdd _ _
    tateRes u (fh₁ + fh₂) gh = tateRes u fh₁ gh + tateRes u fh₂ gh := by
  have heq : lmulK u (fh₁ + fh₂) = lmulK u fh₁ + lmulK u fh₂ := map_add _ _ _
  haveI : FiniteDimensional K (LinearMap.range
      (tateCommRestrict (tateProj u) (lmulK u (fh₁ + fh₂)) (lmulK u gh))) := by
    rw [heq, tateCommRestrict_add_fst]; exact instFinDimRangeAdd _ _
  haveI : FiniteDimensional K (LinearMap.range
      (tateCommRestrict (tateProj u) (lmulK u fh₁ + lmulK u fh₂) (lmulK u gh))) := by
    rw [tateCommRestrict_add_fst]; exact instFinDimRangeAdd _ _
  unfold tateRes
  have hct := tateCommTrace_add_fst (tateProj u) (lmulK u fh₁) (lmulK u fh₂) (lmulK u gh)
  unfold tateCommTrace at hct ⊢
  rw [← hct]
  exact finrankTrace_congr (by rw [heq])

end TateResAddFst

section TateResLeibniz

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (u : Place K L)
variable [u.FiniteResidue]

theorem finiteDimensional_range_epsRestrict_lmulK (φ ψ : u.adicCompletion) :
    FiniteDimensional K (LinearMap.range
      (epsRestrict (tateProj u) (lmulK u φ) (lmulK u ψ))) := by

  haveI hα := finiteDimensional_range_alphaMap u ψ

  set pA := tateProj u
  set β : (u.adicCompletion ⧸ LinearMap.range pA) →ₗ[K] LinearMap.range pA :=
    (LinearMap.range pA).liftQ
      ((pA ∘ₗ lmulK u φ ∘ₗ (LinearMap.id - pA)).codRestrict (LinearMap.range pA)
        (fun x => LinearMap.mem_range_self pA _))
      (by
        rintro x ⟨y, rfl⟩
        apply Subtype.ext
        show (pA ∘ₗ lmulK u φ ∘ₗ (LinearMap.id - pA)) (pA y) = (0 : u.adicCompletion)
        simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply]
        rw [show pA (pA y) = pA y from congrFun (congrArg DFunLike.coe (tateProj_idem u)) y,
          sub_self, _root_.map_zero, _root_.map_zero])
    with hβdef

  have hfactor : epsRestrict pA (lmulK u φ) (lmulK u ψ) = β ∘ₗ alphaMap u ψ := by
    apply LinearMap.ext; intro a; apply Subtype.ext
    rw [epsRestrict_apply]
    rfl
  rw [hfactor, LinearMap.range_comp]
  infer_instance

theorem tateRes_leibniz_snd (hfin : KwF4gRRTateCommFinite K L)
    (f g h : u.adicCompletion) :
    haveI := hfin u f (g * h)
    haveI := hfin u (f * g) h
    haveI := hfin u (f * h) g
    tateRes u f (g * h) = tateRes u (f * g) h + tateRes u (f * h) g := by
  haveI := hfin u f (g * h)
  haveI := hfin u (f * g) h
  haveI := hfin u (f * h) g
  haveI := hfin u f h

  have hlmul : ∀ x y : u.adicCompletion, lmulK u (x * y) = lmulK u x ∘ₗ lmulK u y := by
    intro x y
    apply LinearMap.ext; intro z
    show (x * y) * z = x * (y * z)
    ring

  haveI hL : FiniteDimensional K (LinearMap.range
      (tateCommRestrict (tateProj u) (lmulK u f) (lmulK u g ∘ₗ lmulK u h))) := by
    rw [← hlmul g h]; exact hfin u f (g * h)
  haveI hR₁ : FiniteDimensional K (LinearMap.range
      (tateCommRestrict (tateProj u) (lmulK u f ∘ₗ lmulK u g) (lmulK u h))) := by
    rw [← hlmul f g]; exact hfin u (f * g) h
  haveI hR₂ : FiniteDimensional K (LinearMap.range
      (tateCommRestrict (tateProj u) (lmulK u f ∘ₗ lmulK u h) (lmulK u g))) := by
    rw [← hlmul f h]; exact hfin u (f * h) g

  have hleib := tateCommTrace_leibniz_snd (tateProj u) (lmulK u f) (lmulK u g) (lmulK u h)
    (hfin u f h)
    (finiteDimensional_range_epsRestrict_lmulK u g h)
    (finiteDimensional_range_epsRestrict_lmulK u f g)
    (finiteDimensional_range_epsRestrict_lmulK u f h)

  unfold tateRes
  unfold tateCommTrace at hleib ⊢
  rw [finrankTrace_congr (by rw [hlmul g h] : tateCommRestrict (tateProj u) (lmulK u f)
        (lmulK u (g * h)) = tateCommRestrict (tateProj u) (lmulK u f)
        (lmulK u g ∘ₗ lmulK u h)),
    finrankTrace_congr (by rw [hlmul f g] : tateCommRestrict (tateProj u)
        (lmulK u (f * g)) (lmulK u h) = tateCommRestrict (tateProj u)
        (lmulK u f ∘ₗ lmulK u g) (lmulK u h)),
    finrankTrace_congr (by rw [hlmul f h] : tateCommRestrict (tateProj u)
        (lmulK u (f * h)) (lmulK u g) = tateCommRestrict (tateProj u)
        (lmulK u f ∘ₗ lmulK u h) (lmulK u g))]
  exact hleib

end TateResLeibniz

section TateResCongr

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (u : Place K L)

theorem tateRes_congr_fst {fh₁ fh₂ gh : u.adicCompletion} (heq : fh₁ = fh₂)
    [h₁ : FiniteDimensional K (LinearMap.range
      (tateCommRestrict (tateProj u) (lmulK u fh₁) (lmulK u gh)))]
    [h₂ : FiniteDimensional K (LinearMap.range
      (tateCommRestrict (tateProj u) (lmulK u fh₂) (lmulK u gh)))] :
    tateRes u fh₁ gh = tateRes u fh₂ gh := by
  subst heq; rfl

end TateResCongr

section DerivationFactor

variable (K F : Type*) [Field K] [Field F] [Algebra K F]

def KwF4gRRTateDerivationFactorSnd [HasPrincipalDivisors K F] [Nontrivial Ω[F⁄K]]
    (hfinF : KwF4gRRTateCommFinite K F) : Prop :=
  ∀ (w : Place K F) [w.DCoordGenerates] (f : w.adicCompletion) (g : F),
    haveI := hfinF w f (algebraMap F w.adicCompletion g)
    haveI := hfinF w (f * algebraMap F w.adicCompletion
      (w.differentialCoeff (KaehlerDifferential.D K F g)))
      (algebraMap F w.adicCompletion w.uniformizer)
    tateRes w f (algebraMap F w.adicCompletion g)
      = tateRes w (f * algebraMap F w.adicCompletion
          (w.differentialCoeff (KaehlerDifferential.D K F g)))
          (algebraMap F w.adicCompletion w.uniformizer)

end DerivationFactor

section Reprice

variable {K F E : Type*} [Field K] [Field F] [Algebra K F]
variable [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]
variable [Algebra.IsIntegral E F] [Algebra.IsSeparable E F]
variable [HasCanonicalLocalResidueKStar K F] [HasCanonicalLocalResidueKStar K E]

theorem kwF4gRRTate_chainRule_of_derivationFactor
    (hfinF : KwF4gRRTateCommFinite K F)
    (hDF : ∀ [HasPrincipalDivisors K F] [Nontrivial Ω[F⁄K]],
      KwF4gRRTateDerivationFactorSnd K F hfinF) :
    KwF4gRRTateChainRule K F E hfinF := by
  intro _ _ _ _ _ v _ w _ _ fh

  have hDFw := hDF w fh (algebraMap E F v.uniformizer)

  have hker : KaehlerDifferential.D K F (algebraMap E F v.uniformizer)
      = kaehlerPullback K F E v.dCoord :=
    (kaehlerPullback_D (K := K) (F := F) (E := E) v.uniformizer).symm

  have hX : fh * algebraMap F w.adicCompletion
        (w.differentialCoeff (kaehlerPullback K F E v.dCoord))
      = fh * algebraMap F w.adicCompletion
        (w.differentialCoeff (KaehlerDifferential.D K F (algebraMap E F v.uniformizer))) := by
    rw [hker]
  haveI := hfinF w fh (algebraMap F w.adicCompletion (algebraMap E F v.uniformizer))
  haveI := hfinF w (fh * algebraMap F w.adicCompletion
    (w.differentialCoeff (KaehlerDifferential.D K F (algebraMap E F v.uniformizer))))
    (algebraMap F w.adicCompletion w.uniformizer)
  haveI := hfinF w (fh * algebraMap F w.adicCompletion
    (w.differentialCoeff (kaehlerPullback K F E v.dCoord)))
    (algebraMap F w.adicCompletion w.uniformizer)
  calc tateRes w fh (algebraMap F w.adicCompletion (algebraMap E F v.uniformizer))
      = tateRes w (fh * algebraMap F w.adicCompletion
          (w.differentialCoeff (KaehlerDifferential.D K F (algebraMap E F v.uniformizer))))
          (algebraMap F w.adicCompletion w.uniformizer) := hDFw
    _ = tateRes w (fh * algebraMap F w.adicCompletion
          (w.differentialCoeff (kaehlerPullback K F E v.dCoord)))
          (algebraMap F w.adicCompletion w.uniformizer) := tateRes_congr_fst w hX.symm

end Reprice

section DualDom

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

def DualDom (w : Place K F) : Type _ := w.adicCompletion →ₗ[K] K

scoped instance (w : Place K F) : AddCommGroup (DualDom w) :=
  inferInstanceAs (AddCommGroup (w.adicCompletion →ₗ[K] K))

def DualDom.toLM {w : Place K F} (φ : DualDom w) : w.adicCompletion →ₗ[K] K := φ

@[scoped ext] theorem DualDom.ext {w : Place K F} {φ ψ : DualDom w}
    (h : ∀ x, φ.toLM x = ψ.toLM x) : φ = ψ := LinearMap.ext h

@[scoped simp] theorem DualDom.toLM_add {w : Place K F} (φ ψ : DualDom w) :
    (φ + ψ).toLM = φ.toLM + ψ.toLM := rfl

scoped instance (w : Place K F) : Module F (DualDom w) where
  smul h φ := φ.toLM ∘ₗ lmulK w (algebraMap F w.adicCompletion h)
  one_smul φ := DualDom.ext fun x => by
    show φ.toLM (algebraMap F w.adicCompletion 1 * x) = φ.toLM x
    rw [_root_.map_one, one_mul]
  mul_smul a b φ := DualDom.ext fun x => by
    show φ.toLM (algebraMap F _ (a * b) * x) = φ.toLM (algebraMap F _ b * (algebraMap F _ a * x))
    rw [(algebraMap F w.adicCompletion).map_mul, mul_comm (algebraMap F _ a), mul_assoc]
  smul_zero a := DualDom.ext fun _ => rfl
  smul_add a φ ψ := DualDom.ext fun _ => rfl
  add_smul a b φ := DualDom.ext fun x => by
    show φ.toLM (algebraMap F _ (a + b) * x)
      = φ.toLM (algebraMap F _ a * x) + φ.toLM (algebraMap F _ b * x)
    rw [(algebraMap F w.adicCompletion).map_add, add_mul, φ.toLM.map_add]
  zero_smul φ := DualDom.ext fun x => by
    show φ.toLM (algebraMap F _ 0 * x) = 0
    rw [(algebraMap F w.adicCompletion).map_zero, zero_mul, φ.toLM.map_zero]

@[scoped simp] theorem DualDom.smul_apply {w : Place K F} (h : F) (φ : DualDom w)
    (x : w.adicCompletion) :
    (h • φ).toLM x = φ.toLM (algebraMap F w.adicCompletion h * x) := rfl

scoped instance (w : Place K F) : Module K (DualDom w) :=
  inferInstanceAs (Module K (w.adicCompletion →ₗ[K] K))

theorem DualDom.k_smul_apply {w : Place K F} (c : K) (φ : DualDom w)
    (x : w.adicCompletion) :
    (c • φ).toLM x = c • φ.toLM x := rfl

scoped instance (w : Place K F) : IsScalarTower K F (DualDom w) where
  smul_assoc c h φ := DualDom.ext fun x => by
    show φ.toLM (algebraMap F _ (c • h) * x) = c • φ.toLM (algebraMap F _ h * x)
    rw [Algebra.smul_def, (algebraMap F w.adicCompletion).map_mul,
      ← IsScalarTower.algebraMap_apply K F w.adicCompletion,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_mul_assoc, φ.toLM.map_smul]

end DualDom

section GenericFactor

variable {K F : Type*} [Field K] [Field F] [Algebra K F] [Nontrivial Ω[F⁄K]]
variable {M : Type*} [AddCommGroup M] [Module K M] [Module F M] [IsScalarTower K F M]

theorem derivation_apply_eq_diffCoeff_smul (w : Place K F) [w.DCoordGenerates]
    (δ : Derivation K F M) (g : F) :
    δ g = w.differentialCoeff (KaehlerDifferential.D K F g) • δ w.uniformizer := by
  have hL := Derivation.liftKaehlerDifferential_comp_D δ
  have hLπ : δ.liftKaehlerDifferential w.dCoord = δ w.uniformizer := hL w.uniformizer
  calc δ g = δ.liftKaehlerDifferential (KaehlerDifferential.D K F g) := (hL g).symm
    _ = δ.liftKaehlerDifferential
        (w.differentialCoeff (KaehlerDifferential.D K F g) • w.dCoord) := by
          rw [w.differentialCoeff_smul_dCoord]
    _ = w.differentialCoeff (KaehlerDifferential.D K F g) • δ w.uniformizer := by
          rw [map_smul, hLπ]

end GenericFactor

section TateResDerivation

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem range_smul_le {V : Type*} [AddCommGroup V] [Module K V]
    (c : K) (φ : V →ₗ[K] V) : LinearMap.range (c • φ) ≤ LinearMap.range φ := by
  rintro y ⟨x, rfl⟩
  exact (LinearMap.range φ).smul_mem c (LinearMap.mem_range_self φ x)

theorem finDimRangeSMul {V : Type*} [AddCommGroup V] [Module K V]
    (c : K) (φ : V →ₗ[K] V) [FiniteDimensional K (LinearMap.range φ)] :
    FiniteDimensional K (LinearMap.range (c • φ)) :=
  Submodule.finiteDimensional_of_le (range_smul_le c φ)

theorem finrankTrace_smul {V : Type*} [AddCommGroup V] [Module K V]
    (c : K) (φ : V →ₗ[K] V) [FiniteDimensional K (LinearMap.range φ)] :
    haveI := finDimRangeSMul c φ
    finrankTrace (c • φ) = c • finrankTrace φ := by
  haveI := finDimRangeSMul c φ
  have hW : ∀ x ∈ LinearMap.range φ, (c • φ) x ∈ LinearMap.range φ := fun x _ =>
    range_smul_le c φ (LinearMap.mem_range_self _ x)
  rw [finrankTrace_eq_trace_on_superspace (c • φ) (LinearMap.range φ) (range_smul_le c φ) hW]
  unfold finrankTrace
  rw [← LinearMap.map_smul]
  exact congrArg (LinearMap.trace K _) (LinearMap.ext fun x => Subtype.ext rfl)

theorem tateCommRestrict_smul_snd {V : Type*} [AddCommGroup V] [Module K V]
    (pA φ ψ : V →ₗ[K] V) (c : K) :
    tateCommRestrict pA φ (c • ψ) = c • tateCommRestrict pA φ ψ := by
  apply LinearMap.ext; intro a; apply Subtype.ext
  show (tateCommRestrict pA φ (c • ψ) a : V) = (c • tateCommRestrict pA φ ψ a : V)
  rw [tateCommRestrict_apply, tateCommRestrict_apply]
  unfold tateComm
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply, map_smul,
    smul_sub, Submodule.coe_smul]

theorem tateCommRestrict_smul_fst {V : Type*} [AddCommGroup V] [Module K V]
    (pA φ ψ : V →ₗ[K] V) (c : K) :
    tateCommRestrict pA (c • φ) ψ = c • tateCommRestrict pA φ ψ := by
  apply LinearMap.ext; intro a; apply Subtype.ext
  show (tateCommRestrict pA (c • φ) ψ a : V) = (c • tateCommRestrict pA φ ψ a : V)
  rw [tateCommRestrict_apply, tateCommRestrict_apply]
  unfold tateComm
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply, map_smul,
    smul_sub, Submodule.coe_smul]

theorem tateRes_congr_snd (u : Place K F) {fh gh₁ gh₂ : u.adicCompletion} (heq : gh₁ = gh₂)
    [h₁ : FiniteDimensional K (LinearMap.range
      (tateCommRestrict (tateProj u) (lmulK u fh) (lmulK u gh₁)))]
    [h₂ : FiniteDimensional K (LinearMap.range
      (tateCommRestrict (tateProj u) (lmulK u fh) (lmulK u gh₂)))] :
    tateRes u fh gh₁ = tateRes u fh gh₂ := by
  subst heq; rfl

theorem tateRes_add_snd (u : Place K F) (hfin : KwF4gRRTateCommFinite K F)
    (f g h : u.adicCompletion) :
    haveI := hfin u f (g + h); haveI := hfin u f g; haveI := hfin u f h
    tateRes u f (g + h) = tateRes u f g + tateRes u f h := by
  haveI := hfin u f (g + h); haveI := hfin u f g; haveI := hfin u f h
  have heq : lmulK u (g + h) = lmulK u g + lmulK u h := map_add _ _ _
  haveI : FiniteDimensional K (LinearMap.range
      (tateCommRestrict (tateProj u) (lmulK u f) (lmulK u g + lmulK u h))) := by
    rw [← heq]; exact hfin u f (g + h)
  unfold tateRes
  have hct := tateCommTrace_add_snd (tateProj u) (lmulK u f) (lmulK u g) (lmulK u h)
  unfold tateCommTrace at hct ⊢
  rw [← hct]
  exact finrankTrace_congr (by rw [heq])

def tateResFstLM (w : Place K F) (hfin : KwF4gRRTateCommFinite K F)
    (gh : w.adicCompletion) : DualDom w where
  toFun f := haveI := hfin w f gh; tateRes w f gh
  map_add' f₁ f₂ := by
    haveI := hfin w f₁ gh; haveI := hfin w f₂ gh
    exact tateRes_add_fst w f₁ f₂ gh
  map_smul' c f := by
    haveI := hfin w f gh; haveI := hfin w (c • f) gh
    show tateRes w (c • f) gh = c • tateRes w f gh
    have heq : tateCommRestrict (tateProj w) (lmulK w (c • f)) (lmulK w gh)
        = c • tateCommRestrict (tateProj w) (lmulK w f) (lmulK w gh) := by
      rw [show lmulK w (c • f) = c • lmulK w f from map_smul _ _ _,
        tateCommRestrict_smul_fst]
    haveI := finDimRangeSMul c (tateCommRestrict (tateProj w) (lmulK w f) (lmulK w gh))
    unfold tateRes tateCommTrace
    rw [finrankTrace_congr heq, finrankTrace_smul]

@[scoped simp] theorem tateResFstLM_apply (w : Place K F) (hfin : KwF4gRRTateCommFinite K F)
    (gh f : w.adicCompletion) :
    (tateResFstLM w hfin gh).toLM f = haveI := hfin w f gh; tateRes w f gh := rfl

variable [HasPrincipalDivisors K F] [Nontrivial Ω[F⁄K]]

def tateResSndDer (w : Place K F) [w.DCoordGenerates] [w.FiniteResidue]
    (hfin : KwF4gRRTateCommFinite K F) : Derivation K F (DualDom w) :=
  Derivation.mk'
    { toFun := fun g => tateResFstLM w hfin (algebraMap F w.adicCompletion g)
      map_add' := fun g h => DualDom.ext fun f => by
        simp only [tateResFstLM_apply, DualDom.toLM_add, map_add]
        exact tateRes_add_snd w hfin f _ _
      map_smul' := fun c g => DualDom.ext fun f => by
        simp only [tateResFstLM_apply, RingHom.id_apply, DualDom.k_smul_apply]
        haveI := hfin w f (algebraMap F _ (c • g))
        haveI := hfin w f (algebraMap F _ g)
        show tateRes w f (algebraMap F _ (c • g)) = c • tateRes w f (algebraMap F _ g)
        have heq : tateCommRestrict (tateProj w) (lmulK w f)
              (lmulK w (algebraMap F _ (c • g)))
            = c • tateCommRestrict (tateProj w) (lmulK w f)
              (lmulK w (algebraMap F _ g)) := by
          rw [show lmulK w (algebraMap F _ (c • g)) = c • lmulK w (algebraMap F _ g) from by
              rw [Algebra.smul_def, (algebraMap F w.adicCompletion).map_mul,
                ← IsScalarTower.algebraMap_apply K F w.adicCompletion,
                Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
              exact map_smul _ _ _,
            tateCommRestrict_smul_snd]
        haveI := finDimRangeSMul c
          (tateCommRestrict (tateProj w) (lmulK w f) (lmulK w (algebraMap F _ g)))
        unfold tateRes tateCommTrace
        rw [finrankTrace_congr heq, finrankTrace_smul] }
    (fun g h => DualDom.ext fun f => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, tateResFstLM_apply, DualDom.smul_apply,
        DualDom.toLM_add]
      haveI := hfin w f (algebraMap F _ (g * h))
      haveI := hfin w (algebraMap F _ g * f) (algebraMap F _ h)
      haveI := hfin w (algebraMap F _ h * f) (algebraMap F _ g)
      haveI := hfin w f (algebraMap F _ g * algebraMap F _ h)
      haveI := hfin w (f * algebraMap F _ g) (algebraMap F _ h)
      haveI := hfin w (f * algebraMap F _ h) (algebraMap F _ g)
      show tateRes w f (algebraMap F _ (g * h))
        = tateRes w (algebraMap F _ g * f) (algebraMap F _ h)
          + tateRes w (algebraMap F _ h * f) (algebraMap F _ g)
      rw [tateRes_congr_snd w ((algebraMap F w.adicCompletion).map_mul g h),
        tateRes_leibniz_snd w hfin f (algebraMap F _ g) (algebraMap F _ h),
        tateRes_congr_fst w (mul_comm f (algebraMap F _ g)),
        tateRes_congr_fst w (mul_comm f (algebraMap F _ h))])

@[scoped simp] theorem tateResSndDer_apply (w : Place K F) [w.DCoordGenerates] [w.FiniteResidue]
    (hfin : KwF4gRRTateCommFinite K F) (g : F) (f : w.adicCompletion) :
    ((tateResSndDer w hfin) g).toLM f
      = haveI := hfin w f (algebraMap F _ g); tateRes w f (algebraMap F _ g) := rfl

end TateResDerivation

section Headline

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [HasPrincipalDivisors K F] [Nontrivial Ω[F⁄K]]

theorem kwTateRR2_derivationFactorSnd [∀ w : Place K F, w.FiniteResidue]
    (hfinF : KwF4gRRTateCommFinite K F) :
    KwF4gRRTateDerivationFactorSnd K F hfinF := by
  intro w _ f g
  haveI := hfinF w f (algebraMap F _ g)
  haveI := hfinF w (f * algebraMap F _ (w.differentialCoeff (KaehlerDifferential.D K F g)))
    (algebraMap F _ w.uniformizer)

  have hδ := derivation_apply_eq_diffCoeff_smul (M := DualDom w) w (tateResSndDer w hfinF) g
  haveI := hfinF w (algebraMap F _ (w.differentialCoeff (KaehlerDifferential.D K F g)) * f)
    (algebraMap F _ w.uniformizer)
  calc tateRes w f (algebraMap F _ g)
      = ((tateResSndDer w hfinF) g).toLM f := (tateResSndDer_apply w hfinF g f).symm
    _ = (w.differentialCoeff (KaehlerDifferential.D K F g)
          • (tateResSndDer w hfinF) w.uniformizer).toLM f := by rw [hδ]
    _ = ((tateResSndDer w hfinF) w.uniformizer).toLM
          (algebraMap F _ (w.differentialCoeff (KaehlerDifferential.D K F g)) * f) :=
        DualDom.smul_apply _ _ _
    _ = tateRes w (algebraMap F _ (w.differentialCoeff (KaehlerDifferential.D K F g)) * f)
          (algebraMap F _ w.uniformizer) := tateResSndDer_apply w hfinF w.uniformizer _
    _ = tateRes w (f * algebraMap F _ (w.differentialCoeff (KaehlerDifferential.D K F g)))
          (algebraMap F _ w.uniformizer) :=
        tateRes_congr_fst w (mul_comm _ f)

end Headline

theorem chainRule {K F : Type*} [Field K] [Field F] [Algebra K F]
    {E : Type*} [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]
    [Algebra.IsIntegral E F] [Algebra.IsSeparable E F]
    [HasCanonicalLocalResidueKStar K F] [HasCanonicalLocalResidueKStar K E]
    [∀ w : Place K F, w.FiniteResidue]
    (hfinF : KwF4gRRTateCommFinite K F) : KwF4gRRTateChainRule K F E hfinF :=
  kwF4gRRTate_chainRule_of_derivationFactor hfinF
    (fun {_ _} => kwTateRR2_derivationFactorSnd hfinF)

end ModularCurve.KwF4gRRTate
end IntervalsTuran.OriginalProof.Section2
