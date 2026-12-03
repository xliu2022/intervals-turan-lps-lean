/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
From S_AlgebraicCurve_tateTraceCompat_of_isSeparable at
9e5f05a13048588eeef806e16f4cb2161801bc8a (Git blob 7015bbcb...).
-/
module
public import IntervalsTuran.OriginalProof.Section2.CompletionIntegralBasis
public import IntervalsTuran.OriginalProof.Section2.TateResidueDerivation

/-! # The Tate residue commutes with trace in a finite separable extension

An actual integral basis conjugates multiplication to a matrix over the base
completion. Finite-rank trace is the sum of the diagonal block traces, and the
integral-lattice projection can be replaced by that product projection.
-/
@[expose] public section
noncomputable section
namespace IntervalsTuran.OriginalProof.Section2
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 1600000
set_option linter.unusedSectionVars false
open AlgebraicCurve AlgebraicCurve.Place LinearMap Submodule
namespace ModularCurve.KwF4gRRTate

section DualAmbient

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def tateCommDual (pA φ ψ : V →ₗ[K] V) : V →ₗ[K] V :=
  φ ∘ₗ pA ∘ₗ ψ ∘ₗ pA - ψ ∘ₗ pA ∘ₗ φ ∘ₗ pA

theorem tateCommDual_apply (pA φ ψ : V →ₗ[K] V) (x : V) :
    tateCommDual pA φ ψ x = φ (pA (ψ (pA x))) - ψ (pA (φ (pA x))) := rfl

theorem tateCommTrace_eq_finrankTrace_tateCommDual {pA φ ψ : V →ₗ[K] V}
    [hR : FiniteDimensional K (LinearMap.range (tateCommRestrict pA φ ψ))]
    [hD : FiniteDimensional K (LinearMap.range (tateCommDual pA φ ψ))] :
    tateCommTrace pA φ ψ = finrankTrace (tateCommDual pA φ ψ) := by

  set r : V →ₗ[K] LinearMap.range pA :=
    pA.codRestrict (LinearMap.range pA) (fun x => LinearMap.mem_range_self pA x) with hr
  set incl : LinearMap.range pA →ₗ[K] V := (LinearMap.range pA).subtype with hincl

  set X : V →ₗ[K] V := φ ∘ₗ pA ∘ₗ ψ - ψ ∘ₗ pA ∘ₗ φ with hX

  have hinclr : incl ∘ₗ r = pA := by
    apply LinearMap.ext; intro x; rfl
  have htateCommDual : X ∘ₗ pA = tateCommDual pA φ ψ := by
    apply LinearMap.ext; intro x
    simp only [hX, LinearMap.comp_apply, LinearMap.sub_apply, tateCommDual_apply]
  have htateCommRestrict : r ∘ₗ X ∘ₗ incl = tateCommRestrict pA φ ψ := by
    apply LinearMap.ext; intro a; apply Subtype.ext
    show pA (X (a : V)) = (tateCommRestrict pA φ ψ a : V)
    rw [tateCommRestrict_apply, tateComm_apply]
    simp only [hX, LinearMap.sub_apply, LinearMap.comp_apply, map_sub]

  have heqXir : (X ∘ₗ incl) ∘ₗ r = tateCommDual pA φ ψ := by
    rw [LinearMap.comp_assoc, hinclr, htateCommDual]
  haveI hRfg : FiniteDimensional K (LinearMap.range (r ∘ₗ (X ∘ₗ incl))) :=
    htateCommRestrict.symm ▸ hR
  haveI hRgf : FiniteDimensional K (LinearMap.range ((X ∘ₗ incl) ∘ₗ r)) :=
    heqXir.symm ▸ hD
  calc tateCommTrace pA φ ψ
      = finrankTrace (tateCommRestrict pA φ ψ) := rfl
    _ = finrankTrace (r ∘ₗ (X ∘ₗ incl)) := (finrankTrace_congr htateCommRestrict).symm
    _ = finrankTrace ((X ∘ₗ incl) ∘ₗ r) := finrankTrace_comp_comm (X ∘ₗ incl) r
    _ = finrankTrace (tateCommDual pA φ ψ) := finrankTrace_congr heqXir

end DualAmbient

section FinsetAdditivity

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

scoped instance instFinDimRangeSum {ι : Type*} (s : Finset ι) (f : ι → V →ₗ[K] V)
    [∀ i, FiniteDimensional K (LinearMap.range (f i))] :
    FiniteDimensional K (LinearMap.range (∑ i ∈ s, f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact instFinDimRangeZero
  | insert a s ha ih => rw [Finset.sum_insert ha]; exact instFinDimRangeAdd _ _

theorem finrankTrace_sum {ι : Type*} (s : Finset ι) (f : ι → V →ₗ[K] V)
    [∀ i, FiniteDimensional K (LinearMap.range (f i))] :
    finrankTrace (∑ i ∈ s, f i) = ∑ i ∈ s, finrankTrace (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    calc finrankTrace (∑ i ∈ (∅ : Finset ι), f i)
        = finrankTrace (0 : V →ₗ[K] V) := finrankTrace_congr Finset.sum_empty
      _ = 0 := finrankTrace_zero
      _ = ∑ i ∈ (∅ : Finset ι), finrankTrace (f i) := Finset.sum_empty.symm
  | insert a s ha ih =>
    haveI := instFinDimRangeSum s f
    have hRHS : (∑ i ∈ insert a s, finrankTrace (f i) : K)
        = finrankTrace (f a) + ∑ i ∈ s, finrankTrace (f i) := Finset.sum_insert ha
    rw [hRHS, ← ih]
    calc finrankTrace (∑ i ∈ insert a s, f i)
        = finrankTrace (f a + ∑ i ∈ s, f i) := finrankTrace_congr (Finset.sum_insert ha)
      _ = finrankTrace (f a) + finrankTrace (∑ i ∈ s, f i) := finrankTrace_add _ _

end FinsetAdditivity

section LemmaC

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem finiteDimensional_range_comp_middle
    {M₁ M₂ M₃ M₄ : Type*} [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃]
    [AddCommGroup M₄] [Module K M₁] [Module K M₂] [Module K M₃] [Module K M₄]
    (A : M₃ →ₗ[K] M₄) (δ : M₂ →ₗ[K] M₃) (B : M₁ →ₗ[K] M₂)
    [FiniteDimensional K (LinearMap.range δ)] :
    FiniteDimensional K (LinearMap.range (A ∘ₗ δ ∘ₗ B)) := by
  apply Submodule.finiteDimensional_of_le (S₂ := Submodule.map A (LinearMap.range δ))
  rintro x ⟨y, rfl⟩
  exact ⟨δ (B y), LinearMap.mem_range_self _ _, rfl⟩

end LemmaC

section AmbientFinite

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (u : Place K L)
variable [u.FiniteResidue]

theorem finiteDimensional_range_tateCommDual_tateProj
    (fh : u.adicCompletion) {gh : u.adicCompletion} (hgh : gh ∈ u.adicCompletionIntegers) :
    FiniteDimensional K
      (LinearMap.range (tateCommDual (tateProj u) (lmulK u fh) (lmulK u gh))) := by

  have hker : LinearMap.range (tateProj u)
      ≤ LinearMap.ker (LinearMap.id - tateProj u) := by
    rintro x ⟨y, rfl⟩
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
      tateProj_of_mem u (tateProj_mem_integers u y), sub_self]

  set pre : u.adicCompletion →ₗ[K] LinearMap.range (tateProj u) :=
    (tateProj u).codRestrict (LinearMap.range (tateProj u))
      (fun x => LinearMap.mem_range_self _ x) with hpre
  set post : (u.adicCompletion ⧸ LinearMap.range (tateProj u)) →ₗ[K] u.adicCompletion :=
    (lmulK u gh) ∘ₗ Submodule.liftQ _ (LinearMap.id - tateProj u) hker with hpost

  have hfactor : tateCommDual (tateProj u) (lmulK u fh) (lmulK u gh)
      = post ∘ₗ alphaMap u fh ∘ₗ pre := by
    apply LinearMap.ext; intro x

    change fh * tateProj u (gh * tateProj u x) - gh * tateProj u (fh * tateProj u x)
      = gh * (fh * tateProj u x - tateProj u (fh * tateProj u x))
    rw [tateProj_of_mem u (mul_mem hgh (tateProj_mem_integers u x))]
    ring
  rw [hfactor]
  haveI := finiteDimensional_range_alphaMap u fh
  exact finiteDimensional_range_comp_middle post (alphaMap u fh) pre

end AmbientFinite

section TateResSum

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (u : Place K L)

theorem tateRes_sum_fst {ι : Type*} (s : Finset ι) (f : ι → u.adicCompletion)
    (gh : u.adicCompletion) (hfin : KwF4gRRTateCommFinite K L) :
    haveI := fun i => hfin u (f i) gh
    haveI := hfin u (∑ i ∈ s, f i) gh
    ∑ i ∈ s, tateRes u (f i) gh = tateRes u (∑ i ∈ s, f i) gh := by
  haveI := fun i => hfin u (f i) gh
  classical
  induction s using Finset.induction_on with
  | empty =>
    haveI := hfin u (0 : u.adicCompletion) gh
    rw [Finset.sum_empty, Finset.sum_empty]

    unfold tateRes tateCommTrace
    have h0 : tateCommRestrict (tateProj u) (lmulK u 0) (lmulK u gh) = 0 := by
      apply LinearMap.ext; intro a; apply Subtype.ext
      rw [tateCommRestrict_apply, tateComm_apply]
      simp [lmulK]
    rw [finrankTrace_congr h0, finrankTrace_zero]
  | insert a s ha ih =>
    haveI := hfin u (∑ i ∈ s, f i) gh
    haveI := hfin u (∑ i ∈ insert a s, f i) gh
    haveI := hfin u (f a + ∑ i ∈ s, f i) gh
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ih,
      tateRes_add_fst u (f a) (∑ i ∈ s, f i) gh]

end TateResSum

section BlockSumMint

variable (K F : Type*) [Field K] [Field F] [Algebra K F]
variable (E : Type*) [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]
variable [Algebra.IsIntegral E F] [Algebra.IsSeparable E F]

def KwF4gRRTateTraceCompatBlockSum (hfinF : KwF4gRRTateCommFinite K F)
    (hfinE : KwF4gRRTateCommFinite K E) : Prop :=
  ∀ [HasPrincipalDivisors K E] [HasPrincipalDivisors K F] [FiniteDimensional E F]
    (v : Place K E) (w : Place K F) (hw : w ∈ v.fiberOver F) (g : F),
    haveI := hfinF w (algebraMap F w.adicCompletion g)
      (algebraMap F w.adicCompletion (algebraMap E F v.uniformizer))
    let b := Module.finBasis (w.restrict E).adicCompletion w.adicCompletion
    let M := LinearMap.toMatrix b b
      (Algebra.lmul (w.restrict E).adicCompletion w.adicCompletion
        (algebraMap F w.adicCompletion g))
    haveI := fun i => hfinE (w.restrict E) (M i i)
      (algebraMap E (w.restrict E).adicCompletion (w.restrict E).uniformizer)
    tateRes w (algebraMap F w.adicCompletion g)
        (algebraMap F w.adicCompletion (algebraMap E F v.uniformizer))
      = ∑ i, tateRes (w.restrict E) (M i i)
          (algebraMap E (w.restrict E).adicCompletion (w.restrict E).uniformizer)

end BlockSumMint

section Headline

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {E : Type*} [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]
variable [Algebra.IsIntegral E F] [Algebra.IsSeparable E F]
variable [HasCanonicalLocalResidueKStar K F] [HasCanonicalLocalResidueKStar K E]

theorem kwF4gRRTate_traceCompat_of_blockSum
    (hfinF : KwF4gRRTateCommFinite K F) (hfinE : KwF4gRRTateCommFinite K E)
    (hBS : KwF4gRRTateTraceCompatBlockSum K F E hfinF hfinE) :
    KwF4gRRTateTraceCompat K F E hfinF hfinE := by
  intro _ _ _ v w hw g

  have hv : w.restrict E = v := (Place.mem_fiberOver v).mp hw
  subst hv

  set V₀ := (w.restrict E).adicCompletion
  set W₀ := w.adicCompletion
  set b : Module.Basis (Fin (Module.finrank V₀ W₀)) V₀ W₀ := Module.finBasis V₀ W₀ with hb
  set M := LinearMap.toMatrix b b (Algebra.lmul V₀ W₀ (algebraMap F W₀ g)) with hM
  set πv := algebraMap E V₀ (w.restrict E).uniformizer

  haveI hfiw := hfinF w (algebraMap F W₀ g)
    (algebraMap F W₀ (algebraMap E F (w.restrict E).uniformizer))
  haveI hfiv := fun i => hfinE (w.restrict E) (M i i) πv
  haveI hfisum := hfinE (w.restrict E) (∑ i, M i i) πv

  have hBSw := hBS (w.restrict E) w hw g
  simp only at hBSw
  rw [hBSw]

  rw [tateRes_sum_fst (w.restrict E) Finset.univ (fun i => M i i) πv hfinE]

  have hdiag : ∑ i, M i i = Algebra.trace V₀ W₀ (algebraMap F W₀ g) := by
    have htr := LinearMap.trace_eq_matrix_trace (R := V₀) b
      (Algebra.lmul V₀ W₀ (algebraMap F W₀ g))
    rw [show (Algebra.trace V₀ W₀ (algebraMap F W₀ g) : V₀)
      = LinearMap.trace V₀ W₀ (Algebra.lmul V₀ W₀ (algebraMap F W₀ g)) from rfl, htr,
      hM, Matrix.trace]
    rfl

  have hcast : kwHgfV352_completionTraceAt (w.restrict E) w hw g
      = kw_ffgc_completionTraceF' E w g := rfl
  have hτ : ∑ i, M i i = kwHgfV352_completionTraceAt (w.restrict E) w hw g := by
    exact hdiag
  rw [show (∑ i ∈ Finset.univ, M i i) = ∑ i, M i i from rfl, hτ]

end Headline

section ConjNaturality

variable {K M N : Type*} [Field K] [AddCommGroup M] [Module K M]
variable [AddCommGroup N] [Module K N]

theorem tateCommDual_conj (e : M ≃ₗ[K] N) (pA φ ψ : M →ₗ[K] M) :
    e.conj (tateCommDual pA φ ψ) = tateCommDual (e.conj pA) (e.conj φ) (e.conj ψ) := by
  apply LinearMap.ext; intro x
  simp only [LinearEquiv.conj_apply, tateCommDual_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, map_sub, LinearEquiv.symm_apply_apply]

end ConjNaturality

section ProdProj

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (v : Place K L)

def prodTateProj (ι : Type*) :
    (ι → v.adicCompletion) →ₗ[K] (ι → v.adicCompletion) :=
  LinearMap.pi (fun i => tateProj v ∘ₗ LinearMap.proj i)

theorem prodTateProj_apply {ι : Type*} (x : ι → v.adicCompletion) (i : ι) :
    prodTateProj v ι x i = tateProj v (x i) := rfl

theorem prodTateProj_idem {ι : Type*} (x : ι → v.adicCompletion) :
    prodTateProj v ι (prodTateProj v ι x) = prodTateProj v ι x :=
  funext fun i => congrFun (congrArg DFunLike.coe (tateProj_idem v)) (x i)

end ProdProj

section BlockDecomp

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (v : Place K L)
variable {n : ℕ}

def matMulLin (M : Matrix (Fin n) (Fin n) v.adicCompletion) :
    (Fin n → v.adicCompletion) →ₗ[K] (Fin n → v.adicCompletion) :=
  LinearMap.pi (fun i => ∑ j, lmulK v (M i j) ∘ₗ LinearMap.proj j)

theorem matMulLin_apply (M : Matrix (Fin n) (Fin n) v.adicCompletion)
    (x : Fin n → v.adicCompletion) (i : Fin n) :
    matMulLin v M x i = ∑ j, M i j * x j := by
  simp only [matMulLin, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.proj_apply]
  rfl

def scalarLin (πv : v.adicCompletion) :
    (Fin n → v.adicCompletion) →ₗ[K] (Fin n → v.adicCompletion) :=
  LinearMap.pi (fun i => lmulK v πv ∘ₗ LinearMap.proj i)

theorem scalarLin_apply (πv : v.adicCompletion) (x : Fin n → v.adicCompletion) (i : Fin n) :
    scalarLin v πv x i = πv * x i := rfl

theorem tateCommDual_prodTateProj_eq_blockSum
    (M : Matrix (Fin n) (Fin n) v.adicCompletion) (πv : v.adicCompletion) :
    tateCommDual (prodTateProj v (Fin n)) (matMulLin v M) (scalarLin v πv)
      = ∑ i, ∑ j, LinearMap.single K (fun _ => v.adicCompletion) i
          ∘ₗ tateCommDual (tateProj v) (lmulK v (M i j)) (lmulK v πv)
          ∘ₗ LinearMap.proj j := by
  apply LinearMap.ext; intro x; funext i

  have hRHS : ((∑ i', ∑ j, LinearMap.single K (fun _ => v.adicCompletion) i'
          ∘ₗ tateCommDual (tateProj v) (lmulK v (M i' j)) (lmulK v πv)
          ∘ₗ LinearMap.proj j) x) i
      = ∑ j, tateCommDual (tateProj v) (lmulK v (M i j)) (lmulK v πv) (x j) := by
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      Finset.sum_apply, LinearMap.single_apply]
    rw [Finset.sum_eq_single i (fun i' _ hi' => ?_) (fun h => absurd (Finset.mem_univ i) h)]
    · simp only [Pi.single_eq_same]
    · exact Finset.sum_eq_zero fun j _ => Pi.single_eq_of_ne' hi' _
  rw [hRHS, tateCommDual_apply]

  simp only [prodTateProj_apply, matMulLin_apply, scalarLin_apply, Pi.sub_apply]
  rw [show tateProj v (∑ j, M i j * tateProj v (x j))
      = ∑ j, tateProj v (M i j * tateProj v (x j)) from map_sum _ _ _,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [tateCommDual_apply]; rfl

end BlockDecomp

section BlockTrace

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {n : ℕ}

theorem finrankTrace_blockSum (T : Fin n → Fin n → (V →ₗ[K] V))
    [hT : ∀ i j, FiniteDimensional K (LinearMap.range (T i j))] :
    haveI : ∀ (i j : Fin n), FiniteDimensional K (LinearMap.range
        (LinearMap.single K (fun _ : Fin n => V) i ∘ₗ T i j
          ∘ₗ (LinearMap.proj j : (Fin n → V) →ₗ[K] V))) :=
      fun i j => finiteDimensional_range_comp_middle
        (LinearMap.single K (fun _ : Fin n => V) i) (T i j)
        (LinearMap.proj j : (Fin n → V) →ₗ[K] V)
    finrankTrace (∑ i, ∑ j, LinearMap.single K (fun _ : Fin n => V) i
        ∘ₗ T i j ∘ₗ (LinearMap.proj j : (Fin n → V) →ₗ[K] V))
      = ∑ i, finrankTrace (T i i) := by
  haveI : ∀ (i j : Fin n), FiniteDimensional K (LinearMap.range
      (LinearMap.single K (fun _ : Fin n => V) i ∘ₗ T i j
        ∘ₗ (LinearMap.proj j : (Fin n → V) →ₗ[K] V))) :=
    fun i j => finiteDimensional_range_comp_middle
      (LinearMap.single K (fun _ : Fin n => V) i) (T i j)
      (LinearMap.proj j : (Fin n → V) →ₗ[K] V)
  haveI : ∀ (i : Fin n), FiniteDimensional K (LinearMap.range
      (∑ j, LinearMap.single K (fun _ : Fin n => V) i ∘ₗ T i j
        ∘ₗ (LinearMap.proj j : (Fin n → V) →ₗ[K] V))) :=
    fun i => instFinDimRangeSum _ _
  rw [finrankTrace_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [finrankTrace_sum]

  have hassoc : ∀ (j : Fin n), LinearMap.single K (fun _ : Fin n => V) i ∘ₗ T i j
      ∘ₗ (LinearMap.proj j : (Fin n → V) →ₗ[K] V)
      = (LinearMap.single K (fun _ : Fin n => V) i ∘ₗ T i j)
        ∘ₗ (LinearMap.proj j : (Fin n → V) →ₗ[K] V) := fun j => rfl
  have hswap : ∀ (j : Fin n), (LinearMap.proj j : (Fin n → V) →ₗ[K] V)
      ∘ₗ (LinearMap.single K (fun _ : Fin n => V) i ∘ₗ T i j)
      = if j = i then T i i else 0 := fun j => by
    apply LinearMap.ext; intro y
    simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.single_apply]
    by_cases hji : j = i
    · subst hji; rw [if_pos rfl, Pi.single_eq_same]
    · rw [if_neg hji, Pi.single_eq_of_ne hji, LinearMap.zero_apply]
  rw [Finset.sum_eq_single i (fun j _ hj => ?_) (fun h => absurd (Finset.mem_univ i) h)]
  ·
    haveI hfi : FiniteDimensional K (LinearMap.range
        ((LinearMap.single K (fun _ : Fin n => V) i ∘ₗ T i i)
          ∘ₗ (LinearMap.proj i : (Fin n → V) →ₗ[K] V))) := hassoc i ▸ inferInstance
    haveI hgi : FiniteDimensional K (LinearMap.range
        ((LinearMap.proj i : (Fin n → V) →ₗ[K] V)
          ∘ₗ (LinearMap.single K (fun _ : Fin n => V) i ∘ₗ T i i))) := by
      rw [hswap i, if_pos rfl]; exact hT i i
    calc finrankTrace (LinearMap.single K (fun _ : Fin n => V) i ∘ₗ T i i
            ∘ₗ (LinearMap.proj i : (Fin n → V) →ₗ[K] V))
        = finrankTrace ((LinearMap.single K (fun _ : Fin n => V) i ∘ₗ T i i)
            ∘ₗ (LinearMap.proj i : (Fin n → V) →ₗ[K] V)) := finrankTrace_congr (hassoc i)
      _ = finrankTrace ((LinearMap.proj i : (Fin n → V) →ₗ[K] V)
            ∘ₗ (LinearMap.single K (fun _ : Fin n => V) i ∘ₗ T i i)) :=
          finrankTrace_comp_comm _ _
      _ = finrankTrace (T i i) := finrankTrace_congr (by rw [hswap i, if_pos rfl])
  ·
    haveI hfj : FiniteDimensional K (LinearMap.range
        ((LinearMap.single K (fun _ : Fin n => V) i ∘ₗ T i j)
          ∘ₗ (LinearMap.proj j : (Fin n → V) →ₗ[K] V))) := hassoc j ▸ inferInstance
    haveI hgj : FiniteDimensional K (LinearMap.range
        ((LinearMap.proj j : (Fin n → V) →ₗ[K] V)
          ∘ₗ (LinearMap.single K (fun _ : Fin n => V) i ∘ₗ T i j))) := by
      rw [hswap j, if_neg hj]; exact instFinDimRangeZero
    calc finrankTrace (LinearMap.single K (fun _ : Fin n => V) i ∘ₗ T i j
            ∘ₗ (LinearMap.proj j : (Fin n → V) →ₗ[K] V))
        = finrankTrace ((LinearMap.single K (fun _ : Fin n => V) i ∘ₗ T i j)
            ∘ₗ (LinearMap.proj j : (Fin n → V) →ₗ[K] V)) := finrankTrace_congr (hassoc j)
      _ = finrankTrace ((LinearMap.proj j : (Fin n → V) →ₗ[K] V)
            ∘ₗ (LinearMap.single K (fun _ : Fin n => V) i ∘ₗ T i j)) :=
          finrankTrace_comp_comm _ _
      _ = finrankTrace (0 : V →ₗ[K] V) := finrankTrace_congr (by rw [hswap j, if_neg hj])
      _ = 0 := finrankTrace_zero

end BlockTrace

section IntegralProdProj

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {E : Type*} [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]
variable [Algebra.IsIntegral E F] [Algebra.IsSeparable E F]
variable (w : Place K F) [FiniteDimensional E F] (D : IntegralBasisData (E := E) w)

def integralBasisEquivFunK : w.adicCompletion ≃ₗ[K]
    (Fin (Module.finrank (w.restrict E).adicCompletion w.adicCompletion)
      → (w.restrict E).adicCompletion) :=
  D.basis.equivFun.restrictScalars K

theorem integralBasisEquivFunK_apply (y : w.adicCompletion) :
    integralBasisEquivFunK w D y = D.basis.equivFun y := rfl

def integralProdProj : w.adicCompletion →ₗ[K] w.adicCompletion :=
  (integralBasisEquivFunK w D).symm.conj (prodTateProj (w.restrict E) _)

theorem integralProdProj_idem (y : w.adicCompletion) :
    integralProdProj w D (integralProdProj w D y) = integralProdProj w D y := by
  unfold integralProdProj
  simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]
  rw [prodTateProj_idem]

theorem range_integralProdProj :
    LinearMap.range (integralProdProj w D) = adicIntegersKSubmod w := by
  apply le_antisymm
  · rintro y ⟨z, rfl⟩

    rw [mem_adicIntegersKSubmod_iff, D.mem_integers_iff]
    intro i
    have : D.basis.repr (integralProdProj w D z) i
        = tateProj (w.restrict E) ((D.basis.equivFun z) i) := by
      have hipp : integralProdProj w D z
          = D.basis.equivFun.symm (prodTateProj (w.restrict E) _ (D.basis.equivFun z)) := by
        unfold integralProdProj
        simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
          LinearEquiv.symm_symm, integralBasisEquivFunK, LinearEquiv.restrictScalars_apply,
          LinearEquiv.restrictScalars_symm_apply]
      rw [hipp, ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply,
        prodTateProj_apply]
    rw [this]
    exact tateProj_mem_integers (w.restrict E) _
  · intro y hy
    refine ⟨y, ?_⟩

    have hrepr := (D.mem_integers_iff y).mp ((mem_adicIntegersKSubmod_iff w y).mp hy)
    unfold integralProdProj
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_symm]
    rw [show prodTateProj (w.restrict E) _ ((integralBasisEquivFunK w D) y)
      = (integralBasisEquivFunK w D) y from ?_]
    · exact (integralBasisEquivFunK w D).symm_apply_apply y
    · funext i
      rw [prodTateProj_apply, integralBasisEquivFunK_apply, Module.Basis.equivFun_apply]
      exact tateProj_of_mem (w.restrict E) (hrepr i)

theorem sameRangeIdemProjectors_integralProdProj :
    SameRangeIdemProjectors (tateProj w) (integralProdProj w D) where
  idem_pA x := congrFun (congrArg DFunLike.coe (tateProj_idem w)) x
  idem_pA' := integralProdProj_idem w D
  range_eq := (range_tateProj w).trans (range_integralProdProj w D).symm

end IntegralProdProj

section Headline

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {E : Type*} [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]
variable [Algebra.IsIntegral E F] [Algebra.IsSeparable E F]

theorem integralBasisEquivFunK_conj_lmulK_algebraMap (w : Place K F) [FiniteDimensional E F]
    (D : IntegralBasisData (E := E) w) (g : F) :
    (integralBasisEquivFunK w D).conj (lmulK w (algebraMap F w.adicCompletion g))
      = matMulLin (w.restrict E)
          (LinearMap.toMatrix D.basis D.basis
            (Algebra.lmul (w.restrict E).adicCompletion w.adicCompletion
              (algebraMap F w.adicCompletion g))) := by
  apply LinearMap.ext; intro x; funext i
  rw [matMulLin_apply, LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.coe_coe]
  show D.basis.equivFun (algebraMap F w.adicCompletion g * (D.basis.equivFun.symm x)) i
    = ∑ j, (LinearMap.toMatrix D.basis D.basis
        (Algebra.lmul (w.restrict E).adicCompletion w.adicCompletion
          (algebraMap F w.adicCompletion g))) i j * x j
  have hreprsymm : ⇑(D.basis.repr (D.basis.equivFun.symm x)) = x := by
    funext j; rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
  rw [Module.Basis.equivFun_apply,
    show algebraMap F w.adicCompletion g * D.basis.equivFun.symm x
    = Algebra.lmul (w.restrict E).adicCompletion w.adicCompletion
        (algebraMap F w.adicCompletion g) (D.basis.equivFun.symm x) from rfl,
    ← LinearMap.toMatrix_mulVec_repr D.basis D.basis, hreprsymm, Matrix.mulVec]
  rfl

theorem integralBasisEquivFunK_conj_lmulK_scalar (w : Place K F) [FiniteDimensional E F]
    (D : IntegralBasisData (E := E) w) (e : E) :
    (integralBasisEquivFunK w D).conj
        (lmulK w (algebraMap F w.adicCompletion (algebraMap E F e)))
      = scalarLin (w.restrict E) (algebraMap E (w.restrict E).adicCompletion e) := by
  apply LinearMap.ext; intro x; funext i
  rw [scalarLin_apply, LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.coe_coe]
  show D.basis.equivFun (algebraMap F w.adicCompletion (algebraMap E F e)
      * (D.basis.equivFun.symm x)) i
    = algebraMap E (w.restrict E).adicCompletion e * x i
  have halg : algebraMap F w.adicCompletion (algebraMap E F e)
      = algebraMap (w.restrict E).adicCompletion w.adicCompletion
          (algebraMap E (w.restrict E).adicCompletion e) :=
    kw_ffgc_adicCompletionComap_algebraMap_algebraMap E w e
  rw [halg, ← Algebra.smul_def, map_smul, LinearEquiv.apply_symm_apply,
    Pi.smul_apply, smul_eq_mul]

theorem kwF4gRRTate_blockSum_of_integralBasisCompat
    [∀ w : Place K F, w.FiniteResidue] [∀ v : Place K E, v.FiniteResidue]
    (hfinF : KwF4gRRTateCommFinite K F) (hfinE : KwF4gRRTateCommFinite K E)
    (hIBC : KwF4gRRTateIntegralBasisCompat K F E) :
    KwF4gRRTateTraceCompatBlockSum K F E hfinF hfinE := by
  intro _ _ _ v w hw g
  have hv : w.restrict E = v := (Place.mem_fiberOver v).mp hw
  subst hv
  obtain ⟨D⟩ := hIBC w
  set V₀ := (w.restrict E).adicCompletion
  set W₀ := w.adicCompletion
  set n := Module.finrank V₀ W₀
  set b : Module.Basis (Fin n) V₀ W₀ := Module.finBasis V₀ W₀ with hb
  set M := LinearMap.toMatrix b b (Algebra.lmul V₀ W₀ (algebraMap F W₀ g)) with hM
  set M' := LinearMap.toMatrix D.basis D.basis
    (Algebra.lmul V₀ W₀ (algebraMap F W₀ g)) with hM'
  set πv := algebraMap E V₀ (w.restrict E).uniformizer with hπv
  set ghF := algebraMap F W₀ (algebraMap E F (w.restrict E).uniformizer) with hghF
  set eD : W₀ ≃ₗ[K] (Fin n → V₀) := integralBasisEquivFunK w D with heD
  set P := prodTateProj (w.restrict E) (Fin n) with hP
  set pI := integralProdProj w D with hpI

  have hghmem : ghF ∈ w.adicCompletionIntegers := by
    rw [hghF]; exact (kwHgfV352_algebraMap_mem_adicCompletionIntegers_iff w _).mpr
      ((Place.mem_restrict_iff w).mp (w.restrict E).uniformizer_mem)
  have hπvmem : πv ∈ (w.restrict E).adicCompletionIntegers := by
    rw [hπv]; exact (kwHgfV352_algebraMap_mem_adicCompletionIntegers_iff _ _).mpr
      (w.restrict E).uniformizer_mem

  haveI hFw := hfinF w (algebraMap F W₀ g) ghF
  haveI hFv := fun i => hfinE (w.restrict E) (M i i) πv
  haveI hFv' := fun i => hfinE (w.restrict E) (M' i i) πv
  haveI hFpI : FiniteDimensional K (LinearMap.range
      (tateCommRestrict pI (lmulK w (algebraMap F W₀ g)) (lmulK w ghF))) :=
    kwF4gRRTate_commFiniteGen w pI
      (sameRangeIdemProjectors_integralProdProj w D) (algebraMap F W₀ g) ghF
  haveI hD1 : FiniteDimensional K (LinearMap.range
      (tateCommDual (tateProj w) (lmulK w (algebraMap F W₀ g)) (lmulK w ghF))) :=
    finiteDimensional_range_tateCommDual_tateProj w (algebraMap F W₀ g) hghmem
  haveI hTij' : ∀ (i j : Fin n), FiniteDimensional K (LinearMap.range
      (tateCommDual (tateProj (w.restrict E)) (lmulK (w.restrict E) (M' i j))
        (lmulK (w.restrict E) πv))) := fun i j =>
    finiteDimensional_range_tateCommDual_tateProj (w.restrict E) (M' i j) hπvmem
  haveI hTii : ∀ (i : Fin n), FiniteDimensional K (LinearMap.range
      (tateCommDual (tateProj (w.restrict E)) (lmulK (w.restrict E) (M i i))
        (lmulK (w.restrict E) πv))) := fun i =>
    finiteDimensional_range_tateCommDual_tateProj (w.restrict E) (M i i) hπvmem

  have hPconj : eD.conj pI = P := by
    apply LinearMap.ext; intro x
    change eD (eD.symm (P (eD (eD.symm x)))) = P x
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  have hTCDconj : eD.conj (tateCommDual pI (lmulK w (algebraMap F W₀ g)) (lmulK w ghF))
      = tateCommDual P (matMulLin (w.restrict E) M') (scalarLin (w.restrict E) πv) := by
    rw [tateCommDual_conj, hPconj, heD, integralBasisEquivFunK_conj_lmulK_algebraMap,
      integralBasisEquivFunK_conj_lmulK_scalar]

  haveI hBlk' : ∀ (i j : Fin n), FiniteDimensional K (LinearMap.range
      (LinearMap.single K (fun _ : Fin n => V₀) i
        ∘ₗ tateCommDual (tateProj (w.restrict E)) (lmulK (w.restrict E) (M' i j))
            (lmulK (w.restrict E) πv)
        ∘ₗ (LinearMap.proj j : (Fin n → V₀) →ₗ[K] V₀))) :=
    fun i j => finiteDimensional_range_comp_middle _ _ _
  haveI hBlkI' : ∀ (i : Fin n), FiniteDimensional K (LinearMap.range
      (∑ j, LinearMap.single K (fun _ : Fin n => V₀) i
        ∘ₗ tateCommDual (tateProj (w.restrict E)) (lmulK (w.restrict E) (M' i j))
            (lmulK (w.restrict E) πv)
        ∘ₗ (LinearMap.proj j : (Fin n → V₀) →ₗ[K] V₀))) :=
    fun i => instFinDimRangeSum _ _
  haveI hBlkSum' : FiniteDimensional K (LinearMap.range
      (∑ i, ∑ j, LinearMap.single K (fun _ : Fin n => V₀) i
        ∘ₗ tateCommDual (tateProj (w.restrict E)) (lmulK (w.restrict E) (M' i j))
            (lmulK (w.restrict E) πv)
        ∘ₗ (LinearMap.proj j : (Fin n → V₀) →ₗ[K] V₀))) := instFinDimRangeSum _ _

  set rTCDpI := LinearMap.range
    (tateCommDual pI (lmulK w (algebraMap F W₀ g)) (lmulK w ghF)) with hrTCDpI
  haveI hmapfin : FiniteDimensional K (rTCDpI.map (eD : W₀ →ₗ[K] (Fin n → V₀))) := by
    rw [hrTCDpI, ← range_conj_eq_map, hTCDconj, tateCommDual_prodTateProj_eq_blockSum]
    exact hBlkSum'
  haveI hDpI : FiniteDimensional K rTCDpI :=
    (Submodule.equivMapOfInjective (eD : W₀ →ₗ[K] (Fin n → V₀))
      eD.injective rTCDpI).symm.finiteDimensional
  haveI hDpI' : FiniteDimensional K (LinearMap.range
      (tateCommDual pI (lmulK w (algebraMap F W₀ g)) (lmulK w ghF))) := hrTCDpI ▸ hDpI
  haveI hDeDconj : FiniteDimensional K (LinearMap.range
      (eD.conj (tateCommDual pI (lmulK w (algebraMap F W₀ g)) (lmulK w ghF)))) := by
    rw [range_conj_eq_map, ← hrTCDpI]; exact hmapfin
  haveI hDP : FiniteDimensional K (LinearMap.range
      (tateCommDual P (matMulLin (w.restrict E) M') (scalarLin (w.restrict E) πv))) :=
    hTCDconj ▸ hDeDconj

  simp only
  have hchain : tateRes w (algebraMap F W₀ g) ghF
      = ∑ i, tateRes (w.restrict E) (M' i i) πv := by
    calc tateRes w (algebraMap F W₀ g) ghF
        = tateCommTrace (tateProj w) (lmulK w (algebraMap F W₀ g)) (lmulK w ghF) := rfl
      _ = tateCommTrace pI (lmulK w (algebraMap F W₀ g)) (lmulK w ghF) :=
          kwF4gRRTate_projectorIndep w pI
            (sameRangeIdemProjectors_integralProdProj w D)
            (algebraMap F W₀ g) ghF hghmem
      _ = finrankTrace (tateCommDual pI (lmulK w (algebraMap F W₀ g)) (lmulK w ghF)) :=
          tateCommTrace_eq_finrankTrace_tateCommDual
      _ = finrankTrace (eD.conj (tateCommDual pI (lmulK w (algebraMap F W₀ g))
            (lmulK w ghF))) := (finrankTrace_conj eD _).symm
      _ = finrankTrace (tateCommDual P (matMulLin (w.restrict E) M')
            (scalarLin (w.restrict E) πv)) := finrankTrace_congr hTCDconj
      _ = finrankTrace (∑ i, ∑ j, LinearMap.single K (fun _ : Fin n => V₀) i
            ∘ₗ tateCommDual (tateProj (w.restrict E)) (lmulK (w.restrict E) (M' i j))
                (lmulK (w.restrict E) πv)
            ∘ₗ (LinearMap.proj j : (Fin n → V₀) →ₗ[K] V₀)) :=
          finrankTrace_congr (tateCommDual_prodTateProj_eq_blockSum (w.restrict E) M' πv)
      _ = ∑ i, finrankTrace (tateCommDual (tateProj (w.restrict E))
            (lmulK (w.restrict E) (M' i i)) (lmulK (w.restrict E) πv)) :=
          finrankTrace_blockSum _
      _ = ∑ i, tateRes (w.restrict E) (M' i i) πv := by
          refine Finset.sum_congr rfl fun i _ => ?_
          exact (tateCommTrace_eq_finrankTrace_tateCommDual
            (pA := tateProj (w.restrict E))).symm

  haveI hFsum := hfinE (w.restrict E) (∑ i, M' i i) πv
  haveI hFsumM := hfinE (w.restrict E) (∑ i, M i i) πv
  have htr : (∑ i, M' i i : V₀) = ∑ i, M i i := by
    have h1 : (∑ i, M' i i : V₀) = Algebra.trace V₀ W₀ (algebraMap F W₀ g) := by
      rw [show (Algebra.trace V₀ W₀ (algebraMap F W₀ g) : V₀)
        = LinearMap.trace V₀ W₀ (Algebra.lmul V₀ W₀ (algebraMap F W₀ g)) from rfl,
        LinearMap.trace_eq_matrix_trace (R := V₀) D.basis, hM', Matrix.trace]
      rfl
    have h2 : (∑ i, M i i : V₀) = Algebra.trace V₀ W₀ (algebraMap F W₀ g) := by
      rw [show (Algebra.trace V₀ W₀ (algebraMap F W₀ g) : V₀)
        = LinearMap.trace V₀ W₀ (Algebra.lmul V₀ W₀ (algebraMap F W₀ g)) from rfl,
        LinearMap.trace_eq_matrix_trace (R := V₀) b, hM, Matrix.trace]
      rfl
    rw [h1, h2]
  rw [hchain, tateRes_sum_fst (w.restrict E) Finset.univ (fun i => M' i i) πv hfinE,
    tateRes_sum_fst (w.restrict E) Finset.univ (fun i => M i i) πv hfinE,
    show (∑ i ∈ Finset.univ, M' i i) = ∑ i, M' i i from rfl,
    show (∑ i ∈ Finset.univ, M i i) = ∑ i, M i i from rfl, htr]

theorem kwF4gRRTate_traceCompat_of_integralBasisCompat
    [HasCanonicalLocalResidueKStar K F] [HasCanonicalLocalResidueKStar K E]
    [∀ w : Place K F, w.FiniteResidue] [∀ v : Place K E, v.FiniteResidue]
    (hfinF : KwF4gRRTateCommFinite K F) (hfinE : KwF4gRRTateCommFinite K E)
    (hIBC : KwF4gRRTateIntegralBasisCompat K F E) :
    KwF4gRRTateTraceCompat K F E hfinF hfinE :=
  kwF4gRRTate_traceCompat_of_blockSum hfinF hfinE
    (kwF4gRRTate_blockSum_of_integralBasisCompat hfinF hfinE hIBC)

end Headline

theorem traceCompat_of_isSeparable {K F : Type*} [Field K] [Field F] [Algebra K F]
    {E : Type*} [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]
    [Algebra.IsIntegral E F] [Algebra.IsSeparable E F]
    [HasCanonicalLocalResidueKStar K F] [HasCanonicalLocalResidueKStar K E]
    [∀ w : Place K F, w.FiniteResidue] [∀ v : Place K E, v.FiniteResidue]
    (hfinF : KwF4gRRTateCommFinite K F) (hfinE : KwF4gRRTateCommFinite K E) :
    KwF4gRRTateTraceCompat K F E hfinF hfinE :=
  kwF4gRRTate_traceCompat_of_integralBasisCompat hfinF hfinE
    kwTateRR3_integralBasisCompat_of_isSeparable_global

end ModularCurve.KwF4gRRTate
end IntervalsTuran.OriginalProof.Section2
