/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
Source: TianyiPeng/fermats-last-theorem@9e5f05a13048588eeef806e16f4cb2161801bc8a,
S_AlgebraicCurve_residueTheoremK_of_isAlgClosed (Git blob 9d9498b3...).
-/
module
public import IntervalsTuran.OriginalProof.Section2.CompletionIntegralExtension
public import IntervalsTuran.OriginalProof.Section2.TateResidueDefinitions
public import IntervalsTuran.OriginalProof.Section2.PlaceRamificationSum
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.LinearAlgebra.Trace

/-! # Actual semilocal trace decomposition of a finite separable function field

The tensor product of a local completion with the global extension is the
product of all completions above that place. Distinct kernels follow from the
spectral norm; the degree equality uses actual ramification and inertia indices.
The resulting trace sum is proved for the concrete completion maps.
-/
@[expose] public section
noncomputable section
namespace IntervalsTuran.OriginalProof.Section2
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 3200000
set_option linter.unusedSectionVars false
open AlgebraicCurve AlgebraicCurve.Place IsDedekindDomain TensorProduct
open scoped TensorProduct Valued NNReal WithZero
namespace AlgebraicCurve.Place

def kw_ffgc_residueFieldEquivCompletionResidueField
    {K F : Type*} [Field K] [Field F] [Algebra K F] (V : Place K F) :
    V.ResidueField ≃+* IsLocalRing.ResidueField V.adicCompletionIntegers :=
  IsDedekindDomain.HeightOneSpectrum.ResidueFieldEquivCompletionResidueField F V.heightOneSpectrum


section IntegerLocalComap
open IsLocalRing IsDedekindDomain WithZero
variable {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
variable (F)
variable [Algebra F F'] [IsScalarTower K F F'] [Algebra.IsIntegral F F'] (W : Place K F')
theorem kw_ffgc_adicCompletionComapIntegers_mem_maximalIdeal
    {x : (W.restrict F).adicCompletionIntegers}
    (hx : x ∈ maximalIdeal (W.restrict F).adicCompletionIntegers) :
    kw_ffgc_adicCompletionComapIntegers F W x ∈ maximalIdeal W.adicCompletionIntegers := by
  have hrpos := W.ramificationIndex_pos (F := F)
  rw [show maximalIdeal (W.restrict F).adicCompletionIntegers
      = (W.restrict F).heightOneSpectrum.completionIdeal F from rfl,
    HeightOneSpectrum.mem_completionIdeal_iff] at hx
  rw [show maximalIdeal W.adicCompletionIntegers
      = W.heightOneSpectrum.completionIdeal F' from rfl,
    HeightOneSpectrum.mem_completionIdeal_iff, kw_ffgc_adicCompletionComapIntegers_coe,
    kw_ffgc_valued_adicCompletionComap]
  calc Valued.v (x : (W.restrict F).adicCompletion) ^ W.ramificationIndex F
      < 1 ^ W.ramificationIndex F := pow_lt_pow_left₀ hx (WithZero.zero_le _) hrpos.ne'
    _ = 1 := one_pow _

scoped instance kw_ffgc_isLocalHom_adicCompletionComapIntegers :
    IsLocalHom (kw_ffgc_adicCompletionComapIntegers F W) where
  map_nonunit x hx := by
    by_contra hnu
    exact (IsLocalRing.notMem_maximalIdeal.mpr hx)
      (kw_ffgc_adicCompletionComapIntegers_mem_maximalIdeal F W
        ((IsLocalRing.mem_maximalIdeal x).mpr hnu))

end IntegerLocalComap

end AlgebraicCurve.Place

namespace ModularCurve.CompletedTraceAlgebra
theorem gapsw7_x3x_trace_pi (R : Type*) [CommRing R] {ι : Type*} [Fintype ι]
    (S : ι → Type*) [∀ i, CommRing (S i)] [∀ i, Algebra R (S i)]
    [∀ i, Module.Free R (S i)] [∀ i, Module.Finite R (S i)]
    (x : ∀ i, S i) :
    Algebra.trace R (∀ i, S i) x = ∑ i, Algebra.trace R (S i) (x i) := by
  have _em := Classical.em
  classical
  let b : ∀ i, Module.Basis (Module.Free.ChooseBasisIndex R (S i)) R (S i) :=
    fun i => Module.Free.chooseBasis R (S i)
  have key : Algebra.leftMulMatrix (Pi.basis b) x
      = Matrix.blockDiagonal' (fun i => Algebra.leftMulMatrix (b i) (x i)) := by
    refine Matrix.ext fun ji ji' => ?_
    obtain ⟨i, j⟩ := ji
    obtain ⟨i', j'⟩ := ji'
    rcases eq_or_ne i i' with rfl | hne
    · rw [Matrix.blockDiagonal'_apply_eq, Algebra.leftMulMatrix_eq_repr_mul,
        Algebra.leftMulMatrix_eq_repr_mul, Pi.basis_apply, Pi.basis_repr]
      have hx : (x * Pi.single i (b i j')) i = x i * b i j' := by
        simp
      rw [hx]
    · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hne,
        Algebra.leftMulMatrix_eq_repr_mul, Pi.basis_apply, Pi.basis_repr]
      have hx : (x * Pi.single i' (b i' j')) i = 0 := by
        simp [Pi.single_eq_of_ne hne]
      rw [hx]
      simp
  rw [Algebra.trace_eq_matrix_trace (Pi.basis b), key,
    Matrix.trace_blockDiagonal']
  exact Finset.sum_congr rfl fun i _ =>
    (Algebra.trace_eq_matrix_trace (b i) (x i)).symm

theorem gapsw7_x3x_trace_baseChange (R A B : Type*) [CommRing R] [CommRing A]
    [CommRing B] [Algebra R A] [Algebra R B] [Module.Free R B]
    [Module.Finite R B] (b : B) :
    Algebra.trace A (A ⊗[R] B) ((1 : A) ⊗ₜ[R] b)
      = algebraMap R A (Algebra.trace R B b) := by
  have _em := Classical.em
  have h := LinearMap.trace_baseChange (Algebra.lmul R B b) A
  rw [Algebra.baseChange_lmul] at h
  exact h

theorem gapsw7_x3x_trace_decomposition_of_prod_iso (R A B : Type*)
    [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    [Module.Free R B] [Module.Finite R B] {ι : Type*} [Fintype ι]
    (S : ι → Type*) [∀ i, CommRing (S i)] [∀ i, Algebra A (S i)]
    [∀ i, Module.Free A (S i)] [∀ i, Module.Finite A (S i)]
    (e : (A ⊗[R] B) ≃ₐ[A] ∀ i, S i) (b : B) :
    algebraMap R A (Algebra.trace R B b)
      = ∑ i, Algebra.trace A (S i) (e ((1 : A) ⊗ₜ[R] b) i) := by
  have _em := Classical.em
  rw [← gapsw7_x3x_trace_baseChange R A B b,
    ← Algebra.trace_eq_of_algEquiv e ((1 : A) ⊗ₜ[R] b),
    gapsw7_x3x_trace_pi A S]


end ModularCurve.CompletedTraceAlgebra
namespace ModularCurve.KwF4R1V384a
open ModularCurve.CompletedTraceAlgebra

section FiniteFiber
variable {K F E : Type*} [Field K] [Field F] [Algebra K F]
  [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]
  [Algebra.IsIntegral E F] [Algebra.IsSeparable E F] [FiniteDimensional E F]
  [HasPrincipalDivisors K E] [HasPrincipalDivisors K F]
scoped instance kwF4R1V384a_instFiniteDimensionalFiberCompletion
    (v : Place K E) (w' : v.fiberOver F) :
    FiniteDimensional v.adicCompletion w'.1.adicCompletion := by
  rcases w' with ⟨w', hw'⟩
  have hv : w'.restrict E = v := (Place.mem_fiberOver v).mp hw'
  subst hv
  exact kw_ffgc_finiteDimensional_adicCompletion E w'
end FiniteFiber

section SemilocalDiag

variable {K : Type*} (F : Type*) [Field K] [Field F] [Algebra K F]
variable {E : Type*} [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]
variable [Algebra.IsIntegral E F] [Algebra.IsSeparable E F] [FiniteDimensional E F] [HasPrincipalDivisors K E] [HasPrincipalDivisors K F]
def kwF4R1V384a_semilocalDiag (v : Place K E) :
    v.adicCompletion ⊗[E] F →ₐ[v.adicCompletion]
      ((w' : v.fiberOver F) → w'.1.adicCompletion) :=
  Pi.algHom v.adicCompletion _ (kwF4R1V384a_semilocalComponent F v)

variable {F}

@[scoped simp]
theorem kwF4R1V384a_semilocalDiag_apply (v : Place K E) (x : v.adicCompletion ⊗[E] F)
    (w' : v.fiberOver F) :
    kwF4R1V384a_semilocalDiag F v x w' = kwF4R1V384a_semilocalComponent F v w' x := rfl

theorem kwF4R1V384a_semilocalDiag_one_tmul (v : Place K E) (g : F) (w' : v.fiberOver F) :
    kwF4R1V384a_semilocalDiag F v ((1 : v.adicCompletion) ⊗ₜ[E] g) w'
      = algebraMap F w'.1.adicCompletion g := by
  rw [kwF4R1V384a_semilocalDiag_apply, kwF4R1V384a_semilocalComponent_tmul,
    map_one, one_mul]

end SemilocalDiag

section Mint
variable (K F : Type*) [Field K] [Field F] [Algebra K F]
variable (E : Type*) [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]
variable [Algebra.IsIntegral E F] [Algebra.IsSeparable E F] [FiniteDimensional E F]

def KwF4R1V384aCompletionSemilocalBij : Prop :=
  ∀ [HasPrincipalDivisors K E] [HasPrincipalDivisors K F] [FiniteDimensional E F]
    (v : Place K E),
    Function.Bijective (kwF4R1V384a_semilocalDiag (K := K) (E := E) F v)

end Mint

section SpecificMints

variable (K F : Type*) [Field K] [Field F] [Algebra K F]
variable (E : Type*) [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]
variable [Algebra.IsIntegral E F] [Algebra.IsSeparable E F] [FiniteDimensional E F]

def KwF4R1V384aDistinctKernels : Prop :=
  ∀ [HasPrincipalDivisors K E] [HasPrincipalDivisors K F] [FiniteDimensional E F]
    (v : Place K E) (w' w'' : v.fiberOver F), w' ≠ w'' →
    RingHom.ker (kwF4R1V384a_semilocalComponent (K := K) (E := E) F v w').toRingHom
      ≠ RingHom.ker (kwF4R1V384a_semilocalComponent (K := K) (E := E) F v w'').toRingHom

def KwF4R1V384aFinrankCompletionEF : Prop :=
  ∀ [HasPrincipalDivisors K E] [HasPrincipalDivisors K F] [FiniteDimensional E F]
    (v : Place K E) (w' : v.fiberOver F),
    (Module.finrank v.adicCompletion w'.1.adicCompletion : ℤ)
      = (w'.1.ramificationIndex E : ℤ) * (w'.1.inertiaDeg E : ℤ)

end SpecificMints

section BijEngine

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {E : Type*} [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]
variable [Algebra.IsIntegral E F] [Algebra.IsSeparable E F] [FiniteDimensional E F]

scoped instance kwF4R1V384a_ker_semilocalComponent_isMaximal
    [HasPrincipalDivisors K E] [HasPrincipalDivisors K F] [FiniteDimensional E F]
    (v : Place K E) (w' : v.fiberOver F) :
    (RingHom.ker (kwF4R1V384a_semilocalComponent F v w').toRingHom).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective (kwF4R1V384a_semilocalComponent F v w').toRingHom
    (kwF4R1V384a_semilocalComponent_surjective v w')

theorem kwF4R1V384a_semilocalDiag_surjective_of_distinctKernels
    [HasPrincipalDivisors K E] [HasPrincipalDivisors K F] [FiniteDimensional E F]
    (hdist : KwF4R1V384aDistinctKernels K F E) (v : Place K E) :
    Function.Surjective (kwF4R1V384a_semilocalDiag F v) := by
  classical
  intro y
  let m : v.fiberOver F → Ideal (v.adicCompletion ⊗[E] F) :=
    fun w' => RingHom.ker (kwF4R1V384a_semilocalComponent F v w').toRingHom
  haveI : ∀ w', (m w').IsMaximal :=
    kwF4R1V384a_ker_semilocalComponent_isMaximal v
  have hcop : Pairwise (Function.onFun IsCoprime m) := fun i j hij =>
    Ideal.isCoprime_of_isMaximal (I := m i) (J := m j) (hdist v i j hij)
  choose xw hxw using fun w' => kwF4R1V384a_semilocalComponent_surjective v w' (y w')
  obtain ⟨xbar, hxbar⟩ :=
    Ideal.quotientInfToPiQuotient_surj hcop (fun w' => Ideal.Quotient.mk (m w') (xw w'))
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective xbar
  refine ⟨x, funext fun w' => ?_⟩
  show kwF4R1V384a_semilocalComponent F v w' x = y w'
  have hcomp : Ideal.Quotient.mk (m w') x = Ideal.Quotient.mk (m w') (xw w') := by
    have := congrFun hxbar w'
    rwa [Ideal.quotientInfToPiQuotient_mk' m x w'] at this
  have hmod : x - xw w' ∈ m w' := Ideal.Quotient.eq.mp hcomp
  have hzero : kwF4R1V384a_semilocalComponent F v w' (x - xw w') = 0 := hmod
  rw [map_sub, sub_eq_zero] at hzero
  rw [hzero, hxw w']

scoped instance kwF4R1V384a_instModuleFiberCompletion
    [HasPrincipalDivisors K E] [HasPrincipalDivisors K F]
    (v : Place K E) (w' : v.fiberOver F) :
    Module v.adicCompletion w'.1.adicCompletion :=
  Algebra.toModule

theorem kwF4R1V384a_completionSemilocalBij_of_distinctKernels_finrankEF
    [Algebra.IsSeparable E F]
    (hdist : KwF4R1V384aDistinctKernels K F E)
    (hef : KwF4R1V384aFinrankCompletionEF K F E) :
    KwF4R1V384aCompletionSemilocalBij K F E := by
  intro _ _ _ v
  have hsurj := kwF4R1V384a_semilocalDiag_surjective_of_distinctKernels hdist v
  refine ⟨?_, hsurj⟩

  letI srPi : Semiring ((w' : v.fiberOver F) → w'.1.adicCompletion) := inferInstance
  letI algPi : Algebra v.adicCompletion ((w' : v.fiberOver F) → w'.1.adicCompletion) :=
    inferInstance
  letI modPi : Module v.adicCompletion ((w' : v.fiberOver F) → w'.1.adicCompletion) :=
    @Algebra.toModule _ _ _ srPi algPi

  have hdimcod : Module.finrank v.adicCompletion ((w' : v.fiberOver F) → w'.1.adicCompletion)
      = Module.finrank E F := by
    have hpi : (Module.finrank v.adicCompletion ((w' : v.fiberOver F) → w'.1.adicCompletion) : ℕ)
        = ∑ w' : v.fiberOver F, Module.finrank v.adicCompletion w'.1.adicCompletion := by
      convert Module.finrank_pi_fintype v.adicCompletion using 2 <;>
        exact fun i => inferInstance
    rw [hpi]
    have hsum := Place.sum_ramificationIndex_mul_inertiaDeg_fiberOver (K := K) (F := E) (F' := F) v
    rw [← Nat.cast_inj (R := ℤ), Nat.cast_sum]
    calc ∑ w' : v.fiberOver F,
          ((Module.finrank v.adicCompletion w'.1.adicCompletion : ℤ))
        = ∑ w' : v.fiberOver F,
            ((w'.1.ramificationIndex E : ℤ) * (w'.1.inertiaDeg E : ℤ)) :=
          Finset.sum_congr rfl fun w' _ => hef v w'
      _ = ∑ w' ∈ v.fiberOver F,
            ((w'.ramificationIndex E : ℤ) * (w'.inertiaDeg E : ℤ)) :=
          Finset.sum_attach (v.fiberOver F)
            (fun w => (w.ramificationIndex E : ℤ) * (w.inertiaDeg E : ℤ))
      _ = (Module.finrank E F : ℤ) := hsum
  have hdimdom : Module.finrank v.adicCompletion (v.adicCompletion ⊗[E] F)
      = Module.finrank E F := by
    rw [Module.finrank_tensorProduct, Module.finrank_self, one_mul]
  have hsurj' : Function.Surjective
      (kwF4R1V384a_semilocalDiag F v).toLinearMap := hsurj

  haveI fdPi : FiniteDimensional v.adicCompletion
      ((w' : v.fiberOver F) → w'.1.adicCompletion) := inferInstance
  exact (@LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    v.adicCompletion (v.adicCompletion ⊗[E] F) _ _ _
    ((w' : v.fiberOver F) → w'.1.adicCompletion) _ modPi _ fdPi
    (hdimdom.trans hdimcod.symm)
    (kwF4R1V384a_semilocalDiag F v).toLinearMap).mpr hsurj'

end BijEngine

section Headline

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {E : Type*} [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]
variable [Algebra.IsIntegral E F] [Algebra.IsSeparable E F] [FiniteDimensional E F]


theorem kwF4R1V384a_trace_algebraMap_eq_completionTraceAt
    [HasPrincipalDivisors K E] [HasPrincipalDivisors K F] [FiniteDimensional E F]
    (v : Place K E) (w' : v.fiberOver F) (g : F) :
    Algebra.trace v.adicCompletion w'.1.adicCompletion (algebraMap F w'.1.adicCompletion g)
      = AlgebraicCurve.kwHgfV352_completionTraceAt v w'.1 w'.2 g := by
  rcases w' with ⟨w', hw'⟩
  have hv : w'.restrict E = v := (Place.mem_fiberOver v).mp hw'
  subst hv
  rfl

set_option maxHeartbeats 6400000 in

theorem kwF4R1V384a_completionTraceSum_of_semilocalBij
    (hbij : KwF4R1V384aCompletionSemilocalBij K F E) :
    AlgebraicCurve.KwHgfV352CompletionTraceSum K F E := by
  classical
  intro _ _ _ v g
  let e : v.adicCompletion ⊗[E] F ≃ₐ[v.adicCompletion]
      ((w' : v.fiberOver F) → w'.1.adicCompletion) :=
    AlgEquiv.ofBijective (kwF4R1V384a_semilocalDiag F v) (hbij v)
  rw [gapsw7_x3x_trace_decomposition_of_prod_iso E v.adicCompletion F
        (fun w' : v.fiberOver F => w'.1.adicCompletion) e g]
  refine Finset.sum_congr rfl fun w' _ => ?_
  rw [show e ((1 : v.adicCompletion) ⊗ₜ[E] g) w'
      = kwF4R1V384a_semilocalDiag F v ((1 : v.adicCompletion) ⊗ₜ[E] g) w' from rfl,
    kwF4R1V384a_semilocalDiag_one_tmul,
    kwF4R1V384a_trace_algebraMap_eq_completionTraceAt]

theorem kwF4R1V384a_completionTraceSum_of_distinctKernels_finrankEF
    [Algebra.IsSeparable E F]
    (hdist : KwF4R1V384aDistinctKernels K F E)
    (hef : KwF4R1V384aFinrankCompletionEF K F E) :
    AlgebraicCurve.KwHgfV352CompletionTraceSum K F E :=
  kwF4R1V384a_completionTraceSum_of_semilocalBij
    (kwF4R1V384a_completionSemilocalBij_of_distinctKernels_finrankEF hdist hef)

end Headline

end ModularCurve.KwF4R1V384a
open ModularCurve.KwF4R1V384a
namespace ModularCurve.KwF4R1V386a
section DistinctKernels


variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {E : Type*} [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]
variable [Algebra.IsIntegral E F] [Algebra.IsSeparable E F] [FiniteDimensional E F]

theorem kwF4R1V386a_spectralNorm_eq_absoluteValue [FiniteDimensional E F]
    (w' : Place K F) (y : w'.adicCompletion) :
    letI := kw_ffgc_rankOne_adicCompletion (w'.restrict E)
    letI : NontriviallyNormedField (w'.restrict E).adicCompletion :=
      Valued.toNontriviallyNormedField (w'.restrict E).adicCompletion ℤᵐ⁰
    spectralNorm (w'.restrict E).adicCompletion w'.adicCompletion y
      = kw_ffgc_absoluteValue E w' y := by
  letI := kw_ffgc_rankOne_adicCompletion (w'.restrict E)
  letI : NontriviallyNormedField (w'.restrict E).adicCompletion :=
    Valued.toNontriviallyNormedField (w'.restrict E).adicCompletion ℤᵐ⁰
  haveI : IsUltrametricDist (w'.restrict E).adicCompletion :=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
      (fun a b => Valuation.norm_add_le Valued.v a b)
  haveI : Algebra.IsAlgebraic (w'.restrict E).adicCompletion w'.adicCompletion :=
    Algebra.IsAlgebraic.of_finite _ _
  exact (spectralNorm_unique_field_norm_ext (f := kw_ffgc_absoluteValue E w')
    (kw_ffgc_absoluteValue_extends E w') y).symm

theorem kwF4R1V386a_spectralNorm_eq_absoluteValue_fiber
    [HasPrincipalDivisors K E] [HasPrincipalDivisors K F] [FiniteDimensional E F]
    (v : Place K E) (w' : v.fiberOver F) (y : w'.1.adicCompletion) :
    letI := kw_ffgc_rankOne_adicCompletion v
    letI : NontriviallyNormedField v.adicCompletion :=
      Valued.toNontriviallyNormedField v.adicCompletion ℤᵐ⁰
    spectralNorm v.adicCompletion w'.1.adicCompletion y
      = kw_ffgc_absoluteValue E w'.1 y := by
  rcases w' with ⟨w', hw'⟩
  have hv : w'.restrict E = v := (Place.mem_fiberOver v).mp hw'
  subst hv
  exact kwF4R1V386a_spectralNorm_eq_absoluteValue (K := K) (E := E) w' y

theorem kwF4R1V386a_valuedAlgebraMap_le_one_iff (w' : Place K F) (g : F) :
    Valued.v (algebraMap F w'.adicCompletion g) ≤ 1 ↔ g ∈ w'.toValuationSubring := by
  have hval : Valued.v (algebraMap F w'.adicCompletion g) = w'.adicValuation g :=
    IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation'
      (v := w'.heightOneSpectrum) (K := F) g
  rw [hval]
  rcases eq_or_ne g 0 with rfl | hg
  · simp only [_root_.map_zero, zero_le_one, w'.toValuationSubring.zero_mem]
  · rw [w'.mem_iff_ord_nonneg hg, Place.ord, neg_nonneg]
    have hvne : w'.adicValuation g ≠ 0 := w'.adicValuation_ne_zero hg
    rw [show (0 : ℤ) = WithZero.log (1 : ℤᵐ⁰) from WithZero.log_one.symm]
    exact ⟨fun hle => WithZero.log_le_log hvne one_ne_zero |>.mpr hle,
      fun hlog => (WithZero.log_le_log hvne one_ne_zero).mp hlog⟩

theorem kwF4R1V386a_absoluteValue_algebraMap_le_one_iff
    (w' : Place K F) (g : F) :
    kw_ffgc_absoluteValue E w' (algebraMap F w'.adicCompletion g) ≤ 1
      ↔ g ∈ w'.toValuationSubring := by
  letI := kw_ffgc_rankOne_adicCompletion w'
  have hr : (0 : ℝ) < ((w'.ramificationIndex E : ℝ))⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr (w'.ramificationIndex_pos (F := E)))

  show ‖algebraMap F w'.adicCompletion g‖ ^ ((w'.ramificationIndex E : ℝ))⁻¹ ≤ 1
    ↔ g ∈ w'.toValuationSubring
  constructor
  · intro hle
    have hn : ‖algebraMap F w'.adicCompletion g‖ ≤ 1 := by
      by_contra hgt
      have hgt' : 1 < ‖algebraMap F w'.adicCompletion g‖ := not_le.mp hgt
      exact absurd ((Real.one_lt_rpow_iff_of_pos (lt_trans one_pos hgt')).mpr
        (Or.inl ⟨hgt', hr⟩)) (not_lt.mpr hle)
    rw [Valued.toNormedField.norm_le_one_iff] at hn
    exact (kwF4R1V386a_valuedAlgebraMap_le_one_iff w' g).mp hn
  · intro hmem
    have hn : ‖algebraMap F w'.adicCompletion g‖ ≤ 1 := by
      rw [Valued.toNormedField.norm_le_one_iff]
      exact (kwF4R1V386a_valuedAlgebraMap_le_one_iff w' g).mpr hmem
    calc ‖algebraMap F w'.adicCompletion g‖ ^ ((w'.ramificationIndex E : ℝ))⁻¹
        ≤ 1 ^ ((w'.ramificationIndex E : ℝ))⁻¹ :=
          Real.rpow_le_rpow (norm_nonneg _) hn hr.le
      _ = 1 := Real.one_rpow _

theorem kwF4R1V386a_distinctKernels :
    KwF4R1V384aDistinctKernels K F E := by
  intro _ _ _ v w' w'' hne hker
  apply hne

  have hsurj' := kwF4R1V384a_semilocalComponent_surjective v w'
  have hann : ∀ a ∈ RingHom.ker (kwF4R1V384a_semilocalComponent F v w').toRingHom,
      kwF4R1V384a_semilocalComponent F v w'' a = 0 := fun a ha => by
    have : a ∈ RingHom.ker (kwF4R1V384a_semilocalComponent F v w'').toRingHom :=
      hker ▸ ha
    exact this
  let σ : w'.1.adicCompletion →ₐ[v.adicCompletion] w''.1.adicCompletion :=
    (Ideal.Quotient.liftₐ _ (kwF4R1V384a_semilocalComponent F v w'') hann).comp
      (Ideal.quotientKerAlgEquivOfSurjective hsurj').symm.toAlgHom

  have hσcomp : ∀ x, σ (kwF4R1V384a_semilocalComponent F v w' x)
      = kwF4R1V384a_semilocalComponent F v w'' x := by
    intro x
    have hstep1 : (Ideal.quotientKerAlgEquivOfSurjective hsurj').symm
        (kwF4R1V384a_semilocalComponent F v w' x) = Ideal.Quotient.mk _ x := by
      rw [show kwF4R1V384a_semilocalComponent F v w' x
          = Ideal.quotientKerAlgEquivOfSurjective hsurj' (Ideal.Quotient.mk _ x) from rfl,
        AlgEquiv.symm_apply_apply]
    simp only [σ, AlgHom.coe_comp, Function.comp_apply, Ideal.Quotient.liftₐ_apply]
    erw [hstep1, Ideal.Quotient.lift_mk]
  have hσF : ∀ g : F, σ (algebraMap F w'.1.adicCompletion g)
      = algebraMap F w''.1.adicCompletion g := by
    intro g
    have h' := hσcomp ((1 : v.adicCompletion) ⊗ₜ[E] g)
    rwa [kwF4R1V384a_semilocalComponent_tmul, map_one, one_mul,
      kwF4R1V384a_semilocalComponent_tmul, map_one, one_mul] at h'

  letI := kw_ffgc_rankOne_adicCompletion v
  letI : NontriviallyNormedField v.adicCompletion :=
    Valued.toNontriviallyNormedField v.adicCompletion ℤᵐ⁰
  have hσinj : Function.Injective σ := σ.toRingHom.injective
  have hσspec : ∀ y, spectralNorm v.adicCompletion w''.1.adicCompletion (σ y)
      = spectralNorm v.adicCompletion w'.1.adicCompletion y := by
    intro y
    unfold spectralNorm
    congr 1
    exact minpoly.algHom_eq σ hσinj y

  refine Subtype.ext ?_
  refine AlgebraicCurve.Place.ext (K := K) (F := F) (SetLike.ext fun g => ?_)

  rw [← kwF4R1V386a_absoluteValue_algebraMap_le_one_iff (K := K) (E := E) w'.1 g,
    ← kwF4R1V386a_absoluteValue_algebraMap_le_one_iff (K := K) (E := E) w''.1 g,
    ← kwF4R1V386a_spectralNorm_eq_absoluteValue_fiber (K := K) (E := E) v w'
      (algebraMap F w'.1.adicCompletion g),
    ← kwF4R1V386a_spectralNorm_eq_absoluteValue_fiber (K := K) (E := E) v w''
      (algebraMap F w''.1.adicCompletion g),
    ← hσF g, hσspec]

end DistinctKernels

section FinrankCompletionEF
open IsLocalRing Valuation

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {E : Type*} [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]
variable [Algebra.IsIntegral E F] [Algebra.IsSeparable E F] [FiniteDimensional E F]

theorem kwF4R1V386a_ramificationIdx_completion_eq
    (w' : Place K F) :
    (maximalIdeal (w'.restrict E).adicCompletionIntegers).ramificationIdx'
      (maximalIdeal w'.adicCompletionIntegers) = w'.ramificationIndex E := by
  set e := w'.ramificationIndex E with he
  have hepos : 0 < e := w'.ramificationIndex_pos (F := E)

  obtain ⟨π, hπval⟩ := IsDedekindDomain.HeightOneSpectrum.adicCompletion.exists_uniformizer E
    (w'.restrict E).heightOneSpectrum

  have hmap : (maximalIdeal (w'.restrict E).adicCompletionIntegers).map
      (algebraMap (w'.restrict E).adicCompletionIntegers w'.adicCompletionIntegers)
        = Ideal.span {algebraMap _ w'.adicCompletionIntegers π} := by
    rw [show maximalIdeal ((w'.restrict E).adicCompletionIntegers : Type _)
        = (w'.restrict E).heightOneSpectrum.completionIdeal E from rfl,
      IsDedekindDomain.HeightOneSpectrum.completionIdeal,
      IsDedekindDomain.HeightOneSpectrum.adicCompletion.maximalIdeal_eq_span_uniformizer E
        _ hπval,
      Ideal.map_span, Set.image_singleton]
  have hπval' : Valued.v (π : (w'.restrict E).adicCompletion)
      = (↑(Multiplicative.ofAdd (-1 : ℤ)) : ℤᵐ⁰) := hπval

  have hval : Valued.v ((algebraMap (w'.restrict E).adicCompletionIntegers
        w'.adicCompletionIntegers π : w'.adicCompletionIntegers) : w'.adicCompletion)
      = (↑(Multiplicative.ofAdd (-(e : ℤ))) : ℤᵐ⁰) := by
    rw [show ((algebraMap _ w'.adicCompletionIntegers π
          : w'.adicCompletionIntegers) : w'.adicCompletion)
        = kw_ffgc_adicCompletionComap E w' (π : (w'.restrict E).adicCompletion) from
      (kw_ffgc_adicCompletionComapIntegers_coe E w' π).symm,
      kw_ffgc_valued_adicCompletionComap, hπval', ← WithZero.coe_pow, WithZero.coe_inj,
      ← ofAdd_nsmul, nsmul_eq_mul, mul_neg_one, he]

  refine Ideal.ramificationIdx_spec ?_ ?_
  · rw [hmap, Ideal.span_singleton_le_iff_mem,
      show maximalIdeal (w'.adicCompletionIntegers : Type _)
        = w'.heightOneSpectrum.completionIdeal F from rfl,
      IsDedekindDomain.HeightOneSpectrum.adicCompletion.mem_completionIdeal_pow, hval]
  · rw [hmap, Ideal.span_singleton_le_iff_mem,
      show maximalIdeal (w'.adicCompletionIntegers : Type _)
        = w'.heightOneSpectrum.completionIdeal F from rfl,
      IsDedekindDomain.HeightOneSpectrum.adicCompletion.mem_completionIdeal_pow, hval]
    simp only [WithZero.coe_le_coe, Multiplicative.ofAdd_le, not_le]
    omega

set_option maxHeartbeats 16000000 in

set_option synthInstance.maxHeartbeats 12800000 in
theorem kwF4R1V386a_integersToCompletion_commute
    (w' : Place K F) (a : (w'.restrict E).toValuationSubring) :
    algebraMap (w'.restrict E).adicCompletionIntegers w'.adicCompletionIntegers
        (algebraMap (w'.restrict E).toValuationSubring
          (w'.restrict E).adicCompletionIntegers a)
      = algebraMap w'.toValuationSubring w'.adicCompletionIntegers
          (restrictInclusion E w' a) := by
  apply Subtype.ext
  exact (kw_ffgc_adicCompletionComap_algebraMap_algebraMap E w' (a : E)).symm

set_option maxHeartbeats 16000000 in
set_option synthInstance.maxHeartbeats 8000000 in

theorem kwF4R1V386a_inertiaDeg_completion_eq
    (w' : Place K F) :
    (maximalIdeal (w'.restrict E).adicCompletionIntegers).inertiaDeg'
      (maximalIdeal w'.adicCompletionIntegers) = w'.inertiaDeg E := by

  haveI : IsLocalHom (algebraMap (w'.restrict E).adicCompletionIntegers
      w'.adicCompletionIntegers) :=
    kw_ffgc_isLocalHom_adicCompletionComapIntegers E w'
  haveI : (maximalIdeal w'.adicCompletionIntegers).LiesOver
      (maximalIdeal (w'.restrict E).adicCompletionIntegers) := by
    have hcomap : (maximalIdeal w'.adicCompletionIntegers).comap
        (algebraMap (w'.restrict E).adicCompletionIntegers w'.adicCompletionIntegers)
        = maximalIdeal (w'.restrict E).adicCompletionIntegers :=
      ((IsLocalRing.local_hom_TFAE (algebraMap (w'.restrict E).adicCompletionIntegers
        w'.adicCompletionIntegers )).out 1 5).mp ‹IsLocalHom _›
    exact ⟨hcomap.symm⟩
  rw [Ideal.inertiaDeg'_algebraMap]

  symm
  refine Algebra.finrank_eq_of_equiv_equiv
    (kw_ffgc_residueFieldEquivCompletionResidueField (w'.restrict E))
    (kw_ffgc_residueFieldEquivCompletionResidueField w') ?_

  ext a
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective a
  simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingHom.coe_coe]

  exact congrArg (IsLocalRing.residue w'.adicCompletionIntegers)
    (kwF4R1V386a_integersToCompletion_commute (K := K) (E := E) w' a)

theorem kwF4R1V386a_finrankCompletionEF [Algebra.IsSeparable E F] :
    KwF4R1V384aFinrankCompletionEF K F E := by
  intro _ _ _ v wfib
  have hv : wfib.1.restrict E = v := (Place.mem_fiberOver v).mp wfib.2

  haveI hsep : Algebra.IsSeparable v.adicCompletion wfib.1.adicCompletion :=
    kwF4R1V386a_isSeparable_fiberCompletion v wfib
  rcases wfib with ⟨w', hw'⟩
  dsimp only at hv hsep ⊢
  subst hv

  haveI : Algebra.IsSeparable (w'.restrict E).adicCompletion w'.adicCompletion := hsep
  haveI : Algebra.IsAlgebraic (w'.restrict E).adicCompletion w'.adicCompletion :=
    Algebra.IsAlgebraic.of_finite _ _
  haveI : IsIntegralClosure w'.adicCompletionIntegers
      (w'.restrict E).adicCompletionIntegers w'.adicCompletion :=
    kw_ffgc_isIntegralClosure_adicCompletionIntegers E w'
  haveI : IsNoetherian (w'.restrict E).adicCompletionIntegers w'.adicCompletionIntegers :=
    IsIntegralClosure.isNoetherian (w'.restrict E).adicCompletionIntegers
      (w'.restrict E).adicCompletion w'.adicCompletion w'.adicCompletionIntegers
  haveI : Module.Finite (w'.restrict E).adicCompletionIntegers w'.adicCompletionIntegers :=
    Module.IsNoetherian.finite _ _

  have hpne : maximalIdeal (w'.restrict E).adicCompletionIntegers ≠ ⊥ := by
    intro h
    exact IsDiscreteValuationRing.not_isField _
      ((IsLocalRing.isField_iff_maximalIdeal_eq).mpr h)

  have hef := Ideal.ramificationIdx_mul_inertiaDeg_of_isLocalRing
    w'.adicCompletionIntegers (w'.restrict E).adicCompletion w'.adicCompletion hpne
  rw [kwF4R1V386a_ramificationIdx_completion_eq (K := K) w',
    kwF4R1V386a_inertiaDeg_completion_eq (K := K) w'] at hef
  exact_mod_cast hef.symm

end FinrankCompletionEF

section Headline

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {E : Type*} [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]
variable [Algebra.IsIntegral E F] [Algebra.IsSeparable E F] [FiniteDimensional E F]

theorem kwF4R1V386a_completionTraceSum_of_isSeparable [Algebra.IsSeparable E F] :
    AlgebraicCurve.KwHgfV352CompletionTraceSum K F E :=
  kwF4R1V384a_completionTraceSum_of_distinctKernels_finrankEF
    kwF4R1V386a_distinctKernels kwF4R1V386a_finrankCompletionEF

end Headline

end ModularCurve.KwF4R1V386a
end IntervalsTuran.OriginalProof.Section2
