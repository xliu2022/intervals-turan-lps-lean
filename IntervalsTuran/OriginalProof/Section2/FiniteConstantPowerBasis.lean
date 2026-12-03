/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
Source: TianyiPeng/fermats-last-theorem,
9e5f05a13048588eeef806e16f4cb2161801bc8a.
Exact original retained in verification/resume-work/hecke/upstream/.
-/
module

public import Mathlib.RingTheory.Polynomial.IsIntegral
public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.Tactic

/-! # Trace-compatible power bases for finite constant extensions

Algebraic closedness of the base constants in the function field proves the
minimal-polynomial identity, preservation of the extension degree, and the
compatibility of the trace-dual bases.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Polynomial

namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.FiniteConstantPowerBasis

section

variable {K K' F F' : Type*} [Field K] [Field K'] [Field F] [Field F']
    [Algebra K K'] [Algebra K' F'] [Algebra K F'] [IsScalarTower K K' F']
    [Algebra K F] [Algebra F F'] [IsScalarTower K F F']

theorem minpoly_algebraMap_eq_map [FiniteDimensional K K']
    (hconst : ∀ y : F, IsAlgebraic K y → y ∈ (algebraMap K F).range) (θ : K') :
    minpoly F (algebraMap K' F' θ) = (minpoly K θ).map (algebraMap K F) := by
  set θ' := algebraMap K' F' θ with hθ'
  have hθint : IsIntegral K θ := Algebra.IsIntegral.isIntegral θ
  have hp : (minpoly K θ).Monic := minpoly.monic hθint
  have hP : ((minpoly K θ).map (algebraMap K F)).Monic := hp.map _

  have hθ'root : aeval θ' ((minpoly K θ).map (algebraMap K F)) = 0 := by
    rw [aeval_map_algebraMap, hθ', aeval_algebraMap_apply, minpoly.aeval, map_zero]
  have hθ'int : IsIntegral F θ' := ⟨_, hP, by rwa [← aeval_def]⟩
  have hq : (minpoly F θ').Monic := minpoly.monic hθ'int
  have hdvd : minpoly F θ' ∣ (minpoly K θ).map (algebraMap K F) := minpoly.dvd F θ' hθ'root

  have hcoeff : ∀ i, (minpoly F θ').coeff i ∈ (algebraMap K F).range := fun i =>
    hconst _ (isIntegral_coeff_of_dvd (minpoly K θ) (minpoly F θ') hp hq hdvd i).isAlgebraic
  have hlifts : minpoly F θ' ∈ Polynomial.lifts (algebraMap K F) :=
    (lifts_iff_coeff_lifts _).mpr fun i => hcoeff i
  obtain ⟨q0, hq0map, -, hq0monic⟩ := lifts_and_degree_eq_and_monic hlifts hq

  have hq0θ : aeval θ q0 = 0 := by
    apply (algebraMap K' F').injective
    rw [map_zero, ← aeval_algebraMap_apply, ← hθ', ← aeval_map_algebraMap F, hq0map,
      minpoly.aeval]
  have hpdvd : minpoly K θ ∣ q0 := minpoly.dvd K θ hq0θ
  have hdeg1 : (minpoly K θ).natDegree ≤ (minpoly F θ').natDegree := by
    have := natDegree_le_of_dvd hpdvd hq0monic.ne_zero
    rwa [← hq0map, natDegree_map]
  symm
  exact eq_of_monic_of_dvd_of_natDegree_le hq hP hdvd (by rwa [natDegree_map])

variable [FiniteDimensional K K'] [Algebra.IsSeparable K K']

omit [FiniteDimensional K K'] [Algebra.IsSeparable K K'] in

theorem adjoin_gen_eq_top (hgen : Algebra.adjoin F (Set.range (algebraMap K' F')) = ⊤)
    (pb : PowerBasis K K') :
    Algebra.adjoin F {algebraMap K' F' pb.gen} = ⊤ := by
  apply top_le_iff.mp
  rw [← hgen]
  apply Algebra.adjoin_le
  rintro _ ⟨k, rfl⟩
  have hk : k ∈ Algebra.adjoin K {pb.gen} := by rw [pb.adjoin_gen_eq_top]; trivial
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hk
  obtain ⟨r, rfl⟩ := hk
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, SetLike.mem_coe]
  rw [← aeval_algebraMap_apply, ← aeval_map_algebraMap F]
  exact aeval_mem_adjoin_singleton F _

include K in
omit [Algebra.IsSeparable K K'] in
theorem isIntegral_algebraMap' (θ : K') : IsIntegral F (algebraMap K' F' θ) :=
  ((Algebra.IsIntegral.isIntegral (R := K) θ).map (IsScalarTower.toAlgHom K K' F')).tower_top

noncomputable def pbF (hgen : Algebra.adjoin F (Set.range (algebraMap K' F')) = ⊤)
    (pb : PowerBasis K K') : PowerBasis F F' :=
  PowerBasis.ofAdjoinEqTop (isIntegral_algebraMap' (K := K) pb.gen) (adjoin_gen_eq_top hgen pb)

omit [Algebra.IsSeparable K K'] in
theorem pbF_gen (hgen : Algebra.adjoin F (Set.range (algebraMap K' F')) = ⊤)
    (pb : PowerBasis K K') : (pbF hgen pb).gen = algebraMap K' F' pb.gen :=
  rfl

omit [Algebra.IsSeparable K K'] in
theorem pbF_dim (hgen : Algebra.adjoin F (Set.range (algebraMap K' F')) = ⊤)
    (hconst : ∀ y : F, IsAlgebraic K y → y ∈ (algebraMap K F).range)
    (pb : PowerBasis K K') : (pbF hgen pb).dim = pb.dim := by
  rw [pbF, PowerBasis.ofAdjoinEqTop_dim, minpoly_algebraMap_eq_map hconst, natDegree_map,
    pb.natDegree_minpoly]

include K in

theorem finiteDimensional' (hgen : Algebra.adjoin F (Set.range (algebraMap K' F')) = ⊤) :
    FiniteDimensional F F' :=
  (pbF hgen (Field.powerBasisOfFiniteOfSeparable K K')).finite

theorem finrank_eq' (hgen : Algebra.adjoin F (Set.range (algebraMap K' F')) = ⊤)
    (hconst : ∀ y : F, IsAlgebraic K y → y ∈ (algebraMap K F).range) :
    Module.finrank F F' = Module.finrank K K' := by
  rw [(pbF hgen (Field.powerBasisOfFiniteOfSeparable K K')).finrank, pbF_dim hgen hconst,
    (Field.powerBasisOfFiniteOfSeparable K K').finrank]

theorem isSeparable' (hgen : Algebra.adjoin F (Set.range (algebraMap K' F')) = ⊤)
    (hconst : ∀ y : F, IsAlgebraic K y → y ∈ (algebraMap K F).range) :
    Algebra.IsSeparable F F' := by
  set pb := Field.powerBasisOfFiniteOfSeparable K K'
  have hθ'int : IsIntegral F (algebraMap K' F' pb.gen) := isIntegral_algebraMap' (K := K) pb.gen
  have hsep : IsSeparable F (algebraMap K' F' pb.gen) := by
    rw [IsSeparable, minpoly_algebraMap_eq_map hconst]
    exact Polynomial.Separable.map (Algebra.IsSeparable.isSeparable K pb.gen)
  have htop : IntermediateField.adjoin F {algebraMap K' F' pb.gen} = ⊤ := by
    apply IntermediateField.toSubalgebra_injective
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hθ'int.isAlgebraic,
      adjoin_gen_eq_top hgen pb, IntermediateField.top_toSubalgebra]
  haveI := (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable F F').mpr hsep
  rw [htop] at this
  exact AlgEquiv.Algebra.isSeparable (IntermediateField.topEquiv (F := F) (E := F'))

noncomputable def bF (hgen : Algebra.adjoin F (Set.range (algebraMap K' F')) = ⊤)
    (hconst : ∀ y : F, IsAlgebraic K y → y ∈ (algebraMap K F).range)
    (pb : PowerBasis K K') : Module.Basis (Fin pb.dim) F F' :=
  (pbF hgen pb).basis.reindex (finCongr (pbF_dim hgen hconst pb))

omit [Algebra.IsSeparable K K'] in
theorem bF_apply (hgen : Algebra.adjoin F (Set.range (algebraMap K' F')) = ⊤)
    (hconst : ∀ y : F, IsAlgebraic K y → y ∈ (algebraMap K F).range)
    (pb : PowerBasis K K') (i : Fin pb.dim) :
    bF hgen hconst pb i = algebraMap K' F' (pb.basis i) := by
  simp only [bF, Module.Basis.reindex_apply, finCongr_symm, finCongr_apply, PowerBasis.coe_basis,
    Fin.val_cast, map_pow, pbF_gen]

omit [Algebra.IsSeparable K K'] in

theorem bF_repr_algebraMap (hgen : Algebra.adjoin F (Set.range (algebraMap K' F')) = ⊤)
    (hconst : ∀ y : F, IsAlgebraic K y → y ∈ (algebraMap K F).range)
    (pb : PowerBasis K K') (k : K') (i : Fin pb.dim) :
    (bF hgen hconst pb).repr (algebraMap K' F' k) i = algebraMap K F (pb.basis.repr k i) := by
  set b := bF hgen hconst pb
  have hk : algebraMap K' F' k = ∑ j, algebraMap K F (pb.basis.repr k j) • b j := by
    conv_lhs => rw [← pb.basis.sum_repr k]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, bF_apply, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply]
  rw [hk, ← b.equivFun_symm_apply, ← b.equivFun_apply, b.equivFun.apply_symm_apply]

theorem trace_algebraMap' (hgen : Algebra.adjoin F (Set.range (algebraMap K' F')) = ⊤)
    (hconst : ∀ y : F, IsAlgebraic K y → y ∈ (algebraMap K F).range) (k : K') :
    Algebra.trace F F' (algebraMap K' F' k) = algebraMap K F (Algebra.trace K K' k) := by
  classical
  set pb := Field.powerBasisOfFiniteOfSeparable K K'
  set b := bF hgen hconst pb
  rw [Algebra.trace_eq_matrix_trace b, Algebra.trace_eq_matrix_trace pb.basis, Matrix.trace,
    Matrix.trace, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul,
    Algebra.leftMulMatrix_eq_repr_mul, bF_apply, ← map_mul, bF_repr_algebraMap]

theorem dualBasis_bF_apply (hgen : Algebra.adjoin F (Set.range (algebraMap K' F')) = ⊤)
    (hconst : ∀ y : F, IsAlgebraic K y → y ∈ (algebraMap K F).range)
    [FiniteDimensional F F'] [Algebra.IsSeparable F F'] (pb : PowerBasis K K') (j : Fin pb.dim) :
    (Algebra.traceForm F F').dualBasis (traceForm_nondegenerate F F') (bF hgen hconst pb) j =
      algebraMap K' F' ((Algebra.traceForm K K').dualBasis (traceForm_nondegenerate K K')
        pb.basis j) := by
  classical
  have key : ∀ i j, Algebra.traceForm F F' (algebraMap K' F'
      ((Algebra.traceForm K K').dualBasis (traceForm_nondegenerate K K') pb.basis i))
        (bF hgen hconst pb j) = if j = i then 1 else 0 := by
    intro i j
    rw [Algebra.traceForm_apply, bF_apply, ← map_mul, trace_algebraMap' hgen hconst,
      ← Algebra.traceForm_apply, LinearMap.BilinForm.apply_dualBasis_left]
    split_ifs <;> simp
  have := (LinearMap.BilinForm.dualBasis_eq_iff (traceForm_nondegenerate F F')
    (bF hgen hconst pb) _).mpr key
  exact congrFun this j

end

end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.FiniteConstantPowerBasis

