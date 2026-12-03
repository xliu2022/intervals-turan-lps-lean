/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
Source: TianyiPeng/fermats-last-theorem@9e5f05a13048588eeef806e16f4cb2161801bc8a,
S_AlgebraicCurve_residueTheoremK_of_isAlgClosed (Git blob 9d9498b3...).
-/
module
public import IntervalsTuran.OriginalProof.Section2.NativeResidueTraceCompletion
public import IntervalsTuran.OriginalProof.Section2.CompletionTraceSum
public import IntervalsTuran.OriginalProof.Section2.NativeResidueFunctional

/-! # Actual native residue trace and summation over place fibers

Completed local Tate trace compatibility and the semilocal trace decomposition
prove the original finite-fiber residue formula. All maps, fibers, local
residue functionals, and field traces are the concrete original objects.
-/
@[expose] public section
noncomputable section
namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 800000
set_option linter.unusedSectionVars false
open Place
open ModularCurve.KwF4gRRTate ModularCurve.KwF4R1V391a ModularCurve.KwF4R1V386a

section Pullback
variable {K E F : Type*} [Field K] [Field E] [Field F]
  [Algebra K E] [Algebra K F] [Algebra E F] [IsScalarTower K E F]

theorem kaehlerPullback_smul (g : E) (ωE : Ω[E⁄K]) :
    kaehlerPullback K F E (g • ωE) = algebraMap E F g • kaehlerPullback K F E ωE := by
  show (KaehlerDifferential.map K K E F) (g • ωE) =
    algebraMap E F g • (KaehlerDifferential.map K K E F) ωE
  rw [LinearMap.map_smul, algebra_compatible_smul F g]

theorem Place.differentialCoeff_kaehlerPullback [Nontrivial Ω[E⁄K]] [Nontrivial Ω[F⁄K]]
    (v : Place K E) [v.DCoordGenerates] (w : Place K F) [w.DCoordGenerates]
    (ωE : Ω[E⁄K]) :
    w.differentialCoeff (kaehlerPullback K F E ωE) =
      algebraMap E F (v.differentialCoeff ωE) *
        w.differentialCoeff (kaehlerPullback K F E v.dCoord) := by
  conv_lhs => rw [← v.differentialCoeff_smul_dCoord ωE,
    kaehlerPullback_smul, w.differentialCoeff_smul]

theorem kaehlerResidueTerm_kaehlerPullback_diagonal_eq_dCoord_shift
    [HasCanonicalLocalResidueKStar K F] [Nontrivial Ω[E⁄K]] [Nontrivial Ω[F⁄K]]
    (v : Place K E) [v.DCoordGenerates] (w : Place K F) [w.DCoordGenerates]
    (ωE : Ω[E⁄K]) (g : F) :
    kaehlerResidueTerm (kaehlerPullback K F E ωE) (diagonalHom K F g) w =
      kaehlerResidueTerm (kaehlerPullback K F E v.dCoord)
        (diagonalHom K F (g * algebraMap E F (v.differentialCoeff ωE))) w := by
  unfold kaehlerResidueTerm
  congr 2
  show g * w.differentialCoeff (kaehlerPullback K F E ωE) =
    g * algebraMap E F (v.differentialCoeff ωE) *
      w.differentialCoeff (kaehlerPullback K F E v.dCoord)
  rw [Place.differentialCoeff_kaehlerPullback v w ωE, mul_assoc]
end Pullback

namespace NativeResidues
section CompletionLinearity
variable {K E F : Type*} [Field K] [Field E] [Field F]
  [Algebra K E] [Algebra K F] [Algebra E F] [IsScalarTower K E F]
  [Algebra.IsIntegral E F] [Algebra.IsSeparable E F] [FiniteDimensional E F]
  [HasPrincipalDivisors K E] [HasPrincipalDivisors K F]

theorem completionTrace_mul_algebraMap (w : Place K F) (g : F) (c : E) :
    kw_ffgc_completionTraceF' E w (g * algebraMap E F c) =
      kw_ffgc_completionTraceF' E w g * algebraMap E (w.restrict E).adicCompletion c := by
  change Algebra.trace (w.restrict E).adicCompletion w.adicCompletion
      (algebraMap F w.adicCompletion (g * algebraMap E F c)) =
    Algebra.trace (w.restrict E).adicCompletion w.adicCompletion
      (algebraMap F w.adicCompletion g) * algebraMap E (w.restrict E).adicCompletion c
  rw [map_mul, kw_ffgc_adicCompletionComap_algebraMap_algebraMap E w c,
    mul_comm (algebraMap F w.adicCompletion g) _, ← Algebra.smul_def,
    LinearMap.map_smul, smul_eq_mul, mul_comm]

theorem completionTraceAt_mul_algebraMap (v : Place K E) (w : Place K F)
    (hw : w ∈ v.fiberOver F) (g : F) (c : E) :
    kwHgfV352_completionTraceAt v w hw (g * algebraMap E F c) =
      kwHgfV352_completionTraceAt v w hw g * algebraMap E v.adicCompletion c := by
  have hv : w.restrict E = v := (Place.mem_fiberOver v).mp hw
  subst hv
  change kw_ffgc_completionTraceF' E w (g * algebraMap E F c) =
    kw_ffgc_completionTraceF' E w g * algebraMap E (w.restrict E).adicCompletion c
  exact completionTrace_mul_algebraMap w g c
end CompletionLinearity

section FiberResidues
variable {K E F : Type*} [Field K] [Field E] [Field F] [IsAlgClosed K]
  [Algebra K E] [Algebra K F] [Algebra E F] [IsScalarTower K E F]
  [Algebra.IsIntegral E F] [Algebra.IsSeparable E F] [FiniteDimensional E F]
  [HasCanonicalLocalResidueKStar K E] [HasCanonicalLocalResidueKStar K F]
  [HasPrincipalDivisors K E] [HasPrincipalDivisors K F]
  [Nontrivial Ω[E⁄K]] [Nontrivial Ω[F⁄K]]
  [∀ v : Place K E, v.DCoordGenerates] [∀ w : Place K F, w.DCoordGenerates]
  [∀ v : Place K E, v.FiniteResidue] [∀ w : Place K F, w.FiniteResidue]

theorem fiber_residue_trace (ωE : Ω[E⁄K]) (v : Place K E) (f : F) :
    ∑ w ∈ v.fiberOver F,
      kaehlerResidueTerm (kaehlerPullback K F E ωE) (diagonalHom K F f) w =
        kaehlerResidueTerm ωE (diagonalHom K E (Algebra.trace E F f)) v := by
  have hRTCC := residueTraceCompletionCommute_of_isAlgClosed (K := K) (F := F) (E := E)
  have hCTS := kwF4R1V386a_completionTraceSum_of_isSeparable (K := K) (F := F) (E := E)
  calc ∑ w ∈ v.fiberOver F,
      kaehlerResidueTerm (kaehlerPullback K F E ωE) (diagonalHom K F f) w
      = ∑ w' ∈ (v.fiberOver F).attach,
          Algebra.trace K v.ResidueField (kwHgfV352_localResidueCompletion v
            (kwHgfV352_completionTraceAt v w'.1 w'.2 f *
              algebraMap E v.adicCompletion (v.differentialCoeff ωE))) := by
        rw [← Finset.sum_attach (v.fiberOver F)
          (fun w => kaehlerResidueTerm (kaehlerPullback K F E ωE) (diagonalHom K F f) w)]
        refine Finset.sum_congr rfl fun w' _ => ?_
        rw [kaehlerResidueTerm_kaehlerPullback_diagonal_eq_dCoord_shift v w'.1 ωE f,
          hRTCC v w'.1 w'.2 (f * algebraMap E F (v.differentialCoeff ωE)),
          completionTraceAt_mul_algebraMap v w'.1 w'.2 f (v.differentialCoeff ωE)]
    _ = Algebra.trace K v.ResidueField (kwHgfV352_localResidueCompletion v
          ((∑ w' ∈ (v.fiberOver F).attach, kwHgfV352_completionTraceAt v w'.1 w'.2 f) *
            algebraMap E v.adicCompletion (v.differentialCoeff ωE))) := by
        rw [Finset.sum_mul]
        change (∑ w' ∈ (v.fiberOver F).attach,
          ((Algebra.trace K v.ResidueField).comp (localResidueCompletionₗ v)) _) =
          ((Algebra.trace K v.ResidueField).comp (localResidueCompletionₗ v)) _
        rw [map_sum]
    _ = Algebra.trace K v.ResidueField (kwHgfV352_localResidueCompletion v
          (algebraMap E v.adicCompletion (Algebra.trace E F f) *
            algebraMap E v.adicCompletion (v.differentialCoeff ωE))) := by rw [← hCTS v f]
    _ = Algebra.trace K v.ResidueField
          (v.localResidue (Algebra.trace E F f * v.differentialCoeff ωE)) := by
        rw [← map_mul, kwHgfV352_localResidueCompletion_algebraMap v]
    _ = kaehlerResidueTerm ωE (diagonalHom K E (Algebra.trace E F f)) v := rfl
end FiberResidues

section FiberReindex
variable {K E F : Type*} [Field K] [Field E] [Field F]
  [Algebra K E] [Algebra K F] [Algebra E F] [IsScalarTower K E F]
  [Algebra.IsIntegral E F] [Algebra.IsSeparable E F] [FiniteDimensional E F]
  [HasPrincipalDivisors K F]
variable {M : Type*} [AddCommMonoid M]

theorem finsum_place_eq_finsum_fiber_sum (g : Place K F → M)
    (hg : (Function.support g).Finite) :
    ∑ᶠ w, g w = ∑ᶠ v : Place K E, ∑ w ∈ v.fiberOver F, g w := by
  classical
  set S := hg.toFinset with hS
  set T := S.image (fun w => w.restrict E) with hT
  rw [finsum_eq_finsetSum_of_support_subset g
    (s := S) (fun w hw => (hS ▸ hg.mem_toFinset.mpr hw))]
  have hsup : Function.support (fun v : Place K E => ∑ w ∈ v.fiberOver F, g w) ⊆ ↑T := by
    intro v hv
    simp only [Function.mem_support] at hv
    obtain ⟨w, hwfib, hwne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
    exact Finset.mem_coe.mpr (hT ▸ Finset.mem_image.mpr
      ⟨w, hS ▸ hg.mem_toFinset.mpr hwne, (Place.mem_fiberOver v).mp hwfib⟩)
  rw [finsum_eq_finsetSum_of_support_subset _ hsup]
  have hfib : ∀ v ∈ T, ∑ w ∈ v.fiberOver F, g w =
      ∑ w ∈ S with w.restrict E = v, g w := by
    intro v _
    refine (Finset.sum_subset ?_ ?_).symm
    · intro w hw
      exact (Place.mem_fiberOver v).mpr (Finset.mem_filter.mp hw).2
    · intro w hwfib hwfilt
      by_contra hgw
      exact hwfilt (Finset.mem_filter.mpr
        ⟨hS ▸ hg.mem_toFinset.mpr hgw, (Place.mem_fiberOver v).mp hwfib⟩)
  rw [Finset.sum_congr rfl hfib]
  exact (Finset.sum_fiberwise_of_maps_to
    (fun w hw => hT ▸ Finset.mem_image.mpr ⟨w, hw, rfl⟩) g).symm
end FiberReindex
end NativeResidues
end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve
