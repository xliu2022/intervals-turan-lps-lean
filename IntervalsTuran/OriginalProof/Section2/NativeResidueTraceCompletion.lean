/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
From S_AlgebraicCurve_residueTraceCompletionCommute at
9e5f05a13048588eeef806e16f4cb2161801bc8a (Git blob 1c4798e5...).
-/
module
public import IntervalsTuran.OriginalProof.Section2.TateResidueTrace
public import IntervalsTuran.OriginalProof.Section2.TateResidueAgreement

/-! # Native local differential residues commute with completed trace

The finite-rank Tate trace, its equality to the original local residue, the
Kähler chain rule and the integral-basis trace theorem supply the complete
local trace comparison over algebraically closed constants.
-/
@[expose] public section
noncomputable section
namespace IntervalsTuran.OriginalProof.Section2
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
open AlgebraicCurve AlgebraicCurve.Place
open ModularCurve.KwF4R1V391a
namespace ModularCurve.KwF4gRRTate

section Wire

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {E : Type*} [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]
variable [Algebra.IsIntegral E F] [Algebra.IsSeparable E F]
variable [HasCanonicalLocalResidueKStar K E] [HasCanonicalLocalResidueKStar K F]

theorem kwF4gRRTate_RTCC_of_tate
    [Nontrivial Ω[F⁄K]] [∀ w : Place K F, w.DCoordGenerates]
    [∀ u : Place K E, u.FiniteResidue]
    (hfinF : KwF4gRRTateCommFinite K F) (hfinE : KwF4gRRTateCommFinite K E)
    (hAF : KwF4gRRTateAgreement K F hfinF) (hAE : KwF4gRRTateAgreement K E hfinE)
    (hC : KwF4gRRTateChainRule K F E hfinF)
    (hT : KwF4gRRTateTraceCompat K F E hfinF hfinE) :
    KwF4R1V391aResidueTraceCompletionCommute K F E := by
  intro _ _ _ _ _ v _ w _ hw g

  unfold kaehlerResidueTerm
  rw [diagonalHom_apply]

  rw [← kwHgfV352_localResidueCompletion_algebraMap w
    (g * w.differentialCoeff (kaehlerPullback K F E v.dCoord))]

  haveI := hfinF w (algebraMap F w.adicCompletion
    (g * w.differentialCoeff (kaehlerPullback K F E v.dCoord)))
    (algebraMap F w.adicCompletion w.uniformizer)
  rw [← hAF w (algebraMap F w.adicCompletion
    (g * w.differentialCoeff (kaehlerPullback K F E v.dCoord)))]

  rw [map_mul]
  haveI := hfinF w (algebraMap F w.adicCompletion g)
    (algebraMap F w.adicCompletion (algebraMap E F v.uniformizer))
  rw [← hC v w hw (algebraMap F w.adicCompletion g)]

  haveI := hfinE v (kwHgfV352_completionTraceAt v w hw g)
    (algebraMap E v.adicCompletion v.uniformizer)
  rw [hT v w hw g]

  rw [hAE v (kwHgfV352_completionTraceAt v w hw g)]

end Wire

theorem residueTraceCompletionCommute_of_isAlgClosed
    {K F E : Type*} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]
    [Algebra.IsIntegral E F] [Algebra.IsSeparable E F]
    [HasCanonicalLocalResidueKStar K F] [HasCanonicalLocalResidueKStar K E]
    [Nontrivial Ω[F⁄K]] [∀ w : Place K F, w.DCoordGenerates]
    [∀ w : Place K F, w.FiniteResidue] [∀ v : Place K E, v.FiniteResidue] :
    KwF4R1V391aResidueTraceCompletionCommute K F E :=
  let hF : KwF4gRRTateCommFinite K F := kwF4gRRTate_commFinite
  let hE : KwF4gRRTateCommFinite K E := kwF4gRRTate_commFinite
  kwF4gRRTate_RTCC_of_tate hF hE
    (agreement_of_isAlgClosed hF) (agreement_of_isAlgClosed hE)
    (chainRule hF) (traceCompat_of_isSeparable hF hE)

end ModularCurve.KwF4gRRTate
end IntervalsTuran.OriginalProof.Section2
