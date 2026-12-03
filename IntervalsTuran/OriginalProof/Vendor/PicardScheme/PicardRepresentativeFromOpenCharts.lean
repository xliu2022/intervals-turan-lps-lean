module

public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_RelSubPicGlue

@[expose] public section

universe u
open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian

namespace AlgebraicGeometry.RelPicard

/-- A Zariski sheaf of relative Picard classes covered by scheme-valued open
charts has a relative Picard representing scheme with a zero section. -/
theorem exists_representsRelSubPic_of_covering_openCharts
    {R : Type u} [CommRing R] {C : Scheme.{u}} {c : C ⟶ Spec (CommRingCat.of R)}
    {ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c} {P : SubPicCondition c ε}
    (hG : Presieve.IsSheaf (Scheme.zariskiTopology.over (Spec (CommRingCat.of R)))
      (relSubPicPresheaf c ε P))
    {ι : Type u} {X : ι → Scheme.{u}}
    (f : ∀ i, uliftYoneda.{u + 1}.obj (X i) ⟶ (relSubPicPresheaf c ε P).overTotal)
    (hf : ∀ i, MorphismProperty.presheafULift.{u + 1} @IsOpenImmersion (f i))
    [Presheaf.IsLocallySurjective Scheme.zariskiTopology (Limits.Sigma.desc f)] :
    ∃ D : RelativePic0Designation R c, Nonempty (RepresentsRelSubPic c ε P D) :=
  ⟨gluedDesignation hG f hf, RepresentsRelSubPic.nonempty_gluedDesignation hG f hf⟩

end AlgebraicGeometry.RelPicard
