/-
The pinned V2 source contains only private, inlined copies of the ihom sheaf
and monoidal localization proofs, followed by empty namespaces. Its public
structures are exactly those imported from Def_SheafOfModules_Monoidal.
We reuse that verified dependency, which proves both original propositions,
without creating duplicate monoidal structures. The complete pinned source
and Git blob remain in verification/resume-work/torsion/picard-comparison-upstream.
-/
module
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_SheafOfModules_Monoidal
