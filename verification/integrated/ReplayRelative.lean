module

import Lean.Replay
import Lean.Util.FoldConsts

open Lean

abbrev Collection := Std.HashMap Name ConstantInfo

partial def collect (source trusted : Environment) (n : Name) : StateT Collection IO Unit := do
  if n == `sorryAx then
    throw <| IO.userError "target depends on sorryAx"
  if (trusted.find? n).isSome || (← get).contains n then return
  let some ci := source.find? n | throw <| IO.userError s!"missing constant {n}"
  if ci.isUnsafe || ci.isPartial then
    throw <| IO.userError s!"target depends on non-kernel declaration {n}"
  if ci.isAxiom then throw <| IO.userError s!"target depends on project axiom {n}"
  modify (·.insert n ci)
  for d in ci.getUsedConstantsAsSet do collect source trusted d
  match ci with
  | .inductInfo v => for m in v.all do collect source trusted m
  | .ctorInfo v => collect source trusted v.induct
  | .recInfo v => for m in v.all do collect source trusted m
  | _ => pure ()

/-- The kernel only reads declarations and proof bodies. Omitting interpreted IR
avoids two unnecessary memory mappings per module on large import graphs. -/
def proofArtifacts : IO (NameMap ImportArtifacts) := do
  let paths ← searchPathRef.get
  let mut artifacts : NameMap ImportArtifacts := {}
  for file in ← SearchPath.findAllWithExt paths "olean" do
    if let some m := ← searchModuleNameOfFileName file paths then
      if artifacts.contains m then continue
      let privateFile := OLeanLevel.private.adjustFileName file
      let serverFile := OLeanLevel.server.adjustFileName file
      let mut parts := #[file]
      if ← serverFile.pathExists then
        parts := parts.push serverFile
        if ← privateFile.pathExists then parts := parts.push privateFile
      artifacts := artifacts.insert m (.ofArrays #[parts, #[]])
  return artifacts

public def main (args : List String) : IO Unit := do
  let trusted :: project :: names := args | throw <| IO.userError "expected trusted-module project-module theorem ..."
  if names.isEmpty then throw <| IO.userError "no requested declarations"
  initSearchPath (← findSysroot)
  -- Share the memory-mapped module data when extending the trusted import state.
  -- Reading the two environments separately would map private Mathlib proofs twice.
  let baseImports : Array Import := #[{module := trusted.toName}]
  let projectImports : Array Import := #[{module := project.toName}]
  let kernelInputs ← proofArtifacts
  IO.eprintln "Reading the trusted import."
  let (_, baseState) ← (importModulesCore baseImports (arts := kernelInputs)).run
  let base ← finalizeImport baseState baseImports {} 0 false false
  IO.eprintln "Reading the project import."
  let (_, fullState) ← (importModulesCore projectImports (arts := kernelInputs)).run baseState
  let source ← finalizeImport fullState (baseImports ++ projectImports) {} 0 false false
  IO.eprintln "Collecting proof dependencies."
  let roots := names.map String.toName
  for n in roots do
    if (base.find? n).isSome then throw <| IO.userError s!"target {n} was already present in trusted import"
    match source.find? n with
    | some (.thmInfo _) => pure ()
    | _ => throw <| IO.userError s!"target {n} is not a theorem"
  let (_, selected) ← (roots.forM (collect source base)).run {}
  IO.println s!"Replaying {selected.size} declarations over {trusted}."
  let checked ← base.toKernelEnv.replay selected
  for n in roots do
    unless (checked.find? n).isSome do throw <| IO.userError s!"kernel did not add {n}"
    IO.println s!"Kernel accepted {n}"
