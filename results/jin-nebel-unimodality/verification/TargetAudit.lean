import Conjectures.JinNebel
import Conjectures.JinNebel.Analytic.Binom
import Conjectures.JinNebel.Analytic.Diff
import Conjectures.JinNebel.Analytic.Extract
import Conjectures.JinNebel.Analytic.FarTail
import Conjectures.JinNebel.Analytic.Fourier
import Conjectures.JinNebel.Analytic.GaussTail
import Conjectures.JinNebel.Analytic.Numerics
import Conjectures.JinNebel.Analytic.Phi
import Conjectures.JinNebel.Analytic.ProductReal
import Conjectures.JinNebel.Analytic.Regime
import Conjectures.JinNebel.Analytic.SecondTail
import Conjectures.JinNebel.Analytic.Sinc
import Conjectures.JinNebel.Analytic.SincProduct
import Conjectures.JinNebel.Analytic.Slices
import Conjectures.JinNebel.Analytic.Tails
import Conjectures.JinNebel.Centered
import Conjectures.JinNebel.CertCore
import Conjectures.JinNebel.CertRun
import Conjectures.JinNebel.CertRun.Chunk1a
import Conjectures.JinNebel.CertRun.Chunk1b
import Conjectures.JinNebel.CertRun.Chunk1c
import Conjectures.JinNebel.CertRun.Chunk2a
import Conjectures.JinNebel.CertRun.Chunk2b
import Conjectures.JinNebel.CertRun.Chunk3a
import Conjectures.JinNebel.CertRun.Chunk3b
import Conjectures.JinNebel.CertRun.Chunk4
import Conjectures.JinNebel.CertRun.Chunk5
import Conjectures.JinNebel.Concave
import Conjectures.JinNebel.Criterion
import Conjectures.JinNebel.Final
import Conjectures.JinNebel.Gauss
import Conjectures.JinNebel.Height4
import Conjectures.JinNebel.Kernel
import Conjectures.JinNebel.KernelBound
import Conjectures.JinNebel.KernelCert
import Conjectures.JinNebel.KernelCert.K10Header
import Conjectures.JinNebel.KernelCert.K10s0
import Conjectures.JinNebel.KernelCert.K10s1
import Conjectures.JinNebel.KernelCert.K10s2
import Conjectures.JinNebel.KernelCert.K10s3
import Conjectures.JinNebel.KernelCert.K10s4
import Conjectures.JinNebel.KernelCert.K10s5
import Conjectures.JinNebel.KernelCert.K10s6
import Conjectures.JinNebel.KernelCert.K10s7
import Conjectures.JinNebel.KernelCert.K5to8
import Conjectures.JinNebel.KernelCert.K9Header
import Conjectures.JinNebel.KernelCert.K9s0
import Conjectures.JinNebel.KernelCert.K9s1
import Conjectures.JinNebel.KernelCert.K9s2
import Conjectures.JinNebel.KernelCert.K9s3
import Conjectures.JinNebel.KernelCert.K9s4
import Conjectures.JinNebel.KernelCert.K9s5
import Conjectures.JinNebel.KernelRec
import Conjectures.JinNebel.Main
import Conjectures.JinNebel.Mid.Assembly
import Conjectures.JinNebel.Mid.GridCert
import Conjectures.JinNebel.Mid.Regime
import Conjectures.JinNebel.Mid.Tools
import Conjectures.JinNebel.Product
import Conjectures.JinNebel.Reduction
import Conjectures.JinNebel.SmallHeights
import Conjectures.JinNebel.Statement
import Conjectures.JinNebel.Sylvester
import Lean.Util.CollectAxioms
import Lean.PrivateName
import Lean.Elab.Command
import Lean.Data.Json

set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Lean Elab Command in
run_cmd do
  let expectedModules : Array String := #["Conjectures.JinNebel", "Conjectures.JinNebel.Analytic.Binom", "Conjectures.JinNebel.Analytic.Diff", "Conjectures.JinNebel.Analytic.Extract", "Conjectures.JinNebel.Analytic.FarTail", "Conjectures.JinNebel.Analytic.Fourier", "Conjectures.JinNebel.Analytic.GaussTail", "Conjectures.JinNebel.Analytic.Numerics", "Conjectures.JinNebel.Analytic.Phi", "Conjectures.JinNebel.Analytic.ProductReal", "Conjectures.JinNebel.Analytic.Regime", "Conjectures.JinNebel.Analytic.SecondTail", "Conjectures.JinNebel.Analytic.Sinc", "Conjectures.JinNebel.Analytic.SincProduct", "Conjectures.JinNebel.Analytic.Slices", "Conjectures.JinNebel.Analytic.Tails", "Conjectures.JinNebel.Centered", "Conjectures.JinNebel.CertCore", "Conjectures.JinNebel.CertRun", "Conjectures.JinNebel.CertRun.Chunk1a", "Conjectures.JinNebel.CertRun.Chunk1b", "Conjectures.JinNebel.CertRun.Chunk1c", "Conjectures.JinNebel.CertRun.Chunk2a", "Conjectures.JinNebel.CertRun.Chunk2b", "Conjectures.JinNebel.CertRun.Chunk3a", "Conjectures.JinNebel.CertRun.Chunk3b", "Conjectures.JinNebel.CertRun.Chunk4", "Conjectures.JinNebel.CertRun.Chunk5", "Conjectures.JinNebel.Concave", "Conjectures.JinNebel.Criterion", "Conjectures.JinNebel.Final", "Conjectures.JinNebel.Gauss", "Conjectures.JinNebel.Height4", "Conjectures.JinNebel.Kernel", "Conjectures.JinNebel.KernelBound", "Conjectures.JinNebel.KernelCert", "Conjectures.JinNebel.KernelCert.K10Header", "Conjectures.JinNebel.KernelCert.K10s0", "Conjectures.JinNebel.KernelCert.K10s1", "Conjectures.JinNebel.KernelCert.K10s2", "Conjectures.JinNebel.KernelCert.K10s3", "Conjectures.JinNebel.KernelCert.K10s4", "Conjectures.JinNebel.KernelCert.K10s5", "Conjectures.JinNebel.KernelCert.K10s6", "Conjectures.JinNebel.KernelCert.K10s7", "Conjectures.JinNebel.KernelCert.K5to8", "Conjectures.JinNebel.KernelCert.K9Header", "Conjectures.JinNebel.KernelCert.K9s0", "Conjectures.JinNebel.KernelCert.K9s1", "Conjectures.JinNebel.KernelCert.K9s2", "Conjectures.JinNebel.KernelCert.K9s3", "Conjectures.JinNebel.KernelCert.K9s4", "Conjectures.JinNebel.KernelCert.K9s5", "Conjectures.JinNebel.KernelRec", "Conjectures.JinNebel.Main", "Conjectures.JinNebel.Mid.Assembly", "Conjectures.JinNebel.Mid.GridCert", "Conjectures.JinNebel.Mid.Regime", "Conjectures.JinNebel.Mid.Tools", "Conjectures.JinNebel.Product", "Conjectures.JinNebel.Reduction", "Conjectures.JinNebel.SmallHeights", "Conjectures.JinNebel.Statement", "Conjectures.JinNebel.Sylvester"]
  let required : Array Name := #[`JinNebel.Conjecture, `JinNebel.main]
  let legacyPrefixes : Array String := #[]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let env ← getEnv
  if env.header.isModule then
    throwError "All-owned audit must use legacy private-import mode"
  unless env.header.modules.size == env.header.moduleData.size do
    throwError "Imported module/data inventory size mismatch"
  let mut rawNames : NameSet := {}
  let mut seenModules : Array String := #[]
  for h : idx in [0:env.header.modules.size] do
    let mod := env.header.modules[idx]
    let moduleName := mod.module.toString
    let isProject := moduleName == "Solitaire" || moduleName.startsWith "Solitaire." ||
      moduleName == "Conjectures" || moduleName.startsWith "Conjectures."
    unless !isProject || expectedModules.contains moduleName do
      throwError "Unregistered project module in audit: {moduleName}"
    if expectedModules.contains moduleName then
      unless mod.hasData && mod.importAll do
        throwError "Project module lacks complete private data: {moduleName}"
      let data := env.header.moduleData[idx]!
      unless data.constNames == data.constants.map (·.name) do
        throwError "Serialized declaration names differ from their constants: {moduleName}"
      seenModules := seenModules.push moduleName
      let mut privateCount := 0
      for name in data.constNames do
        unless (env.find? name).isSome do
          throwError "Serialized project declaration is invisible: {moduleName}: {name}"
        rawNames := rawNames.insert name
        if (privateToUserName? name).isSome then
          privateCount := privateCount + 1
      let record := Json.mkObj [
        ("tag", toJson "module"), ("module", toJson moduleName),
        ("modern", toJson data.isModule), ("import_all", toJson mod.importAll),
        ("has_data", toJson mod.hasData),
        ("names", toJson (data.constNames.map (·.toString))),
        ("private_count", toJson privateCount)]
      logInfo m!"ALL-OWNED-JSON {record.compress}"
  unless seenModules.size == expectedModules.size &&
      expectedModules.all seenModules.contains do
    throwError "Incomplete exact project module inventory"
  let mut audited : NameSet := {}
  let mut declarations := 0
  let mut theorems := 0
  let mut privateDeclarations := 0
  for (name, info) in env.constants.toList do
    let owner := match env.getModuleIdxFor? name |>.bind (env.header.modules[·]?) with
      | some mod => mod.module.toString
      | none => ""
    let userName := privateToUserName name
    let byModule := expectedModules.contains owner
    let bySerialized := rawNames.contains name
    let byLegacy := legacyPrefixes.any (fun p => userName.toString.startsWith p)
    if byModule || bySerialized || byLegacy then
      declarations := declarations + 1
      audited := audited.insert name
      let kind := match info with
        | .axiomInfo _ => "axiom"
        | .defnInfo _ => "definition"
        | .thmInfo _ => "theorem"
        | .opaqueInfo _ => "opaque"
        | .quotInfo _ => "quotient"
        | .ctorInfo _ => "constructor"
        | .recInfo _ => "recursor"
        | .inductInfo _ => "inductive"
      if info.isTheorem then
        theorems := theorems + 1
      let privateName := privateToUserName? name
      if privateName.isSome then
        privateDeclarations := privateDeclarations + 1
      if let .axiomInfo _ := info then
        unless allowed.contains name do
          throwError "Unapproved project axiom {name}"
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError "Unapproved axiom {axiomName} in {name}"
      let record := Json.mkObj [
        ("tag", toJson "declaration"), ("name", toJson name.toString),
        ("owner", toJson owner), ("kind", toJson kind),
        ("private_user_name", toJson (privateName.map (·.toString))),
        ("by_module", toJson byModule), ("by_serialized", toJson bySerialized),
        ("by_legacy_prefix", toJson byLegacy),
        ("axioms", toJson (axioms.map (·.toString)))]
      logInfo m!"ALL-OWNED-JSON {record.compress}"
  for name in rawNames.toArray do
    unless audited.contains name do
      throwError "Serialized project declaration escaped the audit: {name}"
  for name in required do
    let _ ← getConstInfo name
    unless audited.contains name do
      throwError "Required declaration is outside audited ownership: {name}"
    let record := Json.mkObj [("tag", toJson "required"), ("name", toJson name.toString)]
    logInfo m!"ALL-OWNED-JSON {record.compress}"
  let record := Json.mkObj [
    ("tag", toJson "passed"), ("modules", toJson seenModules.size),
    ("declarations", toJson declarations), ("theorems", toJson theorems),
    ("private_declarations", toJson privateDeclarations),
    ("raw_declarations", toJson rawNames.toArray.size),
    ("required", toJson required.size), ("allowed_axioms", toJson (allowed.map (·.toString)))]
  logInfo m!"ALL-OWNED-JSON {record.compress}"
