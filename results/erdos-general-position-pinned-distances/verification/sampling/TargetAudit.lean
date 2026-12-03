import Conjectures.ErdosPinnedDistance
import Conjectures.ErdosPinnedDistanceConcentration
import Conjectures.ErdosPinnedDistanceCovariance
import Conjectures.ErdosPinnedDistanceCritical
import Conjectures.ErdosPinnedDistanceDiameter
import Conjectures.ErdosPinnedDistanceDisks
import Conjectures.ErdosPinnedDistanceGeometry
import Conjectures.ErdosPinnedDistanceHullActive
import Conjectures.ErdosPinnedDistanceHullAverages
import Conjectures.ErdosPinnedDistanceHullChains
import Conjectures.ErdosPinnedDistanceHullComplexity
import Conjectures.ErdosPinnedDistanceHullDirectionLaw
import Conjectures.ErdosPinnedDistanceHullDirections
import Conjectures.ErdosPinnedDistanceHullDomination
import Conjectures.ErdosPinnedDistanceHullEstimate
import Conjectures.ErdosPinnedDistanceHullFiber
import Conjectures.ErdosPinnedDistanceHullFrames
import Conjectures.ErdosPinnedDistanceHullGeometry
import Conjectures.ErdosPinnedDistanceHullHolder
import Conjectures.ErdosPinnedDistanceHullIndependent
import Conjectures.ErdosPinnedDistanceHullLocal
import Conjectures.ErdosPinnedDistanceHullMarkedRoot
import Conjectures.ErdosPinnedDistanceHullMoments
import Conjectures.ErdosPinnedDistanceHullNeighbors
import Conjectures.ErdosPinnedDistanceHullNodeFiber
import Conjectures.ErdosPinnedDistanceHullOverlay
import Conjectures.ErdosPinnedDistanceHullPieces
import Conjectures.ErdosPinnedDistanceHullPortmanteau
import Conjectures.ErdosPinnedDistanceHullProduct
import Conjectures.ErdosPinnedDistanceHullProductWeak
import Conjectures.ErdosPinnedDistanceHullProportion
import Conjectures.ErdosPinnedDistanceHullRankBridge
import Conjectures.ErdosPinnedDistanceHullRankGrid
import Conjectures.ErdosPinnedDistanceHullRankInterval
import Conjectures.ErdosPinnedDistanceHullRanks
import Conjectures.ErdosPinnedDistanceHullRegular
import Conjectures.ErdosPinnedDistanceHullRoot
import Conjectures.ErdosPinnedDistanceHullRootRanks
import Conjectures.ErdosPinnedDistanceHullSampling
import Conjectures.ErdosPinnedDistanceHullSectors
import Conjectures.ErdosPinnedDistanceHullSiteRank
import Conjectures.ErdosPinnedDistanceHullSlabs
import Conjectures.ErdosPinnedDistanceHullTriangles
import Conjectures.ErdosPinnedDistanceHullUniform
import Conjectures.ErdosPinnedDistanceIncidence
import Conjectures.ErdosPinnedDistanceIncidenceBands
import Conjectures.ErdosPinnedDistanceIncidenceBlocks
import Conjectures.ErdosPinnedDistanceIncidenceCrossing
import Conjectures.ErdosPinnedDistanceIncidenceCurves
import Conjectures.ErdosPinnedDistanceIncidenceDyadic
import Conjectures.ErdosPinnedDistanceIncidenceGrid
import Conjectures.ErdosPinnedDistanceIncidenceIntersections
import Conjectures.ErdosPinnedDistanceIncidenceLineDrawing
import Conjectures.ErdosPinnedDistanceIncidenceLocal
import Conjectures.ErdosPinnedDistanceIncidenceMoment
import Conjectures.ErdosPinnedDistanceIncidenceMultiplicity
import Conjectures.ErdosPinnedDistanceIncidencePlane
import Conjectures.ErdosPinnedDistanceIncidenceRichLines
import Conjectures.ErdosPinnedDistanceIncidenceST
import Conjectures.ErdosPinnedDistanceIncidenceTriangles
import Conjectures.ErdosPinnedDistanceIncidenceWeighted
import Conjectures.ErdosPinnedDistanceLiftSpan
import Conjectures.ErdosPinnedDistanceLimit
import Conjectures.ErdosPinnedDistanceLongChain
import Conjectures.ErdosPinnedDistanceMoments
import Conjectures.ErdosPinnedDistanceNoFourSequence
import Conjectures.ErdosPinnedDistanceParaboloid
import Conjectures.ErdosPinnedDistanceQuadruples
import Conjectures.ErdosPinnedDistanceRankEmpirical
import Conjectures.ErdosPinnedDistanceRankLimit
import Conjectures.ErdosPinnedDistanceRankSelection
import Conjectures.ErdosPinnedDistanceRankSplit
import Conjectures.ErdosPinnedDistanceRigidity
import Conjectures.ErdosPinnedDistanceSequence
import Conjectures.ErdosPinnedDistanceSupport
import Conjectures.ErdosPinnedDistanceWeakCompact
import Conjectures.ErdosPinnedDistanceWeakConclusion
import Conjectures.ErdosPinnedDistanceWeakCounts
import Conjectures.ErdosPinnedDistanceWeakEmpirical
import Conjectures.ErdosPinnedDistanceWeakLaws
import Conjectures.ErdosPinnedDistanceWeakNormalize
import Conjectures.ErdosPinnedDistances
import Lean.Util.CollectAxioms
import Lean.PrivateName
import Lean.Elab.Command
import Lean.Data.Json

set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Lean Elab Command in
run_cmd do
  let expectedModules : Array String := #["Conjectures.ErdosPinnedDistance", "Conjectures.ErdosPinnedDistanceConcentration", "Conjectures.ErdosPinnedDistanceCovariance", "Conjectures.ErdosPinnedDistanceCritical", "Conjectures.ErdosPinnedDistanceDiameter", "Conjectures.ErdosPinnedDistanceDisks", "Conjectures.ErdosPinnedDistanceGeometry", "Conjectures.ErdosPinnedDistanceHullActive", "Conjectures.ErdosPinnedDistanceHullAverages", "Conjectures.ErdosPinnedDistanceHullChains", "Conjectures.ErdosPinnedDistanceHullComplexity", "Conjectures.ErdosPinnedDistanceHullDirectionLaw", "Conjectures.ErdosPinnedDistanceHullDirections", "Conjectures.ErdosPinnedDistanceHullDomination", "Conjectures.ErdosPinnedDistanceHullEstimate", "Conjectures.ErdosPinnedDistanceHullFiber", "Conjectures.ErdosPinnedDistanceHullFrames", "Conjectures.ErdosPinnedDistanceHullGeometry", "Conjectures.ErdosPinnedDistanceHullHolder", "Conjectures.ErdosPinnedDistanceHullIndependent", "Conjectures.ErdosPinnedDistanceHullLocal", "Conjectures.ErdosPinnedDistanceHullMarkedRoot", "Conjectures.ErdosPinnedDistanceHullMoments", "Conjectures.ErdosPinnedDistanceHullNeighbors", "Conjectures.ErdosPinnedDistanceHullNodeFiber", "Conjectures.ErdosPinnedDistanceHullOverlay", "Conjectures.ErdosPinnedDistanceHullPieces", "Conjectures.ErdosPinnedDistanceHullPortmanteau", "Conjectures.ErdosPinnedDistanceHullProduct", "Conjectures.ErdosPinnedDistanceHullProductWeak", "Conjectures.ErdosPinnedDistanceHullProportion", "Conjectures.ErdosPinnedDistanceHullRankBridge", "Conjectures.ErdosPinnedDistanceHullRankGrid", "Conjectures.ErdosPinnedDistanceHullRankInterval", "Conjectures.ErdosPinnedDistanceHullRanks", "Conjectures.ErdosPinnedDistanceHullRegular", "Conjectures.ErdosPinnedDistanceHullRoot", "Conjectures.ErdosPinnedDistanceHullRootRanks", "Conjectures.ErdosPinnedDistanceHullSampling", "Conjectures.ErdosPinnedDistanceHullSectors", "Conjectures.ErdosPinnedDistanceHullSiteRank", "Conjectures.ErdosPinnedDistanceHullSlabs", "Conjectures.ErdosPinnedDistanceHullTriangles", "Conjectures.ErdosPinnedDistanceHullUniform", "Conjectures.ErdosPinnedDistanceIncidence", "Conjectures.ErdosPinnedDistanceIncidenceBands", "Conjectures.ErdosPinnedDistanceIncidenceBlocks", "Conjectures.ErdosPinnedDistanceIncidenceCrossing", "Conjectures.ErdosPinnedDistanceIncidenceCurves", "Conjectures.ErdosPinnedDistanceIncidenceDyadic", "Conjectures.ErdosPinnedDistanceIncidenceGrid", "Conjectures.ErdosPinnedDistanceIncidenceIntersections", "Conjectures.ErdosPinnedDistanceIncidenceLineDrawing", "Conjectures.ErdosPinnedDistanceIncidenceLocal", "Conjectures.ErdosPinnedDistanceIncidenceMoment", "Conjectures.ErdosPinnedDistanceIncidenceMultiplicity", "Conjectures.ErdosPinnedDistanceIncidencePlane", "Conjectures.ErdosPinnedDistanceIncidenceRichLines", "Conjectures.ErdosPinnedDistanceIncidenceST", "Conjectures.ErdosPinnedDistanceIncidenceTriangles", "Conjectures.ErdosPinnedDistanceIncidenceWeighted", "Conjectures.ErdosPinnedDistanceLiftSpan", "Conjectures.ErdosPinnedDistanceLimit", "Conjectures.ErdosPinnedDistanceLongChain", "Conjectures.ErdosPinnedDistanceMoments", "Conjectures.ErdosPinnedDistanceNoFourSequence", "Conjectures.ErdosPinnedDistanceParaboloid", "Conjectures.ErdosPinnedDistanceQuadruples", "Conjectures.ErdosPinnedDistanceRankEmpirical", "Conjectures.ErdosPinnedDistanceRankLimit", "Conjectures.ErdosPinnedDistanceRankSelection", "Conjectures.ErdosPinnedDistanceRankSplit", "Conjectures.ErdosPinnedDistanceRigidity", "Conjectures.ErdosPinnedDistanceSequence", "Conjectures.ErdosPinnedDistanceSupport", "Conjectures.ErdosPinnedDistanceWeakCompact", "Conjectures.ErdosPinnedDistanceWeakConclusion", "Conjectures.ErdosPinnedDistanceWeakCounts", "Conjectures.ErdosPinnedDistanceWeakEmpirical", "Conjectures.ErdosPinnedDistanceWeakLaws", "Conjectures.ErdosPinnedDistanceWeakNormalize", "Conjectures.ErdosPinnedDistances"]
  let required : Array Name := #[`ErdosPinnedDistances.HullSampling.farthest_sample_moment, `ErdosPinnedDistances.HullSampling.positive_hull_fraction, `ErdosPinnedDistances.HullSampling.half_average_independent, `ErdosPinnedDistances.HullSampling.root_rank_direction_witness, `ErdosPinnedDistances.positive_chain_of_iid, `ErdosPinnedDistances.HullSampling.exists_marked_root]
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
