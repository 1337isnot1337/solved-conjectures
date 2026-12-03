import Conjectures.ErdosPinnedDistanceAtomChildren
import Conjectures.ErdosPinnedDistanceAtomMass
import Conjectures.ErdosPinnedDistanceCarrierAssembly
import Conjectures.ErdosPinnedDistanceCarrierBalance
import Conjectures.ErdosPinnedDistanceCarrierChains
import Conjectures.ErdosPinnedDistanceCarrierDoubling
import Conjectures.ErdosPinnedDistanceCarrierEstimate
import Conjectures.ErdosPinnedDistanceCarrierFamily
import Conjectures.ErdosPinnedDistanceCarrierFrames
import Conjectures.ErdosPinnedDistanceCarrierGroups
import Conjectures.ErdosPinnedDistanceCarrierMarks
import Conjectures.ErdosPinnedDistanceCarrierMidpoints
import Conjectures.ErdosPinnedDistanceCarrierPieces
import Conjectures.ErdosPinnedDistanceCarrierProjections
import Conjectures.ErdosPinnedDistanceCarrierRays
import Conjectures.ErdosPinnedDistanceCarrierScale
import Conjectures.ErdosPinnedDistanceCarrierWeights
import Conjectures.ErdosPinnedDistanceConcentration
import Conjectures.ErdosPinnedDistanceEscape
import Conjectures.ErdosPinnedDistanceGeometry
import Conjectures.ErdosPinnedDistanceHullActive
import Conjectures.ErdosPinnedDistanceHullComplexity
import Conjectures.ErdosPinnedDistanceHullEstimate
import Conjectures.ErdosPinnedDistanceHullGeometry
import Conjectures.ErdosPinnedDistanceHullHolder
import Conjectures.ErdosPinnedDistanceHullMoments
import Conjectures.ErdosPinnedDistanceHullNeighbors
import Conjectures.ErdosPinnedDistanceHullOverlay
import Conjectures.ErdosPinnedDistanceHullPieces
import Conjectures.ErdosPinnedDistanceHullRanks
import Conjectures.ErdosPinnedDistanceHullRegular
import Conjectures.ErdosPinnedDistanceHullSampling
import Conjectures.ErdosPinnedDistanceHullSectors
import Conjectures.ErdosPinnedDistanceHullSlabs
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
import Conjectures.ErdosPinnedDistanceNoFourProgress
import Conjectures.ErdosPinnedDistanceQuadruples
import Conjectures.ErdosPinnedDistanceRankLimit
import Conjectures.ErdosPinnedDistances
import Lean.Util.CollectAxioms
import Lean.PrivateName
import Lean.Elab.Command
import Lean.Data.Json

set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Lean Elab Command in
run_cmd do
  let expectedModules : Array String := #["Conjectures.ErdosPinnedDistanceAtomChildren", "Conjectures.ErdosPinnedDistanceAtomMass", "Conjectures.ErdosPinnedDistanceCarrierAssembly", "Conjectures.ErdosPinnedDistanceCarrierBalance", "Conjectures.ErdosPinnedDistanceCarrierChains", "Conjectures.ErdosPinnedDistanceCarrierDoubling", "Conjectures.ErdosPinnedDistanceCarrierEstimate", "Conjectures.ErdosPinnedDistanceCarrierFamily", "Conjectures.ErdosPinnedDistanceCarrierFrames", "Conjectures.ErdosPinnedDistanceCarrierGroups", "Conjectures.ErdosPinnedDistanceCarrierMarks", "Conjectures.ErdosPinnedDistanceCarrierMidpoints", "Conjectures.ErdosPinnedDistanceCarrierPieces", "Conjectures.ErdosPinnedDistanceCarrierProjections", "Conjectures.ErdosPinnedDistanceCarrierRays", "Conjectures.ErdosPinnedDistanceCarrierScale", "Conjectures.ErdosPinnedDistanceCarrierWeights", "Conjectures.ErdosPinnedDistanceConcentration", "Conjectures.ErdosPinnedDistanceEscape", "Conjectures.ErdosPinnedDistanceGeometry", "Conjectures.ErdosPinnedDistanceHullActive", "Conjectures.ErdosPinnedDistanceHullComplexity", "Conjectures.ErdosPinnedDistanceHullEstimate", "Conjectures.ErdosPinnedDistanceHullGeometry", "Conjectures.ErdosPinnedDistanceHullHolder", "Conjectures.ErdosPinnedDistanceHullMoments", "Conjectures.ErdosPinnedDistanceHullNeighbors", "Conjectures.ErdosPinnedDistanceHullOverlay", "Conjectures.ErdosPinnedDistanceHullPieces", "Conjectures.ErdosPinnedDistanceHullRanks", "Conjectures.ErdosPinnedDistanceHullRegular", "Conjectures.ErdosPinnedDistanceHullSampling", "Conjectures.ErdosPinnedDistanceHullSectors", "Conjectures.ErdosPinnedDistanceHullSlabs", "Conjectures.ErdosPinnedDistanceIncidence", "Conjectures.ErdosPinnedDistanceIncidenceBands", "Conjectures.ErdosPinnedDistanceIncidenceBlocks", "Conjectures.ErdosPinnedDistanceIncidenceCrossing", "Conjectures.ErdosPinnedDistanceIncidenceCurves", "Conjectures.ErdosPinnedDistanceIncidenceDyadic", "Conjectures.ErdosPinnedDistanceIncidenceGrid", "Conjectures.ErdosPinnedDistanceIncidenceIntersections", "Conjectures.ErdosPinnedDistanceIncidenceLineDrawing", "Conjectures.ErdosPinnedDistanceIncidenceLocal", "Conjectures.ErdosPinnedDistanceIncidenceMoment", "Conjectures.ErdosPinnedDistanceIncidenceMultiplicity", "Conjectures.ErdosPinnedDistanceIncidencePlane", "Conjectures.ErdosPinnedDistanceIncidenceRichLines", "Conjectures.ErdosPinnedDistanceIncidenceST", "Conjectures.ErdosPinnedDistanceIncidenceTriangles", "Conjectures.ErdosPinnedDistanceIncidenceWeighted", "Conjectures.ErdosPinnedDistanceNoFourProgress", "Conjectures.ErdosPinnedDistanceQuadruples", "Conjectures.ErdosPinnedDistanceRankLimit", "Conjectures.ErdosPinnedDistances"]
  let required : Array Name := #[`ErdosPinnedDistances.mixedLine_power_saving, `ErdosPinnedDistances.collinear_sparsity_of_near_extremal, `ErdosPinnedDistances.pointLineBound_of_proper, `ErdosPinnedDistances.local_three_base_bound_explicit, `ErdosPinnedDistances.low_richness_base_law, `ErdosPinnedDistances.HullSampling.farthest_sample_moment, `ErdosPinnedDistances.HullSampling.hull_le_sum_sector, `ErdosPinnedDistances.comparable_marked_weight, `ErdosPinnedDistances.comparable_good_marked_mass, `ErdosPinnedDistances.reflected_small_doubling_piece, `ErdosPinnedDistances.euclidean_carrier_family_bound, `ErdosPinnedDistances.selected_carrier_targets_bound, `ErdosPinnedDistances.dense_chain_mean_gap, `ErdosPinnedDistances.disk_child_exceptionalPairs, `ErdosPinnedDistances.shrinking_disk_atom_mass, `ErdosPinnedDistances.outside_pair_local_bound, `ErdosPinnedDistances.exists_closed_chain_of_empirical]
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
