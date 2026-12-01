import Conjectures.NemethSeberryShu
import Conjectures.NemethSeberryShuAlternativePairCoefficient
import Conjectures.NemethSeberryShuAlternativePairContraction
import Conjectures.NemethSeberryShuAlternativePairCounting
import Conjectures.NemethSeberryShuAlternativePairing
import Conjectures.NemethSeberryShuAsymptoticReduction
import Conjectures.NemethSeberryShuConcentration
import Conjectures.NemethSeberryShuCongruence
import Conjectures.NemethSeberryShuCounting
import Conjectures.NemethSeberryShuDeterminant
import Conjectures.NemethSeberryShuExchangeCount
import Conjectures.NemethSeberryShuFourierRepair
import Conjectures.NemethSeberryShuFourierSampling
import Conjectures.NemethSeberryShuFourierSpectral
import Conjectures.NemethSeberryShuFourierTarget
import Conjectures.NemethSeberryShuLogSeparation
import Conjectures.NemethSeberryShuNearFull
import Conjectures.NemethSeberryShuNearFullCounting
import Conjectures.NemethSeberryShuNearFullCountingPrefactor
import Conjectures.NemethSeberryShuPairingGeometric
import Conjectures.NemethSeberryShuPairingGeometricSeries
import Conjectures.NemethSeberryShuPermanentExpansion
import Conjectures.NemethSeberryShuProfile
import Conjectures.NemethSeberryShuQuadratic
import Conjectures.NemethSeberryShuRookCoefficients
import Conjectures.NemethSeberryShuRookComparison
import Conjectures.NemethSeberryShuRookContractionBound
import Conjectures.NemethSeberryShuRookCycleCount
import Conjectures.NemethSeberryShuRookInclusionExclusion
import Conjectures.NemethSeberryShuRookRateBounds
import Conjectures.NemethSeberryShuRookUniformEstimate
import Conjectures.NemethSeberryShuSwapLipschitz
import Lean.Util.CollectAxioms
import Lean.PrivateName
import Lean.Elab.Command
import Lean.Data.Json

set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Lean Elab Command in
run_cmd do
  let expectedModules : Array String := #["Conjectures.NemethSeberryShu", "Conjectures.NemethSeberryShuAlternativePairCoefficient", "Conjectures.NemethSeberryShuAlternativePairContraction", "Conjectures.NemethSeberryShuAlternativePairCounting", "Conjectures.NemethSeberryShuAlternativePairing", "Conjectures.NemethSeberryShuAsymptoticReduction", "Conjectures.NemethSeberryShuConcentration", "Conjectures.NemethSeberryShuCongruence", "Conjectures.NemethSeberryShuCounting", "Conjectures.NemethSeberryShuDeterminant", "Conjectures.NemethSeberryShuExchangeCount", "Conjectures.NemethSeberryShuFourierRepair", "Conjectures.NemethSeberryShuFourierSampling", "Conjectures.NemethSeberryShuFourierSpectral", "Conjectures.NemethSeberryShuFourierTarget", "Conjectures.NemethSeberryShuLogSeparation", "Conjectures.NemethSeberryShuNearFull", "Conjectures.NemethSeberryShuNearFullCounting", "Conjectures.NemethSeberryShuNearFullCountingPrefactor", "Conjectures.NemethSeberryShuPairingGeometric", "Conjectures.NemethSeberryShuPairingGeometricSeries", "Conjectures.NemethSeberryShuPermanentExpansion", "Conjectures.NemethSeberryShuProfile", "Conjectures.NemethSeberryShuQuadratic", "Conjectures.NemethSeberryShuRookCoefficients", "Conjectures.NemethSeberryShuRookComparison", "Conjectures.NemethSeberryShuRookContractionBound", "Conjectures.NemethSeberryShuRookCycleCount", "Conjectures.NemethSeberryShuRookInclusionExclusion", "Conjectures.NemethSeberryShuRookRateBounds", "Conjectures.NemethSeberryShuRookUniformEstimate", "Conjectures.NemethSeberryShuSwapLipschitz"]
  let required : Array Name := #[`NemethSeberryShu.permanent_modEq_card, `NemethSeberryShu.row_family_count, `NemethSeberryShu.exact_row_fourier_sampling_of_admissible, `NemethSeberryShu.centeredCirculant_det, `NemethSeberryShu.centeredFourier_parseval, `NemethSeberryShu.uniform_logDeterminant_profile_of_admissible, `NemethSeberryShu.normalized_permanent_eq_gamma_integral, `NemethSeberryShu.normalized_permanent_eq_sum_rookCoefficient, `NemethSeberryShu.injective_rook_sum_eq_contractions, `NemethSeberryShu.rookContraction_eq_zero_of_left_fixed, `NemethSeberryShu.rookContraction_eq_zero_of_right_fixed, `NemethSeberryShu.normalized_rook_tail_le, `NemethSeberryShu.rookDerangementsByCycles_pair_card_div_le, `NemethSeberryShu.abs_rookContraction_le, `NemethSeberryShu.abs_rookCoefficient_sub_pairing_le, `NemethSeberryShu.abs_pairingRookCoefficient_le, `NemethSeberryShu.pairingRookCoefficient_even, `NemethSeberryShu.pairingRookCoefficient_odd, `NemethSeberryShu.hasSum_pairingRookCoefficient, `NemethSeberryShu.normalized_permanent_sub_pairing_tsum_le, `NemethSeberryShu.logDeterminantCorrection_dense_exchange_bound, `NemethSeberryShu.exchange_distinct_values_nat_div, `NemethSeberryShu.nearFull_permanentDeterminant_rate, `NemethSeberryShu.nearFull_permanent_families, `NemethSeberryShu.nearFull_permanent_count, `NemethSeberryShu.quadratic_lower_bound, `NemethSeberryShu.eventually_superlinear, `NemethSeberryShu.tendsto_permanentCount_div_prime, `NemethSeberryShu.no_eventual_linear_bound]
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
