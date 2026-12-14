#!/usr/bin/env python3
"""Verify all four Féray word conclusions conditional on the two representation estimates."""
import json
import subprocess

import audit_lean_all_owned as owned
import replay_lean as replay
import verify_lean_candidate as gate

TASK = "feray-conjugate-power-word-fibers"
MODULES = [
    "Conjectures.FerayConjugatePowerWordFibers",
    "Conjectures.FerayConjugatePowerWordCounting",
    "Conjectures.FerayWordCycleFixedSubsets",
    "Conjectures.FerayWordSubsetOrbits",
    "Conjectures.FerayWordCycleTail",
    "Conjectures.FerayWordFactorCycles",
    "Conjectures.FerayWordInputTail",
    "Conjectures.FerayWordClassMixture",
    "Conjectures.FerayWordParityMixture",
    "Conjectures.FerayWordMixtureVariation",
    "Conjectures.FerayWordMixingReduction",
    "Conjectures.FerayWordMixingLimit",
    "Conjectures.FerayWordCharacterClass",
    "Conjectures.FerayWordCharacterMoment",
    "Conjectures.FerayWordSpectralEstimate",
    "Conjectures.FerayWordParityCharacter",
    "Conjectures.FerayWordCharacterTransfer",
    "Conjectures.FerayWordCharacterBasis",
    "Conjectures.FerayWordParityEnergy",
    "Conjectures.FerayWordMarkedCycle",
    "Conjectures.FerayWordMarkedLimit",
    "Conjectures.FerayWordCycleProfile",
    "Conjectures.FerayWordRankedTransfer",
    "Conjectures.FerayWordRankedSticks",
    "Conjectures.FerayWordGridLimit",
    "Conjectures.FerayWordDiscreteCuts",
    "Conjectures.FerayWordSampleLaw",
    "Conjectures.FerayWordHistogram",
    "Conjectures.FerayWordRankedCycles",
    "Conjectures.FerayWordProfileMoments",
    "Conjectures.FerayWordStandardCharacter",
    "Conjectures.FerayWordDerangementTerm",
    "Conjectures.FerayWordSignedMoments",
    "Conjectures.FerayWordSharpLeading",
    "Conjectures.FerayWordShortMoments",
    "Conjectures.FerayWordQuadraticModes",
    "Conjectures.FerayWordTruncatedLaw",
    "Conjectures.FerayWordTruncatedSpectrum",
    "Conjectures.FerayWordLowModes",
    "Conjectures.FerayWordHigherModes",
    "Conjectures.FerayWordResidualBound",
    "Conjectures.FerayWordSharpEstimates",
]
REPLAY_ROOT = "Conjectures.FerayWordSharpEstimates"
REQUIRED = [
    "FerayConjugatePowerWord.Permutation.ext",
    "FerayConjugatePowerWord.Permutation.one_forward",
    "FerayConjugatePowerWord.Permutation.one_backward",
    "FerayConjugatePowerWord.Permutation.mul_forward",
    "FerayConjugatePowerWord.Permutation.mul_backward",
    "FerayConjugatePowerWord.Permutation.inv_forward",
    "FerayConjugatePowerWord.Permutation.inv_backward",
    "FerayConjugatePowerWord.Permutation.conj_one",
    "FerayConjugatePowerWord.Permutation.conj_comp",
    "FerayConjugatePowerWord.Permutation.conj_inverse",
    "FerayConjugatePowerWord.Permutation.conj_inverse'",
    "FerayConjugatePowerWord.Permutation.square_conj",
    "FerayConjugatePowerWord.Permutation.conj_two_changes",
    "FerayConjugatePowerWord.Permutation.word_change",
]

ENDPOINTS = [
    "FerayConjugatePowerWord.class_preserved",
    "FerayConjugatePowerWord.fibers_equinumerous",
    "FerayConjugatePowerWord.fiber_nonempty",
    "FerayConjugatePowerWord.fiber_support",
    "FerayConjugatePowerWord.Counting.wordFiber_nonempty_iff",
    "FerayConjugatePowerWord.Counting.word_eq_factor_product",
    "FerayConjugatePowerWord.Counting.conditional_joint_count",
    "FerayConjugatePowerWord.Cycles.card_fixedSubsets",
    "FerayConjugatePowerWord.Cycles.subsetOrbit_iff_ncard_eq",
    "FerayConjugatePowerWord.Cycles.card_subsetOrbits",
    "FerayConjugatePowerWord.Cycles.cycleMoment",
    "FerayConjugatePowerWord.Cycles.exceptional_count_le",
    "FerayConjugatePowerWord.Cycles.uniform_cycle_tail",
    "FerayConjugatePowerWord.Cycles.cycleCount_square_le",
    "FerayConjugatePowerWord.Cycles.cycleCount_conjugate",
    "FerayConjugatePowerWord.Cycles.word_factor_cycleCounts",
    "FerayConjugatePowerWord.Cycles.uniform_product_inputs",
    "FerayConjugatePowerWord.Cycles.uniform_word_factor_tail",
    "FerayConjugatePowerWord.Mixture.classProductAtom_nonneg",
    "FerayConjugatePowerWord.Mixture.sum_classProductAtom",
    "FerayConjugatePowerWord.Mixture.word_representative_mixture",
    "FerayConjugatePowerWord.Mixture.parityAtom_nonneg",
    "FerayConjugatePowerWord.Mixture.sum_parityAtom",
    "FerayConjugatePowerWord.Mixture.parity_representative_mixture",
    "FerayConjugatePowerWord.Mixture.averageAtom_isAtomLaw",
    "FerayConjugatePowerWord.Mixture.atomTV_le_one",
    "FerayConjugatePowerWord.Mixture.atomTV_average_le",
    "FerayConjugatePowerWord.Mixture.uniform_mixture_tv_le",
    "FerayConjugatePowerWord.Mixture.wordTV_le_of_class_mixing",
    "FerayConjugatePowerWord.Mixture.wordTV_isBigO_of_class_mixing",
    "FerayConjugatePowerWord.Mixture.tendsto_wordTV_of_class_mixing",
    "FerayConjugatePowerWord.Mixture.uniformClass_fourier_scalar",
    "FerayConjugatePowerWord.Mixture.classProductAtom_character",
    "FerayConjugatePowerWord.Mixture.wordMass_character",
    "FerayConjugatePowerWord.Mixture.parityAtom_character_zero_of_invariants_bot",
    "FerayConjugatePowerWord.Mixture.parityAtom_character_zero_of_nontrivial_even",
    "FerayConjugatePowerWord.Mixture.exists_nontrivial_even_of_one_lt_finrank",
    "FerayConjugatePowerWord.Mixture.parityAtom_character_zero_of_one_lt_finrank",
    "FerayConjugatePowerWord.Mixture.centeredClassProduct_character",
    "FerayConjugatePowerWord.Mixture.typicalClassMixing_of_character_estimates",
    "FerayConjugatePowerWord.Mixture.typicalClassMixing_of_class_spectrum",
    "FerayConjugatePowerWord.Mixture.IrredChar.character",
    "FerayConjugatePowerWord.Mixture.central_zero_of_moments",
    "FerayConjugatePowerWord.Mixture.central_character_inversion",
    "FerayConjugatePowerWord.Mixture.central_energy_le",
    "FerayConjugatePowerWord.Mixture.parity_coset_energy",
    "FerayConjugatePowerWord.Mixture.typicalClassMixing_of_character_growth_and_zeta",
    "FerayConjugatePowerWord.Mixture.sum_marked_cycleLength",
    "FerayConjugatePowerWord.Mixture.sum_wordMass",
    "FerayConjugatePowerWord.Mixture.word_event_le_tv",
    "FerayConjugatePowerWord.Mixture.uniform_marked_cdf",
    "FerayConjugatePowerWord.Mixture.marked_cycle_cdf_error",
    "FerayConjugatePowerWord.Mixture.marked_cycle_uniform_of_wordTV",
    "FerayConjugatePowerWord.Mixture.marked_cycle_uniform_of_character_growth_and_zeta",
    "FerayConjugatePowerWord.Mixture.inserted_succ_sameCycle",
    "FerayConjugatePowerWord.Mixture.inserted_sameCycle",
    "FerayConjugatePowerWord.Mixture.inserted_length",
    "FerayConjugatePowerWord.Mixture.fixed_length",
    "FerayConjugatePowerWord.Mixture.cycleLength_conjugate",
    "FerayConjugatePowerWord.Mixture.cycleProfile_split",
    "FerayConjugatePowerWord.Mixture.sum_marked_with_remainder",
    "FerayConjugatePowerWord.Mixture.profileMean_succ",
    "FerayConjugatePowerWord.Mixture.word_test_le_tv",
    "FerayConjugatePowerWord.Mixture.ranked_test_error_tendsto_zero",
    "FerayConjugatePowerWord.Mixture.ranked_cycles_of_uniform_limit",
    "FerayConjugatePowerWord.Mixture.remainingLetters_le",
    "FerayConjugatePowerWord.Mixture.gridWeights_bounds",
    "FerayConjugatePowerWord.Mixture.tendsto_grid_ranks",
    "FerayConjugatePowerWord.Mixture.measurable_cutSize",
    "FerayConjugatePowerWord.Mixture.measurable_cyclePart",
    "FerayConjugatePowerWord.Mixture.cyclePart_zero",
    "FerayConjugatePowerWord.Mixture.measurable_grid_test",
    "FerayConjugatePowerWord.Mixture.unitUniform_support",
    "FerayConjugatePowerWord.Mixture.tendsto_gridRankedTest",
    "FerayConjugatePowerWord.Mixture.ranked_cycles_of_finite_coupling",
    "FerayConjugatePowerWord.Mixture.cutProfile_succ",
    "FerayConjugatePowerWord.Mixture.measurableSet_cutBin",
    "FerayConjugatePowerWord.Mixture.exists_cutBin",
    "FerayConjugatePowerWord.Mixture.cutBin_mass",
    "FerayConjugatePowerWord.Mixture.cutProfile_law",
    "FerayConjugatePowerWord.Mixture.cycleProfile_firstLetters",
    "FerayConjugatePowerWord.Mixture.thresholdCount_eq",
    "FerayConjugatePowerWord.Mixture.histogramRanks_grid",
    "FerayConjugatePowerWord.Mixture.histogramRanks_perm",
    "FerayConjugatePowerWord.Mixture.uniformRankedTest_eq_grid",
    "FerayConjugatePowerWord.Mixture.ranked_cycles_of_wordTV",
    "FerayConjugatePowerWord.Mixture.ranked_cycles_of_character_growth_and_zeta",
    "FerayConjugatePowerWord.Mixture.profileMean_const",
    "FerayConjugatePowerWord.Mixture.profileMean_weighted",
    "FerayConjugatePowerWord.Mixture.profileMean_bin",
    "FerayConjugatePowerWord.Mixture.cycleLength_one_iff",
    "FerayConjugatePowerWord.Mixture.cycleLength_two_iff",
    "FerayConjugatePowerWord.Mixture.fixedExcess_conj",
    "FerayConjugatePowerWord.Mixture.fixedExcess_inv",
    "FerayConjugatePowerWord.Mixture.fixedExcess_one",
    "FerayConjugatePowerWord.Mixture.fixedExcess_square",
    "FerayConjugatePowerWord.Mixture.sum_fixedExcess",
    "FerayConjugatePowerWord.Mixture.sum_fixedExcess_sq",
    "FerayConjugatePowerWord.Mixture.sum_fixedExcess_power",
    "FerayConjugatePowerWord.Mixture.fixedExcess_integral",
    "FerayConjugatePowerWord.Mixture.repr_fixedExcess",
    "FerayConjugatePowerWord.Mixture.wordMass_fixedExcess",
    "FerayConjugatePowerWord.Mixture.sum_abs_fixedExcess",
    "FerayConjugatePowerWord.Mixture.derangement_probability_error",
    "FerayConjugatePowerWord.Mixture.standardAtom_variation",
    "FerayConjugatePowerWord.Mixture.standardAtom_variation_error",
    "FerayConjugatePowerWord.Mixture.sum_signReal_local",
    "FerayConjugatePowerWord.Mixture.sum_signReal",
    "FerayConjugatePowerWord.Mixture.sum_signReal_fixedExcess",
    "FerayConjugatePowerWord.Mixture.sum_signReal_fixedExcess_sq",
    "FerayConjugatePowerWord.Mixture.sum_signReal_power",
    "FerayConjugatePowerWord.Mixture.signed_word_test",
    "FerayConjugatePowerWord.Mixture.wordMass_signReal",
    "FerayConjugatePowerWord.Mixture.classProduct_fixedExcess",
    "FerayConjugatePowerWord.Mixture.wordMass_signed_fixedExcess",
    "FerayConjugatePowerWord.Mixture.sum_residualAtom",
    "FerayConjugatePowerWord.Mixture.residualAtom_fixedExcess",
    "FerayConjugatePowerWord.Mixture.residualAtom_signReal",
    "FerayConjugatePowerWord.Mixture.residualAtom_signed_fixedExcess",
    "FerayConjugatePowerWord.Mixture.wordTV_derangement_error",
    "FerayConjugatePowerWord.Mixture.wordTV_leading_error",
    "FerayConjugatePowerWord.Mixture.sharp_rate_of_residual",
    "FerayConjugatePowerWord.Cycles.logCutoff_iff",
    "FerayConjugatePowerWord.Mixture.mass_eq_average",
    "FerayConjugatePowerWord.Mixture.char_pairing",
    "FerayConjugatePowerWord.Mixture.classProduct_conj",
    "FerayConjugatePowerWord.Mixture.same_inverse",
    "FerayConjugatePowerWord.Mixture.linearCharacter_centered",
    "FerayConjugatePowerWord.Mixture.eventually_loglog_ratio_le",
    "FerayConjugatePowerWord.Mixture.shortLetters_nonneg",
    "FerayConjugatePowerWord.Mixture.shortLetters_moment",
    "FerayConjugatePowerWord.Mixture.fixed_power_le_short",
    "FerayConjugatePowerWord.Mixture.character_formula_count",
    "FerayConjugatePowerWord.Mixture.quadraticMatch_count",
    "FerayConjugatePowerWord.Mixture.abs_signReal",
    "FerayConjugatePowerWord.Mixture.quadraticValue_degree",
    "FerayConjugatePowerWord.Mixture.quadraticMatch_dim",
    "FerayConjugatePowerWord.Mixture.quadraticMatch_product_bound",
    "FerayConjugatePowerWord.Mixture.quadraticMatch_mean",
    "FerayConjugatePowerWord.Mixture.residual_split",
    "FerayConjugatePowerWord.Mixture.typicalResidual_conj",
    "FerayConjugatePowerWord.Mixture.partialAverage_norm",
    "FerayConjugatePowerWord.Mixture.exceptional_norm",
    "FerayConjugatePowerWord.Mixture.residualNorm_split",
    "FerayConjugatePowerWord.Mixture.typicalResidual_norm_le",
    "FerayConjugatePowerWord.Mixture.characterMoment_partialAverage",
    "FerayConjugatePowerWord.Mixture.centeredProduct_moment_zero",
    "FerayConjugatePowerWord.Mixture.centeredProduct_moment_norm",
    "FerayConjugatePowerWord.Mixture.firstMatch_count",
    "FerayConjugatePowerWord.Mixture.moment_standardAtom_zero",
    "FerayConjugatePowerWord.Mixture.typicalResidual_moment",
    "FerayConjugatePowerWord.Mixture.firstMatch_moment",
    "FerayConjugatePowerWord.Mixture.linear_moment_zero",
    "FerayConjugatePowerWord.Mixture.moment_norm_le_average",
    "FerayConjugatePowerWord.Mixture.quadratic_moment_le",
    "FerayConjugatePowerWord.Mixture.higher_moment_le",
    "FerayConjugatePowerWord.Mixture.eventually_sixthBound",
    "FerayConjugatePowerWord.Mixture.typical_norm_bound",
    "FerayConjugatePowerWord.Mixture.residualNorm_bound",
    "FerayConjugatePowerWord.Mixture.residualNorm_bound_of_weight",
    "FerayConjugatePowerWord.Mixture.residual_of_higher_estimates",
    "FerayConjugatePowerWord.Mixture.sharp_rate_of_higher_estimates",
    "FerayConjugatePowerWord.Mixture.wordTV_of_higher_estimates",
    "FerayConjugatePowerWord.Mixture.marked_cycle_of_higher_estimates",
    "FerayConjugatePowerWord.Mixture.ranked_cycles_of_higher_estimates",
]


def audit_declarations(modules):
    prefixes = ["FerayConjugatePowerWord."]
    spec = {"modules": modules, "required": ENDPOINTS, "legacy_prefixes": prefixes}
    audit_file = gate.LEAN / ".lake" / f"AllOwnedAudit-{TASK}.lean"
    audit_file.write_text(owned.audit_source(modules, ENDPOINTS, prefixes))
    command = ["lake", "env", "lean", "-j1", "-M4500", "-DwarningAsError=true", str(audit_file)]
    log = subprocess.check_output(command, cwd=gate.LEAN, text=True)
    inventory = owned.validate_log(log, spec, {module: False for module in modules})
    for name in REQUIRED + ENDPOINTS:
        if inventory["declarations"].get(name, {}).get("kind") != "theorem":
            raise RuntimeError(f"Missing required theorem: {name}")
    print(json.dumps(inventory["summary"], sort_keys=True), flush=True)
    return inventory


def main():
    modules = gate.dependency_order(MODULES)
    closure = replay.local_closure(gate.LEAN, [REPLAY_ROOT])
    if modules != MODULES or closure != set(MODULES):
        raise RuntimeError(f"Unexpected project import closure for {REPLAY_ROOT}: {sorted(closure)}")
    before = gate.source_hashes(modules)
    for module in modules:
        path = module.replace(".", "/") + ".lean"
        gate.run("lake", "env", "lean", "-j1", "-M4500", "-DwarningAsError=true", path)
        gate.run("lake", "build", module)
    inventory = audit_declarations(modules)
    gate.run("lake", "env", "python3", "../scripts/replay_lean.py", "--root", REPLAY_ROOT)
    if gate.source_hashes(modules) != before:
        raise RuntimeError("Candidate proof inputs changed")
    gate.export_artifacts(TASK, MODULES, modules)
    destination = gate.ROOT / ".candidate-artifacts" / TASK
    inventory_file = destination / "declaration-inventory.json"
    inventory_file.write_text(json.dumps(inventory, indent=2, sort_keys=True) + "\n")
    receipt_file = destination / "candidate-receipts" / f"{TASK}.json"
    receipt = json.loads(receipt_file.read_text())
    receipt["kernel_replay_closures"] = {REPLAY_ROOT: sorted(closure)}
    receipt["owned_declaration_summary"] = inventory["summary"]
    receipt["declaration_inventory_sha256"] = gate.digest(inventory_file)
    receipt["required_endpoints"] = ENDPOINTS
    receipt_file.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
    print("PASS: strict source, all-owned axiom audit, exact scoped kernel replay")


if __name__ == "__main__":
    main()
