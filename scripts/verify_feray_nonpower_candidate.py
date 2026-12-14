#!/usr/bin/env python3
"""Check the phase and cycle-count drift theorems for Féray's positive non-power words."""

import json
import subprocess

import audit_lean_all_owned as owned
import replay_lean as replay
import verify_lean_candidate as gate

TASK = "feray-nonpower-words"
MODULES = [
    "Conjectures.NonpowerWordPhases",
    "Conjectures.NonpowerWordEntropy",
    "Conjectures.NonpowerWordStability",
    "Conjectures.NonpowerWordArrays",
    "Conjectures.NonpowerWordCounting",
    "Conjectures.NonpowerWordErrors",
    "Conjectures.NonpowerWordTypes",
    "Conjectures.NonpowerWordTests",
    "Conjectures.NonpowerWordUnion",
    "Conjectures.NonpowerWordPhaseLimit",
    "Conjectures.NonpowerWordSwitch",
    "Conjectures.NonpowerWordAverages",
    "Conjectures.NonpowerWordCollisions",
    "Conjectures.NonpowerWordComparison",
    "Conjectures.NonpowerWordDrift",
    "Conjectures.FerayWordCycleFixedSubsets",
    "Conjectures.NonpowerWordCycleSwap",
    "Conjectures.NonpowerWordRegions",
    "Conjectures.NonpowerWordBlocks",
    "Conjectures.NonpowerWordPacking",
    "Conjectures.NonpowerWordColors",
]
ENDPOINTS = [
    "FerayConjugatePowerWord.Cycles.card_fixedSubsets",
    "FerayNonpower.cylinder_empty",
    "FerayNonpower.cylinder_univ",
    "FerayNonpower.joint_shift",
    "FerayNonpower.translated_factors",
    "FerayNonpower.refine_cylinders",
    "FerayNonpower.common_marginal",
    "FerayNonpower.phase_product",
    "FerayNonpower.rotate_steps",
    "FerayNonpower.reach_phase",
    "FerayNonpower.repeated_prefix_of_period",
    "FerayNonpower.separates_of_nonpower",
    "FerayNonpower.nonpower_product",
    "FerayNonpower.rejoin_expect",
    "FerayNonpower.total_rejoin",
    "FerayNonpower.cylinder_rejoin",
    "FerayNonpower.rejoin_eq",
    "FerayNonpower.cylinder_ge",
    "FerayNonpower.deficit_nonneg",
    "FerayNonpower.factors_of_zero",
    "FerayNonpower.projectedEntropy_eq",
    "FerayNonpower.projectedEntropy_map",
    "FerayNonpower.matching_deficit",
    "FerayNonpower.nonpower_product_of_entropy",
    "FerayNonpower.continuous_totalMass",
    "FerayNonpower.continuous_cylinder",
    "FerayNonpower.continuous_projectedEntropy",
    "FerayNonpower.continuous_deficit",
    "FerayNonpower.matches_limit",
    "FerayNonpower.mass_box",
    "FerayNonpower.continuous_phaseDistance",
    "FerayNonpower.phase_stability",
    "FerayNonpower.empirical_nonneg",
    "FerayNonpower.empirical_total",
    "FerayNonpower.empirical_cylinder",
    "FerayNonpower.nearMatches_of_admissible",
    "FerayNonpower.phaseArray_zero",
    "FerayNonpower.phaseArray_admissible",
    "FerayNonpower.phaseArray_distance",
    "FerayNonpower.phaseArray_stability",
    "FerayNonpower.log_factorial_bounds",
    "FerayNonpower.log_fiber_factorial",
    "FerayNonpower.sum_multiplicity",
    "FerayNonpower.exact_orders_le",
    "FerayNonpower.fiberOrders_log",
    "FerayNonpower.fiberOrders_pos",
    "FerayNonpower.fiberOrders_ratio",
    "FerayNonpower.closeRows_code",
    "FerayNonpower.Records.unique",
    "FerayNonpower.closeRows_card",
    "FerayNonpower.close_orders_le",
    "FerayNonpower.multiplicity_pos",
    "FerayNonpower.entropy_average",
    "FerayNonpower.empirical_average",
    "FerayNonpower.project_eq",
    "FerayNonpower.cylinder_frequency",
    "FerayNonpower.entropy_project",
    "FerayNonpower.entropy_full",
    "FerayNonpower.mass_at_sample",
    "FerayNonpower.array_weight",
    "FerayNonpower.all_weights",
    "FerayNonpower.type_class_card",
    "FerayNonpower.multiplicity_le",
    "FerayNonpower.histogram_frequency",
    "FerayNonpower.empirical_of_histogram",
    "FerayNonpower.close_orders_ratio",
    "FerayNonpower.passes_ratio",
    "FerayNonpower.admissible_ratio",
    "FerayNonpower.fraction_nonneg",
    "FerayNonpower.fraction_cover",
    "FerayNonpower.one_type",
    "FerayNonpower.fraction_mono",
    "FerayNonpower.fraction_zero",
    "FerayNonpower.badArray_bound",
    "FerayNonpower.typeBound_tendsto_zero",
    "FerayNonpower.phase_estimate",
    "FerayNonpower.exceptionFraction_nonneg",
    "FerayNonpower.phase_lemma",
    "FerayNonpower.changeInput_twice",
    "FerayNonpower.prefix_switches",
    "FerayNonpower.word_switches",
    "FerayNonpower.switch_stationary",
    "FerayNonpower.mean_const",
    "FerayNonpower.mean_mono",
    "FerayNonpower.mean_add",
    "FerayNonpower.mean_sub",
    "FerayNonpower.mean_neg",
    "FerayNonpower.mean_smul",
    "FerayNonpower.mean_comm",
    "FerayNonpower.mean_abs",
    "FerayNonpower.mean_bound",
    "FerayNonpower.mean_diff",
    "FerayNonpower.mean_event",
    "FerayNonpower.row_mean",
    "FerayNonpower.independent_row",
    "FerayNonpower.phase_test",
    "FerayNonpower.double_test",
    "FerayNonpower.phase_pair_test",
    "FerayNonpower.mean_equiv",
    "FerayNonpower.mean_product",
    "FerayNonpower.exchangeAt_twice",
    "FerayNonpower.refresh_mean",
    "FerayNonpower.pair_collision",
    "FerayNonpower.collisions",
    "FerayNonpower.bothRows_comp",
    "FerayNonpower.both_collisions",
    "FerayNonpower.color_envelope",
    "FerayNonpower.pairMean_mono",
    "FerayNonpower.pairMean_add_cost",
    "FerayNonpower.pairMean_neg",
    "FerayNonpower.one_sided_comparison",
    "FerayNonpower.cut_comparison",
    "FerayNonpower.actual_stationary",
    "FerayNonpower.pairMean_bound",
    "FerayNonpower.drift_pointwise",
    "FerayNonpower.drift_estimate",
    "FerayNonpower.drift_tendsto_zero",
    "FerayNonpower.stable_iff_fixed",
    "FerayNonpower.stable_swap",
    "FerayNonpower.stable_after_merge",
    "FerayNonpower.toggle_involution",
    "FerayNonpower.toggle_stable",
    "FerayNonpower.toggle_agree",
    "FerayNonpower.merge_choices",
    "FerayNonpower.stable_count",
    "FerayNonpower.cycle_merge",
    "FerayNonpower.split_separation",
    "FerayNonpower.cycle_split",
    "FerayNonpower.cycle_step",
    "FerayNonpower.cycle_stack_bound",
    "FerayNonpower.cycles_bounded",
    "FerayNonpower.closed_color",
    "FerayNonpower.sameCycle_of_regions",
    "FerayNonpower.count_of_regions",
    "FerayNonpower.switches_fixed",
    "FerayNonpower.distinct_rows",
    "FerayNonpower.outside_rows",
    "FerayNonpower.move_last_switch",
    "FerayNonpower.prefix_regions",
    "FerayNonpower.cycle_color_stable",
    "FerayNonpower.mem_arc",
    "FerayNonpower.arc_card_le",
    "FerayNonpower.arc_add",
    "FerayNonpower.arc_exits",
    "FerayNonpower.arc_connected",
    "FerayNonpower.block_exits",
    "FerayNonpower.single_block",
    "FerayNonpower.join_blocks",
    "FerayNonpower.partition_arc",
    "FerayNonpower.closed_pow",
    "FerayNonpower.closed_difference",
    "FerayNonpower.orbit_block",
    "FerayNonpower.extract_blocks",
    "FerayNonpower.partition_closed",
    "FerayNonpower.block_colors",
    "FerayNonpower.regions_of_blocks",
    "FerayNonpower.boundary_of_blocks",
    "FerayNonpower.thin_of_blocks",
    "FerayNonpower.fixed_alphabet",
    "FerayNonpower.cycle_covers",
    "FerayNonpower.cycle_drift_tendsto_zero",
]


def main():
    root = MODULES[-1]
    closure = replay.local_closure(gate.LEAN, [root])
    if gate.dependency_order([root]) != MODULES or closure != set(MODULES):
        raise RuntimeError(f"Unexpected project dependency list for {root}")
    before = gate.source_hashes(MODULES)
    strict = ["lake", "env", "lean", "-j1", "-M4500", "-DwarningAsError=true"]
    for module in MODULES:
        gate.run(*strict, module.replace(".", "/") + ".lean")
        gate.run("lake", "build", module)

    prefixes = ["FerayNonpower.", "FerayConjugatePowerWord.Cycles."]
    spec = {"modules": MODULES, "required": ENDPOINTS, "legacy_prefixes": prefixes}
    audit_file = gate.LEAN / ".lake" / f"AllOwnedAudit-{TASK}.lean"
    audit_file.write_text(owned.audit_source(MODULES, ENDPOINTS, prefixes))
    log = subprocess.check_output([*strict, str(audit_file)], cwd=gate.LEAN, text=True)
    inventory = owned.validate_log(log, spec, {module: False for module in MODULES})
    for name in ENDPOINTS:
        if inventory["declarations"].get(name, {}).get("kind") != "theorem":
            raise RuntimeError(f"Missing required theorem: {name}")
    print(json.dumps(inventory["summary"], sort_keys=True), flush=True)

    gate.run("lake", "env", "python3", "../scripts/replay_lean.py", "--root", root)
    if gate.source_hashes(MODULES) != before:
        raise RuntimeError("Proof sources or toolchain inputs changed during verification")
    print(f"PASS {len(MODULES)} modules and {len(ENDPOINTS)} required theorems, "
          "strict build, all-owned axiom audit and kernel replay")


if __name__ == "__main__":
    main()
