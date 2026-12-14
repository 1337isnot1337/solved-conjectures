#!/usr/bin/env python3
"""Check the research lemmas for Féray's joint cycle supplement."""

import json
import subprocess

import audit_lean_all_owned as owned
import replay_lean as replay
import verify_lean_candidate as gate

TASK = "feray-joint-words"
MODULES = [
    "Conjectures.NonpowerWordPhases",
    "Conjectures.NonpowerWordEntropy",
    "Conjectures.JointWordEntropy",
    "Conjectures.JointWordCover",
    "Conjectures.JointWordTransport",
    "Conjectures.JointWordCircuits",
    "Conjectures.JointWordSeparation",
    "Conjectures.NonpowerWordStability",
    "Conjectures.JointWordStability",
    "Conjectures.JointWordRoots",
    "Conjectures.NonpowerWordArrays",
    "Conjectures.NonpowerWordCounting",
    "Conjectures.NonpowerWordErrors",
    "Conjectures.NonpowerWordTypes",
    "Conjectures.NonpowerWordTests",
    "Conjectures.NonpowerWordUnion",
    "Conjectures.NonpowerWordPhaseLimit",
    "Conjectures.JointWordEdges",
    "Conjectures.JointWordCounting",
    "Conjectures.JointWordArrayLimit",
    "Conjectures.JointWordOriented",
    "Conjectures.JointWordOffsets",
    "Conjectures.JointWordPhase",
    "Conjectures.JointWordSwitch",
    "Conjectures.JointWordSources",
    "Conjectures.NonpowerWordSwitch",
    "Conjectures.NonpowerWordAverages",
    "Conjectures.NonpowerWordCollisions",
    "Conjectures.JointWordEndpoints",
    "Conjectures.JointWordOrdered",
    "Conjectures.NonpowerWordComparison",
    "Conjectures.NonpowerWordDrift",
    "Conjectures.JointWordRestrict",
    "Conjectures.JointWordComparison",
    "Conjectures.JointWordDrift",
    "Conjectures.FerayWordCycleFixedSubsets",
    "Conjectures.NonpowerWordCycleSwap",
    "Conjectures.NonpowerWordRegions",
    "Conjectures.NonpowerWordBlocks",
    "Conjectures.NonpowerWordPacking",
    "Conjectures.NonpowerWordColors",
    "Conjectures.NonpowerWordStep",
    "Conjectures.NonpowerWordIteration",
    "Conjectures.NonpowerWordSquareMass",
    "Conjectures.NonpowerWordProbes",
    "Conjectures.NonpowerWordSamples",
    "Conjectures.NonpowerWordPartition",
    "Conjectures.NonpowerWordVariance",
    "Conjectures.NonpowerWordRanks",
    "Conjectures.NonpowerWordContinuity",
    "Conjectures.NonpowerWordRankedStationarity",
    "Conjectures.JointWordRanked",
]
ENDPOINTS = [
    "FerayNonpower.Joint.projected_submodular",
    "FerayNonpower.Joint.projected_nonnegative",
    "FerayNonpower.Joint.cover_deficit",
    "FerayNonpower.Joint.factors_of_cover",
    "FerayNonpower.Joint.Paired.entropy",
    "FerayNonpower.Joint.Paired.pull",
    "FerayNonpower.Joint.Together.mem",
    "FerayNonpower.Joint.Together.step",
    "FerayNonpower.Joint.product_of_separation",
    "FerayNonpower.Joint.Circuits.back_next",
    "FerayNonpower.Joint.Circuits.name_prev",
    "FerayNonpower.Joint.Circuits.mem_port",
    "FerayNonpower.Joint.Circuits.twofold",
    "FerayNonpower.Joint.Circuits.go_name",
    "FerayNonpower.Joint.Circuits.go_back",
    "FerayNonpower.Joint.Circuits.go_mem",
    "FerayNonpower.Joint.Circuits.go_reverse",
    "FerayNonpower.Joint.Circuits.move_mem",
    "FerayNonpower.Joint.Circuits.move_port",
    "FerayNonpower.Joint.Circuits.separates",
    "FerayNonpower.Joint.Circuits.phase_product",
    "FerayNonpower.Joint.Circuits.entropy_sum",
    "FerayNonpower.Joint.Circuits.continuous_excess",
    "FerayNonpower.Joint.Circuits.stability",
    "FerayNonpower.Joint.Circuits.Roots.period",
    "FerayNonpower.Joint.Circuits.Roots.period_inv",
    "FerayNonpower.Joint.Circuits.Roots.shortest",
    "FerayNonpower.Joint.Circuits.Roots.shortest_inv",
    "FerayNonpower.Joint.Circuits.Roots.no_reflection",
    "FerayNonpower.Joint.Circuits.Roots.traces",
    "FerayNonpower.Joint.Circuits.Roots.stability",
    "FerayNonpower.Joint.continuous_distance",
    "FerayNonpower.Joint.bound_le",
    "FerayNonpower.Joint.bound_vanishes",
    "FerayNonpower.Joint.Circuits.Admits.edge",
    "FerayNonpower.Joint.Circuits.Admits.near",
    "FerayNonpower.Joint.Circuits.edge_ratio",
    "FerayNonpower.Joint.Circuits.admits_ratio",
    "FerayNonpower.Joint.Circuits.one_histogram",
    "FerayNonpower.Joint.Circuits.excess_bound",
    "FerayNonpower.Joint.Circuits.exceptional_nonneg",
    "FerayNonpower.Joint.Circuits.Roots.estimate",
    "FerayNonpower.Joint.Circuits.Roots.array_limit",
    "FerayNonpower.Joint.Circuits.follow_target",
    "FerayNonpower.Joint.Circuits.follow_source",
    "FerayNonpower.Joint.Circuits.follow_flip",
    "FerayNonpower.Joint.Circuits.Follows.oriented",
    "FerayNonpower.Joint.Circuits.Follows.test",
    "FerayNonpower.Joint.Circuits.Follows.admits",
    "FerayNonpower.Joint.Circuits.fails_bounds",
    "FerayNonpower.Joint.Circuits.Roots.follows_limit",
    "FerayNonpower.Joint.Circuits.starts_exist",
    "FerayNonpower.Joint.Circuits.reached",
    "FerayNonpower.Joint.Circuits.first",
    "FerayNonpower.Joint.Circuits.Roots.short_offset",
    "FerayNonpower.Joint.Circuits.Roots.offset_next",
    "FerayNonpower.Joint.Circuits.Allowed.steps",
    "FerayNonpower.Joint.Circuits.Roots.coloring_bounds",
    "FerayNonpower.Joint.Circuits.Roots.phase_limit",
    "FerayNonpower.Joint.Circuits.row_marginal",
    "FerayNonpower.Joint.paint_mass",
    "FerayNonpower.Joint.array_mean",
    "FerayNonpower.Joint.color_test",
    "FerayNonpower.Joint.Circuits.change_twice",
    "FerayNonpower.Joint.Circuits.changed_step",
    "FerayNonpower.Joint.Circuits.changed_walk",
    "FerayNonpower.Joint.Circuits.stationary",
    "FerayNonpower.Joint.Circuits.source_injective",
    "FerayNonpower.Joint.Circuits.source_permutation",
    "FerayNonpower.Joint.Circuits.Follows.restore",
    "FerayNonpower.Joint.Circuits.Follows.shifted",
    "FerayNonpower.Joint.Circuits.shifted_at_source",
    "FerayNonpower.Joint.Circuits.shifted_marginal",
    "FerayNonpower.Joint.Circuits.independent_mean",
    "FerayNonpower.Joint.Circuits.endpoint_test",
    "FerayNonpower.Joint.Circuits.endpoints_test",
    "FerayNonpower.Joint.Circuits.Roots.endpoint_bound",
    "FerayNonpower.Joint.Circuits.Roots.endpoint_limit",
    "FerayNonpower.Joint.Circuits.base_walk",
    "FerayNonpower.Joint.Circuits.Roots.offset_walk",
    "FerayNonpower.Joint.Circuits.Roots.cut_mark",
    "FerayNonpower.Joint.Circuits.Roots.ordered",
    "FerayNonpower.Joint.Circuits.Roots.switched_word",
    "FerayNonpower.Joint.refresh_twice",
    "FerayNonpower.Joint.mean_restrict",
    "FerayNonpower.Joint.Circuits.Roots.phase_injective",
    "FerayNonpower.Joint.Circuits.Roots.phase_next",
    "FerayNonpower.Joint.Circuits.Roots.align",
    "FerayNonpower.Joint.Circuits.lifted_color",
    "FerayNonpower.Joint.Circuits.lifted_source",
    "FerayNonpower.Joint.Circuits.sample_test",
    "FerayNonpower.Joint.Circuits.pair_test",
    "FerayNonpower.Joint.Circuits.sample_estimate",
    "FerayNonpower.Joint.Circuits.Roots.align_marks",
    "FerayNonpower.Joint.Circuits.mean_actual",
    "FerayNonpower.Joint.Circuits.allowed_single",
    "FerayNonpower.Joint.Circuits.Roots.good",
    "FerayNonpower.Joint.Circuits.Roots.pointwise",
    "FerayNonpower.Joint.Circuits.Roots.drift_bound",
    "FerayNonpower.Joint.Circuits.Roots.drift_limit",
    "FerayNonpower.Joint.Circuits.drift_iterated",
    "FerayNonpower.Joint.Circuits.Roots.count_stationary",
    "FerayNonpower.Joint.Circuits.Roots.sample_rank_drift",
    "FerayNonpower.Joint.Circuits.drift_difference",
    "FerayNonpower.Joint.Circuits.Roots.ranked_stationary",
]


def main():
    root = MODULES[-1]
    closure = replay.local_closure(gate.LEAN, [root])
    if gate.dependency_order([root]) != MODULES or closure != set(MODULES):
        raise RuntimeError(f"Unexpected project dependency list for {root}")
    before = gate.source_hashes(MODULES)
    strict = ["lake", "env", "lean", "-j1", "-M4500", "-DwarningAsError=true"]
    # Build the complete checked import graph once. Recheck each source
    # strictly even if its compiled artifact came from a previous build.
    gate.run("lake", "build", root)
    for module in MODULES:
        gate.run(*strict, module.replace(".", "/") + ".lean")

    prefixes = ["FerayNonpower.", "FerayConjugatePowerWord."]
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
