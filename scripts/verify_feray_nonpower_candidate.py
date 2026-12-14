#!/usr/bin/env python3
"""Check the deterministic phase argument for Féray's positive non-power words."""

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
]
ENDPOINTS = [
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

    prefixes = ["FerayNonpower."]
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
