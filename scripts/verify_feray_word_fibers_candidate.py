#!/usr/bin/env python3
"""Verify the conditional factor counts and cycle cutoff in Féray’s word proof."""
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
]
REPLAY_ROOTS = [
    "Conjectures.FerayConjugatePowerWordCounting",
    "Conjectures.FerayWordInputTail",
]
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
    closures = {root: sorted(replay.local_closure(gate.LEAN, [root])) for root in REPLAY_ROOTS}
    if modules != MODULES or set().union(*closures.values()) != set(MODULES):
        raise RuntimeError(f"Unexpected project import closure for the replay roots: {closures}")
    before = gate.source_hashes(modules)
    for module in modules:
        path = module.replace(".", "/") + ".lean"
        gate.run("lake", "env", "lean", "-j1", "-M4500", "-DwarningAsError=true", path)
        gate.run("lake", "build", module)
    inventory = audit_declarations(modules)
    for root in REPLAY_ROOTS:
        gate.run("lake", "env", "python3", "../scripts/replay_lean.py", "--root", root)
    if gate.source_hashes(modules) != before:
        raise RuntimeError("Candidate proof inputs changed")
    gate.export_artifacts(TASK, MODULES, modules)
    destination = gate.ROOT / ".candidate-artifacts" / TASK
    inventory_file = destination / "declaration-inventory.json"
    inventory_file.write_text(json.dumps(inventory, indent=2, sort_keys=True) + "\n")
    receipt_file = destination / "candidate-receipts" / f"{TASK}.json"
    receipt = json.loads(receipt_file.read_text())
    receipt["kernel_replay_closures"] = closures
    receipt["owned_declaration_summary"] = inventory["summary"]
    receipt["declaration_inventory_sha256"] = gate.digest(inventory_file)
    receipt["required_endpoints"] = ENDPOINTS
    receipt_file.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
    print("PASS: strict source, all-owned axiom audit, exact scoped kernel replay")


if __name__ == "__main__":
    main()
