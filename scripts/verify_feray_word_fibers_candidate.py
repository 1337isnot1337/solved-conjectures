#!/usr/bin/env python3
"""Verify the finite fiber and conditional counting steps of Féray’s word proof."""
import json
import subprocess

import audit_lean_all_owned as owned
import verify_lean_candidate as gate

TASK = "feray-conjugate-power-word-fibers"
MODULES = [
    "Conjectures.FerayConjugatePowerWordFibers",
    "Conjectures.FerayConjugatePowerWordCounting",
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
    if modules != MODULES:
        raise RuntimeError("Unexpected project closure")
    before = gate.source_hashes(modules)
    for module in modules:
        path = module.replace(".", "/") + ".lean"
        gate.run("lake", "env", "lean", "-j1", "-M4500", "-DwarningAsError=true", path)
        gate.run("lake", "build", module)
    inventory = audit_declarations(modules)
    gate.run("lake", "env", "python3", "../scripts/replay_lean.py", "--root", MODULES[-1])
    if gate.source_hashes(modules) != before:
        raise RuntimeError("Candidate proof inputs changed")
    gate.export_artifacts(TASK, MODULES, modules)
    inventory_file = gate.ROOT / ".candidate-artifacts" / TASK / "declaration-inventory.json"
    inventory_file.write_text(json.dumps(inventory, indent=2, sort_keys=True) + "\n")
    print("PASS: strict source, all-owned axiom audit, exact scoped kernel replay")

if __name__ == "__main__":
    main()
