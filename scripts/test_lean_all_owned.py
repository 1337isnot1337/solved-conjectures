#!/usr/bin/env python3
"""Protocol tests; synthetic records are not Lean verification evidence."""
import copy
import hashlib
import importlib
import json
import unittest
from pathlib import Path

import audit_lean_all_owned as audit


def fixture():
    module = "Conjectures.Example"
    private = "_private.Conjectures.Example.0.Example.hidden"
    names = ["Example.value", "Example.result", private]
    spec = {"modules": [module], "required": ["Example.value", "Example.result"],
            "legacy_prefixes": ["Historical."]}
    records = [{"tag": "module", "module": module, "modern": True,
                "import_all": True, "has_data": True, "names": names, "private_count": 1}]
    for name, kind, user in ((names[0], "definition", None), (names[1], "theorem", None),
                             (private, "definition", "Example.hidden")):
        records.append({"tag": "declaration", "name": name, "owner": module, "kind": kind,
                        "private_user_name": user, "by_module": True, "by_serialized": True,
                        "by_legacy_prefix": False, "axioms": []})
    records.extend({"tag": "required", "name": name} for name in spec["required"])
    records.append({"tag": "passed", "modules": 1, "declarations": 3, "theorems": 1,
                    "private_declarations": 1, "raw_declarations": 3, "required": 2,
                    "allowed_axioms": list(audit.ALLOWED)})
    return records, spec, {module: True}


def log(records):
    return "\n".join("info: " + audit.MARKER + json.dumps(row) for row in records)


class RequiredNamesTests(unittest.TestCase):
    @staticmethod
    def registry(*groups):
        return "\n".join(
            "open Lean Elab Command in\nrun_cmd do\n"
            f"  let {label} : Array Name := #[{body}]\n"
            f"  for name in {label} do\n    let _ ← getConstInfo name\n"
            for label, body in groups) + "  let allowed : Array Name := #[]\n"

    def test_read_both_layouts_in_order(self):
        tail = ("required", "`C.z'")
        self.assertEqual(audit._required_names(self.registry(tail)), ["C.z'"])
        source = self.registry(("batch", "`A.x,\n    `B.y"), tail)
        self.assertEqual(audit._required_names(source), ["A.x", "B.y", "C.z'"])

    def test_reject_broken_or_ambiguous_registration(self):
        tail = ("required", "`A.x")
        first = ("batch", "`B.y")
        valid = self.registry(first, tail)
        for source in (self.registry(), self.registry(first), self.registry(tail, tail),
                       self.registry(("batch", ""), tail),
                       self.registry(("batch", "`C.z `C.y"), tail),
                       self.registry(("batch", "`C.z,, `C.y"), tail),
                       self.registry(("batch", "`A.x"), tail),
                       self.registry(("batch", "`C.z, unsupported"), tail),
                       valid.replace("in batch do", "in required do"),
                       valid.replace("getConstInfo name", "pure ()", 1),
                       valid.replace("let batch", "let other", 1)):
            with self.subTest(source=source), self.assertRaises(ValueError):
                audit._required_names(source)


class ProtocolTests(unittest.TestCase):
    def test_required_definition_and_unused_private_definition_are_kept(self):
        records, spec, modern = fixture()
        result = audit.validate_log(log(records), spec, modern)
        self.assertEqual(result["kind_counts"]["definition"], 2)
        self.assertEqual(len(result["private_declarations"]), 1)

    def test_omitted_private_declaration_is_rejected(self):
        records, spec, modern = fixture()
        records = [r for r in records if r.get("private_user_name") != "Example.hidden"]
        with self.assertRaises(ValueError):
            audit.validate_log(log(records), spec, modern)

    def test_missing_raw_module_or_private_visibility_is_rejected(self):
        for mutation in (lambda r: r.update(import_all=False),
                         lambda r: r.update(has_data=False),
                         lambda r: r.update(modern=False),
                         lambda r: r.update(private_count=0)):
            records, spec, modern = fixture()
            mutation(records[0])
            with self.subTest(mutation=mutation), self.assertRaises(ValueError):
                audit.validate_log(log(records), spec, modern)

    def test_duplicate_module_declaration_required_and_summary_are_rejected(self):
        for tag in ("module", "declaration", "required", "passed"):
            records, spec, modern = fixture()
            records.append(copy.deepcopy(next(r for r in records if r["tag"] == tag)))
            with self.subTest(tag=tag), self.assertRaises(ValueError):
                audit.validate_log(log(records), spec, modern)

    def test_forbidden_axiom_in_definition_is_rejected(self):
        records, spec, modern = fixture()
        records[1]["axioms"] = ["External.bad"]
        with self.assertRaises(ValueError):
            audit.validate_log(log(records), spec, modern)

    def test_direct_axiom_is_rejected_even_if_dependency_list_is_empty(self):
        records, spec, modern = fixture()
        records[1]["kind"] = "axiom"
        with self.assertRaises(ValueError):
            audit.validate_log(log(records), spec, modern)

    def test_false_ownership_claim_is_rejected(self):
        records, spec, modern = fixture()
        records[1]["by_module"] = False
        with self.assertRaises(ValueError):
            audit.validate_log(log(records), spec, modern)

    def test_historical_prefix_remains_an_additional_owned_lane(self):
        records, spec, modern = fixture()
        records.insert(-1, {"tag": "declaration", "name": "Historical.extra",
            "owner": "External.Legacy", "kind": "definition", "private_user_name": None,
            "by_module": False, "by_serialized": False, "by_legacy_prefix": True, "axioms": []})
        records[-1]["declarations"] += 1
        result = audit.validate_log(log(records), spec, modern)
        self.assertIn("Historical.extra", result["declarations"])

    def test_extra_or_missing_required_names_are_rejected(self):
        for change in (lambda rows: rows.__setitem__("required", ["Example.missing"]),
                       lambda rows: rows.__setitem__("required", [])):
            records, spec, modern = fixture()
            change(spec)
            with self.assertRaises(ValueError):
                audit.validate_log(log(records), spec, modern)

    def test_required_names_keep_trailing_primes(self):
        names = ["Example.result", "Example.result'", "Example.result''"]
        self.assertEqual(audit._names(", ".join(chr(96) + n for n in names)), names)
        with self.assertRaises(ValueError):
            audit._names("`Example.result', `Example.result'")

    def test_required_name_parser_rejects_code_and_duplicates(self):
        tick = chr(96)
        self.assertEqual(audit._names(tick + "Example.one, " + tick + "Example.two"),
                         ["Example.one", "Example.two"])
        for value in (tick + "A, " + tick + "A", tick + "A, evil()", tick + "A-B"):
            with self.subTest(value=value), self.assertRaises(ValueError):
                audit._names(value)

    def test_serialized_raw_declaration_inventory_is_authoritative(self):
        records, spec, modern = fixture()
        records[0]["names"].append("Example.unseen")
        with self.assertRaises(ValueError):
            audit.validate_log(log(records), spec, modern)

    def test_summary_must_equal_logged_inventory(self):
        records, spec, modern = fixture()
        records[-1]["private_declarations"] = 0
        with self.assertRaises(ValueError):
            audit.validate_log(log(records), spec, modern)


class FocusedGateTests(unittest.TestCase):
    def test_documented_gates_import(self):
        # Focused gates that a reader runs by hand. No workflow runs them.
        for name in ("verify_frankl_high_girth_theorem", "verify_seven_spectrum_norm_exact",
                     "verify_six_spectrum_realization", "verify_two_insertions_exact"):
            with self.subTest(name=name):
                importlib.import_module(name)

    def test_gate_pins_match_the_current_files(self):
        # A gate refuses to start when a file it pins has changed. If the change is safe for the
        # gate, update the hash in the named JSON file in the same commit.
        root = Path(__file__).resolve().parents[1]
        for name in ("seven-spectrum-norm-exact", "six-spectrum-realization", "two-insertions-exact-theorem"):
            model = json.loads((root / f"docs/{name}-sources.json").read_text())
            for path, digest in {**model["configuration_sha256"], **model["helper_sha256"]}.items():
                with self.subTest(sources=name, path=path):
                    self.assertEqual(hashlib.sha256((root / path).read_bytes()).hexdigest(), digest)


if __name__ == "__main__":
    unittest.main()
