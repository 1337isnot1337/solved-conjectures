#!/usr/bin/env python3
"""Mutation tests for bounded-map evidence and the fresh gate's added checks."""
from __future__ import annotations

import io
import json
import shutil
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch
import warnings
import zipfile

import preserve_five_speed_bounded_receipts as history
import verify_five_speed_bounded_coverage as gate


def fixture():
    module = "Conjectures.Example"
    task = "bounded-maps-00"
    group = {"task": task, "modules": [module], "targets": [module],
             "required_theorems": ["Loneliness.Example.sound"],
             "job_id": 31, "artifact_id": 41, "artifact_name": "five-speed-" + task}
    historical = {
        "run_id": 21, "commit": "a" * 40,
        "source_flags": list(history.OLD_FLAGS), "audit_scope": history.OLD_AUDIT,
        "source_sha256": {path: history.digest(b"source") for path in
                          [history.source_path(module), *history.OLD_CONTROLS]},
    }
    object_path = "lib/lean/Conjectures/Example.olean"
    receipt = {
        "task": task, "commit": historical["commit"],
        "status": "checked candidate; not registered in accepted roots",
        "targets": [module], "checked_project_modules": [module],
        "checks": list(history.OLD_CHECKS), "source_sha256": historical["source_sha256"].copy(),
        "artifact_sha256": {object_path: history.digest(b"object")},
    }
    return group, historical, receipt, [(object_path, b"object")]


def packet(group, historical, receipt, entries):
    raw = (json.dumps(receipt, indent=1) + "\n").encode()
    path = "receipts/" + group["task"] + ".json"
    output = io.BytesIO()
    with warnings.catch_warnings():
        warnings.simplefilter("ignore", UserWarning)
        with zipfile.ZipFile(output, "w", compression=zipfile.ZIP_DEFLATED) as archive:
            for name, data in [*entries, (path, raw)]:
                archive.writestr(name, data)
    payload = output.getvalue()
    group = {**group, "archive_sha256": history.digest(payload), "archive_bytes": len(payload)}
    artifact = {
        "id": group["artifact_id"], "name": group["artifact_name"],
        "workflow_run": {"id": historical["run_id"], "head_sha": historical["commit"]},
        "expired": False, "digest": "sha256:" + group["archive_sha256"],
    }
    return artifact, payload, group, raw


class PreservedHistoryTests(unittest.TestCase):
    def setUp(self):
        self.model = json.loads((history.ROOT / history.MODEL).read_text())
        self.original = history.ROOT / "docs/verification/five-speed-bounded-history-44471625352"
        self.files = {path.name: path.read_bytes() for path in self.original.iterdir()}

    def test_reuses_exact_bytes_without_network(self):
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "output"
            with patch.object(history.network, "api", side_effect=AssertionError("network")), \
                    patch.object(history.network, "request", side_effect=AssertionError("network")), \
                    patch.object(history, "validate_historical_git",
                                 wraps=history.validate_historical_git) as validate_git, \
                    patch("builtins.print") as printed:
                history.reuse_preserved(self.model, self.original, output)
            validate_git.assert_called_once_with(self.model["historical"])
            self.assertEqual({p.name: p.read_bytes() for p in output.iterdir()}, self.files)
            self.assertEqual(history.history_inventory(output, self.model),
                             self.model["historical"]["preserved_sha256"])
            self.assertIn("no new historical archive validation", printed.call_args.args[0])
        self.assertEqual({p.name: p.read_bytes() for p in self.original.iterdir()}, self.files)

    def test_rejects_mutations_without_output(self):
        for mutation in ("receipt", "index", "receipt-and-index", "missing", "extra",
                         "directory", "symlink", "directory-symlink"):
            with self.subTest(mutation=mutation), tempfile.TemporaryDirectory() as directory:
                root = Path(directory)
                preserved = root / "preserved"
                shutil.copytree(self.original, preserved)
                receipt = preserved / (self.model["historical"]["groups"][0]["task"] + ".json")
                index_path = preserved / "index.json"
                if mutation in ("receipt", "receipt-and-index"):
                    receipt.write_bytes(receipt.read_bytes() + b"\n")
                if mutation == "index":
                    index_path.write_bytes(index_path.read_bytes() + b"\n")
                if mutation == "receipt-and-index":
                    index = json.loads(index_path.read_bytes())
                    for group in index["groups"]:
                        if group["receipt"] == receipt.name:
                            group["receipt_sha256"] = history.digest(receipt.read_bytes())
                    index_path.write_bytes(history.encoded(index))
                if mutation in ("missing", "symlink"):
                    receipt.unlink()
                if mutation == "symlink":
                    receipt.symlink_to(self.original / receipt.name)
                if mutation == "extra":
                    (preserved / "extra").write_bytes(b"extra")
                if mutation == "directory":
                    (preserved / "extra").mkdir()
                if mutation == "directory-symlink":
                    link = root / "link"
                    link.symlink_to(preserved, target_is_directory=True)
                    preserved = link
                output = root / "output"
                with self.assertRaises(RuntimeError):
                    history.reuse_preserved(self.model, preserved, output)
                self.assertFalse(output.exists())

    def test_semantics_checked_before_output(self):
        self.model["historical"]["commit"] = "0" * 40
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "output"
            with self.assertRaisesRegex(RuntimeError, "Historical index identity differs"):
                history.reuse_preserved(self.model, self.original, output)
            self.assertFalse(output.exists())

    def test_historical_git_failure_prevents_output(self):
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "output"
            with patch.object(history, "validate_historical_git",
                              side_effect=RuntimeError("Historical Git source differs")) as validate_git:
                with self.assertRaisesRegex(RuntimeError, "Historical Git source differs"):
                    history.reuse_preserved(self.model, self.original, output)
            validate_git.assert_called_once_with(self.model["historical"])
            self.assertFalse(output.exists())

    def test_does_not_overwrite_nonempty_output(self):
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory)
            sentinel = output / "keep"
            sentinel.write_bytes(b"original")
            with self.assertRaisesRegex(RuntimeError, "fresh history directory"):
                history.reuse_preserved(self.model, self.original, output)
            self.assertEqual(list(output.iterdir()), [sentinel])
            self.assertEqual(sentinel.read_bytes(), b"original")


class HistoricalTests(unittest.TestCase):
    def test_preserves_exact_original_receipt_bytes(self):
        group, historical, receipt, entries = fixture()
        artifact, payload, group, raw = packet(group, historical, receipt, entries)
        result = history.validate_archive(artifact, payload, group, historical)
        self.assertEqual(result["raw"], raw)
        self.assertFalse(result["metadata"]["new_source_compilation"])
        self.assertFalse(result["metadata"]["new_axiom_audit"])
        self.assertFalse(result["metadata"]["historical_binary_hash_recorded"])

    def rejected(self, change):
        group, historical, receipt, entries = fixture()
        change(group, historical, receipt, entries)
        artifact, payload, group, _ = packet(group, historical, receipt, entries)
        with self.assertRaises(RuntimeError):
            history.validate_archive(artifact, payload, group, historical)

    def test_source_hash_mutation(self):
        self.rejected(lambda g, h, r, e: r["source_sha256"].__setitem__(
            "lean/Conjectures/Example.lean", "0" * 64))

    def test_receipt_commit_mutation(self):
        self.rejected(lambda g, h, r, e: r.__setitem__("commit", "b" * 40))

    def test_missing_object(self):
        self.rejected(lambda g, h, r, e: e.clear())

    def test_corrupt_object_with_correct_archive_digest(self):
        self.rejected(lambda g, h, r, e: e.__setitem__(0, (e[0][0], b"changed")))

    def test_unknown_extra_file(self):
        self.rejected(lambda g, h, r, e: e.append(("unrecorded.txt", b"x")))

    def test_duplicate_zip_member(self):
        self.rejected(lambda g, h, r, e: e.append(e[0]))

    def test_path_traversal(self):
        self.rejected(lambda g, h, r, e: e.append(("../escape", b"x")))

    def test_symlink_member(self):
        def mutate(g, h, r, entries):
            item = zipfile.ZipInfo("link")
            item.create_system = 3
            item.external_attr = 0o120777 << 16
            entries.append((item, b"target"))
        self.rejected(mutate)

    def test_partial_private_server_pair(self):
        def mutate(g, h, r, entries):
            path = "lib/lean/Conjectures/Example.olean.private"
            entries.append((path, b"private"))
            r["artifact_sha256"][path] = history.digest(b"private")
        self.rejected(mutate)

    def test_historical_linter_policy_cannot_be_upgraded(self):
        self.rejected(lambda g, h, r, e: h.__setitem__("source_flags",
            ["-j1", "-M4500", "-DwarningAsError=true"]))

    def test_wrong_artifact_run(self):
        group, historical, receipt, entries = fixture()
        artifact, payload, group, _ = packet(group, historical, receipt, entries)
        artifact["workflow_run"]["id"] += 1
        with self.assertRaises(RuntimeError):
            history.validate_archive(artifact, payload, group, historical)


def named_inventory():
    module = "Conjectures.Example"
    private = ["Loneliness.Example.pairs_" + str(i) for i in range(4952)]
    model = {"required_theorems": ["Loneliness.Example.sound"],
             "required_owner": {"Loneliness.Example.sound": module},
             "numeric_private_theorems": {module: private}}
    declarations = {"Loneliness.Example.sound":
                    {"kind": "theorem", "private_user_name": None}}
    for i, user in enumerate(private):
        declarations["_private.Example." + str(i)] = {
            "kind": "theorem", "private_user_name": user}
    inventory = {"declarations": declarations,
                 "modules": {module: {"names": list(declarations)}}}
    return model, inventory


class FreshGateTests(unittest.TestCase):
    def test_current_candidate_preflight(self):
        model = json.loads((gate.ROOT / gate.MODEL).read_text())
        modules, required, modern = gate.preflight(model)
        self.assertEqual(set(modules), set(model["source_sha256"]))
        self.assertEqual(required, model["required_theorems"])
        self.assertEqual(set(modern), set(modules))

    def test_changed_replay_helper_is_rejected(self):
        model = json.loads((gate.ROOT / gate.MODEL).read_text())
        original_sha = gate.sha
        helper = gate.ROOT / "scripts/replay_lean.py"
        with patch.object(gate, "sha", side_effect=lambda path:
                          "0" * 64 if path == helper else original_sha(path)):
            with self.assertRaisesRegex(RuntimeError, "Pinned configuration/helper differs: scripts/replay_lean"):
                gate.preflight(model)

    def test_changed_lake_configuration_is_rejected(self):
        model = json.loads((gate.ROOT / gate.MODEL).read_text())
        original_sha = gate.sha
        configuration = gate.ROOT / "lean/lakefile.toml"
        with patch.object(gate, "sha", side_effect=lambda path:
                          "0" * 64 if path == configuration else original_sha(path)):
            with self.assertRaisesRegex(RuntimeError, "Pinned configuration/helper differs: lean/lakefile"):
                gate.preflight(model)

    def test_named_numeric_private_proofs_are_visible(self):
        model, inventory = named_inventory()
        gate.validate_named_inventory(inventory, model)

    def test_omitted_private_proof_is_rejected(self):
        model, inventory = named_inventory()
        del inventory["declarations"]["_private.Example.4951"]
        with self.assertRaisesRegex(RuntimeError, "private theorem"):
            gate.validate_named_inventory(inventory, model)

    def test_required_definition_is_not_a_theorem(self):
        model, inventory = named_inventory()
        inventory["declarations"]["Loneliness.Example.sound"]["kind"] = "definition"
        with self.assertRaisesRegex(RuntimeError, "kind or serialized ownership"):
            gate.validate_named_inventory(inventory, model)

    def test_wrong_serialized_private_owner(self):
        model, inventory = named_inventory()
        inventory["modules"]["Conjectures.Example"]["names"].remove("_private.Example.0")
        with self.assertRaisesRegex(RuntimeError, "private theorem"):
            gate.validate_named_inventory(inventory, model)

    def test_name_components_control_singleton_replay(self):
        gate.exact_singleton(["Conjectures.Exact", "Conjectures.ExactOther"], "Conjectures.Exact")
        with self.assertRaises(RuntimeError):
            gate.exact_singleton(["Conjectures.Exact", "Conjectures.Exact.Child"], "Conjectures.Exact")

    def test_incomplete_legacy_private_facet_is_rejected(self):
        with tempfile.TemporaryDirectory() as directory:
            stage = Path(directory)
            stem = stage / "lib/lean/Conjectures/Example"
            stem.parent.mkdir(parents=True)
            Path(str(stem) + ".olean").write_bytes(b"public")
            Path(str(stem) + ".olean.private").write_bytes(b"private")
            with self.assertRaisesRegex(RuntimeError, "private/server"):
                gate.objects(stage, ["Conjectures.Example"], {"Conjectures.Example": False})


if __name__ == "__main__":
    unittest.main()
