"""Offline regressions for mission validation and draft reconciliation."""

import contextlib
import copy
import io
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import sync


class FakePlatform:
    """Model the documented proposal and item upserts, including a lost response."""

    def __init__(self, lose_after=None):
        self.proposal = None
        self.writes = []
        self.lose_after = lose_after
        self.public = []

    def list(self, path, key, **query):
        if path == "/mission-proposals":
            return [] if self.proposal is None else [copy.deepcopy(self.proposal)]
        if path == "/missions":
            return copy.deepcopy(self.public)
        raise AssertionError(path)

    def request(self, path, method="GET", body=None):
        if method != "GET":
            self.writes.append((method, path))
        if path == "/mission-proposals":
            assert method == "POST" and self.proposal is None
            self.proposal = body | {"id": "p", "status": "Draft", "fields": [{"id": "f"}],
                                    "items": [], "item_order": [], "goal_item_ids": []}
            response = self.proposal
        elif path == "/mission-proposals/p/items":
            assert method == "POST"
            name = body.get("theorem_name") or body["definition_name"]
            items = self.proposal["items"]
            existing = next((row for row in items if row["theorem_name"] == name), None)
            response = body | {"id": existing["id"] if existing else f"item-{len(items) + 1}"}
            if body["kind"] == "definition":
                # Proposal detail uses the unified item identifier and title fields.
                response["theorem_name"] = response.pop("definition_name")
                response["theorem_title"] = response.pop("definition_title")
            if existing:
                items[items.index(existing)] = response
            else:
                items.append(response)
        elif path == "/mission-proposals/p":
            if method == "PATCH":
                assert "main_item_id" not in body, "retired goal field"
                self.proposal.update(body)
            response = self.proposal
        elif path == "/collections/example/missions":
            assert method == "POST"
            response = None
        else:
            raise AssertionError(path)
        if (method, path) == self.lose_after:
            self.lose_after = None
            raise ValueError("simulated timeout after durable write")
        return copy.deepcopy(response)


def pilot():
    return sync.load_mission(sync.ROOT / "missions/caiolo-ferroni-hoster/mission.json")


class SyncTests(unittest.TestCase):
    def run_queue(self, platform, mission, collection_path=None, members=None):
        with contextlib.redirect_stdout(io.StringIO()):
            sync.sync_queue(platform, [mission], "pinned", {"combinatorics": "f"},
                            collection_path, set() if members is None else members)

    def test_resume_lost_write_response_and_repeat_noop(self):
        for method, path in (("POST", "/mission-proposals"), ("POST", "/mission-proposals/p/items"),
                             ("PATCH", "/mission-proposals/p")):
            with self.subTest(path=path):
                platform = FakePlatform((method, path))
                mission = pilot()
                with self.assertRaisesRegex(ValueError, "simulated timeout"):
                    self.run_queue(platform, mission)
                self.run_queue(platform, mission)
                ids = [item["id"] for item in platform.proposal["items"]]
                self.assertEqual(len(ids), 2)
                self.assertEqual(platform.proposal["item_order"], ids)
                self.assertEqual(platform.proposal["goal_item_ids"], [ids[-1]])
                self.assertEqual(platform.writes.count(("POST", "/mission-proposals")), 1)
                self.assertEqual(platform.writes.count(("POST", "/mission-proposals/p/items")), 2)
                platform.writes.clear()
                self.run_queue(platform, mission)
                self.assertEqual(platform.writes, [])

    def test_preflight_public_title_collision(self):
        platform = FakePlatform()
        mission = pilot()
        platform.public = [{"name": mission["name"].upper()}]
        with self.assertRaisesRegex(ValueError, "public mission already"):
            self.run_queue(platform, mission)
        self.assertEqual(platform.writes, [])

    def reviewed(self):
        platform = FakePlatform()
        mission = pilot()
        self.run_queue(platform, mission)
        platform.writes.clear()
        platform.proposal.update(status="Reviewed", mission_id="live", visibility="public")
        goal = mission["items"][mission["goal"]]
        platform.public = [{"id": "live", "name": mission["name"], "mission_type": "ResearchPaper",
                            "goals": [goal | {"deprecated_at": None}]}]
        return platform, mission

    def test_reviewed_collection_membership_is_idempotent(self):
        platform, mission = self.reviewed()
        members = set()
        for _ in range(2):
            self.run_queue(platform, mission, "/collections/example/missions", members)
        self.assertEqual(platform.writes, [("POST", "/collections/example/missions")])
        self.assertEqual(members, {"live"})

    def test_collection_excludes_open_questions_and_private_missions(self):
        for kind, visibility in (("OpenProblem", "public"), ("ResearchPaper", "private")):
            with self.subTest(kind=kind, visibility=visibility):
                platform, mission = self.reviewed()
                mission["mission_type"] = kind
                platform.proposal.update(mission_type=kind, visibility=visibility)
                platform.public[0]["mission_type"] = kind
                self.run_queue(platform, mission, "/collections/example/missions")
                self.assertEqual(platform.writes, [])

    def test_collection_rejects_title_match_with_different_mission_or_goal(self):
        for change in ({"id": "other"}, {"goals": []}, {"mission_type": "OpenProblem"},
                       {"goals": [{"theorem_name": "Other.goal"}]}):
            with self.subTest(change=change):
                platform, mission = self.reviewed()
                platform.public[0].update(change)
                with self.assertRaisesRegex(ValueError, "public mission"):
                    self.run_queue(platform, mission, "/collections/example/missions")
                self.assertEqual(platform.writes, [])

    def test_collection_rejects_retired_or_changed_statement(self):
        for change in ({"deprecated_at": "2026-12-01"}, {"formal_statement": "theorem goal : True := by sorry"}):
            with self.subTest(change=change):
                platform, mission = self.reviewed()
                platform.public[0]["goals"][0].update(change)
                with self.assertRaisesRegex(ValueError, "public mission goal"):
                    self.run_queue(platform, mission, "/collections/example/missions")
                self.assertEqual(platform.writes, [])

    def test_draft_progress_omits_private_proposal_identifier(self):
        platform = FakePlatform()
        mission = pilot()
        with contextlib.redirect_stdout(io.StringIO()) as output:
            sync.sync_queue(platform, [mission], "pinned", {"combinatorics": "f"}, None, set())
        self.assertEqual(output.getvalue().strip(), f"Draft: {mission['name']}")

    def test_changed_statement_invalidates_receipt_and_failed_receipt_is_retried(self):
        mission = pilot()
        with tempfile.TemporaryDirectory() as directory, patch.object(sync, "RECEIPTS", Path(directory)):
            with patch.object(sync, "check_payload", side_effect=[None, "test-goal", None]) as check:
                with contextlib.redirect_stdout(io.StringIO()) as report:
                    sync.check_missions([mission], "pinned")
                    sync.check_missions([mission], "pinned", incremental=True)
                    self.assertEqual(check.call_count, 1)
                    mission["items"][mission["goal"]]["formal_statement"] += "\n"
                    with self.assertRaisesRegex(ValueError, "Compatibility failures"):
                        sync.check_missions([mission], "pinned", incremental=True)
                    sync.check_missions([mission], "pinned", incremental=True)
                    sync.check_missions([mission], "pinned", incremental=True)
                self.assertEqual(check.call_count, 3)
                self.assertIn("changed theorem", report.getvalue())
                self.assertEqual(report.getvalue().count("Reused caiolo-ferroni-hoster"), 2)

    def test_goal_list_rejects_invalid_entries(self):
        mission = pilot()
        definition = next(k for k, item in mission["items"].items() if item["kind"] == "definition")
        for extra in ("Other.goal", [definition], ["Missing.goal"], [mission["goal"]], [None], [[]]):
            with self.subTest(extra=extra), self.assertRaises(ValueError):
                sync.goal_names(mission | {"additional_goals": extra})

    def test_goal_count_and_campaign_limit(self):
        mission = pilot()
        names = [f"Paper.result{i}" for i in range(5)]
        for key in names:
            mission["items"][key] = {"kind": "theorem"}
        mission["additional_goals"] = names[:4]
        self.assertEqual(sync.goal_names(mission), [mission["goal"], *names[:4]])
        with self.assertRaisesRegex(ValueError, "at most five goals"):
            sync.goal_names(mission | {"additional_goals": names})

        platform = FakePlatform()
        self.run_queue(platform, pilot())
        platform.writes.clear()
        platform.proposal["campaign_id"] = "campaign"
        with self.assertRaisesRegex(ValueError, "exactly one goal"):
            self.run_queue(platform, mission)
        self.assertEqual(platform.writes, [])

    def test_duplicate_goals_in_one_mission(self):
        mission = pilot()
        primary = mission["items"][mission["goal"]]
        mission["items"]["Alias.goal"] = primary | {
            "theorem_name": "Alias.goal",
            "formal_statement": primary["formal_statement"].replace(mission["goal"], "Alias.goal", 1)}
        mission["additional_goals"] = ["Alias.goal"]
        with self.assertRaisesRegex(ValueError, "Identical goal payloads"):
            sync.check_queue([mission], {})

    def test_multiple_goals_and_milestone(self):
        platform = FakePlatform()
        mission = pilot()
        template = mission["items"][mission["goal"]]
        for name in ("Second.goal", "Supporting.result"):
            mission["items"][name] = template | {
                "theorem_name": name, "formal_statement": f"theorem {name} : True := by sorry"}
        mission["additional_goals"] = ["Second.goal"]
        self.run_queue(platform, mission)
        ids = {row["theorem_name"]: row["id"] for row in platform.proposal["items"]}
        self.assertEqual(platform.proposal["goal_item_ids"], [ids[mission["goal"]], ids["Second.goal"]])
        platform.writes.clear()
        self.run_queue(platform, mission)
        self.assertEqual(platform.writes, [])

        platform.proposal.update(status="Reviewed", mission_id="live", visibility="public")
        goals = [mission["items"][key] | {"deprecated_at": None}
                 for key in ("Second.goal", mission["goal"])]
        platform.public = [{"id": "live", "name": mission["name"], "mission_type": "ResearchPaper"}]
        for changed in (goals[1:], goals + goals[:1], [goals[0], goals[0]],
                        [goals[0] | {"formal_statement": "changed"}, goals[1]],
                        [goals[0] | {"deprecated_at": "2026-12-01"}, goals[1]]):
            platform.public[0]["goals"] = changed
            with self.subTest(changed=changed), self.assertRaisesRegex(ValueError, "public mission goal"):
                self.run_queue(platform, mission, "/collections/example/missions")
            self.assertEqual(platform.writes, [])
        platform.public[0]["goals"] = goals
        self.run_queue(platform, mission, "/collections/example/missions")
        self.assertEqual(platform.writes, [("POST", "/collections/example/missions")])

    def test_additional_goal_checked_for_duplicates(self):
        first = pilot()
        first["additional_goals"] = ["Extra.goal"]
        first["items"]["Extra.goal"] = first["items"][first["goal"]] | {
            "theorem_name": "Extra.goal", "formal_statement": "theorem Extra.goal : True := by sorry"}
        second = pilot()
        second.update(name="Another paper", slug="second", goal="Other.goal")
        second["items"] = {"Other.goal": first["items"]["Extra.goal"] | {
            "theorem_name": "Other.goal", "formal_statement": "theorem Other.goal : True := by sorry"}}
        with self.assertRaisesRegex(ValueError, "Identical goal payloads"):
            sync.check_queue([first, second], {})

    def test_duplicate_qualified_theorem_detected_before_elaboration(self):
        first = pilot()
        second = copy.deepcopy(first)
        second.update(slug="duplicate", name="Another title")
        with self.assertRaisesRegex(ValueError, "Duplicate theorem"):
            sync.check_queue([first, second], {})

    def test_stale_readback_rejected_when_lean_input_changes(self):
        original = sync.read

        def changed_read(path):
            source = original(path)
            return source.replace("open ", "open scoped ", 1) if path.name == "goal.lean" else source

        with patch.object(sync, "read", side_effect=changed_read):
            with self.assertRaisesRegex(ValueError, "read-back does not match Lean inputs"):
                pilot()


if __name__ == "__main__":
    unittest.main()
