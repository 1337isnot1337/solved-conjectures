#!/usr/bin/env python3
"""Elaborate repository mission payloads and optionally stage them on Prove2Me."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from functools import cache
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import tomllib
import unicodedata
from urllib.error import HTTPError, URLError
from urllib.parse import quote, urlencode
from urllib.request import HTTPRedirectHandler, Request, build_opener


ROOT = Path(__file__).resolve().parent
API = "https://prove2.me/api/v1"
SOURCE_REPO = "https://github.com/1337isnot1337/solved-conjectures.git"
THEOREM_NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*")
SLUG = re.compile(r"[a-z0-9]+(?:-[a-z0-9]+)*")
STATUSES = {"written_unformalized", "written_lean_incomplete", "lean_complete", "open"}
RECEIPTS = ROOT / ".lake" / "prove2me" / "validation"


def read(path):
    return path.read_text(encoding="utf-8").strip()


def digest(value):
    data = json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
    return hashlib.sha256(data.encode("utf-8")).hexdigest()


def title_key(name):
    return " ".join(unicodedata.normalize("NFKC", name).casefold().split())


def local_file(parent, relative):
    path = (parent / relative).resolve()
    if Path(relative).is_absolute() or not path.is_relative_to(parent.resolve()):
        raise ValueError(f"File outside {parent.name}: {relative}")
    return path


def readback_digest(code, definitions):
    return digest([code, definitions])


def platform_markdown(content):
    # The repository uses GitHub's dollar-backtick math where needed. Prove2Me uses KaTeX.
    return re.sub(r"\$`([^`\n]+)`\$", r"$\1$", content)


def goal_names(mission):
    """Return the reviewed goals in proposal order, excluding supporting theorems."""
    additional = mission.get("additional_goals", [])
    if not isinstance(additional, list) or (additional and mission["mission_type"] != "ResearchPaper"):
        raise ValueError("Only research papers can list additional goals")
    names = [mission["goal"], *additional]
    if len(names) > 5:
        raise ValueError("A mission can have at most five goals")
    if any(not isinstance(name, str) or mission["items"].get(name, {}).get("kind") != "theorem"
           for name in names) or len(set(names)) != len(names):
        raise ValueError("Mission goals must name distinct theorem items")
    return names


def load_mission(manifest):
    spec = json.loads(read(manifest))
    spec["slug"] = manifest.parent.name
    spec["description"] = platform_markdown(read(local_file(manifest.parent, spec["description"])))
    items = {}
    definitions = []
    for entry in spec["items"]:
        kind = entry["kind"]
        name = entry["name"]
        if name in items or not THEOREM_NAME.fullmatch(name):
            raise ValueError(f"{manifest.parent.name}: invalid or repeated name {name}")
        code = read(local_file(ROOT, entry["file"]))
        expected = readback_digest(code, definitions)
        if entry.get("readback_sha256") != expected:
            raise ValueError(f"{name}: read-back does not match Lean inputs (expected {expected})")
        item = {key: entry[key] for key in ("kind", "natural_language_statement", "source", "tags", "readback_model")}
        item["readback"] = platform_markdown(read(local_file(manifest.parent, entry["readback"])))
        if not item["readback"] or item["readback"].startswith("Pending"):
            raise ValueError(f"{name}: missing independent read-back")
        if kind == "definition":
            if "." in name or entry["file"] != f"Definitions/Def_{name}.lean":
                raise ValueError(f"{name}: definition path must match its platform import")
            item.update(definition_name=name, definition_title=entry["title"], definition=code)
            definitions.append(code)
        elif kind == "theorem":
            marker = re.search(rf"^theorem {re.escape(name)}\b", code, re.MULTILINE)
            if (marker is None or not code.endswith(":= by sorry")
                    or len(re.findall(r"\bsorry\b", code)) != 1):
                raise ValueError(f"{name}: expected the named theorem with one final `:= by sorry`")
            item.update(theorem_name=name, theorem_title=entry["title"],
                        preamble=code[:marker.start()].rstrip(), formal_statement=code[marker.start():])
        else:
            raise ValueError(f"{name}: unknown item kind {kind}")
        items[name] = item
    spec["items"] = items
    goal_names(spec)
    return spec


def check_queue(missions, inventory):
    if not missions:
        raise ValueError("Expected at least one mission")
    titles = set()
    declarations = set()
    definitions = {}
    goals = {}
    for mission in missions:
        name = title_key(mission["name"])
        if not SLUG.fullmatch(mission["slug"]) or not name or name in titles:
            raise ValueError(f"{mission['slug']}: invalid slug, blank title or duplicate title")
        titles.add(name)
        for item_name, item in mission["items"].items():
            if item["kind"] == "theorem":
                if item_name in declarations:
                    raise ValueError(f"Duplicate theorem declaration {item_name}")
                declarations.add(item_name)
            else:
                previous = definitions.setdefault(item_name, item["definition"])
                if previous != item["definition"]:
                    raise ValueError(f"Conflicting definition bundle {item_name}")
        for goal_name in goal_names(mission):
            goal = mission["items"][goal_name]
            statement = goal["formal_statement"].removeprefix("theorem " + goal["theorem_name"])
            signature = digest([goal["preamble"], statement])
            if signature in goals:
                raise ValueError(f"Identical goal payloads in {goals[signature]} and {mission['slug']}")
            goals[signature] = mission["slug"]
    if inventory["schema_version"] != 1:
        raise ValueError("Unsupported inventory schema")
    ids = set()
    mapped = {}
    for row in inventory["results"]:
        identifier = row["id"]
        if not SLUG.fullmatch(identifier) or identifier in ids or row["status"] not in STATUSES:
            raise ValueError(f"Invalid or repeated inventory record {identifier}")
        ids.add(identifier)
        if row["status"] != "open" and not row.get("proof"):
            raise ValueError(f"{identifier}: written result needs a proof link")
        if row["status"] in {"written_lean_incomplete", "lean_complete"} and not row.get("formalization"):
            raise ValueError(f"{identifier}: Lean status needs a source link")
        if "mission" in row:
            slug = row["mission"]
            if slug in mapped:
                raise ValueError(f"Multiple inventory records map to {slug}")
            mapped[slug] = row
    if set(mapped) != {mission["slug"] for mission in missions}:
        raise ValueError("Inventory mission links and mission directories differ")
    for mission in missions:
        row = mapped[mission["slug"]]
        if row["title"] != mission["name"]:
            raise ValueError(f"{mission['slug']}: inventory title differs from mission title")
        if (row["status"] == "open") != (mission["mission_type"] == "OpenProblem"):
            raise ValueError(f"{mission['slug']}: mathematical status differs from mission type")


def check_published_inputs():
    if os.getenv("GITHUB_ACTIONS") == "true" and os.getenv("GITHUB_REF") != "refs/heads/main":
        raise ValueError("Prove2Me Actions writes require the upstream main ref.")
    published = subprocess.check_output(
        ["git", "ls-remote", "--exit-code", SOURCE_REPO, "refs/heads/main"], cwd=ROOT, text=True
    ).split()[0]
    subprocess.run(["git", "fetch", "--no-tags", "--no-write-fetch-head", SOURCE_REPO, published],
                   cwd=ROOT, check=True)
    diff = subprocess.run(["git", "diff", "--quiet", published, "--", "."], cwd=ROOT, check=False)
    untracked = subprocess.check_output(["git", "ls-files", "--others", "--exclude-standard", "--", "."], cwd=ROOT)
    if diff.returncode != 0 or untracked:
        raise ValueError("Prove2Me writes require the integration files published on upstream main.")


@cache
def lean_dependency_path():
    return subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=ROOT, text=True).strip()


def lean_env(build):
    return os.environ | {"LEAN_PATH": os.pathsep.join((str(build), lean_dependency_path()))}


def compatibility():
    pin_files = ("lean-toolchain", "lakefile.toml", "lake-manifest.json")
    pins = {file: read(ROOT / file) for file in pin_files}
    toolchain = pins["lean-toolchain"]
    version = subprocess.check_output(["lean", "--version"], cwd=ROOT, text=True).strip()
    if not version.startswith(f"Lean (version {toolchain.rsplit(':v', 1)[1]},"):
        raise ValueError(f"Expected {toolchain}, found {version}")
    revision = tomllib.loads(pins["lakefile.toml"])["require"][0]["rev"]
    mathlib = ROOT / ".lake" / "packages" / "mathlib"
    actual = subprocess.check_output(["git", "-C", str(mathlib), "rev-parse", "HEAD"],
                                     cwd=ROOT, text=True).strip()
    if actual != revision:
        raise ValueError(f"Expected Mathlib {revision}, found {actual}")
    return revision, digest([pins, version, read(Path(__file__))])


def read_receipt(path):
    try:
        receipt = json.loads(read(path))
    except (FileNotFoundError, json.JSONDecodeError):
        return {}
    return receipt if isinstance(receipt, dict) else {}


def write_receipt(path, record):
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode="w", encoding="utf-8", dir=path.parent,
                                     prefix=f".{path.stem}-", delete=False) as file:
        temporary = Path(file.name)
        json.dump(record, file, indent=2, sort_keys=True)
        file.write("\n")
    temporary.replace(path)


def check_missions(missions, environment, incremental=False, jobs=1):
    pending = []
    for mission in missions:
        slug = mission["slug"]
        statements = {
            name: digest([item["preamble"], item["formal_statement"]])
            for name, item in mission["items"].items() if item["kind"] == "theorem"
        }
        definitions = {
            name: digest(item["definition"])
            for name, item in mission["items"].items() if item["kind"] == "definition"
        }
        fingerprint = digest([environment, statements, definitions, list(mission["items"])])
        receipt = RECEIPTS / f"{slug}.json"
        old = read_receipt(receipt)
        for name in sorted(old.get("statements", {}).keys() | statements.keys()):
            before, after = old.get("statements", {}).get(name), statements.get(name)
            if old and before != after:
                change = "changed" if before and after else "added" if after else "removed"
                print(f"{slug}: {change} theorem {name}", flush=True)
        if old.get("definitions") is not None and old["definitions"] != definitions:
            print(f"{slug}: definition bundle changed", flush=True)
        if incremental and old.get("fingerprint") == fingerprint and old.get("result") == "elaborated":
            print(f"Reused {slug}", flush=True)
            continue
        record = dict(fingerprint=fingerprint, statements=statements, definitions=definitions)
        pending.append((mission, receipt, record))

    if not pending:
        return
    if jobs > 1:
        lean_dependency_path()

    def check(task):
        mission, receipt, record = task
        slug = mission["slug"]
        failed = check_payload(slug, mission, lean_threads=2 if jobs == 1 else 1)
        write_receipt(receipt, record | {"result": "failed" if failed else "elaborated"})
        if failed:
            return f"{slug}/{failed}"
        print(f"Checked {slug}", flush=True)
        return None

    workers = ThreadPoolExecutor(max_workers=jobs)
    try:
        failures = [failure for failure in workers.map(check, pending) if failure]
    finally:
        workers.shutdown(cancel_futures=True)
    if failures:
        raise ValueError("Compatibility failures: " + ", ".join(failures))


def check_payload(slug, mission, lean_threads=2):
    with tempfile.TemporaryDirectory(prefix=f"prove2me-{slug}-") as directory:
        build = Path(directory)
        (build / "Definitions").mkdir()
        env = lean_env(build)
        for name, item in mission["items"].items():
            args = ["lean", f"-j{lean_threads}", "-DautoImplicit=false", f"--root={build}"]
            if item["kind"] == "definition":
                source = build / "Definitions" / f"Def_{name}.lean"
                source.write_text(item["definition"] + "\n", encoding="utf-8")
                args += ["-DwarningAsError=true", "-o", str(source.with_suffix(".olean"))]
            else:
                source = build / "Statement.lean"
                source.write_text(item["preamble"] + "\n\n" + item["formal_statement"] + "\n", encoding="utf-8")
            result = subprocess.run([*args, str(source)], cwd=ROOT, env=env,
                                    text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if result.returncode:
                print(f"{slug}/{name}: Lean exited {result.returncode}\n{result.stdout}", flush=True)
                return name
            for line in result.stdout.splitlines():
                if not line.endswith("warning: declaration uses `sorry`"):
                    print(f"{slug}/{name}: {line}", flush=True)
    return None


class NoRedirect(HTTPRedirectHandler):
    def redirect_request(self, request, response, code, message, headers, new_url):
        return None


class Client:
    def __init__(self, key):
        self.opener = build_opener(NoRedirect())
        self.token = None
        self.token = self.request("/agent/refresh", "POST", {"api_key": key})["access_token"]

    def request(self, path, method="GET", body=None):
        log_path = re.sub(r"(/mission-proposals/)[^/?]+", r"\1<proposal>", path)
        headers = {"Accept": "application/json"}
        if self.token:
            headers["Authorization"] = f"Bearer {self.token}"
        data = None
        if body is not None:
            headers["Content-Type"] = "application/json"
            data = json.dumps(body, ensure_ascii=False).encode("utf-8")
        request = Request(API + path, data, headers, method=method)
        try:
            with self.opener.open(request, timeout=45) as response:
                content = response.read()
        except HTTPError as error:
            detail = error.read().decode(errors="replace")[:800] if self.token else ""
            raise ValueError(f"{method} {log_path} returned HTTP {error.code}. {detail}") from None
        except (URLError, TimeoutError) as error:
            raise ValueError(f"{method} {log_path} did not return a response: {error}") from None
        return json.loads(content) if content else None

    def list(self, path, key, **query):
        offset = 0
        while True:
            params = urlencode({**query, "limit": 100, "offset": offset})
            result = self.request(f"{path}?{params}")
            rows = result[key]
            yield from rows
            offset += len(rows)
            if not rows or offset >= result["total"]:
                return


def public_missions(client, name):
    return [row for row in client.list("/missions", "missions", q=name, visibility="public")
            if title_key(row["name"]) == title_key(name)]


def draft_items(proposal):
    items = {}
    for row in proposal["items"]:
        name = row.get("theorem_name") or row.get("definition_name")
        if not name or name in items:
            raise ValueError(f"{proposal['name']}: duplicate or unidentified item in the draft")
        items[name] = row
    return items


def sync_mission(client, mission, revision, matches, fields, collection_path, members):
    name = mission["name"]
    meta = {"name": name, "description": mission["description"], "mission_type": mission["mission_type"],
            "field_ids": [fields[field] for field in mission["fields"]]}
    if matches:
        path = f"/mission-proposals/{matches[0]['id']}"
        proposal = client.request(path)
        if proposal["env"] != revision:
            raise ValueError(f"{name} uses a different platform environment")
    else:
        proposal = client.request("/mission-proposals", "POST", {**meta, "env": revision})
        path = f"/mission-proposals/{proposal['id']}"
    if (collection_path and proposal["status"] == "Reviewed" and proposal["visibility"] == "public"
            and mission["mission_type"] == "ResearchPaper"):
        mission_id = proposal["mission_id"]
        if mission_id not in members:
            live = public_missions(client, name)
            if (not mission_id or len(live) != 1 or live[0]["id"] != mission_id
                    or live[0]["mission_type"] != mission["mission_type"]):
                raise ValueError(f"Could not identify the approved public mission for {name}")
            goals = live[0]["goals"]
            expected = goal_names(mission)
            if (len(goals) != len(expected) or {g["theorem_name"] for g in goals} != set(expected)
                    or any(g["deprecated_at"] or g["formal_statement"].strip()
                           != mission["items"][g["theorem_name"]]["formal_statement"].strip() for g in goals)):
                raise ValueError(f"The public mission goal differs from the reviewed statement for {name}")
            client.request(collection_path, "POST", {"mission_id": mission_id})
            members.add(mission_id)
            print(f"Collected {name} ({mission_id})", flush=True)
    if proposal["status"] != "Draft":
        print(f"{proposal['status']}: {name}", flush=True)
        return

    names = goal_names(mission)
    if proposal.get("campaign_id") and len(names) != 1:
        raise ValueError(f"{name}: a campaign proposal must have exactly one goal")
    existing_items = draft_items(proposal)
    if existing_items.keys() - mission["items"].keys():
        raise ValueError(f"{name} has draft items outside the repository manifest. Reconcile them before syncing.")
    ids = {}
    for item_name, payload in mission["items"].items():
        row = existing_items.get(item_name, {})
        stored = row.copy()
        if payload["kind"] == "definition":
            # Draft detail exposes definition identifiers and titles under the theorem keys.
            stored.setdefault("definition_name", row.get("theorem_name"))
            stored.setdefault("definition_title", row.get("theorem_title"))
        if any(stored.get(key) != value for key, value in payload.items()):
            row = client.request(f"{path}/items", "POST", payload)
        ids[item_name] = row["id"]
    updates = {"goal_item_ids": [ids[key] for key in names], "item_order": list(ids.values())}
    for key in ("description", "mission_type"):
        if proposal.get(key) != meta[key]:
            updates[key] = meta[key]
    if {field["id"] for field in proposal["fields"]} != set(meta["field_ids"]):
        updates["field_ids"] = meta["field_ids"]
    if any(proposal.get(key) != value for key, value in updates.items()):
        client.request(path, "PATCH", updates)
    print(f"Draft: {name}", flush=True)


def sync_queue(client, missions, revision, fields, collection_path, members):
    proposals = {}
    for row in client.list("/mission-proposals", "proposals"):
        proposals.setdefault(title_key(row["name"]), []).append(row)
    # Check remote title conflicts before creating the first proposal in this batch.
    for mission in missions:
        name = mission["name"]
        matches = proposals.get(title_key(name), [])
        if len(matches) > 1:
            raise ValueError(f"Multiple proposals match {name}. Resolve the duplicate in My Missions.")
        if not matches and public_missions(client, name):
            raise ValueError(f"A public mission already uses the name {name}")
    for mission in missions:
        name = mission["name"]
        try:
            sync_mission(client, mission, revision, proposals.get(title_key(name), []),
                         fields, collection_path, members)
        except (ValueError, KeyError) as error:
            raise ValueError(
                f"Sync stopped at {mission['slug']}: {error}. "
                "Resolve the reported condition and rerun to reconcile from the platform's saved state."
            ) from None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("missions", metavar="SLUG", nargs="*", help="mission directories, defaulting to all")
    parser.add_argument("--apply", action="store_true", help="stage private proposals after checking Lean")
    parser.add_argument("--incremental", action="store_true",
                        help="reuse matching successful local Lean validation receipts")
    parser.add_argument("--jobs", type=int, default=min(3, os.cpu_count() or 1),
                        help="maximum mission payloads elaborated concurrently (default: up to 3)")
    parser.add_argument("--username", help="expected Prove2Me account, required for --apply")
    parser.add_argument("--key-file", type=Path, help="read key from a local file instead of PROVE2ME_API_KEY")
    parser.add_argument("--collection", help="add approved public missions to an existing collection")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    if args.apply and not args.username:
        parser.error("--apply requires --username")
    if args.apply and args.incremental:
        parser.error("--apply always re-elaborates the complete selected payloads")
    if any(not SLUG.fullmatch(slug) for slug in args.missions):
        parser.error("invalid mission slug")
    if len(set(args.missions)) != len(args.missions):
        parser.error("duplicate mission slug")
    if args.apply:
        check_published_inputs()
    all_missions = [load_mission(path) for path in sorted((ROOT / "missions").glob("*/mission.json"))]
    check_queue(all_missions, json.loads(read(ROOT / "inventory.json")))
    by_slug = {mission["slug"]: mission for mission in all_missions}
    unknown = set(args.missions) - by_slug.keys()
    if unknown:
        parser.error("unknown mission slugs: " + ", ".join(sorted(unknown)))
    missions = [by_slug[slug] for slug in sorted(args.missions)] if args.missions else all_missions
    revision, environment = compatibility()
    check_missions(missions, environment, args.incremental, args.jobs)
    if not args.apply:
        return
    key = read(args.key_file) if args.key_file else os.getenv("PROVE2ME_API_KEY", "").strip()
    if not key:
        parser.error("--apply requires a key file or PROVE2ME_API_KEY")
    client = Client(key)
    account = client.request("/me")
    if account["username"] != args.username:
        raise ValueError(f"Authenticated as {account['username']}, expected {args.username}")
    available = client.request("/environments")["environments"]
    if not any(row["mathlib_rev"] == revision and row["toolchain"] == read(ROOT / "lean-toolchain") for row in available):
        raise ValueError("The pinned environment is unavailable on Prove2Me")
    collection_path, members = None, set()
    if args.collection:
        path = f"/collections/{quote(args.collection, safe='')}"
        collection = client.request(path)
        if not collection["permissions"]["can_manage_missions"]:
            raise ValueError(f"Missing editor access to collection {args.collection}")
        collection_path = f"{path}/missions"
        members = {row["mission_id"] for row in client.list(collection_path, "missions")}
    fields = {}
    for slug in sorted({field for mission in missions for field in mission["fields"]}):
        field = next((row["id"] for row in client.list("/fields", "fields", q=slug) if row["slug"] == slug), None)
        if field is None:
            raise ValueError(f"Prove2Me field slug not found: {slug}")
        fields[slug] = field
    sync_queue(client, missions, revision, fields, collection_path, members)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, OSError, URLError, StopIteration, subprocess.CalledProcessError) as error:
        raise SystemExit(str(error) or "No matching platform field found.") from None
