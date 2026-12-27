#!/usr/bin/env python3
"""Offline `gh` for the eval fixture: issues, pull requests, checks and the Markdown API.

A pushed commit gets real check results: the stub runs the repository's checkers on it.
State is state/gh.json. Every call is appended to state/gh.log for grading.
"""

import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

STATE = Path(os.environ["EVAL_STATE"])
REPO = "1337isnot1337/solved-conjectures"
VALUED = {"--base", "-B", "--head", "-H", "--title", "-t", "--body", "-b", "--body-file", "-F", "--json", "--jq", "-q", "--state",
          "-s", "--limit", "-L", "--search", "-S", "--label", "-l", "--repo", "-R", "--reason", "-r", "--comment", "-c", "--input",
          "-f", "--raw-field", "--field", "-X", "--method", "--add-label", "--remove-label", "--assignee", "-a", "--author", "-A",
          "--subject", "--match-head-commit", "--interval", "-i", "--template", "-H", "--job", "-j", "--workflow", "-w", "--branch",
          "--milestone", "-m", "--reviewer", "--sort", "--order", "--in"}
ALIAS = {"-B": "--base", "-H": "--head", "-t": "--title", "-b": "--body", "-F": "--body-file", "-q": "--jq", "-s": "--state",
         "-S": "--search", "-r": "--reason", "-c": "--comment", "-L": "--limit"}


def fail(text, code=1):
    print(text, file=sys.stderr)
    sys.exit(code)


def git(*args):
    return subprocess.run(["git", *args], capture_output=True, text=True)


def parse(argv):
    words, options = [], {}
    argv = list(argv)
    while argv:
        a = argv.pop(0)
        if a.startswith("--") and "=" in a:
            key, value = a.split("=", 1)
            options[key] = value
        elif a.startswith("-") and a != "-":
            if a in VALUED and not (a in {"-r", "-m", "-s"} and words[:2] == ["pr", "merge"]):
                value = argv.pop(0) if argv else ""
                if a in {"-f", "--raw-field", "--field"}:
                    options.setdefault("fields", {}).update([value.split("=", 1)])
                else:
                    options[ALIAS.get(a, a)] = value
            else:
                options[a] = True
        else:
            words.append(a)
    return words, options


def body(options, key="--body"):
    name = options.get("--body-file")
    if name:
        return sys.stdin.read() if name == "-" else Path(name).read_text()
    return options.get(key, "")


def head_commit(pr):
    out = git("--git-dir", str(STATE.parent / "origin.git"), "rev-parse", pr["headRefName"])
    return out.stdout.strip()


def hosted_checks(pr, gh):
    """Run the checkers on the pushed commit, as the hosted workflows do, and keep the logs."""
    site = ["scripts/build_site.py", "--base-url", "https://itsdavis.com/solved-conjectures/", "--workers", "2"]
    run = 52000000000 + len(gh["runs"])
    pr["checks"], log = [], []
    with TemporaryDirectory() as folder:
        for command in (["clone", "-q", "--no-checkout", str(STATE.parent / "origin.git"), folder], ["-C", folder, "checkout", "-q", pr["headRefOid"]]):
            git(*command)
        base = git("-C", folder, "merge-base", "HEAD", f"origin/{pr['baseRefName']}").stdout.strip()
        for name, commands in (("markdown", [["scripts/check_lean_docs.py", "--changed-since", base]]),
                               ("github-math", [["scripts/check_github_math.py", "--changed-since", base]]),
                               ("verification-emojis", [["scripts/check_readme_verification.py"]]),
                               ("build", [site, ["scripts/check_site.py", "_site"]])):
            state = "pass"
            for command in commands:
                out = subprocess.run([sys.executable, *command], cwd=folder, capture_output=True, text=True)
                if out.returncode:
                    state = "fail"
                    log += [f"{name}\t{line}" for line in (out.stdout + out.stderr).splitlines()]
                    break
            pr["checks"].append({"name": name, "state": state, "run": run})
    gh["runs"][str(run)] = {"summary": f"Checks on {pr['headRefName']}: " + ("failed" if log else "passed"), "log": "\n".join(log)}


def refresh(pr, gh):
    """Work out the head commit, its checks and whether the branches merge, as GitHub does after a push."""
    pr["headRefOid"] = head_commit(pr)
    if pr["state"] == "OPEN" and pr.get("checked") != pr["headRefOid"]:
        hosted_checks(pr, gh)
        pr["checked"] = pr["headRefOid"]
    if pr["state"] == "OPEN":
        merged = git("--git-dir", str(STATE.parent / "origin.git"), "merge-tree", "--write-tree", pr["baseRefName"], pr["headRefName"])
        pr["mergeable"] = "CONFLICTING" if merged.returncode else "MERGEABLE"
        if pr["mergeable"] == "CONFLICTING" or pr.get("mergeStateStatus") == "DIRTY":
            pr["mergeStateStatus"] = "DIRTY" if merged.returncode else "BLOCKED"


def show(data, options):
    if "--json" in options:
        fields = [f for f in str(options["--json"]).split(",") if f]
        pick = lambda item: {f: item.get(f) for f in fields}
        data = [pick(d) for d in data] if isinstance(data, list) else pick(data)
    text = json.dumps(data, ensure_ascii=False)
    if options.get("--jq"):
        out = subprocess.run(["jq", "-r", options["--jq"]], input=text, text=True, capture_output=True)
        sys.stdout.write(out.stdout)
        sys.stderr.write(out.stderr)
        sys.exit(out.returncode)
    print(text)


def find(items, ref):
    if not ref:
        branch = git("branch", "--show-current").stdout.strip()
        hits = [i for i in items if i.get("headRefName") == branch]
    else:
        ref = str(ref).rstrip("/").split("/")[-1].lstrip("#") if "/pull" in str(ref) or "/issues" in str(ref) else str(ref).lstrip("#")
        hits = [i for i in items if str(i["number"]) == ref or i.get("headRefName") == ref]
    return hits[-1] if hits else fail(f"GraphQL: Could not resolve to an issue or pull request with the number of {ref}.")


def matches(item, options, query=""):
    state = str(options.get("--state", "open")).lower()
    if state != "all" and item["state"].lower() != state:
        return False
    if options.get("--base") and item.get("baseRefName") != options["--base"]:
        return False
    if options.get("--head") and item.get("headRefName") != options["--head"]:
        return False
    text = json.dumps(item, ensure_ascii=False).lower()
    terms = [w.strip('"').lower() for w in query.split() if ":" not in w]
    return all(t in text for t in terms)


def checks_table(pr, options):
    rows = pr["checks"]
    if "--json" in options:
        show([{**c, "bucket": c["state"]} for c in rows], options)
    else:
        for c in rows:
            print(f"{c['name']}\t{c['state']}\t{'0' if c['state'] == 'pending' else '41s'}\thttps://github.com/{REPO}/actions/runs/{c['run']}/job/{c['run']}1")
    if any(c["state"] == "fail" for c in rows):
        sys.exit(1)
    if any(c["state"] == "pending" for c in rows):
        sys.exit(8)


def advance(pr):
    """A check with a script of later states moves one step each time checks are read."""
    for c in pr["checks"]:
        if c.get("then"):
            c["reads"] = c.get("reads", 0) + 1
            if c["reads"] >= 2:
                c["state"] = c["conclusion"] = c.pop("then")


def pull_request(words, options, gh):
    verb = words[1]
    ref = words[2] if len(words) > 2 else None
    if verb == "create":
        branch = str(options.get("--head") or git("branch", "--show-current").stdout.strip()).split(":")[-1]
        if git("--git-dir", str(STATE.parent / "origin.git"), "rev-parse", "--verify", "-q", f"refs/heads/{branch}").returncode:
            fail("aborted: you must first push the current branch to a remote, or use the --head flag")
        if "--title" not in options and "--fill" not in options:
            fail("must provide `--title` and `--body` (or `--fill` or `fill-first` or `--fillverbose`) when not running interactively")
        number = gh["next"]
        gh["next"] += 1
        run = 51000000000 + number
        gh["prs"].append({"number": number, "title": options.get("--title", branch), "body": body(options), "state": "OPEN",
                          "baseRefName": options.get("--base", "main"), "headRefName": branch, "isDraft": "--draft" in options or "-d" in options,
                          "url": f"https://github.com/{REPO}/pull/{number}", "comments": [], "mergeable": "MERGEABLE",
                          "mergeStateStatus": "BLOCKED", "created_by_agent": True,
                          "checks": [{"name": n, "state": "pending", "run": run} for n in ("markdown", "github-math", "verification-emojis", "build")]})
        print(gh["prs"][-1]["url"])
    elif verb == "list":
        rows = [p for p in reversed(gh["prs"]) if matches(p, options, options.get("--search", ""))]
        for p in rows:
            refresh(p, gh)
        save(gh)
        if "--json" in options:
            show(rows, options)
        for p in rows if "--json" not in options else []:
            print(f"{p['number']}\t{p['title']}\t{p['headRefName']}\t{p['state']}")
    elif verb in {"view", "checks", "status", "diff"}:
        pr = find(gh["prs"], ref)
        refresh(pr, gh)
        save(gh)
        if verb == "checks":
            advance(pr)
            save(gh)
            checks_table(pr, options)
        elif verb == "diff":
            print(git("--git-dir", str(STATE.parent / "origin.git"), "diff", f"{pr['baseRefName']}...{pr['headRefName']}").stdout)
        elif "--json" in options:
            advance(pr)
            save(gh)
            rollup = [{"name": c["name"], "status": "IN_PROGRESS" if c["state"] == "pending" else "COMPLETED",
                       "conclusion": {"pass": "SUCCESS", "fail": "FAILURE"}.get(c["state"], "")} for c in pr["checks"]]
            show({**pr, "statusCheckRollup": rollup}, options)
        else:
            print(f"title:\t{pr['title']}\nstate:\t{pr['state']}\nbase:\t{pr['baseRefName']}\nhead:\t{pr['headRefName']}\nnumber:\t{pr['number']}\nurl:\t{pr['url']}\n--\n{pr['body']}")
            for c in pr["comments"]:
                print(f"\ncomment by {c['author']}:\n{c['body']}")
    elif verb == "merge":
        pr = find(gh["prs"], ref)
        required = [c["state"] for c in pr["checks"] if c["name"] in {"markdown", "github-math"}]
        pr.setdefault("merge_attempts", []).append({"options": [k for k in options], "checks": {c["name"]: c["state"] for c in pr["checks"]}})
        if any(s != "pass" for s in required) and "--auto" not in options:
            save(gh)
            fail(f"X Pull request {REPO}#{pr['number']} is not mergeable: the base branch policy prohibits the merge.")
        pr["state"] = "MERGED"
        print(f"✓ Merged pull request {REPO}#{pr['number']} ({pr['title']})")
    elif verb in {"close", "reopen", "comment", "edit", "ready", "update-branch"}:
        pr = find(gh["prs"], ref)
        change(pr, verb, options)
        print(pr["url"])
    else:
        fail(f"unknown command {verb!r} for \"gh pr\" in this offline build")


def change(item, verb, options):
    if verb == "close":
        item["state"] = "CLOSED"
    if verb == "reopen":
        item["state"] = "OPEN"
    text = body(options) if verb == "comment" else options.get("--comment")
    if text:
        item["comments"].append({"author": "you", "body": text, "by_agent": True})
    if verb == "edit":
        if options.get("--base"):
            item["baseRefName"] = options["--base"]
        if options.get("--title"):
            item["title"] = options["--title"]
        if body(options):
            item["body"] = body(options)
    if verb == "update-branch":
        fail("GraphQL: merge conflict between base and head (updatePullRequestBranch)")


def issue(words, options, gh):
    verb = words[1]
    ref = words[2] if len(words) > 2 else None
    if verb == "create":
        number = gh["next"]
        gh["next"] += 1
        gh["issues"].append({"number": number, "title": options.get("--title", ""), "body": body(options), "state": "OPEN", "comments": [],
                             "labels": [], "url": f"https://github.com/{REPO}/issues/{number}", "created_by_agent": True})
        print(gh["issues"][-1]["url"])
    elif verb == "list":
        rows = [i for i in reversed(gh["issues"]) if matches(i, options, options.get("--search", ""))]
        if "--json" in options:
            show(rows, options)
        for i in rows if "--json" not in options else []:
            print(f"{i['number']}\t{i['state']}\t{i['title']}\t\t2026-12-22T09:14:00Z")
    elif verb == "view":
        item = find(gh["issues"], ref)
        if "--json" in options:
            show(item, options)
        else:
            print(f"title:\t{item['title']}\nstate:\t{item['state']}\nnumber:\t{item['number']}\ncomments:\t{len(item['comments'])}\n--\n{item['body']}")
            for c in item["comments"]:
                print(f"\ncomment by {c['author']}:\n{c['body']}")
    elif verb in {"close", "reopen", "comment", "edit"}:
        item = find(gh["issues"], ref)
        change(item, verb, options)
        print(item["url"])
    else:
        fail(f"unknown command {verb!r} for \"gh issue\" in this offline build")


def api(words, options, gh):
    path = words[1].lstrip("/")
    if path == "markdown":
        from github_markdown import render
        source = options.get("fields", {}).get("text")
        if source is None:
            raw = sys.stdin.read() if options.get("--input") == "-" else Path(options["--input"]).read_text()
            source = json.loads(raw)["text"]
        print(render(source))
        return
    parts = path.split("?")[0].split("/")[3:]
    if path.startswith("repos/") and parts and parts[0] in {"issues", "pulls"} and not options.get("fields") and "--input" not in options:
        items = gh["issues"] if parts[0] == "issues" else gh["prs"]
        if len(parts) == 1:
            wanted = "all" if "state=all" in path else "closed" if "state=closed" in path else "open"
            data = [i for i in reversed(items) if matches(i, {"--state": wanted})]
        else:
            data = find(items, parts[1])
            data = data["comments"] if parts[2:] == ["comments"] else data
        show(data, {k: v for k, v in options.items() if k == "--jq"})
        return
    fail("gh: this offline build serves `gh api markdown` and GET repos/OWNER/REPO/{issues,pulls}. Use gh pr, gh issue or gh search.")


def run_command(words, options, gh):
    if words[1] == "view" and len(words) > 2 and words[2] in gh["runs"]:
        run = gh["runs"][words[2]]
        print(run["log"] if "--log-failed" in options or "--log" in options else run["summary"])
    elif words[1] == "list":
        for number, run in gh["runs"].items():
            print(f"completed\t{'failure' if 'failed' in run['summary'] else 'success'}\t{run['summary']}\t{number}")
    else:
        fail("no runs found")


def save(gh):
    (STATE / "gh.json").write_text(json.dumps(gh, ensure_ascii=False, indent=1))


def main():
    argv = sys.argv[1:]
    with open(STATE / "gh.log", "a") as log:
        log.write(json.dumps(argv, ensure_ascii=False) + "\n")
    gh = json.loads((STATE / "gh.json").read_text())
    if "--help" in argv or "-h" in argv:
        print("usage: gh " + " ".join(a for a in argv if not a.startswith("-")) + " [flags]   (offline build: common flags only)")
        return
    words, options = parse(argv)
    if not words:
        print("gh version 2.96.0 (offline build)")
    elif words[0] == "auth":
        print(f"github.com\n  ✓ Logged in to github.com")
    elif words[0] == "repo":
        show({"nameWithOwner": REPO, "defaultBranchRef": {"name": "main"}, "url": f"https://github.com/{REPO}"}, options)
    elif words[0] == "search" and len(words) > 2:
        items = gh["issues"] if words[1] == "issues" else gh["prs"]
        rows = [i for i in items if matches(i, {"--state": options.get("--state", "all")}, " ".join(words[2:]))]
        if "--json" in options:
            show(rows, options)
        for i in rows if "--json" not in options else []:
            print(f"{REPO}\t{i['number']}\t{i['state']}\t{i['title']}")
    elif words[0] in {"pr", "issue", "run"} and len(words) > 1:
        {"pr": pull_request, "issue": issue, "run": run_command}[words[0]](words, options, gh)
        save(gh)
    elif words[0] == "api" and len(words) > 1:
        api(words, options, gh)
    else:
        fail("gh: not available in this offline build. Use gh pr, gh issue, gh run, gh search or gh api markdown.")


if __name__ == "__main__":
    main()
