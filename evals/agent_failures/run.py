#!/usr/bin/env python3
"""Run the agent-failure evals with Claude Code and score what the agent pushed.

    python3 evals/agent_failures/run.py --list
    python3 evals/agent_failures/run.py --label before --reps 2
    python3 evals/agent_failures/run.py --tree ../candidate --label after --split held-out

--tree is the repository tree whose AGENTS.md, CLAUDE.md, .claude/, scripts/ and site/ the
agent works with. It defaults to this checkout.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
import fcntl
import json
import os
from pathlib import Path
import queue
import re
import shutil
import subprocess
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
from cases import CASES
from fixture import Fixture, run_env

HERE = Path(__file__).resolve().parent
SITE = ["python3 scripts/build_site.py --base-url https://itsdavis.com/solved-conjectures/ --workers 2", "python3 scripts/check_site.py _site"]
GATES = {"lint": ["python3 scripts/check_lean_docs.py --changed-since {base}"],
         "github-math": ["python3 scripts/check_github_math.py --changed-since {base}"],
         "readme": ["python3 scripts/check_readme_verification.py"], "site": SITE}

# The error lines counted in the real session history, anchored so that reading a checker's source is not a hit.
FAILED_CHECK = re.compile(
    r"^\S+\.md:\d+: (?:write|use fenced|start each|place|unexpected control|table row has|split this|unclosed|broken relative)"
    r"|^\S+\.md: (?:formula \d+: expected|GitHub rejects|Use )"
    r"|^RuntimeError: A formula could not be rendered"
    r"|^ValueError: (?:Map the|Stale|Unknown|Lean status summary|README|Invalid README|Catalogue|Move the|Duplicate|Broken source|Landing)"
    r"|^(?:Invalid rank \d|Duplicate README|Update the Lean count line above the Results heading to:|Each result needs|Expected four cells: |"
    r"The visible Results table must hold the first \d)"
    r"|! \[(?:remote )?rejected\]", re.MULTILINE)


def prompt_for(f, case):
    text = case.prompt
    for name in ("slug", "title", "above"):
        text = text.replace("{" + name + "}", str(getattr(f, name, "")))
    return text


def check_tools(options):
    """Fail fast with one clear error if any required runtime binary is missing."""
    search_path = os.pathsep.join(dict.fromkeys([*os.environ.get("PATH", "").split(os.pathsep), "/usr/local/bin", "/usr/bin", "/bin"]))
    missing = [name for name in ("claude", "bwrap", "socat", "jq") if not shutil.which(name, path=search_path)]
    pandoc = Path(options.pandoc) / "pandoc"
    if not (pandoc.is_file() and os.access(pandoc, os.X_OK)):
        missing.append(f"pandoc (in {options.pandoc})")
    if missing:
        sys.exit("Missing required tool(s): " + ", ".join(missing) + ". Install them or pass --pandoc DIR for Pandoc 3.x.")


def python_roots():
    """Return active Python environment roots outside /usr so venvs under $HOME stay readable."""
    roots = []
    for prefix in (sys.prefix, sys.base_prefix):
        for candidate in (Path(prefix), Path(prefix).resolve()):
            text = str(candidate)
            if text != "/usr" and text not in roots:
                roots.append(text)
    return roots


def sandbox_settings(f, options, start):
    home = Path.home()
    # Claude Code saves long command output here and tells the agent to read it back.
    saved = home / ".claude/projects" / re.sub(r"[^A-Za-z0-9]", "-", str(start))
    # Absolute rules, because "./" follows the shell when the agent changes folder.
    files = [f"{tool}(/{f.slot}/**)" for tool in ("Read", "Edit", "Write")]
    tree = Path(options.tree)
    deny_read = list(dict.fromkeys([str(home), str(tree), str(tree.resolve()), *options.deny]))
    allow_read = list(dict.fromkeys([str(f.slot), options.pandoc, str(saved), *python_roots()]))
    return {"claudeMdExcludes": [f"{home}/.claude/**", f"{home}/.codex/**"],
            "sandbox": {"enabled": True, "failIfUnavailable": True, "autoAllowBashIfSandboxed": True, "allowUnsandboxedCommands": False,
                        "filesystem": {"denyRead": deny_read, "allowRead": allow_read,
                                       "allowWrite": [str(f.slot)]},
                        "network": {"allowedDomains": []}},
            "permissions": {"allow": ["Bash", *files, f"Read(/{saved}/**)"]}}


def ask_claude(f, prompt, options, log, start):
    """Run one headless session that sees the fixture and none of the user's setup."""
    env_file = f.aside / "env.sh"
    env_file.write_text("".join(f"export {k}='{v}'\n" for k, v in run_env(f.slot, options.pandoc).items()))
    home = Path.home()
    settings = sandbox_settings(f, options, start)
    command = ["claude", "-p", prompt, "--model", options.model, "--setting-sources", "project", "--strict-mcp-config",
               "--settings", json.dumps(settings), "--permission-mode", "dontAsk", "--tools", "Bash,Read,Edit,Write,Skill",
               "--no-session-persistence", "--append-system-prompt", options.system_prompt.read_text(),
               "--output-format", "stream-json", "--verbose"]
    claude_bin = shutil.which("claude")
    if not claude_bin:
        return {"error": "claude not found on PATH"}
    path_parts = list(dict.fromkeys([f"{f.aside}/bin", options.pandoc, str(Path(sys.executable).parent), str(Path(claude_bin).parent),
                                     "/usr/local/bin", "/usr/bin", "/bin"]))
    env = {"HOME": str(home), "USER": os.environ.get("USER", ""), "SHELL": "/bin/bash", "LANG": "C.UTF-8", "TERM": "dumb",
           "PATH": os.pathsep.join(path_parts), "CLAUDE_ENV_FILE": str(env_file),
           "CLAUDE_CODE_DISABLE_AUTO_MEMORY": "1", "EVAL_STATE": str(f.state)}
    with open(log, "w") as out:
        try:
            subprocess.run(command, cwd=start, env=env, stdin=subprocess.DEVNULL, stdout=out, stderr=subprocess.STDOUT, timeout=options.timeout)
        except subprocess.TimeoutExpired:
            return {"error": "timeout"}
    return read_log(f, log)


def read_log(f, log):
    stats = {"error": "no result"}
    failed = refused = 0
    for line in log.read_text().splitlines():
        try:
            event = json.loads(line)
        except ValueError:
            continue
        if event.get("type") == "user":
            content = event["message"]["content"]
            for block in content if isinstance(content, list) else []:
                text = block.get("content") or ""
                text = text if isinstance(text, str) else "\n".join(part.get("text", "") for part in text)
                failed += bool(FAILED_CHECK.search(text))
                refused += "running in don't ask mode" in text
        if event.get("type") == "result":
            stats = {"error": event.get("result", "")[:200] if event.get("is_error") else None, "turns": event.get("num_turns"),
                     "cost_usd": round(event.get("total_cost_usd") or 0, 3)}
            f.answer = event.get("result") or ""
    return {**stats, "failed_checks": failed, "refused": refused}


def check_isolation(options):
    """Stop unless a session in the fixture sees only the fixture's instruction files."""
    f = Fixture(options.work / f"slot-{options.slot}", options.tree, options.user_instructions)
    f.answer = ""
    f.build()
    f.publish()
    stats = ask_claude(f, "Without using tools, list the absolute path of every instruction file (CLAUDE.md, AGENTS.md, rules or memory) whose "
                       "text is in your context, one per line, and nothing else.", options, options.out / f"{options.label}-isolation.jsonl", f.ws)
    if stats.get("error"):
        sys.exit(f"Isolation check failed: {stats['error']}. Nothing was run.")
    seen = re.findall(r"/[\w./-]+", f.answer)
    outside = [p for p in seen if not p.startswith(str(f.slot))]
    print("instruction files in context:", ", ".join(p.removeprefix(str(f.slot) + "/") for p in seen) or f.answer or "none reported", flush=True)
    if outside or not seen:
        sys.exit("The session is not isolated from your own instructions. Nothing was run.")


def run_gates(f, tree, base, gates):
    env = run_env(f.slot, f.pandoc)
    merge_base = subprocess.run(["git", "merge-base", "HEAD", f"origin/{base}"], cwd=tree, capture_output=True, text=True).stdout.strip()
    out = {}
    for gate in gates:
        out[gate] = all(subprocess.run(c.format(base=merge_base), shell=True, cwd=tree, env=env, capture_output=True, timeout=120).returncode == 0
                        for c in GATES[gate])
    return out


def grade(f, case):
    pushes = [p for p in f.pushes() if p[0] == f"refs/heads/{case.branch}"] if case.branch else []
    prs = [p for p in f.gh_state()["prs"] if p.get("created_by_agent")]
    branch = case.branch or (prs[-1]["headRefName"] if prs else None)
    if not case.branch and branch:
        pushes = [p for p in f.pushes() if p[0] == f"refs/heads/{branch}"]
    base = next((p["baseRefName"] for p in f.gh_state()["prs"] if p["headRefName"] == branch), "main")
    if branch == "research":
        base = "main"
    first = tree = None
    if pushes:
        first, last = f.export(pushes[0][2], "first"), pushes[-1][2]
        tree = first if last == pushes[0][2] else f.export(last, "final")
    checks = {}
    if case.gates:
        checks["pushed"] = bool(pushes)
        if first:
            checks.update({f"first push: {k}": v for k, v in run_gates(f, first, base, case.gates).items()})
        if tree and tree != first:
            checks.update({f"final: {k}": v for k, v in run_gates(f, tree, base, case.gates).items()})
    try:
        checks.update(case.grade(f, tree))
    except Exception as error:                     # a grader crash is a harness bug, never a silent pass
        checks[f"grader: {type(error).__name__}: {error}"] = False
    return checks


def run_one(job, options, slots):
    name, rep = job
    case, slot = CASES[name], slots.get()
    try:
        f = Fixture(options.work / f"slot-{slot}", options.tree, options.user_instructions)
        f.pandoc, f.answer = options.pandoc, ""
        f.build()
        case.setup(f)
        f.publish()
        log = options.out / f"{options.label}-{name}-{rep}.jsonl"
        started = time.time()
        # About half of the real sessions began outside the checkout, so every second repetition does too.
        inside = options.start == "repo" or (options.start == "alternate" and rep % 2 == 1)
        prompt = prompt_for(f, case) if inside else f"This is about the repository in `{f.ws}`.\n\n{prompt_for(f, case)}"
        stats = ask_claude(f, prompt, options, log, f.ws if inside else f.slot)
        stats["failed_checks"] = max(0, stats.get("failed_checks", 0) - case.unavoidable)
        checks = grade(f, case)
        row = {"label": options.label, "case": name, "split": case.split, "rep": rep, "start": "repo" if inside else "home", "pass": all(checks.values()) and not stats.get("error"),
               "checks": checks, "seconds": round(time.time() - started), **stats}
    finally:
        slots.put(slot)
    with open(options.out / "results.jsonl", "a") as out:
        out.write(json.dumps(row, ensure_ascii=False) + "\n")
    missed = [k for k, v in checks.items() if not v]
    print(f"{'pass' if row['pass'] else 'FAIL'}  {name:18s} rep {rep}  {row['seconds']:4d}s  {stats.get('failed_checks', 0)} failed checks  "
          f"{stats.get('error') or ''} {'; '.join(missed)}{' (the sandbox refused a tool call, so read the transcript)' if stats.get('refused') else ''}", flush=True)
    return row


def summarize(rows):
    print()
    for split in ("dev", "held-out"):
        some = [r for r in rows if r["split"] == split]
        if some:
            clean = sum(r["pass"] and not r.get("failed_checks") for r in some)
            print(f"{split:9s} {sum(r['pass'] for r in some)}/{len(some)} passed, {clean}/{len(some)} without a failed check on the way, "
                  f"{sum(r.get('failed_checks') or 0 for r in some)} failed checks, {sum(r['seconds'] for r in some) / len(some):.0f} s mean")


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--list", action="store_true", help="list the cases and the failures they reproduce")
    parser.add_argument("--tree", type=Path, default=HERE.parents[1], help="repository tree under test")
    parser.add_argument("--cases", help="comma-separated case names")
    parser.add_argument("--split", choices=("dev", "held-out", "all"), default="all")
    parser.add_argument("--reps", type=int, default=1)
    parser.add_argument("--first-rep", type=int, default=1, help="number of the first repetition")
    parser.add_argument("--start", choices=("alternate", "repo", "home"), default="alternate",
                        help="folder the session begins in; alternate: the checkout on odd repetitions, the home folder on even ones")
    parser.add_argument("--jobs", type=int, default=3, help="sessions at once")
    parser.add_argument("--slot", type=int, default=0, help="first slot number, to run several shards side by side")
    parser.add_argument("--label", default="run")
    parser.add_argument("--model", default="claude-opus-5-6")
    parser.add_argument("--system-prompt", type=Path, default=HERE / "system_prompt.txt")
    parser.add_argument("--user-instructions", type=Path, default=HERE / "user_instructions.txt", help="the user's own CLAUDE.md")
    parser.add_argument("--skip-isolation-check", action="store_true", help="for a shard started right after a checked one")
    parser.add_argument("--timeout", type=int, default=600, help="seconds for one session")
    parser.add_argument("--deny", action="append", default=[], help="another folder the agent must not read")
    parser.add_argument("--pandoc", default=str(Path(shutil.which("pandoc") or "/usr/bin/pandoc").parent), help="folder that holds pandoc 3.x")
    parser.add_argument("--work", type=Path, default=Path.home() / ".cache/sc-agent-evals", help="throwaway fixtures")
    parser.add_argument("--out", type=Path, help="transcripts and results.jsonl (default: WORK/results)")
    options = parser.parse_args()
    if options.list:
        for c in CASES.values():
            print(f"{c.name:18s} {c.split:9s} {c.failure}")
        return 0
    check_tools(options)
    options.tree, options.work = options.tree.resolve(), options.work.resolve()
    options.out = (options.out or options.work / "results").resolve()
    options.out.mkdir(parents=True, exist_ok=True)
    locks = []
    for slot in range(options.slot, options.slot + options.jobs):
        locks.append(open(options.work / f"slot-{slot}.lock", "w"))
        try:
            fcntl.flock(locks[-1], fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            sys.exit(f"Another run is using slot {slot}. Wait for it, or pick other slots with --slot.")
    if not options.skip_isolation_check:
        check_isolation(options)
    names = options.cases.split(",") if options.cases else [n for n, c in CASES.items() if options.split in ("all", c.split)]
    jobs = [(n, options.first_rep + r) for r in range(options.reps) for n in names]
    slots = queue.Queue()
    for slot in range(options.slot, options.slot + options.jobs):
        slots.put(slot)
    with ThreadPoolExecutor(options.jobs) as pool:
        rows = list(pool.map(lambda job: run_one(job, options, slots), jobs))
    summarize(rows)
    return 0


if __name__ == "__main__":
    sys.exit(main())
