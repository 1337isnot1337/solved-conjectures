# Newcomer setup audit — 2026-11-28

## Baseline and method

Audited publication revision `44dd10073` on Ubuntu 24.04.4 with Python 3.12.3.
Used a separate clone with no generated output or Lean cache and a fresh Python
virtual environment without system packages. Restricted PATH to that environment
and system binaries; neither Pandoc nor elan/Lake was initially installed.
This isolates repository state and Python dependencies, but is not a newly
provisioned operating system. Git and Python were already available. The clone
was made from the local checkout to keep the exact audited revision; the public
HTTPS clone command in the guide is not a claim of an anonymous-network test.

Read the root README, site build guide, verification guide, Lean reproduction
instructions and corresponding CI workflows. The permanent branches had identical
`AGENTS.md` policies. No mathematical claims or catalogue entries were changed.

## Initial observations

1. **No clone-to-first-test route in the root README.** The verification guide
   starts with individual results, not prerequisites. Added a linked setup guide
   with an explicit repository-root working directory and a bounded test path.
2. **Pandoc installation omitted.** The site guide specifies Python 3.12+ and
   Pandoc 3.x but provides no installation steps. The README check passed (198
   entries), but `python3 scripts/test_build_site.py` exited 1 (12 tests, 15 errors)
   with `FileNotFoundError: ... 'pandoc'`. The build then exited 1 with
   `RuntimeError: Pandoc 3.x is required. Install pandoc before building the site.`
   Added Ubuntu 24.04 package installation and version checks, plus other-platform
   upstream guidance. This was a missing prerequisite, not a failed renderer.
3. **Cascading output-check failure.** Following the site's next command,
   `python3 scripts/check_site.py _site`, exited 1 because
   `_site/build-manifest.json` did not exist. Chained the site commands with `&&`
   and explained that validation follows a successful build.
4. **Markdown dependency not in newcomer guidance.**
   `python3 scripts/check_lean_docs.py` exited 1 with
   `ModuleNotFoundError: No module named 'markdown_it'`. CI pins
   `markdown-it-py==4.2.0`; documented that same pin in an isolated virtual
   environment and ignored `.venv/`. The site generator itself still needs no
   third-party Python packages; its dependency claim was not wrong.
5. **Lean executable and working directory implicit.**
   `scripts/verify_lean.sh` exited 127 with `lake: command not found`.
   The reproduction block also began with `lake update` and later `cd ..`, without
   first entering `lean/`. Added elan installation/PATH guidance, explicit
   `cd lean`, Python/Bash/Git prerequisites, and a warning that the verifier runs
   the whole package even with module arguments. No full Lean build or Mathlib
   cache download was attempted; they are not required for the first-test route.
6. **Different checks need different access.** Documented that the optional
   GitHub-rendered math check requires authenticated GitHub CLI/network access
   and committed edits, unlike the offline local Markdown check.

## Verification boundaries

Installing Ubuntu's Pandoc package supplied Pandoc 3.1.3. Installing the pinned
Python package in the isolated environment fixed the observed test failures:
all 12 site tests passed, the README check passed, and the Markdown checker
passed across 1,279 baseline files. Full-site build/check and final candidate
results are recorded in the accompanying pull request.

The audit covers the newcomer documentation/site path and the Lean bootstrap
instructions, not every mathematical verifier, full Lean verification, Windows
native shells, or public-site deployment. No script changes were necessary for
the observed setup failures.

## Full Lean CI follow-up

The first PR's full Lean job failed on pre-existing plane-partition certificates:
indices 164–183 and 184–199 terminated with excessive interpreter memory
consumption (exit 134); the sign checks at indices 247–250 exceeded the kernel's
memory limit. This is separate from the successful documentation/site path.

The two earlier batches now disable asynchronous declaration elaboration, as the
240–250 batch already did. The later batch checks each of the four sign
obligations separately so one kernel reduction does not retain the work for all
four. The mathematical statements, `decide +kernel` verification, axiom audit,
full replay, and existing 4,500 MB process memory ceiling are unchanged. These
are memory-management fixes, not a relaxation of the accepted proof policy.
Targeted and hosted verification receipts belong to the PR; these edits alone
are not evidence that the complete Lean gate passed.
