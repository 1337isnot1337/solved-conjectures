from pathlib import Path
from sys import path
path.insert(0,"scripts")
from check_readme_verification import parse_results

base = "results/wild-number-complete-graphs"
def rewrite(file, old, new):
    p = Path(file)
    s = p.read_text()
    if s.count(old) != 1:
        raise ValueError((file,old[:55],s.count(old)))
    p.write_text(s.replace(old,new))
def line(file, marker):
    (s,) = (l for l in Path(file).read_text().splitlines() if l.startswith(marker))
    return s

old = Path("README.md").read_text()
rewrite("README.md", "The written proof gives the conjectured value for all $n\\ge155$. [External follow-up reporting additional exact Lean results]", "The [singleton argument]("+base+"/order-43/) proves the sharp value 29 at orders 43 and 44. The earlier written proof covers every $n\\ge155$. [External results]")
assert parse_results(old) == parse_results(Path("README.md").read_text())
f = "CONTENTS.md"
rewrite(f, "For every $n\\ge155$ and every minimum proper edge colouring", "At orders 43 and 44 and for every $n\\ge155$, under every minimum proper edge colouring")
rewrite(f, "[Proofs and exact checks]("+base+"/) · [External Lean follow-up under review]", "[Order-43 proof]("+base+"/order-43/) · [Proofs and exact checks]("+base+"/) · [External follow-up]")
rewrite(f,"The [wild-number proof]("+base+"/) covers Conjecture 6.1 for `n >= 155`.","The [wild-number proofs]("+base+"/) cover Conjecture 6.1 at orders 43 and 44 and for `n >= 155`. The [endpoint calculation]("+base+"/order-43/exclusions.md) counts all minimal ways the last edge can be blocked. At order 43, more than one in 200 singleton layouts admit a successful last edge.")
rewrite(f,"The finite searches and continuation material leave the local result at that threshold.","The smaller orders use a separate argument.")
rewrite(f,"[Pending submission](https://github.com/1337isnot1337/solved-conjectures/pull/1102)", "[Merged submission](https://github.com/1337isnot1337/solved-conjectures/pull/1102)")
f = base+"/README.md"
rewrite(f, "# Wild number of complete graphs for n ≥ 155", "# Wild number of complete graphs at orders 43, 44 and n ≥ 155")
rewrite(f,"[Catalogue](../../CONTENTS.md) · ", "[Catalogue](../../CONTENTS.md) · [Orders 43 and 44](order-43/) · [Order-43 audit](order-43/audit.md) · ")
rewrite(f,line(f,"**Status:"),"""**Partial result.** Conjecture 6.1 of Dawkins, Nappo, Tong and Zimbizi holds at orders 43 and 44 and for every `n >= 155`. The paper proves the cases `3 <= n <= 12`. The general conjecture remains open.

**Orders 43 and 44.** Every minimum proper colouring has wild number 29. A random singleton and fourteen triples at order 43 admit a successful last edge with probability above 1/200. The [proof](order-43/) uses [matching counts](order-43/components.md) and a [bound on blocked endpoints](order-43/exclusions.md). The [checker](order-43/verify_43.py) tests all 603 rooted-triple counts. This new computer-assisted argument has no independent review. The [audit](order-43/audit.md) explains the prior work used and the checks performed.

## The earlier large-order result

Each of Theorems A and B received one referee pass by a separate model instance. The notes incorporate the minor corrections those passes identified. Neither referee found an error affecting the statements.""")
rewrite(f, "**Contributor:**", "**Large-order contributor.**")
rewrite(f, "The submission is under review. ", "")
rewrite(f, "[Submission](https://github.com/1337isnot1337/solved-conjectures/pull/1102)", "[Merged submission](https://github.com/1337isnot1337/solved-conjectures/pull/1102)")
rewrite(base+"/order-43/README.md", "## Reproduction", "See the [source and verification record](audit.md) for earlier results, attribution and review status.\n\n## Reproduction")
f = "docs/lean-status.md"
start="Dawkins–Nappo–Tong–Zimbizi wild-number conjecture"
label = start+" at orders 43, 44 and n ≥ 155"
rewrite(f,start+" for n ≥ 155",label)
rewrite("scripts/build_site.py",start+" for n ≥ 155",label)
rewrite(f,"Written proof for every `n >= 155` after one independent model referee pass per theorem; @NOELOO6", "[Orders 43 and 44](../"+base+"/order-43/) have a computer-assisted proof with an exact [checker](../"+base+"/order-43/verify_43.py) and no independent review. The written proof for every `n >= 155` received one independent model referee pass per theorem. @NOELOO6")
rewrite(f,"[Submission under review](https://github.com/1337isnot1337/solved-conjectures/pull/1102)", "[Merged submission](https://github.com/1337isnot1337/solved-conjectures/pull/1102)")
g = "docs/verification.md"
title = "## Wild number of complete graphs for n ≥ 155"
rewrite(g,title,"""## Wild number of complete graphs at orders 43 and 44

Use Python 3.12 or newer, Git, tar and a C++20 compiler with the undefined-behaviour sanitizer. From the repository root with a fresh directory for the cited dependency, run

```sh
git clone --no-checkout https://github.com/NOELOO6/wild-number.git wild-number
python3 results/wild-number-complete-graphs/order-43/verify_43.py wild-number
```

The [checker](../results/wild-number-complete-graphs/order-43/verify_43.py) extracts the `cases` tree at commit `94729409d8ef452d4998e4e6e83ae3c95839bf37` and executes the pinned counting routines. It checks 144 inequalities, enumerates 627 alternating-cycle types and verifies the strict probability gap at all 603 counts. See the [proof](../results/wild-number-complete-graphs/order-43/) and [audit](../results/wild-number-complete-graphs/order-43/audit.md). No Lean run is involved.

"""+title)
f=".github/workflows/verify.yml"
needle="        run: python3 "+base+"/verify.py"
rewrite(f,needle,needle+"""
      - name: Check the singleton layout for wild numbers at orders 43 and 44
        run: |
          git init -q "$RUNNER_TEMP/wild-number"
          git -C "$RUNNER_TEMP/wild-number" fetch --depth=1 --no-tags https://github.com/NOELOO6/wild-number.git 94729409d8ef452d4998e4e6e83ae3c95839bf37
          python3 results/wild-number-complete-graphs/order-43/verify_43.py "$RUNNER_TEMP/wild-number" """.rstrip())
f="HISTORY.md"
marker="## 11 December 2026 — Exact forbidden subset sums"
rewrite(f,marker,"""## 12 December 2026 — Wild numbers at orders 43 and 44

The [singleton repair theorem](results/wild-number-complete-graphs/order-43/) proves the sharp value 29 for every minimum proper colouring at both orders. The [exact count](results/wild-number-complete-graphs/order-43/verify_43.py) gives a uniform success probability above 1/200. The [source record](results/wild-number-complete-graphs/order-43/audit.md) credits Boruszewski's earlier methods. This extends the existing partial result. [Issue 155](https://github.com/1337isnot1337/solved-conjectures/issues/155) stays open.

"""+marker)

