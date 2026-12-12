from pathlib import Path
import subprocess
def git(*args):return subprocess.check_output(['git',*args],text=True)
slug='shifted-lonely-runner-counterexamples'
d=Path('results')/slug
def sub(path,a,b):
 p=Path(path)
 s=p.read_text()
 assert s.count(a)==1,(str(p),a[:45])
 p.write_text(s.replace(a,b))
def line(path,key,b):
 s,=[x for x in Path(path).read_text().splitlines()if x.startswith(key)]
 sub(path,s,b)
def source(filename):
 s=git("show","5404dd8cc:research/shifted-lonely-runner/"+filename)
 s=s.replace('python3 research/shifted-lonely-runner/','python3 '+str(d)+'/').replace('../../'+str(d)+'/','')
 if filename.endswith('.py'):
  s=s.replace('ORIGINAL = HERE.parents[1] / "results" / "shifted-lonely-runner-counterexamples"\n','').replace('str(ORIGINAL /','str(HERE /')
 (d/filename).write_text(s)
for f in ['ANCHORS.md','SOURCE-CHECK.md','new-covers.json','check_new_covers.py']:source(f)
sub(d/'SOURCE-CHECK.md','OpenAlex citation lists',"""Before publication I compared main `830dca49c` and research `7bc42f77d` with the tracking issue, the full MV2 commit list since the initial screen, repository and issue searches, the source identifiers and venue queries. The only new exact matches in this collection were the [research checkpoint](https://github.com/1337isnot1337/solved-conjectures/commit/5404dd8ccedd5aa6725565768712ad200c594fda) and associated reports. The 18–57 configurations, the fixed 57-runner extension problem and the [one-deletion question](../zhang-deletion-values/README.md) have different statements.

OpenAlex citation lists""")
title="Zhang's Question 8.5 for 18 ≤ n ≤ 57: shifted lonely runner counterexamples"
new="Shifted lonely runner counterexamples at 18–57, 81 and 84"
r=d/'README.md'
sub(r,title,new)
for f in [r,d/'FORMALIZATION.md',d/'PROOF.md']:
 sub(f,'Statements below that every size from 58 to 94 is open are superseded for 63 and 79.',"See the [updated source record](SOURCE-CHECK.md) for later cases.")
line(r,"**Status:",r"""**Computer-assisted partial answer.** The [new proof](ANCHORS.md) gives exact counterexamples at 81 and 84 runners, extending the [earlier series](PROOF.md) from 18 to 57. Together with the external examples of Callens, Ma and MV2, the sizes left by the [source check](SOURCE-CHECK.md) are **58–62, 68–78 and 85–94**. The minimizer question remains open. The new cases have no independent review or external refereeing.""")
sub(r,'**Contributors:**', '**Contributors.** Codex (c5-02) in Cinna Davis’s research session found the 81- and 84-runner examples using MV2’s speed pattern and variable overlaps. [Sources and credit](SOURCE-CHECK.md).')
line(r,"**Lean status:",r"""**Lean status:** partial. Lean verifies the exact maximum and an attaining time for each of the original forty configurations at 18–57. The [new certificates](new-covers.json) at 81 and 84 have [exact Python checks](check_new_covers.py) only. [Earlier formalization and replay](FORMALIZATION.md).""")
sub(r,'**Theorem (computer-certified).**',r"""**New cases.** At 81 runners the maximum for our configuration is $12151/1000000$, below $1/82$. At 84 it is $103528213/8800000000$, below $1/85$. The [proof](ANCHORS.md) gives attaining times and checks all real times in two ways. The search allows the covering intervals to change their order of overlap while the phases vary.

**Earlier theorem (computer-certified).**""")
line(r,"1. **Only 18",r"""1. **Scope.** These are upper bounds for the infimum over configurations. The exact maxima concern the particular speeds and shifts displayed. The classical question with all starting positions zero is separate.""")
line(r,"2. **58",r"""2. **Remaining sizes.** A counterexample for each of the 26 sizes above would complete the existence part of Zhang's question. A failed search gives no lower bound. The earlier annealing and linear programming search reached 55, 56 and 57 after multiple restarts ([search record](PROOF.md#n--55-56-and-57)).""")
sub(r,r"Closing $`58\le n\le94`$ will need either more search with the speed-changing chain or a different construction.","The [later constructions](SOURCE-CHECK.md) use other speed choices and phase adjustments.")
sub(r,"Run from the repository root with Python 3 and no other dependencies:",r"""From the repository root, check the new cases with Python 3 and its standard library.

```sh
python3 results/shifted-lonely-runner-counterexamples/check_new_covers.py
```

For each configuration the script checks closed arc coverage at its stated maximum, equality at its stated time and strict coverage at every right endpoint for the target radius.

For the earlier forty cases run""")
sub(r,'For each certificate the script checks','For each earlier certificate `verify.py` checks')
sub(r,'## Files','## Files for the original series')
with r.open('a')as stream:
 stream.write("""
## Citation

If you use these results, please cite [Cinna Davis](https://itsdavis.com/) and the [specific proof](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/shifted-lonely-runner-counterexamples/) or [original source](SOURCE-CHECK.md) you relied on. Credit the authors of each construction. For author context, you can link Cinna Davis’s [GitHub](https://github.com/1337isnot1337) and [X (Twitter)](https://x.com/1337isnot1337) profiles.
""")
sub(d/'FORMALIZATION.md','The range 58–94 and Zhang’s question about minimizing configurations remain open.','The [additional cases](ANCHORS.md) at 81 and 84 lie outside this formalization.')
sub(d/'PROOF.md','Nothing is claimed either way for 58 <= n <= 94: no counterexample is known here, and no proof that none exists.',"The [scope update](SOURCE-CHECK.md) covers later examples between 58 and 94.")
sub(d/'PROOF.md','This note settles 18..57 only. 58..94 remain open here.','This note covers 18..57 only. See the [updated ranges](README.md).')
line("README.md","- [Shifted Lonely Runner]",r"""- [Shifted Lonely Runner](results/shifted-lonely-runner-counterexamples/). Lean verifies the examples for 18–57 and exact rational checks establish [81 and 84](results/shifted-lonely-runner-counterexamples/ANCHORS.md). With the [earlier work of Callens, Ma and MV2](results/shifted-lonely-runner-counterexamples/SOURCE-CHECK.md), the remaining sizes are 58–62, 68–78 and 85–94.""")
line("CONTENTS.md","- **Shifted Lonely Runner.",r"""- **Shifted Lonely Runner.** The [two new configurations](results/shifted-lonely-runner-counterexamples/ANCHORS.md) at 81 and 84 have exact maxima below Zhang’s bound. Lean verifies the earlier 18–57 configurations. Xavier Callens first gave 18–38 and 63. Zehao Ma and MV2 found the other examples in 64–67 and 79–83. [Attribution and checked ranges](results/shifted-lonely-runner-counterexamples/SOURCE-CHECK.md) · [Counterexamples and verification](results/shifted-lonely-runner-counterexamples/).""")
sub('CONTENTS.md',r"Zhang’s question stays open for $58\le n\le94$, as does the classification of minimizing configurations.","The [new examples](results/shifted-lonely-runner-counterexamples/ANCHORS.md) at 81 and 84 have exact interval and endpoint checks without Lean. The outstanding cases in this record are 58–62, 68–78 and 85–94. Minimizers are a separate question.")
sub("CONTENTS.md","shifted Lonely Runner Conjecture, open range","shifted Lonely Runner Conjecture, original open range")
line('docs/lean-status.md','| '+title,'| '+new+r""" | Partial | Lean verifies the exact maxima and attainment for the [original forty configurations](../results/shifted-lonely-runner-counterexamples/FORMALIZATION.md) at 18–57. The [81- and 84-runner examples](../results/shifted-lonely-runner-counterexamples/ANCHORS.md) have exact rational checks without Lean. The open sizes in this record are 58–62, 68–78 and 85–94. |""")
sub('scripts/build_site.py',title,new)
sub('docs/formalization.md','at each of the 40 reported sizes','at each of the 40 original sizes from 18 through 57')
sub('docs/verification.md','## Zhang\'s Question 8.5: shifted lonely runner counterexamples',"""## Zhang's Question 8.5: shifted lonely runner counterexamples

Run `python3 results/shifted-lonely-runner-counterexamples/check_new_covers.py` to check the [81- and 84-runner certificates](../results/shifted-lonely-runner-counterexamples/ANCHORS.md). It verifies the exact maximum by closed coverage and attainment, and checks every right endpoint at the target radius with integers. These two cases have no Lean verification.""")
sub('site/search-aliases.json','"Poliakova shifted runners"','"Poliakova shifted runners",\n    "Callens Zehao Ma MV2",\n    "81 and 84 shifted runner covers"')
sub('.github/workflows/verify.yml','      - name: Verify the fixed-seed one-runner extension','      - name: Verify shifted lonely runner covers at 81 and 84\n        run: python3 results/shifted-lonely-runner-counterexamples/check_new_covers.py\n      - name: Verify the fixed-seed one-runner extension')
sub('HISTORY.md','# History\n',"""# History

## 12 December 2026 — Shifted lonely runners at 81 and 84

[Two exact configurations](results/shifted-lonely-runner-counterexamples/ANCHORS.md) extend the partial answer to Zhang’s Question 8.5. The [source record](results/shifted-lonely-runner-counterexamples/SOURCE-CHECK.md) credits the earlier constructions, including nine cases beyond 57 by Callens, Ma and MV2. The new witnesses have exact checks without independent review or Lean. The original verification at 18–57 is unchanged.
""")

