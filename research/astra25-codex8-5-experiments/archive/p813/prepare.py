from pathlib import Path
from subprocess import check_output as out
import json,sys
def git(*args): return out(('git',)+args).decode()
sha='6088c676bd10047ea6de28f2625f7fd7c89beb6c'
slug='erdos-813-local-triangle'
base=git('rev-parse','HEAD').strip()
assert git('status','--porcelain').strip()==''
assert git('rev-parse','origin/main').strip()==base
assert slug not in Path('README.md').read_text()
dest=Path('results',slug)
dest.mkdir()
for name in ('TWO-THRESHOLDS.md','TWO-THRESHOLDS-AUDIT.md','WEIGHTED.md','check_two_thresholds.py'):
 s=git('show',f'{sha}:research/{slug}/{name}')
 if name=='TWO-THRESHOLDS-AUDIT.md':
  s=s.replace('python3 research/','python3 results/').replace('# Review of the two-threshold argument','# Author checks and sources for the Erdős–Hajnal clique bound').replace('[Written proof]','[Weighted bound](WEIGHTED.md) · [Two-threshold argument]')
  s+=r"""
## Publication check on 12 December 2026

This is the same mathematical argument as in the [research version](https://github.com/1337isnot1337/solved-conjectures/tree/6088c676bd10047ea6de28f2625f7fd7c89beb6c/research/erdos-813-local-triangle). The publication search covered main `8b9b4119d`, research `212c25c13`, issue and PR records, both formulations of the graph problem, the primary paper identifiers, the author names, the problem number, and the exponents. The construction notes and the two stages of this argument belong to one problem. I found no corresponding entry in the published catalogue.

I repeated the problem and forum checks, web and repository searches and queries against the public registries. The [DataCite records](https://api.datacite.org/dois?query=Erd%C5%91s%20813) again included the framework, the matching-dependent papers and Demin's preprint. I found no prior unconditional bound of this strength. The search limitations above apply. The [owner's review exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264) applies to this submission. There has been no independent review.
"""
 (dest/name).write_text(s)
(dest/'README.md').write_text(r"""# Erdős–Hajnal local triangles and global cliques

**Partial result on [Erdős problem 813](https://www.erdosproblems.com/813).** Suppose every seven vertices of an $`n`$-vertex graph contain a triangle. Then the graph has a clique of order at least $`c n^{8/19}`$ for an absolute constant $`c>0`$.

**Lean status:** none.

Let $`h(n)`$ be the minimum clique number over these graphs. The open part of the question asks whether there is an absolute $`\varepsilon>0`$ such that $`h(n)=O(n^{1/2-\varepsilon})`$. The lower bound here still permits such a construction.

## Why the exponent is 8/19

Pass to the complement $`G`$ and write $`A=\alpha(G)`$. Each seven vertices now contain an independent triple. If $`G`$ has a four-clique, the graph outside it is triangle-free and gives $`A\gg\sqrt n`$. Otherwise $`G`$ contains neither a four-clique nor the seven-vertex Moser spindle. For **every** graph avoiding those two subgraphs we prove

```math
\overline d(G)\ll A^{11/8}.
```

The independent set bound in terms of average degree gives $`n\le A(1+\overline d(G))\ll A^{19/8}`$. An independent set in $`G`$ is a clique in the original graph.

The proof first selects expanding subsets of vertex neighborhoods. It weights each selected neighbor by its contribution to the sum of squared common-neighbor counts. A second selection keeps the center of a configuration available for counting. Varying the expansion factor with the common-neighbor count makes the losses summable.

## Reading and checking the proof

1. Read Sections 1–3 of [the two-threshold argument](TWO-THRESHOLDS.md) for the selections and the counting estimates. Its Sections 4–5 give an earlier bound and can be skipped.
2. Read [the weighted proof](WEIGHTED.md) for the degree theorem, then [the complement argument](TWO-THRESHOLDS.md#6-the-seven-vertex-condition) with the exponent above.
3. See [sources and author checks](TWO-THRESHOLDS-AUDIT.md) and [the finite checks](check_two_thresholds.py). The written proof is self-contained apart from standard graph inequalities and Hall's theorem. No independent review or Lean formalization has been performed.

The argument builds on [Bucić and Sudakov](https://doi.org/10.1007/s00493-023-00023-w) and [Demin](https://doi.org/10.5281/zenodo.25079451). Their lower exponents are $`5/12`$ up to subpolynomial factors and $`23/55`$ up to logarithmic factors, respectively. The new estimate has an absolute constant and no logarithmic loss.

[Research issue 925](https://github.com/1337isnot1337/solved-conjectures/issues/925) · [Research version](https://github.com/1337isnot1337/solved-conjectures/tree/6088c676bd10047ea6de28f2625f7fd7c89beb6c/research/erdos-813-local-triangle)

Please credit the original problem to Erdős and Hajnal and cite Cinna Davis and the [project](https://itsdavis.com/) for the [weighted bound](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-813-local-triangle/WEIGHTED.md).
""")
def before(path,needle,add):
 p=Path(path)
 s=p.read_text()
 assert s.count(needle)==1,(path,needle)
 p.write_text(s.replace(needle,add+needle))
before('README.md','- [Erdős’s triangle-free bipartization conjecture]',r"""- [Erdős–Hajnal local triangles and global cliques](results/erdos-813-local-triangle/). If every seven vertices contain a triangle, there is a clique of order $`\gg n^{8/19}`$. Whether examples can beat the square-root exponent by a fixed power remains open.
""")
before('CONTENTS.md','- **Erdős’s triangle-free bipartization conjecture',r"""- **Erdős–Hajnal local triangles and global cliques (partial).** A graph with independence number $`A`$ containing neither a four-clique nor a Moser spindle has average degree $`O(A^{11/8})`$. Consequently every $`n`$-vertex graph in which each seven vertices contain a triangle has a clique of order $`\gg n^{8/19}`$. The fixed-power upper bound in Erdős 813 remains open. [Statement](results/erdos-813-local-triangle/) · [Proof](results/erdos-813-local-triangle/WEIGHTED.md) · [Sources and author checks](results/erdos-813-local-triangle/TWO-THRESHOLDS-AUDIT.md) · [Finite checks](results/erdos-813-local-triangle/check_two_thresholds.py). No independent review or Lean formalization.

""")
before('HISTORY.md','## 12 December 2026 — Matched clusters',r"""## 12 December 2026 — Local triangles and the Erdős–Hajnal clique bound

[Weighted neighborhood counts](results/erdos-813-local-triangle/) give a clique of order $`\gg n^{8/19}`$ whenever each seven vertices contain a triangle. This is an unranked partial result on Erdős 813. The fixed-power upper question remains open. The written proof has author checks only.

""")
before('docs/lean-status.md','## Erdős’s triangle-free bipartization conjecture',r"""## Erdős–Hajnal local triangles and global cliques (partial theorem)

[The clique lower bound for Erdős 813](../results/erdos-813-local-triangle/) has a written proof and finite cross-checks. No independent review or Lean formalization.

""")
before('docs/verification.md','## Erdős’s triangle-free bipartization conjecture',r"""## Erdős–Hajnal local triangles and global cliques

Read Sections 1–3 and 6 of the [two-threshold argument](../results/erdos-813-local-triangle/TWO-THRESHOLDS.md) with the [weighted degree proof](../results/erdos-813-local-triangle/WEIGHTED.md). Run `python3 results/erdos-813-local-triangle/check_two_thresholds.py` with assertions enabled. This checks the seven-vertex reduction, the counting estimates on finite examples and the exponent arithmetic. The [author checks](../results/erdos-813-local-triangle/TWO-THRESHOLDS-AUDIT.md) give the limits of this evidence. The asymptotic bound is a written partial theorem with no independent review or Lean formalization.

""")
before('.github/workflows/verify.yml','      - name: Replay the Sidon, pattern-packing',"""      - name: Check the seven-vertex reduction and weighted counts for Erdős 813
        run: python3 results/erdos-813-local-triangle/check_two_thresholds.py
""")
before('scripts/build_site.py','    "erdos-gyarfas-abelian-covers": "Graph theory and discrete geometry",','    "erdos-813-local-triangle": "Graph theory and discrete geometry",\n')
before('scripts/build_site.py','    "Erdős’s minimum overlap problem": "erdos-36-minimum-overlap",','    "Erdős–Hajnal local triangles and global cliques": "erdos-813-local-triangle",\n')
before('site/search-aliases.json','  "erdos-36-minimum-overlap":',"""  "erdos-813-local-triangle": ["Erdős problem 813", "Erdos 813", "Erdos Hajnal local triangle", "Moser spindle", "K4 H7", "independent triples", "seven vertices", "Bucić Sudakov", "Demin", "8/19", "11/8"],
""")
old=git('show','HEAD:README.md').split('\n## Results\n')[1].split('\n\n')[0]
assert old==Path('README.md').read_text().split('\n## Results\n')[1].split('\n\n')[0]
print('unchanged table',len(old),'chars,',base)
