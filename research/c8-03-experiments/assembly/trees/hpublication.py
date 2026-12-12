from pathlib import Path
import os, subprocess
from shutil import copyfile

src = Path(os.environ['D'])/'trees'
root = Path('results/gyarfas-tree-ramsey')
dest = str(root)
proof = (src/'HEIGHT.md').read_text().replace('LINEAR.md','PROOF.md').replace('POLYNOMIAL.md#small-uniformity','PROOF.md#7-the-auxiliary-graph-bound')
(root/'HEIGHT.md').write_text(proof)
copyfile(src/'check_height.py',root/'check_height.py')

def update(path, needle, phrase):
    p = Path(path)
    s = p.read_text()
    assert s.count(needle) == 1, (path, needle)
    p.write_text(s.replace(needle,phrase))

update('README.md','independently of the edge size. The absolute $O(tk)$ bound remains open.',
'''independently of the edge size. The [bounded-depth bound](results/gyarfas-tree-ramsey/HEIGHT.md) is linear in $tk$ when the number of shared vertices per edge is also bounded. An absolute $O(tk)$ bound remains open.'''.replace('bounded-depth bound','bounded-depth estimate'))
update('CONTENTS.md','[Theorem](results/gyarfas-tree-ramsey/) · [Proof](results/gyarfas-tree-ramsey/PROOF.md)',r'''At edge depth $h$ from a root edge the [second bound](results/gyarfas-tree-ramsey/HEIGHT.md) gives $`\chi(T,t)\le2+8192b^2(h+1)^6tk`$. [Theorem](results/gyarfas-tree-ramsey/) · [First proof](results/gyarfas-tree-ramsey/PROOF.md)''')
update('HISTORY.md','asks for linear dependence on both. This is an unranked partial result.','''asks for linear dependence on both. The [bounded-depth theorem](results/gyarfas-tree-ramsey/HEIGHT.md) achieves that dependence when the number of shared vertices per edge is also bounded, allowing arbitrary vertex degrees. The general question remains open.''')
update('docs/lean-status.md','[Finite checks and author audit](../results/gyarfas-tree-ramsey/AUDIT.md).','''A [second proof](../results/gyarfas-tree-ramsey/HEIGHT.md) gives linear dependence on both parameters at bounded edge depth and bounded numbers of shared vertices per edge. [Finite checks and author audit](../results/gyarfas-tree-ramsey/AUDIT.md).''')
old = '[proof](../results/gyarfas-tree-ramsey/PROOF.md) for the general argument.'
update('docs/verification.md',old,old+'''

Run `python3 results/gyarfas-tree-ramsey/check_height.py` to check the reciprocal margins, intersections and constants for the [bounded-depth estimate](../results/gyarfas-tree-ramsey/HEIGHT.md). The [supplementary audit](../results/gyarfas-tree-ramsey/AUDIT.md#bounded-depth-supplement) explains the tests.''')
update('.github/workflows/verify.yml','''      - name: Check tree chromatic Ramsey charge transfers and conditioning bounds
        run: python3 results/gyarfas-tree-ramsey/check_linear.py''','''      - name: Check tree chromatic Ramsey estimates
        run: |
          python3 results/gyarfas-tree-ramsey/check_linear.py
          python3 results/gyarfas-tree-ramsey/check_height.py''')
update(root/'README.md','## Why the edge size drops out',r'''**A linear bound for a class of trees.** Root the tree at an edge. Write $h$ for the greatest distance of another edge from the root, counting steps between incident edges. The [second proof](HEIGHT.md) gives

```math
 \chi(T,t)\le 2+8192 b^2(h+1)^6 tk.
```

At fixed $b,h$ this is linear in both parameters. For example, take an ordinary tree of bounded diameter and enlarge every edge to size $r$ with new vertices used only there. Vertex degrees can be arbitrarily large. The [choice of which edge to add next](HEIGHT.md#1-choosing-the-order-of-extensions) keeps unfinished branches from blocking each other. See the [additional checks](check_height.py).

## Why the edge size drops out''')
update(root/'README.md','the [specific proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/gyarfas-tree-ramsey/PROOF.md) and the [original paper]', 'the proof used ([general](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/gyarfas-tree-ramsey/PROOF.md) or [bounded depth](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/gyarfas-tree-ramsey/HEIGHT.md)) and the [original paper]')
update(root/'README.md','link to [their source](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/gyarfas-tree-ramsey/check_linear.py).','link to the [general](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/gyarfas-tree-ramsey/check_linear.py) or [bounded-depth](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/gyarfas-tree-ramsey/check_height.py) checks.')
with (root/'AUDIT.md').open('a') as file:
    file.write(r'''
## Bounded-depth supplement

The [second proof](HEIGHT.md) reaches the order requested in Question 4 at bounded edge depth $h$ and bounded number $b$ of shared vertices per edge. It allows unbounded vertex degrees and uniformities. The new estimate and the earlier estimate apply simultaneously. Neither gives an absolute linear bound for arbitrary shapes.

This supplements [the earlier publication](https://github.com/1337isnot1337/solved-conjectures/pull/1910) in the same entry. See the [research version](https://github.com/1337isnot1337/solved-conjectures/blob/ccf608c4adbb1c346ee0992526b5fb06caf7f7c3/research/gyarfas-tree-ramsey/HEIGHT.md) and [renewed source check](https://github.com/1337isnot1337/solved-conjectures/issues/1732#issuecomment-7656954350). The additional searches included bounded diameter, bounded height, expansions, paths and stars. They did not locate this bound or a full resolution. The coverage limits above still apply.

- **Choice of extension.** The expectation bound applies separately to each surviving request, before one common record is selected. Maximizing the load makes the reciprocal margin of the removed request large enough to pay for all increases. The initial budget counts future requests, including children that will share an anchor.
- **Colors at different times.** The bound on an actual prefix at the time it enters a record survives later colorings. A new color on an exception can add one color token in addition to its individual token. The average over a different list uses all colors known at the time of the root.
- **Incidences.** Only the anchor is omitted from the new vertices tested for collision. All required groups of children use distinct positions. The full list at one such position can serve multiple requests there, because all previously selected vertices are included in the next collision test.
- **Cost.** If the uniformity is small, the auxiliary graph estimate covers it. Otherwise there are exactly $f$ free positions at exposure and at least one permanently colored vertex. The factor $h$ in the number of lists counts all levels, including the lists for leaves.

Run `python3 results/gyarfas-tree-ramsey/check_height.py` with assertions enabled. The [standard-library checker](check_height.py) tests 34,400 scheduling instances with coupled choices, 131,072 tests of actual intersections against the measures at two coloring times and 122,500 exact depth inequalities. These are finite checks of the written argument. They do not establish the theorem by enumeration. The supplement has author checks only, without independent review or Lean verification.
''')
