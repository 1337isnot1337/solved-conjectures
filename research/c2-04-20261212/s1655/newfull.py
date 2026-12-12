from pathlib import Path
import os, subprocess, re
from scripts.check_lean_docs import ROOT, check_document, repair_document
t=Path(os.environ["P"])
r=Path(os.environ["D"])/"s1655"
for n in ("audit-runs.py", "fullcells.py", "fullcells.md"):
 (t/n).write_bytes((r/n).read_bytes())
p=t/"README.md"; s=p.read_text()
a=s.index("The written proofs")
b=s.index("There is no Lean",a)
s=s[:a]+"""The upper bound uses a [finite price certificate](fullcells.py).
See [reproduction and author audit](REVIEW.md).
"""+s[b:]
a=s.index("**Theorem.**")
b=s.index("The [lower bound and",a)
s=s[:a]+r"""**Theorem.** As even $n$ tends to infinity,

```math
\Delta_{\min}^p(n)=4n/9+O(1).
```

The [integral construction](fullcells.md) uses five hubs and adjacent
pairs of positions along the nine edges of a triangular bipyramid.
An extra constant number of cells on the triangle edges allows
rounding an assignment and routing every pairing. In contrast,
[half-integral routing](exact-half.md) has leading coefficient $2/5$.

For all even $n\ge4$, the simpler four-hub proof below gives
$\Delta_{\min}^p(n)\le n/2+3$, with $n/2+1$ when $n\equiv4\pmod{12}$.
Compare the $2n/3$ construction of
[Theorem 3 of the paper](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v26i2p18/pdf/#page=4).
"""+s[b:]
s=s.replace("## 1. The graph and its local routes","## 1. The four-hub graph and its local routes")
p.write_text(s)
p=t/"REVIEW.md"; s=p.read_text()
s=s.replace("wrote the verifier","wrote the verifiers")
s=s.replace("The leading coefficient and eventual exact value remain open.",r"""The [square obstruction](square.md) and [integral upper bound](fullcells.md)
determine the minimum to within an additive constant as $4n/9+O(1)$.
The eventual exact value remains open.""")
a=s.index("## Proof audit")
s=s[:a]+r"""## Audit of the sharp leading coefficient

* The [lower bound](square.md) keeps the same pairing for both
  cuts forming the square metric. Only as many collapsed positions
  as there are opposite spokes receive the high price. The block
  loss is required to diverge, with all strip and exceptional
  losses bounded. The obstruction gives equal type counts to
  bounded error for graphs within bounded error of the optimum.
* The [upper bound](fullcells.md) uses a price on each refined
  metric ray. The two-step test checks a common repair for the rays
  of a chamber, so the proof applies to any nonnegative combination
  in the chamber. The split at a repeated step retains both
  closing triples and uses nonnegative slack. A constant odd
  subword has a two-step repair by changing one relation.
* Reversal affects long runs only through the two end vectors
  and boundary demands. Blocked runs consume distinct numerical
  incidences. This leaves either a margin on the nonsingleton
  tests or enough assignable triangle cells. The case split
  precedes separation and uses only the pairing.
* The rounding preserves the twelve mark counts and ten demands
  to absolute error by bisecting local vectors. Reopening a closed
  artificial pair removes its bonus. The original eight edges
  give degree excess two at every hub after accounting for the
  six special terminals. The final operation switches preserve
  all five degree sums and the missing apex pair.
* The [cycle audit](audit-runs.py) is a supplemental stress test.
  Up to relabelling, rotation and choice of traversal it includes
  every oriented assignment on cycles of lengths two through five.
  The first spoke can be taken to enter at apex 0 and leave at
  hub 2. With only triangles the first cell can use 2 then 3.
  It checks 112,704 words, 329,820 reversals, 28,575 loop gains
  and 31,552 forced marks. These are distinct test cases with
  repetitions under symmetry, not counts of orbits.

## Earlier proof audit

"""+s[a+len("## Proof audit\n\n"):]
s=s.replace("Run `python3 -I -B verify.py` from this directory. The program",r"""For the sharp coefficient run the following from this directory.
The price certificate imports the ray enumerator, so keep the files together.

```sh
python3 -I -B exact-lower.py
python3 -I -B square.py
python3 -I -B exact-half.py
python3 -I -B fullcells.py
python3 -I -B audit-runs.py
```

The full-cell price proof checks 100 rays, 426 chambers, 46 chamber
classes and 4,480 prefixes in the 16 classes requiring the two-step
argument. The cycle audit and lower-bound checks support the written
arguments. The [restricted construction](exact-routing.md) has its
own `python3 -I -B exact-routing.py` check.

Run `python3 -I -B verify.py` for the four-hub construction and
initial lower bound. The program""")
s+=r"""
On 12 December 2026 the renewed search for the four-ninths
coefficient, integral planar path-pairability, the DOI, the
preprint and related results again found only the diameter paper
among citations returned by Semantic Scholar. The OpenAlex forward
query was still throttled. Searches of main `c568ea65d` and research
`f93cfc399`, open and closed issues and PRs distinguished the
unrestricted work on [PR 1550](https://github.com/1337isnot1337/solved-conjectures/pull/1550)
from this [single planar package](https://github.com/1337isnot1337/solved-conjectures/pull/1746).
The new rounding argument uses the established
[Hobby–Rice theorem](https://ntrl.ntis.gov/NTRL/dashboard/searchResults/titleDetail/ADA024078.xhtml).
"""
p.write_text(s)
for p in [t/'fullcells.md',t/'README.md',t/'REVIEW.md']:
 s=repair_document(p.read_text())
 p.write_text(s)
 errors=list(check_document(ROOT,p.resolve(),s))
 print(p.name,len(errors),errors[:6])
 forms=re.findall(r'\$\x60([^\x60]*)\x60\$',s)+re.findall('\x60\x60\x60math\\n([^'+chr(96)+']+)\x60\x60\x60',s)
 a=subprocess.run(['pandoc','--mathml','-f','markdown','-t','html5'],text=True,input='\n\n'.join('$$'+v+'$$' for v in forms),capture_output=True,check=True)
 print(p.name,len(forms),a.stdout.count('<math'),a.stderr[:660])
 assert not a.stderr
