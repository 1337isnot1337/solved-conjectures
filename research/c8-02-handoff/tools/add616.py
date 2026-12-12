from pathlib import Path
import subprocess,sys
sys.path.insert(0,'scripts')
from check_readme_verification import parse_results

slug='erdos-616-local-transversals'
label='Erdős–Hajnal–Tuza local transversal problem'
rev='ec74dbb02363778531f9c5e754e4df889b323fe9'
source='research/erdos-hajnal-tuza-local-transversals'
base='https://github.com/1337isnot1337/solved-conjectures/blob/'+rev+'/'+source+'/'
folder=Path('results',slug)
folder.mkdir(exist_ok=True)
def research(name):
    return subprocess.check_output(['git','show',f'{rev}:{source}/{name}']).decode()
for f0,f1 in [('EXPLICIT-GAP.md','PROOF.md'),('FINITE-ROWS.md','FINITE-ROWS.md'),('EXPLICIT-AUDIT.md','AUDIT.md'),('check_explicit_gap.py','check.py')]:
    val=research(f0).replace('EXPLICIT-GAP.md','PROOF.md').replace('check_explicit_gap.py','check.py')
    for link in ['MULTIPLICITY.md','COVER.md','GAP-AUDIT.md','NEAR-THRESHOLD-PETALS.md']:
        val=val.replace(']('+link+')',']('+base+link+')')
    if f1=='PROOF.md':
        start=val.index(' We can restrict to a finite family')
        end=val.index('From here on',start)
        val=val[:start]+r'''
Finiteness is unnecessary. All random choices in the proof use finite lists.

Here is the [minimum-pair argument]('''+base+r'''NEAR-THRESHOLD-PETALS.md)
in ordinary cardinalities. Every two edges meet by the span hypothesis.
If three had empty intersection their pair intersections would be disjoint
and nonempty, giving span at most $3r-3$. Thus every pair intersection
is a transversal. Let $m$ be the smallest size of a pair intersection and
$`j=\lceil m/t\rceil\ge2`$. Cover a minimum intersection by $j$ sets
of size $t$ in it and choose an edge avoiding each one. Each new edge
meets each original edge in at least $m$ points but meets the original
intersection in at most $m-t$. It adds at most $r-m-t$ points.
The resulting collection has empty intersection, so
```math
 0\lt(j-1)r-(j+1)m-jt+3.
```
For $j\ge3$, substituting $`m\ge(j-1)t+1`$ and $`r\le(11t+1)/2`$
puts the right side at most $`-(j-3)(j-3/2)t+(3-j)/2\le0`$.
Hence $j=2$, which gives $`3m+2t\le r+2`$ and $r\ge5t+1$.

'''+val[end:]
        val=val.replace('The proof uses only collections of at most four edges.','After the minimum-pair reduction, only collections of at most four edges are used.')
    elif f1=='AUDIT.md':
        val=val.replace('Because of rounding, Euclidean\ndivision by five can give a better estimate at small ranks.', 'The old integer estimate can still be\nstronger at small ranks.')
    (folder/f1).write_text(val)
(folder/'README.md').write_text(r'''# Erdős–Hajnal–Tuza local transversal problem

**Partial result on [Erdős 616](https://www.erdosproblems.com/616).**
Let every edge have $r\ge3$ vertices. Suppose any nonempty collection
of edges spanning at most $3r-3$ vertices has a common vertex. A
transversal is a set of vertices meeting every edge. The
[proof](PROOF.md) gives the following upper bound for the minimum
size of a transversal.
```math
 \tau\le\left\lceil\frac{r+2}{5+10^{-28}}\right\rceil .
```

For the leading coefficient this is a small explicit improvement on
the upper bound $1/5$ of [Erdős, Hajnal and Tuza](https://doi.org/10.1016/0097-3165%2891%2990074-Q).
Their lower construction has coefficient $3/16$. The optimum is open.

The proof finds three sets of vertices that are nearly contained in
many edges. A [finite lemma](FINITE-ROWS.md) controls how those sets can
be split and recombined. The final four edges would have empty
intersection and too small a union.

**Lean status:** none. Written proof with [author checks](AUDIT.md)
and [finite diagnostics](check.py). No independent mathematical review.
[Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/1019)

If you use this work, please cite [the project](https://itsdavis.com/)
and [the proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-616-local-transversals/PROOF.md)
and credit the original authors for their results. For author context,
see Cinna Davis on [GitHub](https://github.com/1337isnot1337)
and [X](https://x.com/1337isnot1337).
''')

def insert(path,needle,addition):
    f=Path(path)
    s=f.read_text()
    assert s.count(needle)==1 and slug not in s,path
    out=s.replace(needle,addition+needle)
    if path=='README.md':
        assert parse_results(s)==parse_results(out)
        print('unchanged ranked entries',len(parse_results(s)))
    f.write_text(out)

insert('README.md','- [Erdős–Hajnal–Szemerédi independence-ratio problem]',r'''- [Erdős–Hajnal–Tuza local transversal problem](results/erdos-616-local-transversals/). For all ranks, an explicit bound gives a leading coefficient strictly below $1/5$. The optimum in Erdős 616 remains open.
''')
insert('CONTENTS.md','- **Erdős–Hajnal–Szemerédi independence-ratio problem.',r'''- **Erdős–Hajnal–Tuza local transversal problem.** If every nonempty collection of edges spanning at most $3r-3$ points has a common point, an $r$-uniform family with $r\ge3$ has a transversal of size at most $`\lceil(r+2)/(5+10^{-28})\rceil`$. The optimal bound remains open. [Partial theorem](results/erdos-616-local-transversals/) · [Proof](results/erdos-616-local-transversals/PROOF.md) · [Author checks](results/erdos-616-local-transversals/AUDIT.md)
''')
insert('HISTORY.md','## 12 December 2026 — Matched clusters at the Bollobás–Eldridge–Catlin threshold',r'''## 12 December 2026 — Effective upper bound for Erdős 616

The [local transversal proof](results/erdos-616-local-transversals/PROOF.md) makes the gap below the classical upper coefficient explicit without a fixed-core hypothesis. The [source and check record](results/erdos-616-local-transversals/AUDIT.md) describes the geometric argument and the remaining gap. The optimum remains open.

''')
insert('docs/lean-status.md','| Erdős essential-component conjecture |',r'''| Erdős–Hajnal–Tuza local transversal problem | Not formalized | [Written upper bound](../results/erdos-616-local-transversals/PROOF.md) and [author checks](../results/erdos-616-local-transversals/AUDIT.md). No independent review. The exact problem is open. |
''')
insert('docs/verification.md','## Erdős essential-component conjecture\n',r'''## Erdős–Hajnal–Tuza local transversal problem

Run `python3 -I -B results/erdos-616-local-transversals/check.py` for the numerical slack, the 30-row example and the distance obstruction on the pairs of a six-set. The [proof](../results/erdos-616-local-transversals/PROOF.md) and [geometric lemma](../results/erdos-616-local-transversals/FINITE-ROWS.md) give the general upper bound. See the [source audit](../results/erdos-616-local-transversals/AUDIT.md) for scope and limitations.

''')
insert('scripts/build_site.py','    "Erdős essential-component conjecture":',f'    "{label}": "{slug}",\n')
f=Path('scripts/build_site.py')
s=f.read_text()
s=s.replace('PARTIAL_CATEGORIES = {\n','PARTIAL_CATEGORIES = {\n    "erdos-616-local-transversals": "Combinatorics",\n')
f.write_text(s)
insert('site/search-aliases.json','  "erdos-36-minimum-overlap":',f'  "{slug}": ["Erdős problem 616", "Erdos 616", "Erdos Hajnal Tuza", "local constraints ensuring small representing sets", "10.1016/0097-3165(91)90074-Q", "covering number"],\n')
insert('.github/workflows/verify.yml','      - name: Check the big-descent Schur expansion',f'''      - name: Check the local transversal estimates for Erdos problem 616
        run: python3 -I -B results/{slug}/check.py
''')
