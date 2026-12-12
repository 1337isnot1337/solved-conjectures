from pathlib import Path
import subprocess,sys
sys.path.insert(0,'scripts')
from check_readme_verification import parse_results

slug='strong-colorability'
label='Strong colorability at fixed partition width'
rev=sys.argv[1]
source='research/'+slug
folder=Path('results',slug)
folder.mkdir(exist_ok=True)
for f in ['LOCAL.md','PACKING.md','AUDIT.md','check_local.py']:
    val=subprocess.check_output(['git','show',f'{rev}:{source}/{f}']).decode()
    (folder/f.replace('check_local.py','check.py')).write_text(val.replace('check_local.py','check.py'))

(folder/'README.md').write_text(r'''# Strong colorability at fixed partition width

**Partial result on the [strong colorability conjecture](https://www.openproblemgarden.org/op/strong_colorability).**
How many colors always suffice for a graph of maximum degree at most
$d$ if each part of a given partition into sets of at most $k$ vertices
must receive distinct colors? Write $F(k,d)$ for this worst-case
number. Uniformly over integers $`k\ge d\ge1`$, as $k$ grows,
```math
 F(k,d)=(1+o(1))\max\{k,2d\}.
```
There is no restriction on the graph order or the number of neighbors
of one vertex in another part. The [fixed-width argument](AUDIT.md)
also gives the matching lower examples.

At width $2d$ this gives $`2d+o(d)`$ colors. The conjecture asks
for exactly $2d$. The extra colors matter because increasing the
width changes the family of partitions to be colored. The strong
chromatic number problem remains open.

## Proof and checks

1. The [local sampling theorem](LOCAL.md) gives partial independent
   transversals with uniform average selection probabilities in each
   part. Once the type and deterministic parameters are fixed, a
   vertex uses only nearby independent randomness.
2. The [packing argument](PACKING.md) uses independent samples in
   balanced batches. Even on graphs of arbitrary order, the remaining
   uncolored set is simultaneously small in every part and neighborhood.
3. The [palette estimate and author checks](AUDIT.md) explain how to
   finish with a small extra palette, including at the exact width
   $2d$. See the [finite checks](check.py) for the search operations.

**Lean status:** none. Written proof without independent mathematical
review. [Research thread](https://github.com/1337isnot1337/solved-conjectures/issues/1770)

If you use this work, please cite [the project](https://itsdavis.com/)
and [the specific result](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/strong-colorability)
and credit the original authors for their contributions. For author
context see Cinna Davis on [GitHub](https://github.com/1337isnot1337)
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

insert('README.md','- [Erdős’s triangle-free bipartization conjecture]',r'''- [Strong colorability at fixed partition width](results/strong-colorability/). With maximum degree $d$ and parts of size at most $k\ge d$, the worst-case palette size is $`(1+o(1))\max\{k,2d\}`$, uniformly in graph order. The exact strong coloring conjecture remains open.
''')
insert('CONTENTS.md','- **Erdős’s triangle-free bipartization conjecture (partial).',r'''- **Strong colorability at fixed partition width (partial).** For $`k\ge d\ge1`$ the worst-case number of colors is $`(1+o(1))\max\{k,2d\}`$ as $k$ grows, with no restriction on order or local degree. The exact strong coloring problem is open. [Result](results/strong-colorability/) · [Sampling](results/strong-colorability/LOCAL.md) · [Packing](results/strong-colorability/PACKING.md) · [Author checks](results/strong-colorability/AUDIT.md)
''')
insert('HISTORY.md','## 12 December 2026 — Matched clusters at the Bollobás–Eldridge–Catlin threshold',r'''## 12 December 2026 — Asymptotic palette size at fixed partition width

A [local selection argument](results/strong-colorability/LOCAL.md) gives [partial packings](results/strong-colorability/PACKING.md) and the [sharp leading term](results/strong-colorability/AUDIT.md) for the number of colors when partition width is fixed separately. The strong colorability conjecture remains open.

''')
insert('docs/lean-status.md','| Alexandersson’s graphical dist conjecture |',r'''| Strong colorability at fixed partition width | Not formalized | [Written partial theorem](../results/strong-colorability/) and [author checks](../results/strong-colorability/AUDIT.md). No independent review. |
''')
insert('docs/verification.md','## Akbari–Ghandehari–Hadian–Mohammadian’s commuting-graph conjecture\n',r'''## Strong colorability at fixed partition width

Run `python3 -I -B results/strong-colorability/check.py` for the simultaneous search and leaf incidence checks on three pairs. The [sampling](../results/strong-colorability/LOCAL.md), [batch argument](../results/strong-colorability/PACKING.md) and [palette estimate](../results/strong-colorability/AUDIT.md) are written proofs. The exact conjecture remains open.

''')
insert('scripts/build_site.py','    "Alexandersson’s graphical dist conjecture":',f'    "{label}": "{slug}",\n')
f=Path('scripts/build_site.py')
s=f.read_text()
s=s.replace('PARTIAL_CATEGORIES = {\n','PARTIAL_CATEGORIES = {\n    "strong-colorability": "Graph theory and discrete geometry",\n')
f.write_text(s)
insert('site/search-aliases.json','  "erdos-36-minimum-overlap":',f'  "{slug}": ["Strong 2Δ-colorability", "strong colouring", "Aharoni Alon Haxell", "strong chromatic number", "partial independent transversals", "10.1007/s00493-007-2086-y", "1711.08214"],\n')
insert('.github/workflows/verify.yml','      - name: Check the big-descent Schur expansion',f'''      - name: Check local search for partial independent transversals
        run: python3 -I -B results/{slug}/check.py
''')
