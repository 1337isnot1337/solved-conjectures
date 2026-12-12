from pathlib import Path
from subprocess import check_output
p=Path('results/erdos-1011')
def change(f,old,new):
 a=Path(f)
 t=a.read_text()
 assert t.count(old)==1,(f,old[:40])
 a.write_text(t.replace(old,new))
def cut(f,start,end,new):
 a=Path(f).read_text()
 i=a.index(start)
 change(f,a[i:a.index(end,i+1)],new)
def source(name):
 return check_output(['git','show','1929949223e79adc57d58f6a9467b9a4d0f0a6c4:research/erdos-1011/'+name])
for f in ('SEVEN.md','SUPPORT.md','COVERS.md','DELETIONS.md','SMALL-LIFT.md','small_lift.cpp','exceptions23.txt','deletions.cpp'):
 (p/f).write_bytes(source(f))
archive='https://github.com/1337isnot1337/solved-conjectures/blob/1929949223e79adc57d58f6a9467b9a4d0f0a6c4/research/erdos-1011/LIFT.md'
change(p/'SMALL-LIFT.md','(LIFT.md)','('+archive+')')
change(p/'SEVEN.md','python3 research/erdos-1011/seven.py','python3 results/erdos-1011/seven.py')
change(p/'SEVEN.md','behind the test, recorded as a research argument','behind the test')
for file in ['lift.cpp','LIFT.md']:
 assert (p/file).read_bytes()==check_output(['git','show','f279d25f9:results/erdos-1011/'+file])
 (p/file).unlink()
readme=p/'README.md'
cut(readme,'At seven colors a single shifted','The exact correction remains open.',r'''At seven colors the [order-23 census bound](DELETIONS.md) gives a single shifted quadratic for $`n\ge12675`$, with additive correction between $`-191`$ and $`276`$ for the edge maximum. The [87-vertex construction](SMALL-LIFT.md) gives the lower bound from order 108. ''')
change(readme,'at most 668 labels','at most 491 labels')
change(readme,'The [separate construction check](LIFT.md#5-replay) requires only a C++20 compiler.', 'The [construction check](SMALL-LIFT.md#reproduction-and-credit) requires only a C++20 compiler. The [order-23 replay](DELETIONS.md#3-reproduction) uses the published census and [88 more certificates](exceptions23.txt).')
change(readme,'the [seven-color construction](LIFT.md).','the [seven-color construction](SMALL-LIFT.md) and [deletion estimates](DELETIONS.md).')
cut(p/'PRIOR.md','The separate [seven-color construction]','The source checks also included','''The [87-vertex construction](SMALL-LIFT.md) uses row 45 of the order-22 census and improves the earlier [89-vertex construction]('''+archive+''') by 68 edges in their common balanced range. This arithmetic concerns large-order edge counts. It gives no improvement to the least order of a seven-chromatic graph. The [deletion estimate](DELETIONS.md) uses Goedgebeur’s separate enumeration on 23 vertices to bound the correction from above. Its completeness is an input.

''')
cut(p/'REVIEW.md','- For the [89-vertex','- These arguments are self-audited',r'''- For the [87-vertex construction](SMALL-LIFT.md) the base graph agrees with row 45 of the order-22 census. The ordinary four colors can be permuted freely after distinguishing the color of the vertex adjacent to all 20 new vertices. A mask already seeing the four ordinary colors remains an obstruction under any continuation. The exhaustive check visited 1,541,552 nodes. A separate NetworkX calculation confirmed 712 edges, parts of sizes 21 and 43 and zero triangles. Balancing becomes possible at order 108 since 85 can split as 42 and 43.
- For the [order-23 deletion estimate](DELETIONS.md) the pinned file has 315,457 entries. The bounds need only the 88 exceptional records to be excluded by explicit five-colorings. Each certificate precludes a rainbow independent set by testing all independent transversals. The neighborhood inequalities still hold on the matched restriction, so the same bound of 276 applies there. This gives $`24+276+191=491`$ explicitly listed labels per side and the bound on the number of independent sets gives $`23+2\cdot6326=12675`$. The census and the published lower bound on six-chromatic order are external inputs.
''')
change('README.md','A construction improves the seven-color lower bound by 17 edges.',r'''For $`n\ge12675`$ the seven-color edge maximum is $`\lfloor(n-23)^2/4\rfloor+C_7`$ with $`-191\le C_7\le276`$.''')
cut('CONTENTS.md','The [seven-color construction](results/erdos-1011/LIFT.md)','The [support bound](results/erdos-1011/',r'''The [construction](results/erdos-1011/SMALL-LIFT.md) gives $`\lfloor(n-23)^2/4\rfloor-191`$ edges for $`n\ge108`$. For $`n\ge12675`$ the [deletion argument](results/erdos-1011/DELETIONS.md) puts the correction to the shifted quadratic between $`-191`$ and $`276`$. ''')
change('HISTORY.md','# History\n\n',r'''# History

## 12 December 2026 — Erdős’s triangle threshold at six and seven colors

The [six-color case of Erdős 1011](results/erdos-1011/) has threshold $`\lfloor n^2/4\rfloor-6n+1`$ for every $`n\ge372`$. A finite classification and search supply the upper bound. The [seven-color coefficient](results/erdos-1011/SEVEN.md) is $`g(7)=23`$. An [87-vertex construction](results/erdos-1011/SMALL-LIFT.md) and an [order-23 census bound](results/erdos-1011/DELETIONS.md) give a correction between $`-191`$ and $`276`$ from order 12675. Its exact value and the general chromatic problem remain open.

''')
change('docs/lean-status.md','A [C++ verifier](../results/erdos-1011/lift.cpp) checks the separate 89-vertex construction.', 'C++ verifiers check the [87-vertex construction](../results/erdos-1011/small_lift.cpp) and the [order-23 bounds](../results/erdos-1011/deletions.cpp) with 88 further certificates.')
cut('docs/verification.md','The [seven-color lower bound](../results/erdos-1011/LIFT.md)','## Heinig',r'''The [seven-color lower bound](../results/erdos-1011/SMALL-LIFT.md) uses a self-contained C++20 check of the 43-vertex base. For the [upper bound and cutoff](../results/erdos-1011/DELETIONS.md#3-reproduction), the following commands check all 315,457 entries of the order-23 census and 88 certificates. The digest is for the decompressed file. The proof assumes completeness of this separate census.

```sh
set -eu
tmp=$(mktemp -d)
c++ -O3 -std=c++20 results/erdos-1011/small_lift.cpp -o "$tmp/small"
"$tmp/small"
curl -fsSL --retry 3 https://houseofgraphs.org/data/kchromatic/5chromatic/tf_graphs_23v_5chrom.g6.gz -o "$tmp/graphs.gz"
gzip -dc "$tmp/graphs.gz" > "$tmp/graphs.g6"
printf '%s  %s\n' 478d4a2390b93abf7832a289d46f991c7cb1afb56c64139809a8734f33dc16bb "$tmp/graphs.g6" | sha256sum -c -
c++ -O3 -std=c++20 results/erdos-1011/deletions.cpp -o "$tmp/check"
"$tmp/check" "$tmp/graphs.g6" results/erdos-1011/exceptions23.txt
```

''')
change('.github/workflows/verify.yml','six-color threshold and seven-color coefficient for Erdos problem 1011','six-color threshold and seven-color bounds for Erdos problem 1011')
change('.github/workflows/verify.yml','''          c++ -O3 -std=c++20 -Wall -Wextra -Wpedantic lift.cpp -o "$RUNNER_TEMP/erdos1011-lift"
          "$RUNNER_TEMP/erdos1011-lift"''',r'''          c++ -O3 -std=c++20 -Wall -Wextra -Wpedantic small_lift.cpp -o "$RUNNER_TEMP/erdos1011-small"
          "$RUNNER_TEMP/erdos1011-small"
          curl -fsSL --retry 3 https://houseofgraphs.org/data/kchromatic/5chromatic/tf_graphs_23v_5chrom.g6.gz -o "$RUNNER_TEMP/erdos1011-23.gz"
          gzip -dc "$RUNNER_TEMP/erdos1011-23.gz" > "$RUNNER_TEMP/erdos1011-23.g6"
          printf '%s  %s\n' 478d4a2390b93abf7832a289d46f991c7cb1afb56c64139809a8734f33dc16bb "$RUNNER_TEMP/erdos1011-23.g6" | sha256sum -c -
          c++ -O3 -std=c++20 -Wall -Wextra -Wpedantic deletions.cpp -o "$RUNNER_TEMP/erdos1011-deletions"
          "$RUNNER_TEMP/erdos1011-deletions" "$RUNNER_TEMP/erdos1011-23.g6" exceptions23.txt''')
