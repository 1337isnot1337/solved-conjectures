from pathlib import Path
from shutil import copyfile
import os
new=Path('results/erdos-1011')
src=Path(os.environ['P'],'research/erdos-1011')
for page in ('lift.cpp','LIFT.md'):
 copyfile(src/page,new/page)
def change(file,old,ins):
 p=Path(file)
 s=p.read_text()
 assert s.count(old)==1,(p,old)
 p.write_text(s.replace(old,ins))
change(new/'README.md','including GPT-6.3 Astra for the [support](SUPPORT.md) and [vertex-cover](COVERS.md) results.', 'including GPT-6.3 Astra for the [support](SUPPORT.md) and [vertex-cover](COVERS.md) results and the [seven-color construction](LIFT.md).')
change(new/'README.md','for the pinned download and the scope of this dependency.', 'for the pinned download and the scope of this dependency. The [separate construction check](LIFT.md#5-replay) requires only a C++20 compiler.')
change(new/'REVIEW.md','- All three arguments are self-audited',r'''- For the [89-vertex construction](LIFT.md) the starting graph matches row 23 of the census. The verifier embeds its adjacency data. A separate NetworkX calculation also gave zero triangles, 749 edges and the indicated cross edges. The argument considers the possibility that the two distinguished right-side vertices have the same color, including the color of the additional isolated vertex. Each ordinary color is forced at some original vertex, since the full enumeration excludes four colors.
- The projection requires only necessary constraints. Original vertices forced to change by a target color of a shadow form a subset of the vertices actually changed. Enlarging this subset can only remove possibilities for the remaining requests. The second implementation used a fixed vertex order and checked the state after each request. The first used dynamic selection and checked after completing the choices. Their counts agree on 5,515,140 projected colorings and no successful extension.
- These arguments are self-audited''')
change(new/'PRIOR.md','The source checks also included',r'''The separate [seven-color construction](LIFT.md) adapts the earlier [six-color example](CONSTANT.md#1-an-attaining-graph). It uses row 23 of the order-22 census, distinct from enumeration on **23 vertices**. The edge count 749 on 89 vertices and its correction of −259 concern the growth of the maximum edge count at large orders. They imply no improvement to the least order of a seven-chromatic graph.

The source checks also included''')
change('README.md','The proof also gives a sharp vertex-deletion bound and the seven-color linear coefficient $`g(7)=23`$.','The proof also gives a sharp vertex-deletion bound and the seven-color linear coefficient $`g(7)=23`$. A construction improves the seven-color lower bound by 17 edges.')
change('CONTENTS.md','The [support bound](results/erdos-1011/SUPPORT.md) gives explicit cutoffs',r'''The [seven-color construction](results/erdos-1011/LIFT.md) attains the edge count $`\lfloor(n-23)^2/4\rfloor-259`$ for $`n\ge107`$. The [support bound](results/erdos-1011/SUPPORT.md) gives explicit cutoffs''')
change('HISTORY.md','The additive constant there and the general chromatic problem remain open.', 'The [89-vertex construction](results/erdos-1011/LIFT.md) improves the seven-color lower bound by 17 edges. The additive constant there and the general chromatic problem remain open.')
change('docs/lean-status.md','uses 80 checked colorings and a published graph census.', 'uses 80 checked colorings and a published graph census. A [C++ verifier](../results/erdos-1011/lift.cpp) checks the separate 89-vertex construction.')
change('docs/verification.md','python3 results/erdos-1011/seven.py "$corpus"\n```',r'''python3 results/erdos-1011/seven.py "$corpus"
```

The [seven-color lower bound](../results/erdos-1011/LIFT.md) uses the following standalone check. It verifies the graph and excludes extensions of all 5,515,140 projected colorings.

```sh
c++ -O3 -std=c++20 results/erdos-1011/lift.cpp -o /tmp/erdos1011-lift
/tmp/erdos1011-lift
```''')
change('.github/workflows/verify.yml','          python3 seven.py "$RUNNER_TEMP/erdos1011.g6"\n',r'''          python3 seven.py "$RUNNER_TEMP/erdos1011.g6"
          c++ -O3 -std=c++20 -Wall -Wextra -Wpedantic lift.cpp -o "$RUNNER_TEMP/erdos1011-lift"
          "$RUNNER_TEMP/erdos1011-lift"
''')
