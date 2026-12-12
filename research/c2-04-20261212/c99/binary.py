from pathlib import Path
import subprocess as sp
folder=Path('results/conway-99-transport/binary-incidence')
folder.mkdir(exist_ok=True)
sha="cdf1cd71f74c53d8be64c65dce14089b5ce01120"
for file in ['README.md','SOURCES.md','check.py']:
 s=sp.check_output(['git','show',sha+':research/conway-99-binary-incidence/'+file],text=True)
 s=s.replace('../conway-99-transport/','../').replace('../conway-99-triangle/', 'https://github.com/1337isnot1337/solved-conjectures/blob/'+sha+'/research/conway-99-triangle/')
 (folder/file).write_text(s)
def edit(f,a,b):
 p=Path(f)
 t=p.read_text()
 assert t.count(a)==1
 p.write_text(t.replace(a,b))
edit(folder.parent/'README.md','\nThe proof assumes no symmetries','''6. [Binary incidence bounds](binary-incidence/README.md). The point-by-triangle matrix has binary rank at least 88. Deleting the rows of a closed neighbourhood leaves rank at least 80.

The proof assumes no symmetries''')
edit('README.md', 'an abelian normal subgroup of index at most 22.', 'an abelian normal subgroup of index at most 22. The point-by-triangle matrix has binary rank at least 88.')
edit('CONTENTS.md', 'acts doubly transitively on the directions.', 'acts doubly transitively on the directions. The [binary incidence ranks](results/conway-99-transport/binary-incidence/README.md) are at least 88 on all points and 80 off any closed neighbourhood.')
edit('HISTORY.md','## 12 December 2026 — Fixed transport', '''## 12 December 2026 — Binary bounds in Conway’s 99-graph problem

The [binary incidence supplement](results/conway-99-transport/binary-incidence/README.md) gives minimum ranks of 88 on all points and 80 outside a closed neighbourhood. These are lower bounds for a hypothetical graph. Written partial proof with arithmetic checks, without independent review or Lean.

## 12 December 2026 — Fixed transport''')
edit('docs/lean-status.md','have written proofs and small controls. No independent review.', 'and [binary ranks](../results/conway-99-transport/binary-incidence/README.md) have written proofs and small controls. No independent review.')
edit('docs/verification.md','These are controls for written arguments.', '''These are controls for written arguments.

For the [binary bounds](../results/conway-99-transport/binary-incidence/README.md), run `python3 results/conway-99-transport/binary-incidence/check.py`. This checks the polynomial and the finite shortened-code profiles in the argument. See [sources and reproduction](../results/conway-99-transport/binary-incidence/SOURCES.md).''')
edit('.github/workflows/verify.yml','          python3 results/conway-99-transport/holonomy/cover_check.py','''          python3 results/conway-99-transport/holonomy/cover_check.py
          python3 results/conway-99-transport/binary-incidence/check.py''')
