from pathlib import Path
import os, subprocess
s = 'abss-triangle-free-packing'
root = Path('results',s)
def change(f,old,new):
    p=Path(f)
    text=p.read_text()
    assert text.count(old)==1,(f,old)
    p.write_text(text.replace(old,new))
for name in ('ALL-ORDERS.md','ROTATIONS.md','ALL-ORDERS-AUDIT.md','check_all_orders.py'):
    path=root/name
    assert not path.exists()
    path.write_bytes(subprocess.check_output(['git','show',f'5d395fd4d4fe54d330f0ab37aae23f0af1cabdc2:research/{s}/{name}']))
title='Allen–Böttcher–Skokan–Sudakov’s triangle-free packing question'
for f in ('README.md','CONTENTS.md','docs/lean-status.md'):
    change(f,title,title+' (all orders)')
page=root/'README.md'
change(page,'**Yes, for all sufficiently large degrees in the range of the question.**',r'''**Yes, with a logarithmic gain at every order.** Let $`F,H`$ be graphs on $n$ vertices with respective maximum degrees $`D,d\ge1`$. If $F$ is triangle-free, it embeds in the complement of $H$ whenever

```math
n\ge C\,\frac{Dd}{\log(2+\min(D,d))}
```

for an absolute constant $C$. In particular, both degrees can be as large as a small constant times $`\sqrt{n\log n}`$. The [all-orders proof](ALL-ORDERS.md) controls the unused vertices on both sides of the embedding. It repairs conflicts by [rotating the images along a directed cycle](ROTATIONS.md). See the [source comparison and self-audit](ALL-ORDERS-AUDIT.md) for examples showing why the smaller degree occurs inside the logarithm.

**An explicit constant for large orders.**''')
change(page,'## How the proof works','## The large-order argument')
change(page,'tracks this result.',r'''tracks the original result. The [all-orders extension](https://github.com/1337isnot1337/solved-conjectures/issues/1812) has separate [exact finite checks](check_all_orders.py) and a written self-audit.''')
change(page,'For a particular calculation, link to', 'When using the stronger result, cite [the all-orders proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/abss-triangle-free-packing/ALL-ORDERS.md) and its [checks](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/abss-triangle-free-packing/check_all_orders.py). For a calculation from the original argument, link to')
change('CONTENTS.md',r'''Every triangle-free graph of maximum degree at most $`d`$ embeds in every host of the same order $`n\ge 2d^5`$ and minimum degree at least $`(1-10^{-13}\log(d)/d)n`$, for sufficiently large $`d`$. This gives the sharp order of the logarithmic gain.''',r'''Two graphs of maximum degrees $`D,d\ge1`$, the first triangle-free, pack for $`n\ge C Dd/\log(2+\min(D,d))`$ with an absolute constant. The original large-order proof gives an explicit constant.''')
change('CONTENTS.md','[Proof](results/abss-triangle-free-packing/PROOF.md)', '[All orders](results/abss-triangle-free-packing/ALL-ORDERS.md) · [Rotations](results/abss-triangle-free-packing/ROTATIONS.md) · [Audit and checks](results/abss-triangle-free-packing/ALL-ORDERS-AUDIT.md) · [Large orders](results/abss-triangle-free-packing/PROOF.md)')
change('docs/lean-status.md','[Written proof](../results/abss-triangle-free-packing/PROOF.md) and [author checks](../results/abss-triangle-free-packing/AUDIT.md) for triangle-free guests in the fifth-root degree range.', '[All-orders proof](../results/abss-triangle-free-packing/ALL-ORDERS.md) and [author checks](../results/abss-triangle-free-packing/ALL-ORDERS-AUDIT.md), extending the [large-order theorem](../results/abss-triangle-free-packing/PROOF.md).')
change('docs/verification.md','## '+title+'\n\n','## '+title+''' (all orders)

Run `python3 results/abss-triangle-free-packing/check_all_orders.py` to check 1,296 products across an edge, 1,458 in the same row, 21 return identities and six rotations. The [all-orders audit](../results/abss-triangle-free-packing/ALL-ORDERS-AUDIT.md) describes the examples and the scope of these checks.

''')
change('.github/workflows/verify.yml','        run: python3 results/abss-triangle-free-packing/check.py\n','''        run: python3 results/abss-triangle-free-packing/check.py
      - name: Check products and rotations for all-orders triangle-free packing
        run: python3 results/abss-triangle-free-packing/check_all_orders.py
''')
change('HISTORY.md','# History\n\n',r'''# History

## 12 December 2026 — Triangle-free packing at every order

The [all-orders proof](results/abss-triangle-free-packing/ALL-ORDERS.md) extends the answer to Allen, Böttcher, Skokan and Sudakov to the range of comparable degrees up to a small constant times $`\sqrt{n\log n}`$. The [audit](results/abss-triangle-free-packing/ALL-ORDERS-AUDIT.md) explains the dependence on the smaller degree. This strengthens the same result and keeps its verification status.

''')
