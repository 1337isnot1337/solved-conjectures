from pathlib import Path
import os, re, sys
sys.path.insert(0,"scripts")
from check_readme_verification import parse_results,cells
def before(name,key,stuff):
    p=Path(name); t=p.read_text()
    assert t.count(key)==1,(name,t.count(key))
    assert 'davies-kang-occupancy' not in t,name
    p.write_text(t.replace(key,stuff+key))
name='Davies–Kang occupancy conjecture'
slug='davies-kang-occupancy'
prefix='results/'+slug
f=Path('README.md')
doc=f.read_text()
base=parse_results(doc)
assert all(u!=slug for _,u,_ in base)
idx=next(i for i,(_,s,_) in enumerate(base) if s=='triangle-free-correspondence-packing')+1
r=base[idx-1][0]
preamble,body=doc.split("## Results\n\n",1)
table,tail=body.split("\n\n",1)
parts=table.splitlines()
rows=[cells(a) for a in parts[2:]]
old=[(p.split('** ',1)[1],q) for j in (0,2) for row in rows for p,q in [row[j:j+2]] if p]
assert len(old)==len(base)
updated=[(a+(a>r),u,q) for a,u,q in base]
labels=old.copy()
updated.insert(idx,(r,slug,'⬜'))
labels.insert(idx,(f'[{name}]({prefix}/)','⬜'))
lines=[f'**{a}.** {s} | {q}' for (a,u,q),(s,e) in zip(updated,labels) if q==e]
n=(len(lines)+1)//2
block='\n'.join('| '+a+' | '+b+' |' for a,b in zip(lines[:n],lines[n:]+[' | ']))
doc=preamble+'## Results\n\n'+'\n'.join(parts[:2])+'\n'+block+'\n\n'+tail
assert parse_results(doc)==updated
print('New rows',len(updated),idx+1,updated[idx-1:idx+2],flush=True)
f.write_text(doc)
before('CONTENTS.md','## Correspondence packing\n',f'''## Hard-core occupancy and the degree sequence

| Result | Scope | Lean status | Evidence |
| --- | --- | --- | --- |
| [{name}]({prefix}/) | Conjecture A for every finite simple graph and positive common activity. The expected size of a hard-core independent set is at least the sum of the corresponding clique occupancies at the individual degrees. Equality characterizes disjoint unions of cliques. | ⬜ Not formalized | [Proof]({prefix}/PROOF.md) · [Comparison of squares]({prefix}/SQUARES.md) · [Scalar estimate]({prefix}/SCALAR.md) · [Sources and audit]({prefix}/AUDIT.md) · [Checks]({prefix}/check.py) |

''')
before('docs/history-2026-12-12.md','## 12 December 2026 — Restricted sharp bounds for Erdős’s edge-distance problem\n',f'''## 12 December 2026 — Sharp occupancy at every activity

The [Davies–Kang argument](../{prefix}/) proves the proposed lower bound on the mean size of a hard-core independent set by reducing to an ordered bipartite graph and comparing squared vacancy probabilities. Equality holds exactly on unions of cliques. [Sources and author checks](../{prefix}/AUDIT.md)

''')
hist=Path('HISTORY.md')
h=hist.read_text()
key='the [triangle-free correspondence packing theorem](results/triangle-free-correspondence-packing/)'
assert h.count(key)==1
h=h.replace(key,f'[hard-core occupancy]({prefix}/), [triangle-free packing](results/triangle-free-correspondence-packing/)')
h=h.replace('The [partial results](CONTENTS.md#partial-results-on-open-problems) retain their open cases.', 'See also [partial results](CONTENTS.md#partial-results-on-open-problems).')
import json
print('history rendered request',len(json.dumps({"mode":"gfm","text":h})),flush=True)
assert len(json.dumps({"mode":"gfm","text":h})) < 409600
hist.write_text(h)
before('docs/lean-status.md','| Triangle-free correspondence packing conjecture |',f'| {name} | Not formalized | [Written proof](../{prefix}/) |\n')
print('Status bytes',Path('docs/lean-status.md').stat().st_size,flush=True)
assert Path('docs/lean-status.md').stat().st_size < 200*1024
before('docs/verification.md','## Triangle-free correspondence packing\n',f'''## {name}

Run `python3 -I -B {prefix}/check.py` from the repository root. The exact checks cover the mean, equality and variance correction in small graphs, and the weighted counting identities for the [bipartite comparison](../{prefix}/SQUARES.md). The [proof](../{prefix}/PROOF.md) and [scalar estimate](../{prefix}/SCALAR.md) are analytic. See the [author audit](../{prefix}/AUDIT.md).

''')
before('scripts/build_site.py','    "Triangle-free correspondence packing conjecture":',f'    "{name}": "{slug}",\n')
before('site/search-aliases.json','  "triangle-free-correspondence-packing":',f'  "{slug}": ["Ewan Davies", "Ross J. Kang", "arXiv:2501.03379", "Conjecture A", "Caro–Wei", "hard-core model", "occupancy fraction", "expected independent set size", "fugacity", "Sah Sawhney Stoner Zhao"],\n')
before('.github/workflows/verify.yml','      - name: Check correspondence packing probabilities and multiplier tails\n',f'''      - name: Check Davies–Kang occupancy and squared vacancy identities
        run: python3 -I -B {prefix}/check.py
''')
