from pathlib import Path
import re, os, sys, shutil, subprocess
sys.path.insert(0, '.')
from scripts.check_readme_verification import parse_results, cells
slug = 'packing-bounded-codegree'
title = 'Cames van Batenburg–Kang’s bounded-codegree graph packing problem'
base=Path('results',slug)
assert not base.exists()
src=Path(os.environ['P'],'research',slug)
shutil.copytree(src,base,ignore=shutil.ignore_patterns('__pycache__'))
def patch(name,old,new):
    p=Path(name)
    s=p.read_text()
    assert s.count(old)==1,(name,old)
    p.write_text(s.replace(old,new))
def before(name,old,new):
    patch(name,old,new+old)
s=Path('README.md').read_text()
current=parse_results(s)
assert not any(x==slug for r,x,v in current)
table=s.split('\n## Results\n\n')[1].split('\n\n')[0]
head=table.splitlines()[:2]
rows=list(map(cells,table.splitlines()[2:]))
pairs=[row[i:i+2] for i in [0,2] for row in rows if row[i]]
pos=next((i for i,(_,x,_) in enumerate(current) if x=='abss-triangle-free-packing'),None)
if pos is None: pos=next(i for i,(_,x,_) in enumerate(current) if x=='erdos-917-critical-graphs')
rank=current[pos][0]
new=[]
for i,(problem,status) in enumerate(pairs):
    r=current[i][0]
    if r>rank: problem=problem.replace(f'**{r}.**',f'**{r+1}.**',1)
    new.append([problem,status])
    if i==pos: new.append([f'**{rank}.** [{title}](results/{slug}/)','⬜'])
half=(len(new)+1)//2
padded=new+[['','']]
table2='\n'.join(head+['| '+' | '.join(padded[i]+padded[half+i])+' |' for i in range(half)])
s2=s.replace(table,table2)
got=parse_results(s2)
assert [(x,v) for r,x,v in got if x!=slug]==[(x,v) for r,x,v in current]
assert [(re.sub(r'^\*\*\d+\.\*\* ','',x),v) for x,v in new if f'/{slug}/' not in x]==[(re.sub(r'^\*\*\d+\.\*\* ','',x),v) for x,v in pairs]
assert all((r if r<=rank else r+1)==a for (r,x,v),a in zip(current,[r for r,x,v in got if x!=slug]))
print('ranked validated',len(got),got[pos:pos+3])
Path('README.md').write_text(s2)
before('CONTENTS.md','## Dense color-critical graphs\n',f'''## Graph packing with bounded common neighborhoods

| Result | Scope | Lean status | Evidence |
| --- | --- | --- | --- |
| [{title}](results/{slug}/) | For maximum degrees $`D,d`$ a fixed bound on triple common neighborhoods in the first graph gives packing at $`n\\ge D+1+C_t Dd/\\log(D+2)`$. With bounded pair codegrees it also suffices that $`n\\ge D+C_t d^2`$. | ⬜ Not formalized | [Proof](results/{slug}/PROOF.md) · [Random bijection](results/{slug}/BIJECTION.md) · [Larger orders](results/{slug}/GROUPS.md) · [Sources](results/{slug}/SOURCES.md) · [Self-audit](results/{slug}/REVIEW.md) |

''')
patch('CONTENTS.md','## Primary sources\n\n',f'''## Primary sources

- **{title}.** [Cames van Batenburg and Kang, *Packing Graphs of Bounded Codegree*, pp. 738–739](https://doi.org/10.1017/S0963548318000032). The [source note](results/{slug}/SOURCES.md) identifies the request about degree-product terms preceding the separate triangle-free question.

''')
before('docs/lean-status.md','| Erdős’s nine-color critical graph conjecture |',f'| {title} | Not formalized | [Written proof](../results/{slug}/PROOF.md) with [finite checks and self-audit](../results/{slug}/REVIEW.md). No independent review. |\n')
before('scripts/build_site.py','    "Erdős’s nine-color critical graph conjecture": "erdos-917-critical-graphs",',f'    "{title}": "{slug}",\n')
before('docs/verification.md','## Duke–Erdős–Rödl’s strong six-cycle problem\n',f'''## {title}

Run `python3 results/{slug}/check.py` for the exact deletion probabilities, conflict rotations on four vertices and exponent comparisons. The [proof](../results/{slug}/PROOF.md) is analytic. See the [self-audit](../results/{slug}/REVIEW.md) for the test scope and the separate checks on the large-order dependency.

''')
before('.github/workflows/verify.yml','      - name: Check the strong six-cycle construction\n',f'''      - name: Check the bounded-codegree packing estimates and switches
        run: python3 results/{slug}/check.py
''')
patch('HISTORY.md','# History\n\n',f'''# History

## 12 December 2026 — Graph packing with bounded codegree

[The proof](results/{slug}/PROOF.md) answers the degree-product improvement problem of Cames van Batenburg and Kang. It gives a logarithmic saving under a fixed bound on triple common neighborhoods and a second sufficient order for bounded pair codegrees. The [self-audit](results/{slug}/REVIEW.md) records finite checks and scope. No independent or Lean review.

''')
