from pathlib import Path
import re,sys
sys.path.insert(0,'scripts')
from check_readme_verification import parse_results, cells

slug = 'proper-conflict-free-coloring'
label = 'Proper h-conflict-free coloring conjectures'
def insert(path, needle, addition):
    f=Path(path)
    txt=f.read_text()
    assert txt.count(needle)==1 and slug not in txt, path
    f.write_text(txt.replace(needle,addition+needle))

file=Path('README.md')
raw=file.read_text()
old=parse_results(raw)
start=raw.index('\n| **',raw.index('## Results'))+1
end=raw.index('\n\n',start)
rows=[cells(row) for row in raw[start:end].splitlines()]
pairs=[(row[n],row[n+1]) for n in (0,2) for row in rows if row[n]]
assert len(pairs)==len(old)
point=next(i for i,(_,k,_) in enumerate(old) if k=='erdos-917-critical-graphs')
new=[(r,s,t,e) for (r,s,e),(t,x) in zip(old,pairs)]
point += 1
new.insert(point,(new[point-1][0],slug,f'**1.** [{label}](results/{slug}/)','⬜'))
last=None
out=[]
for pos,(group,s,title,e) in enumerate(new,1):
    if group!=last:
        rank=pos
    last=group
    out.append([re.sub(r'^\*\*\d+\.\*\*',f'**{rank}.**',title),e])
assert [(re.sub(r'^\*\*\d+\.\*\*','',a),b) for a,b in out if slug not in a] == [(re.sub(r'^\*\*\d+\.\*\*','',a),b) for a,b in pairs]
mid=(len(out)+1)//2
if len(out)%2: out.append(['',''])
txt=raw[:start]+'\n'.join('| '+' | '.join(x+y)+' |' for x,y in zip(out[:mid],out[mid:]))+raw[end:]
results=parse_results(txt)
print(len(old),len(results),results[point-1:point+2])
file.write_text(txt)
insert('CONTENTS.md','## Dense color-critical graphs\n',r'''## Proper coloring with singleton colors in neighborhoods

| Result | Scope | Lean status | Evidence |
| --- | --- | --- | --- |
| [Proper h-conflict-free coloring conjectures](results/proper-conflict-free-coloring/) | Proves Conjectures 7 and 11 of Chuet, Dai, Ouyang and Pirot. For sufficiently large $`\Delta`$, $`h\Delta+1`$ colors suffice when $`1\le h\le b\sqrt{\Delta}`$. With $`\Delta+1`$ colors one can give every neighborhood of size at least $`C\log\Delta`$ a positive fraction of singleton colors. | ⬜ Not formalized | [Partial coloring lemma](results/proper-conflict-free-coloring/PROOF.md) · [Both deductions](results/proper-conflict-free-coloring/APPLICATIONS.md) · [Sources and audit](results/proper-conflict-free-coloring/AUDIT.md) · [Checks](results/proper-conflict-free-coloring/check.py) |

''')
insert('HISTORY.md','## 12 December 2026 — Matched clusters at the Bollobás–Eldridge–Catlin threshold\n',r'''## 12 December 2026 — Proper conflict-free coloring at large maximum degree

The [two theorems](results/proper-conflict-free-coloring/APPLICATIONS.md) settle Conjectures 7 and 11 of Chuet, Dai, Ouyang and Pirot. A common [partial coloring argument](results/proper-conflict-free-coloring/PROOF.md) preserves many singleton colors on large sets. The general bounded-degree cases of Caro, Petruševski and Škrekovski remain open. [Author audit and finite checks](results/proper-conflict-free-coloring/AUDIT.md). No independent review or Lean verification.

''')
insert('docs/lean-status.md','| Erdős’s nine-color critical graph conjecture |',r'''| Proper h-conflict-free coloring conjectures | Not formalized | [Written proof](../results/proper-conflict-free-coloring/PROOF.md) and [deductions](../results/proper-conflict-free-coloring/APPLICATIONS.md) of Conjectures 7 and 11. [Author audit and finite checks](../results/proper-conflict-free-coloring/AUDIT.md). No independent review. |
''')
insert('docs/verification.md','## Duke–Erdős–Rödl’s strong six-cycle problem\n','''## Proper h-conflict-free coloring

Run `python3 -I -B results/proper-conflict-free-coloring/check.py` for exact small priority distributions, erasures of double collisions and checks of the two greedy completion rules. The mathematical proofs are the [partial coloring lemma](../results/proper-conflict-free-coloring/PROOF.md) and the [two deductions](../results/proper-conflict-free-coloring/APPLICATIONS.md). See the [source comparison and author audit](../results/proper-conflict-free-coloring/AUDIT.md).

''')
insert('scripts/build_site.py','    "Erdős’s nine-color critical graph conjecture":',f'    "{label}": "{slug}",\n')
insert('site/search-aliases.json','  "erdos-1146-expansion":',f'  "{slug}": ["Chuet Dai Ouyang Pirot", "proper conflict-free colouring", "h-PCF", "arXiv:2505.04543", "10.1002/rsa.70054", "Conjectures 7 and 11", "Cranston Conjecture 47", "singleton colors in neighborhoods"],\n')
insert('.github/workflows/verify.yml','      - name: Check the grid colorings for Erdos problem 917',f'''      - name: Check proper conflict-free coloring and singleton estimates
        run: python3 -I -B results/{slug}/check.py
''')
