from pathlib import Path
import re,sys
sys.path.insert(0,'scripts')
from check_readme_verification import parse_results, cells

slug = 'triangle-free-correspondence-packing'
label = 'Triangle-free correspondence packing conjecture'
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
new.insert(point,(new[point][0],slug,f'**1.** [{label}](results/{slug}/)','⬜'))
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
insert('CONTENTS.md','## Dense color-critical graphs\n',r'''## Correspondence packing

| Result | Scope | Lean status | Evidence |
| --- | --- | --- | --- |
| [Triangle-free correspondence packing conjecture](results/triangle-free-correspondence-packing/) | Proves Conjecture 12 of Cambie, Cames van Batenburg, Davies and Kang. The correspondence packing number is at most $(1+o(1))d/\log d$ for triangle-free graphs of maximum degree at most $d$. The cover theorem also gives Conjecture 15 for $r=3$ only. | ⬜ Not formalized | [Proof](results/triangle-free-correspondence-packing/PROOF.md) · [Sources and author audit](results/triangle-free-correspondence-packing/REVIEW.md) · [Finite checks](results/triangle-free-correspondence-packing/check.py) |

''')
insert('HISTORY.md','## 11 December 2026 — Exact forbidden subset sums\n',r'''## 12 December 2026 — Triangle-free correspondence packing

The [proof](results/triangle-free-correspondence-packing/PROOF.md) gives full correspondence packings with $(1+o(1))d/\log d$ colors on triangle-free graphs of maximum degree at most $d$. It proves Conjecture 12 of Cambie, Cames van Batenburg, Davies and Kang and the $r=3$ case of Conjecture 15. [Author audit and finite checks](results/triangle-free-correspondence-packing/REVIEW.md). No independent review or Lean verification.

''')
insert('docs/lean-status.md','| Erdős’s nine-color critical graph conjecture |',r'''| Triangle-free correspondence packing conjecture | Not formalized | [Written proof](../results/triangle-free-correspondence-packing/PROOF.md) of Conjecture 12 and the $r=3$ case of Conjecture 15. [Author audit and finite checks](../results/triangle-free-correspondence-packing/REVIEW.md). No independent review. |
''')
insert('docs/verification.md','## Duke–Erdős–Rödl’s strong six-cycle problem\n','''## Triangle-free correspondence packing

Run `python3 results/triangle-free-correspondence-packing/check.py` to check the joint proposal probabilities in a four-board example and the truncated multiplier bounds at rational thresholds. The [written argument](../results/triangle-free-correspondence-packing/PROOF.md) proves the asymptotic theorem independently of the script. See the [scope and author audit](../results/triangle-free-correspondence-packing/REVIEW.md).

''')
insert('scripts/build_site.py','    "Erdős’s nine-color critical graph conjecture":',f'    "{label}": "{slug}",\n')
insert('site/search-aliases.json','  "erdos-1146-expansion":',f'  "{slug}": ["Cambie Cames van Batenburg Davies Kang", "arXiv:2110.05230", "10.1002/rsa.21181", "Conjecture 12", "DP-coloring", "packing list-colourings", "independent transversal factor"],\n')
insert('.github/workflows/verify.yml','      - name: Check the grid colorings for Erdos problem 917',f'''      - name: Check correspondence packing probabilities and multiplier tails
        run: python3 results/{slug}/check.py
''')
