import os,subprocess,shutil
from pathlib import Path
w=Path(os.environ['W'])
start=Path.cwd()
src=Path('research/erdos-719-clique-decomposition')
here='docs/research-results/erdos-sauer-multiplicity'
branch=(w/'pushed719').read_text().strip()
texts={name:subprocess.check_output(['git','show',f'{branch}:{src/name}']) for name in ['MULTIPLICITY.md','MULTIPLICITY-AUDIT.md','check_multiplicity.py']}
os.chdir(w/'main719')
assert subprocess.check_output(['git','rev-parse','HEAD'])==subprocess.check_output(['git','rev-parse','origin/main'])
d=Path(here)
d.mkdir()
for name,text in texts.items():
 (d/name).write_bytes(text)
def replace(f,s,t):
 p=Path(f);v=p.read_text();assert v.count(s)==1,(f,s);p.write_text(v.replace(s,t))
def before(f,s,t):replace(f,s,t+s)
def line(f,start,t):
 a,=[j for j in Path(f).read_text().splitlines() if j.startswith(start)]
 replace(f,a,t)
line('README.md','- [Erdős–Sauer conjecture]',r'- [Erdős–Sauer conjecture](docs/erdos-sauer-research.md). Earlier work gives the leading asymptotic. For $`r\ge3`$ the exact decomposition bound holds at multiplicity three. For any fixed $`0<c\lt1/2`$ and sufficiently large $`r`$ [the exact bound holds](docs/research-results/erdos-sauer-multiplicity/MULTIPLICITY.md) up to multiplicity $`c\,r\log r`$.')
line('CONTENTS.md','- **Erdős–Sauer conjecture.',r'- **Erdős–Sauer conjecture.** The leading asymptotic for each fixed uniformity follows from earlier covering and packing theorems. The [original note](docs/erdos-sauer-research.md) gives explicit packing savings. The exact bound holds for $`r\ge3`$ when each edge belongs to at most three simplices, and up to $`c\,r\log r`$ simplices per edge for any fixed $`0<c\lt1/2`$ and all sufficiently large $`r`$. The unrestricted statement is open. [Proof](docs/research-results/erdos-sauer-multiplicity/MULTIPLICITY.md) · [Author audit](docs/research-results/erdos-sauer-multiplicity/MULTIPLICITY-AUDIT.md) · [Finite checks](docs/research-results/erdos-sauer-multiplicity/check_multiplicity.py) · [Issue #72](https://github.com/1337isnot1337/solved-conjectures/issues/72).')
before('docs/erdos-sauer-research.md','## Leading asymptotic from earlier work',r"""## Exact results at bounded multiplicity

The [multiplicity supplement](research-results/erdos-sauer-multiplicity/MULTIPLICITY.md) proves the exact decomposition bound for any $`r\ge3`$ when each edge belongs to at most three simplices. For any fixed $`0<c\lt1/2`$ and all sufficiently large $`r`$, it allows up to $`c\,r\log r`$ simplices through each edge. It includes a finite test, a direct linear range and a sufficient condition on a maximum packing without a multiplicity restriction. In the supplement the letter $`D`$ denotes a multiplicity bound, separate from the decomposition number $`D(G)`$ on this page.

[Source and proof audit](research-results/erdos-sauer-multiplicity/MULTIPLICITY-AUDIT.md) · [Finite checks](research-results/erdos-sauer-multiplicity/check_multiplicity.py). This partial result extends the two-copy regime below. The general conjecture remains open.

""")
before('docs/lean-status.md','## Written partial results on eleven open problems',"""## Erdős–Sauer decomposition conjecture

The [multiplicity bounds](research-results/erdos-sauer-multiplicity/MULTIPLICITY.md) are written partial results with [finite checks](research-results/erdos-sauer-multiplicity/check_multiplicity.py). They have no Lean verification. The unrestricted decomposition conjecture remains open.

""")
before('docs/verification.md','## Bollobás–Eldridge–Catlin matched clusters (partial results)',"""## Erdős–Sauer decomposition at bounded multiplicity

Run `python3 docs/research-results/erdos-sauer-multiplicity/check_multiplicity.py`. The [checker](research-results/erdos-sauer-multiplicity/check_multiplicity.py) tests both covers on every four-set family on six points and on larger examples. It also checks simultaneous replacements, repeated records, the coloring repair and strict finite inequalities. The [proof](research-results/erdos-sauer-multiplicity/MULTIPLICITY.md) gives the all-orders and asymptotic arguments.

""")
before('.github/workflows/verify.yml','      - name: Verify partial results at Hadamard order 2396',"""      - name: Check the Erdős–Sauer multiplicity bounds
        run: python docs/research-results/erdos-sauer-multiplicity/check_multiplicity.py
""")
before('HISTORY.md','## 12 December 2026 — Matched clusters at the Bollobás–Eldridge–Catlin threshold',r"""## 12 December 2026 — Erdős–Sauer decomposition at bounded multiplicity

The [new partial theorem](docs/research-results/erdos-sauer-multiplicity/MULTIPLICITY.md) gives the exact decomposition bound at multiplicity three for $`r\ge3`$ and up to $`c\,r\log r`$ for each fixed $`0<c\lt1/2`$ and sufficiently large uniformity. The [source audit](docs/research-results/erdos-sauer-multiplicity/MULTIPLICITY-AUDIT.md) tracks earlier results including Yu’s linear range. The unrestricted conjecture stays open.

""")
def table(t):return t.split(b'\n## Results\n')[1].split(b'\n\n')[0]
assert table(Path('README.md').read_bytes())==table(subprocess.check_output(['git','show','origin/main:README.md']))
print('unchanged ranked catalogue')
