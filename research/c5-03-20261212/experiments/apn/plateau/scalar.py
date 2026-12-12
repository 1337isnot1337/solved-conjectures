from pathlib import Path
import sys
from scripts.check_readme_verification import parse_results
from scripts.check_lean_docs import check_document
base=Path('results/plateaued-apn-exclude-multiplicities')
def edit(p,a,b):
 p=Path(p)
 s=p.read_text()
 assert s.count(a)==1,(p,a)
 p.write_text(s.replace(a,b))
def afterline(p,pattern,addition):
 s,=[x for x in Path(p).read_text().splitlines() if pattern in x]
 edit(p,s,s+addition)
for f in base.glob('*.md'):
 s=f.read_text()
 if '#page=27' in s:
  f.write_text(s.replace('2509.02280v3#page=27','2509.02280v3#page=26'))
edit(base/'scalars.md','2509.02280v3#page=14) applied','2509.02280v3#page=13) applied')
edit(base/'scalars.md','https://github.com/1337isnot1337/solved-conjectures/blob/ec13a309bb43def5b3a0a55fa45705c188a19a8c/research/plateaued-apn-exclude-multiplicities/concentration.md','concentration.md')
edit(base/'README.md','The minimum in the exceptional subspace remains open. Neither theorem supplies',r'''* For plateaued maps of fixed binary degree at most $`d`$ with a compatible action of the nonzero scalars of a field of order $`2^k`$, the minimum is asymptotic to $`Q/6`$ as $`k^2/(2m)`$ tends to infinity. This covers every offset. The [scalar and subspace bounds](scalars.md) give precise hypotheses and a separate argument for restrictions to subspaces.

The minimum in the exceptional subspace without added hypotheses remains open. These results do not supply''')
edit(base/'README.md','(check.py). Follow','(check.py) and the [scalar tests](check_scalars.py). Follow')
edit(base/'AUDIT.md','## Checks of the proofs',r'''The [scalar and subspace supplement](scalars.md) is from the [separate research checkpoint](https://github.com/1337isnot1337/solved-conjectures/tree/43db4758560c75af13b30683677f0bcbb91f66e6/research/apn-hyperplane-minimum) on the same question. It controls all offsets under additional hypotheses. In particular, the condition on scalar symmetries is stronger than the plateaued APN assumption. Its proof credits earlier sparse character estimates and distinguishes the prior three-to-one theorem. See the [source search and scope](https://github.com/1337isnot1337/solved-conjectures/issues/1753#issuecomment-7650337241).

## Checks of the proofs''')
edit(base/'AUDIT.md','## Reproduction and limits',r'''5. For the scalar argument, the affine error drops out after polarization. The multiplicative translates of the resulting Boolean function span a space bounded by the dimension of the offset orbit's span. In the difference argument each possible surviving top support lies inside an original top support. This gives the rank estimate with the stated factor $`d(d-1)`$. The separate field-line count uses the determinant to place each plane on exactly one line.

## Reproduction and limits''')
edit(base/'AUDIT.md','\n\n5. For the scalar','\n5. For the scalar')
cmd=f'python3 -I -B {base}/check.py'
for f in (base/'AUDIT.md','docs/verification.md'):
 edit(f,cmd,cmd+'\n'+cmd.replace('check.py','check_scalars.py'))
edit(base/'AUDIT.md','Author-checked on homelab.',r'''The [scalar checks](check_scalars.py) enumerate the small Boolean functions and field-line examples detailed in [the supplement](scalars.md). They test the weight and character estimates separately from the triple counts.

Author-checked on homelab.''')
old=Path("README.md").read_text()
afterline('README.md','- [Exclude multiplicities of plateaued APN maps]', ' Scalar symmetry gives a sharp asymptotic minimum in a separate range.')
new=Path('README.md').read_text()
assert parse_results(old)==parse_results(new) and old.split("## Partial results on open problems")[0]==new.split("## Partial results on open problems")[0]
edit("CONTENTS.md",'The universal minimum is open. [Proofs and finite checks](results/plateaued-apn-exclude-multiplicities/)',r'Under scalar symmetry and fixed bounded degree, the [supplement](results/plateaued-apn-exclude-multiplicities/scalars.md) gives the sharp asymptotic minimum $`Q/6`$ for growing scalar fields with $`k^2/m`$ tending to infinity, where $`k`$ is the binary dimension of the field and $`Q=2^{2m}`$. The universal minimum is open. [Proofs and finite checks](results/plateaued-apn-exclude-multiplicities/)')
edit('HISTORY.md','a low-dimensional subspace. The general minimum remains open.','a low-dimensional subspace. A [scalar symmetry argument](results/plateaued-apn-exclude-multiplicities/scalars.md) gives a sharp asymptotic minimum under additional hypotheses. The general minimum remains open.')
edit('docs/lean-status.md','Extremal offsets and concentration for quadratic maps.','Extremal offsets, concentration for quadratic maps and [bounds under scalar symmetry](../results/plateaued-apn-exclude-multiplicities/scalars.md).')
afterline('docs/verification.md','[six-variable obstruction]', ' The second checker enumerates small Boolean functions and tests the [scalar and field-line bounds](../results/plateaued-apn-exclude-multiplicities/scalars.md).')
edit('.github/workflows/verify.yml','        run: '+cmd,'        run: '+cmd+'\n      - name: Check APN scalar and field-line bounds\n        run: '+cmd.replace('check.py','check_scalars.py'))
for f in base.glob("*.md"):
 errors=list(check_document(Path.cwd(),f,f.read_text()))
 print(f,errors[:2])
 assert not errors
