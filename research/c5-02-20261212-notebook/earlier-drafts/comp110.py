from pathlib import Path
s="shifted-lonely-runner-counterexamples"
p=Path('README.md')
text=p.read_text()
a=f'[optimal shifts at $(2,3,4,5,6,8)$](results/{s}/SIX-PHASES.md)'
b=f'[all optimal shifts](results/{s}/SIX-PHASES.md) for $(2,3,4,5,6,8)$'
assert text.count(a)==1
p.write_text(text.replace(a,b))
p=Path("docs/lean-status.md")
lines=p.read_text().splitlines(keepends=True)
i,=[i for i,x in enumerate(lines) if x.startswith('| Shifted lonely runner minimizers and strict covers |')]
lines[i]=f"| Shifted lonely runner minimizers and strict covers | Partial | [Lean](../results/{s}/FORMALIZATION.md) verifies exact maxima and attainment at 18–57. The [minimizer theorems and covers at 81 and 84](../results/{s}/) have no Lean verification. |\n"
p.write_text(''.join(lines))
import subprocess,sys
sys.path.insert(0,'scripts')
from check_readme_verification import parse_results
a=parse_results(Path('README.md').read_text())
assert a==parse_results(subprocess.check_output(['git','show','HEAD^:README.md'],text=True))
print(len(a),"orders and statuses unchanged. status index bytes",p.stat().st_size)

