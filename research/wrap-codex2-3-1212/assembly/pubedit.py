import os,sys,shutil,subprocess as sp,re
from pathlib import Path as P
from scripts.check_readme_verification import parse_results
d='green-12-abelian-mobius-ladder'
src=P(os.environ['D']); out=P('results')/d
name='Green’s Problem 12 on the Möbius ladder'
def change(fn,old,new,pre=True):
 p=P(fn); s=p.read_text(); assert s.count(old)==1,(fn,old,s.count(old))
 s=s.replace(old,new+old if pre else old+new);p.write_text(s)
R=P('README.md')
prev=R.read_text();assert len(parse_results(prev))>=206
shutil.copytree(sys.argv[1]+'/'+str(src),out)
a=out/'README.md';s=a.read_text().replace('**Partial result, 12 December 2026.**','**Lean status:** none. Written proof and supplementary exact checks. [Research commit](https://github.com/1337isnot1337/solved-conjectures/commit/349fd6c16ecf487de834f4b94002fb07ea5f6699)\n\n**Partial result, 12 December 2026.**').replace('research/'+d+'/verify.py','results/'+d+'/verify.py')
a.write_text(s)
change('README.md','- [Erdős’s minimum overlap problem]',r'''- [Green’s Problem 12 on the Möbius ladder](results/green-12-abelian-mobius-ladder/). The conjectured count holds if every nonconstant Fourier coefficient of a set of density $p$ has magnitude at most $§7p^2/10§$. A spectral criterion covers all odd ladder lengths from five onward. The unrestricted count remains open.
'''.replace('§',chr(96)))
assert parse_results(prev)==parse_results(R.read_text())
assert prev.split('## Partial results on open problems')[0]==R.read_text().split('## Partial results on open problems')[0]
change('CONTENTS.md','- **Erdős’s minimum overlap problem.**',r'''- **Green’s Problem 12 on the Möbius ladder.** For a density-$p$ subset of an abelian group of order $N$, the lower bound $§p^{15}N^{10}§$ holds when the normalized Fourier coefficients of the indicator at all nontrivial characters have magnitude at most $§7p^2/10§$. More generally, every biregular bipartite host with second singular value at most $§7p/10§$ times the first satisfies the corresponding inequality for every odd ladder length from five on. [Proof, scope and exact checks](results/green-12-abelian-mobius-ladder/).
'''.replace('density-$p$ subset','subset of density $p$').replace('§',chr(96)))
change('docs/lean-status.md','| Erdős’s minimum overlap problem |','| '+name+' | Not formalized | [Written spectral criterion](../results/'+d+'/SPECTRAL.md) and [finite checks](../results/'+d+'/verify.py). The general case remains open. |\n')
change('docs/verification.md','## Erdős’s minimum overlap problem\n',f'''## {name}

Run §python3 -I -O -B results/{d}/verify.py§. The checker compares the increment formula with direct counts in small cyclic groups. It also checks the scalar comparisons and the negative character trace. The [proof](../results/{d}/SPECTRAL.md) establishes the interpolation estimate and its consequences. [Sources and scope](../results/{d}/SOURCES.md)

'''.replace('§',chr(96)))
change('.github/workflows/verify.yml','      - name: Check the minimum-overlap window',f'''      - name: Check Green 12 spectral estimates and cyclic counts
        run: python3 -I -O -B results/{d}/verify.py
''')
change('scripts/build_site.py','    "erdos-36-minimum-overlap": "Number theory, packing and partitions",',f'    "{d}": "Graph theory and discrete geometry",\n')
change('scripts/build_site.py','    "Erdős’s minimum overlap problem": "erdos-36-minimum-overlap",',f'    "{name}": "{d}",\n')
change('HISTORY.md','# History\n',f'''
## 12 December 2026 — A spectral condition for Möbius ladders

[The partial theorem](results/{d}/) gives Green’s lower bound for sets with small nonconstant Fourier coefficients and extends it to biregular hosts at every odd ladder length from five onward. [The proof](results/{d}/SPECTRAL.md) uses Peng and Wu’s rung representation. The unrestricted question remains open. The result has no independent review or Lean verification.
''',False)
print('ranked rows preserved',len(parse_results(prev)))
