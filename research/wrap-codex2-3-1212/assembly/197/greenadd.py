from pathlib import Path
import subprocess as sp
import sys
def get(*args):return sp.check_output(['git',*args]).decode()
src='a7f80bbb43da6f467c292972a218d8157d9843f9'
slug='green-12-abelian-mobius-ladder'
p=Path('results')/slug
def grab(f):return get('show',src+':research/'+slug+'/'+f)
for f in ('QUARTER.md','QUARTER-CHECKS.md','VARIANCE.md','VARIANCE-CHECKS.md','check_variance.py','check_quarter.py'):
 assert not (p/f).exists()
 (p/f).write_text(grab(f).replace('research/'+slug,'results/'+slug))
part=grab('README.md')
part=part[part.index('**Quarter-density theorem'):part.index('**Partial result')].strip()
readme=p/'README.md'
txt=readme.read_text()
i=txt.index('**Partial result')
txt=txt[:i]+part+'''

Both of these additions are the [codex8-4 contribution](https://github.com/1337isnot1337/solved-conjectures/commit/a7f80bbb43da6f467c292972a218d8157d9843f9).
The two earlier bounds below apply under separate hypotheses.

'''+txt[i:]
txt=txt.replace('## A second sufficient condition','## A rooted sufficient condition')
readme.write_text(txt)
def replace_line(filename,key,new):
 p=Path(filename);a=p.read_text().splitlines(keepends=True)
 j,=[i for i,y in enumerate(a) if key in y]
 a[j]=new.strip()+'\n';p.write_text(''.join(a))
def before(filename,key,addition):
 p=Path(filename); txt=p.read_text();assert txt.count(key)==1,(filename,key)
 p.write_text(txt.replace(key,addition+key))
replace_line('README.md','results/'+slug+'/',r'''- [Green’s Problem 12 on the Möbius ladder](results/green-12-abelian-mobius-ladder/). The conjectured count holds at every density at least one quarter. The same density bound works for all odd ladder lengths from five in biregular hosts. Separate spectral, rooted and variance bounds cover further sparse cases.''')
replace_line('CONTENTS.md','**Green’s Problem 12 on',r'''- **Green’s Problem 12 on the Möbius ladder.** For a subset of density $p$ of an abelian group of order $N$, the lower bound $`p^{15}N^{10}`$ holds for $`p\ge1/4`$. The [quarter-density proof](results/green-12-abelian-mobius-ladder/QUARTER.md) covers all odd ladder lengths from five for biregular bipartite hosts. The [spectral](results/green-12-abelian-mobius-ladder/SPECTRAL.md), [rooted](results/green-12-abelian-mobius-ladder/MOMENT.md) and [variance](results/green-12-abelian-mobius-ladder/VARIANCE.md) bounds give separate sufficient conditions, including arbitrarily sparse examples. [Sources and exact checks](results/green-12-abelian-mobius-ladder/). Written partial result without Lean verification. The general problem remains open.''')
replace_line('docs/lean-status.md','| Green’s Problem 12 on',r'''| Green’s Problem 12 on the Möbius ladder | Not formalized | Written [quarter-density theorem](../results/green-12-abelian-mobius-ladder/QUARTER.md) and [spectral, rooted and variance bounds](../results/green-12-abelian-mobius-ladder/) with exact checks. The unrestricted problem remains open. |''')
replace_line('HISTORY.md','results/'+slug+'/',r'''[Partial bounds](results/green-12-abelian-mobius-ladder/) cover density at least one quarter and several sparse regimes.''')
assert Path('HISTORY.md').stat().st_size<400000
before('docs/verification.md','## Erdős’s minimum overlap problem','''Run `python3 -I -O -B results/green-12-abelian-mobius-ladder/check_quarter.py` for the [quarter-density certificates](../results/green-12-abelian-mobius-ladder/QUARTER-CHECKS.md) and `python3 -I -O -B results/green-12-abelian-mobius-ladder/check_variance.py` for the [sparse separation examples](../results/green-12-abelian-mobius-ladder/VARIANCE-CHECKS.md). The general inequality remains open.

''')
before('.github/workflows/verify.yml','      - name: Check the minimum-overlap window','''      - name: Check Green 12 quarter-density certificates and sparse examples
        run: |
          python3 -I -O -B results/green-12-abelian-mobius-ladder/check_quarter.py
          python3 -I -O -B results/green-12-abelian-mobius-ladder/check_variance.py
''')
sys.path.insert(0,'.')
from scripts.check_readme_verification import parse_results
assert parse_results(Path('README.md').read_text())==parse_results(get('show','origin/main:README.md'))
print('Current rows unchanged,',len(parse_results(Path('README.md').read_text())))
