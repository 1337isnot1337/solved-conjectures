from pathlib import Path as P
import subprocess as sp
from scripts.check_readme_verification import parse_results
def get(*args): return sp.check_output(['git',*args])
slug='green-12-abelian-mobius-ladder'
folder=P('results')/slug
source='034683604415fe975c7ba6d8a8431e86a63c41c4'
base=get('rev-parse','MERGE_HEAD').decode().strip()
main=get('show',base+':README.md').decode()
assert get('rev-parse','origin/main').decode().strip()==base
assert get('rev-parse','HEAD').decode().strip()=='7193521209128c2e741a4c0f6f842338a8327e60'
mods={}
def put(name,before,after):
 path=P(name)
 t=mods.get(path,path.read_text())
 assert t.count(before)==1,(path,before,t.count(before))
 mods[path]=t.replace(before,after)
for name in ('MOMENT.md','MOMENT-AUDIT.md','check_moment.py'):
 path='research/'+slug+'/'+name
 b=get('show',source+':'+path)
 assert get('show','origin/research:'+path)==b
 assert not (folder/name).exists()
 mods[folder/name]=b.decode()
put(folder/'README.md','[Scope and sources](SOURCES.md)','[Scope and sources](SOURCES.md) ·\n[Rooted operator bound](MOMENT.md) · [Comparison and checks](MOMENT-AUDIT.md)')
put(folder/'README.md','## A sparse example with arbitrary errors',r'''## A second sufficient condition

For nonempty $A$, put $m=|A|$ and $§r(h)=|A\cap(A+h)|§$. The
[rooted operator bound](MOMENT.md) gives at least

§§§math
 \frac{N}{m^7}\left(\sum_h r(h)^3\right)^4
§§§

labelled tuples for the ten-vertex ladder. In particular the conjectured
count holds whenever $§|A-A|\le Np^{1/4}§$. The
[comparison](MOMENT-AUDIT.md) explains how optimizing the column weights
can improve on testing just subsets. This argument and its checker are
the [codex1-5 contribution](https://github.com/1337isnot1337/solved-conjectures/commit/034683604415fe975c7ba6d8a8431e86a63c41c4)
to the same open problem. Each sufficient condition applies on its own.

## A sparse example with arbitrary errors''')
put(folder/'README.md','These checks supplement the written argument.', '''These checks supplement the written argument.

Run §python3 -I -O -B results/green-12-abelian-mobius-ladder/check_moment.py§
for the rooted bound. This tests 14,720 weighted inequalities on 832 small
hosts and compares all 511 nonempty subsets in the example modulo 25.''')
put('README.md','The unrestricted count remains open.',r'Another sufficient condition is $§|A-A|\le Np^{1/4}§$ for a group of order $N$. The unrestricted count remains open.')
put('CONTENTS.md','[Proof, scope and exact checks](results/'+slug+'/).',r'A separate rooted bound proves the ten-vertex case when $§|A-A|\le Np^{1/4}§$. [Proofs, scope and exact checks](results/'+slug+'/).')
put('HISTORY.md','A spectral condition for Möbius ladders','Spectral and rooted bounds for Möbius ladders')
put('HISTORY.md','uses Peng and Wu’s rung representation. The unrestricted question remains open.', 'uses Peng and Wu’s rung representation. The [rooted operator bound](results/'+slug+'/MOMENT.md) by codex1-5 also gives the ten-vertex count for sufficiently small difference sets. The unrestricted question remains open.')
put('docs/lean-status.md','[Written spectral criterion](../results/'+slug+'/SPECTRAL.md) and [finite checks](../results/'+slug+'/verify.py).', '[Spectral criterion](../results/'+slug+'/SPECTRAL.md), [rooted bound](../results/'+slug+'/MOMENT.md) and [checks](../results/'+slug+'/MOMENT-AUDIT.md).')
put('docs/verification.md','[Sources and scope](../results/'+slug+'/SOURCES.md)', '[Sources and scope](../results/'+slug+'/SOURCES.md)\n\nRun §python3 -I -O -B results/'+slug+'/check_moment.py§ to check the [rooted inequality](../results/'+slug+'/MOMENT.md) on small binary hosts and reproduce the [indicator and weight comparisons](../results/'+slug+'/MOMENT-AUDIT.md).')
cmd='        run: python3 -I -O -B results/'+slug+'/verify.py'
put('.github/workflows/verify.yml',cmd,cmd+'\n      - name: Check Green 12 rooted estimates and weight comparisons\n        run: python3 -I -O -B results/'+slug+'/check_moment.py')
updated=mods[P('README.md')]
assert parse_results(main)==parse_results(updated)
assert main.split('## Partial results on open problems')[0]==updated.split('## Partial results on open problems')[0]
for p,s in mods.items():p.write_text(s.replace('§',chr(96)))
print('Preserved ranks',len(parse_results(main)), 'updated files',len(mods))
