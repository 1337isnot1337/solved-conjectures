from pathlib import Path
import sys,subprocess
sys.path.insert(0,'scripts')
from check_readme_verification import parse_results
root='results/wild-number-complete-graphs'
old='15, 21, 22, 27, 28, 33, 34, 39 and 40'
new='15, 21, 22, 27, 28, 33 and 34'
q=f'{root}/order-39'
orig={}
def edit(file,changes):
 p=Path(file)
 t=p.read_text()
 orig[file]=t
 for a,b,num in changes:
  assert t.count(a)==num,(file,a,t.count(a))
  t=t.replace(a,b)
 p.write_text(t)
edit('README.md',[(old,new,1),(f'({root}/order-37/), [43–44]',f'({root}/order-37/), [39–40]({q}/), [43–44]',1),('some orders below 41.','seven orders below 35.',1)])
assert parse_results(orig['README.md'])==parse_results(Path('README.md').read_text())==parse_results(subprocess.check_output(['git','show','origin/main:README.md'],text=True))
print('all ranked pairs identical',len(parse_results(orig['README.md'])))
title=('wild-number conjecture with nine orders remaining','wild-number conjecture with seven orders remaining',1)
edit('CONTENTS.md',[(old,new,2),(f'({root}/order-37/) · [43–44]',f'({root}/order-37/) · [39–40]({q}/) · [43–44]',1),('31, 32, 37, 38, 43, 44, 45, 46, 51 and 52','31, 32, 37, 38, 39, 40, 43, 44, 45, 46, 51 and 52',1),('The [seven-point calculation](results/wild-number',f'The [nine-point energy bound]({q}/) proves the sharp value 26 at orders 39 and 40, completing the range from 35 onward. The [seven-point calculation](results/wild-number',1)])
edit('HISTORY.md',[(old,new,1),('Wild numbers at fourteen further orders','Wild numbers at sixteen further orders',1),('give the conjectured value for every order from 41','give the conjectured value for every order from 35',1),('The [singleton repair theorem](results/wild-number',f'The [nine-point calculation]({q}/) gives the sharp value 26 at orders 39 and 40. Its [checker]({q}/verify_39.py) combines a lower bound on the energy of the witness counts with an upper bound from one and two marked triples over 385 rooted cycle types.\n\nThe [singleton repair theorem](results/wild-number',1)])
edit('docs/lean-status.md',[title,('cover the other orders from 41 on','cover the other orders from 35 on',1),('[Orders 43 and 44](../results/wild-number',f'[Orders 39 and 40](../{q}/) have a computer-assisted proof with an exact [checker](../{q}/verify_39.py) and no independent review. [Orders 43 and 44](../results/wild-number',1)])
edit('scripts/build_site.py',[title])
marker='## Wild number of complete graphs at orders 43 and 44'
ticks=chr(96)*3
guide=f"""## Wild number of complete graphs at orders 39 and 40

Use the same pinned wild-number checkout as for 37 and 38. This run also needs GCC with C++20 and its undefined-behaviour sanitizer runtime, about 1 GiB of memory and several minutes of CPU time.

{ticks}sh
python3 {q}/verify_39.py wild-number
{ticks}

The [checker](../{q}/verify_39.py) rebuilds the [frame inequalities](../{q}/frames.md) and the [marked-triple sums](../{q}/marks.md) using integers and rationals. It checks all 385 rooted cycle types and 256,985 triple orbits. The [audit](../{q}/audit.md) gives the exact coefficient gaps and source information.

"""
edit('docs/verification.md',[(marker,guide+marker,1)])
marker='      - name: Check the four wild-number subdivision certificates'
edit('.github/workflows/verify.yml',[(marker,f'      - name: Check the wild-number energy bound at orders 39 and 40\n        run: python3 {q}/verify_39.py "$RUNNER_TEMP/wild-number"\n'+marker,1)])
edit(root+'/README.md',[(old,new,1),('with nine orders remaining','with seven orders remaining',1),('31, 32, 37, 38, 43, 44','31, 32, 37, 38, 39, 40, 43, 44',1),('every order from 41 on','every order from 35 on',1),('the seven pairs of consecutive orders','the eight pairs of consecutive orders',1),('[Orders 43 and 44](order-43/)', '[Orders 39 and 40](order-39/) · [Order-39 audit](order-39/audit.md) · [Orders 43 and 44](order-43/)',1),('**Orders 43 and 44.**','**Orders 39 and 40.** The [proof](order-39/) gives the sharp value 26. If no partition wins, the [frame inequalities](order-39/frames.md) force more variation between points than the [marked-triple estimate](order-39/marks.md) allows. The [checker](order-39/verify_39.py) covers all 385 rooted cycle types. This computer-assisted proof has no independent review. See the [audit](order-39/audit.md).\n\n**Orders 43 and 44.**',1)])
