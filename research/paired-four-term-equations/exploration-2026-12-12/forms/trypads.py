from runpy import run_path
import os
from pathlib import Path
p=Path('check_strips.py')
g=run_path(str(p))
b=Path(os.environ['W'])/'thetafit.log'
choices=[g['DATA'][6]+(80134,), (6000,"124.403","166.316","297.767","1267.697","281.436",76446)]
import re
for x in b.read_text().splitlines():
 if x.startswith("6 6 -"):
  t=[round(float(i)*10**6) for i in x.split("[")[1].split("]")[0].split()]
  if len(t)==6:
   choices.insert(0,(6000,*[str(v/1000)for v in (t[0],t[1],t[3],t[4],t[5])],t[2]))
for s in choices:
 src=p.read_text()
 src='\n'.join('    6: '+repr(s[:-1])+',' if line.startswith('    6: (6000,') else line for line in src.splitlines())+'\n'
 src=src.replace('80134, 10**6',str(s[-1])+', 10**6')
 print('trying',s,flush=True)
 w=Path(os.environ['W'])/'striptemp.py'
 w.write_text(src.replace('Path(__file__).with_name("check_integers.py")','Path("check_integers.py")'))
 z=run_path(str(w))
 for pad in (5,9,16,30):
  print('pad',pad,flush=True)
  try: print('passed',z['verify'](6,pad),flush=True)
  except ArithmeticError as ex:
   import traceback
   summary=traceback.extract_tb(ex.__traceback__)
   print('failed',[(t.name,t.lineno)for t in summary[-4:]],flush=True)
   if any(e.name=='positive_bernstein' for e in summary):break
   continue
  p.write_text(src.replace('    lengths = range','    if l == 6:\n        pad = '+str(pad)+'\n    lengths = range'))
  raise SystemExit(0)
raise ArithmeticError('all fail')
