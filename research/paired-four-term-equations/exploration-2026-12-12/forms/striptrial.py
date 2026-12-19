from runpy import run_path
from pathlib import Path
from fractions import Fraction as F
src=Path('check_strips.py');s=src.read_text()
u=run_path(str(src))
data=u['DATA']; verify=u['verify']
old=data[6]
r,a,b,c,d,k=[F(x)/1000 for x in old]
g=F(91669,10**6)
for sh in [(295200,1431000),(295800,1434000),(297991,1444610),(295300,1431600)]:
 cs,ds=[F(x,1000000) for x in sh]
 try:
  print('check spectrum',sh,u['spectrum'](6,r,a,b,cs,ds,k,g),flush=True)
 except ArithmeticError: print('spectrum fail',sh,flush=True);continue
 data[6]=(*old[:3],str(sh[0]/1000),str(sh[1]/1000),old[5])
 for pad in (10,20,40):
  try:
   print('trying',sh,pad,flush=True)
   result=verify(6,pad)
   print(sh,pad,result,flush=True)
   src.write_text(s.replace('6: (6000, "125.629", "153.565", "297.991", "1444.610", "462.566"),','6: '+repr(data[6])+',').replace('    lengths = range','    if l == 6:\n        pad = '+str(pad)+'\n    lengths = range'))
   raise SystemExit(0)
  except ArithmeticError: print('fails',sh,pad,flush=True)
raise ArithmeticError('No candidates')
