from collections import Counter
from pathlib import Path
import hashlib, sys
sys.path.insert(0,'k51')
from verify_51 import cover
rows=[tuple(map(int,line.split())) for line in Path('k51/boxes.txt').read_text().splitlines()]
cover(rows)
bands=sorted({r[:2] for r in rows})
expected=Counter([r[2:-2]+(r[-1]-r[-2],)for r in rows])
print("cover",len(bands),len(rows),sum(b-a+1 for a,b in bands))
minrow=min(rows,key=lambda r:r[-1]-r[-2])
print(minrow,minrow[-1]-minrow[-2])
assert minrow[-1]-minrow[-2]==1909240 and 1909240*1700000000>3220*10**12
assert len(bands)==12 and len(rows)==len(expected)==187
for name in ['verify_51.py','boxes.txt','planes.json.gz']:
 b=Path('k51',name).read_bytes()
 assert b==Path('cli',name).read_bytes(),name
 print(name,hashlib.sha256(b).hexdigest())
for f in sys.argv[1:]:
 log=Path(f).read_text().splitlines()
 checked=Counter([tuple(map(int,l.split()))for l in log if l and l[0].isdigit()])
 assert not checked-expected
 print(f,len(checked),len(expected-checked),'remaining',log[-1][:75] if log else '')
 if len(checked)==len(expected):
  assert log[-1].startswith(('ALL OK','Verified bands'))
  assert checked==expected
  print('MATCHED',f)
for i in [0,len(rows)//2,len(rows)-1]:
 try:cover(rows[:i]+rows[i+1:])
 except ValueError as error:print("correctly rejected deleted row",i,str(error)[:55])
 else: print("redundant row",i)

