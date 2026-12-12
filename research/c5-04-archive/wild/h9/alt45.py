import sys, json,gzip, subprocess,pickle,numpy as np
sys.path.insert(0,'exact')
from pairs import *
from levels import certificate
from cut_transfer import rooted
from joint_transfers import supports
from pathlib import Path
er,forms=certificate(45,24,json.load(gzip.open('high24.json.gz')))
forms.pop(('success',))
constant,den,w=contributions(forms)
def parts(n,a=2):
 if not n:yield ()
 for i in range(a,n+1):
  for t in parts(n-i,i):yield (i,)+t
types=list(rooted(23))
ref={(r,)+t for r in range(2,24)for t in parts(23-r)}
assert len(types)==len(ref) and ref==set(types)
inputs=''.join(f'{len(t)} '+' '.join(map(str,t))+'\n'for t in types)
raw=subprocess.check_output(['./alt45'],input=inputs.encode())
a3=range(3,43,3)
keys=[(a,b,k) for a in a3 for b in a3 for k in range(max(0,a+b-45),min(a,b)+1)]
ks=set(keys)
assert set(w)<=ks
x=np.frombuffer(raw,dtype=np.int64).reshape(len(types),-1)
assert x.shape==(len(types),len(keys))
print('rows',x.shape,len(w))
# separate state implementation, comparison at integer weighted cost
t=Path('exact/pairs.py').read_text().replace("cost = common + F", "tallies.append(value)\n        cost = common + F")
tallies=[]
exec(t)
_,bs=cycle_prices(forms)
for i,row in enumerate(x):
 c=sum(int(u)*w[k]for k,u in zip(keys,row))
 assert c==tallies[i],(types[i],c,tallies[i])
print('agreements',len(types),len(keys),[(r, float(q[0]))for r,q in bs.items()])
