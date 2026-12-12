import sys, json,gzip, subprocess,pickle,numpy as np
folder=sys.argv[1];N=int(sys.argv[2]);H=16 if N==19 else 19
sys.path.insert(0,folder)
from pairs import *
from levels import certificate
from cut_transfer import rooted
from joint_transfers import supports
from pathlib import Path
er,forms=certificate(N,H,json.load(gzip.open(f'{folder}/prices{N}.json.gz')))
forms.pop(('success',))
constant,den,w=contributions(forms,N)
def parts(n,a=2):
 if not n:yield ()
 for i in range(a,n+1):
  for t in parts(n-i,i):yield (i,)+t
types=list(rooted(N//2+1))
ref={(r,)+t for r in range(2,N//2+2)for t in parts(N//2+1-r)}
assert len(types)==len(ref) and ref==set(types)
inputs=''.join(f'{len(t)} '+' '.join(map(str,t))+'\n'for t in types)
raw=subprocess.check_output(['./altgen'],input=(str(N)+'\n'+inputs).encode())
a3=[i for i in range(3,N-2)if i%3!=2]
keys=[(a,b,k) for a in a3 for b in a3 for k in range(max(0,a+b-N),min(a,b)+1)]
ks=set(keys)
assert set(w)<=ks
x=np.frombuffer(raw,dtype=np.int64).reshape(len(types),-1)
assert x.shape==(len(types),len(keys))
print('rows',x.shape,len(w))
# separate state implementation, comparison at integer weighted cost
t=Path(folder+'/pairs.py').read_text().replace("cost = common + F", "tallies.append(value)\n        cost = common + F")
tallies=[]
exec(t)
_,bs=cycle_prices(forms,N)
for i,row in enumerate(x):
 c=sum(int(u)*w[k]for k,u in zip(keys,row))
 assert c==tallies[i],(types[i],c,tallies[i])
print('agreements',len(types),len(keys),[(r, float(q[0]))for r,q in bs.items()])
