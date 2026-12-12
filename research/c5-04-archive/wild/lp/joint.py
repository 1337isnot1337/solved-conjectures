from l import *
from itertools import permutations
W=read('jointp')
def setup_joint(cls,nv):
 idx0=nv
 # p for each of k=0,1,2 five-variable own pattern, no 4-moment gap in k=3
 eq=[];ie=[]
 for mask in range(32):
  if W[0][mask]!=-1:continue
  row={nv:24}
  for i,(z,rep) in enumerate(cls):
   c=0
   for a,b,c1,d in permutations(range(4)):
    q=0
    for j,t in enumerate((1<<a,1<<b,1<<(4+((a^b)-1)),1<<c1,1<<(4+((a^c1)-1)))):
     if rep&t:q|=1<<j
    if q&mask==mask:c+=1
   if c:row[N+i]=-c
  eq.append((row,0))
 for k in range(3):
  W[k][-1]=idx0+k
  for mask in range(32):
   row=Counter()
   for i in range(32):
    if i&mask==mask:row[W[k][i]]-=(-1)**((i^mask).bit_count())
   ie.append((row,0))
 return eq,ie
def jointgrams(x,cp):
 GG=[]
 for who in range(2):
  for d in range(4):
   co=[sum(math.comb(3-d,j-d)*math.comb(9-j-d,3-j)*math.comb(j,k)*(-1)**(j-k) for j in range(max(k,d),4)) for k in range(4)]
   row=[]
   for i in range(4):
    for j in range(4):
     mask=(i<<1)+(j<<3)
     r=Counter()
     for k,v in enumerate(co):
      r[W[k][mask|1]]+=v*(1 if who else -1)
      if not who:r[W[k][mask]]+=v
     row.append((r,0))
   a=mat(row,x.shape[0])[0]
   sz=4
   if d: a=a[[i for i in range(16) if i>=4 and i%4]];sz=3
   GG.append(cp.reshape(a@x,(sz,sz),order='C')>>0)
 return GG
