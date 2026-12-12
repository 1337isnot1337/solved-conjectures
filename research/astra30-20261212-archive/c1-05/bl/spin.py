import itertools, random, numpy as np
from functools import cache
@cache
def data(n):
 m=n//2;mask=(1<<n)-1
 C=[a for a in range(mask+1) if a.bit_count()==m]
 D=[a for a in range(mask+1) if a.bit_count()==m-1]
 A=np.array([[not (s&t^t) for s in C] for t in D],dtype=float)
 return mask,C,A
def calc(n,H,info=False):
 n+=n%2
 mask,C,A=data(n)
 valid=[j for j,s in enumerate(C) if all(0<(s&t)<t for t in H)]
 M=A[:,valid]
 if info:
  print('support',len(valid),'rows:',np.unique(M.sum(axis=1),return_counts=True))
  return len(valid)-np.linalg.matrix_rank(M)
 if not valid:return -1
 b=M.T@M
 try:
  if np.linalg.cholesky(b).diagonal().min()>1e-5: return 0
 except np.linalg.LinAlgError:pass
 return len(valid)-np.linalg.matrix_rank(b)
def nice(H):
 return ','.join(''.join(chr(i+97) for i in range(25) if a>>i&1) for a in H)
def rigid(n):
 import collections
 pos=[a for a in range(3,1<<n) if 2<=a.bit_count()<=(n//2+1)]
 count=collections.Counter();hs=set()
 for x in range(500):
  allowed=set(pos)
  if x%5:allowed={a for a in allowed if a.bit_count()>=3}
  H=[]
  while allowed:
   a=random.choice(tuple(allowed))
   H.append(a)
   allowed={b for b in allowed if (a&b).bit_count()!=1 and a&b not in (a,b)}
  h=tuple(sorted(H))
  if h in hs:continue
  hs.add(h)
  d=calc(n,h);count[d]+=1
  if d<=0:
   print('ZERO',n,nice(h),calc(n,h,1));break
 print(n,count,flush=True)
def read(s):
 return [sum(1<<(ord(c)-97) for c in word) for word in s.split(',')]
if __name__=='__main__':
 for n,H in [(7,'abc,defg,bcde,bcfg,acdf,aceg,abdg,abef'),(5,'abc,abd,abe,acde,bcde')]:
  print(H,calc(n,read(H),True))
 for n in range(5,11):
  rigid(n)
