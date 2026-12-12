from itertools import combinations,permutations
from math import prod,comb,gcd
from collections import Counter
S=(2,3,5,7,11,13,17,19)
E=(4,2,1,2,3,1,1,2)
N=prod(q**e for q,e in zip(S,E))
count=hits=0
for p,e in zip(S,E):
 a=N//p**e
 for j in range(1,9):
  m=p**j;M=a%m
  for q in S:
   if p==q:continue
   u=a//q%m
   assert u>0 and u==M*pow(q,-1,m)%m
   if u**4*p < m**4:
    hits+=1
    vals=[v for v in range(q) if v**4*p < q**4 and (M+v*m)%q==0]
    assert vals==[(u*q-M)//m]
   count+=1
print("single congruences, hits",count,hits)
for r in (3,5):
 paths=Counter();c=0
 for perm in permutations(S):
  # s=1 reserved test, R=2, h=1, fixed part before two draws,
  # partition uniformly, pick a distinguished member per half
  p,*a=perm;e=E[S.index(p)]
  rem=(r if r<=4 else 7-r)-2
  part=a[:rem];a=a[rem:]
  x,y=a[0],a[len(a)//2]; z=x*y
  if r<=4:
   T=set(part+[x,y]);base=N//prod(part);sign=-1
  else:
   T=set(S)-set(part+[p,x,y]);base=N//prod(S)*prod(part)*p;sign=1
  m=N//prod(T)
  paths[p,tuple(sorted(T))]+=1
  for j in (1,2,5):
   assert (m//p**e)%p**j==(base//p**e*pow(z,sign,p**j))%p**j
   c+=1
 assert len(paths)==comb(len(S),r)*(len(S)-r) and len(set(paths.values()))==1
 print(r,"tests and deletion sets, multiplicity, residue checks",len(paths),next(iter(paths.values())),c)
# small failures of simple transfer
for n in [900,20806,1225,2310,9009,30030]:
 def D(n):
  z=1;d=1
  for k in range(1,n//2+1):
   z=z*(n-k+1)//k
   if k>=2:d=max(d,n//gcd(n,z))
  return d
 vals=[(p,D(n//p)) for p in S if n%p==0]
 print(n,D(n),vals)
