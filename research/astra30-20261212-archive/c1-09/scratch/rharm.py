from harmonic import dimension
from random import Random
r=Random(842)
for n in [8,9,10,11,12]:
 S=[i for i in range(1,2**n) if i.bit_count()>=2]
 m=100000
 for z in range({8:500,9:500,10:200,11:80,12:50}[n]):
  r.shuffle(S)
  t=r.choice([3,4,n//2,n//2+1,0])
  if t: S.sort(key=lambda a:abs(a.bit_count()-t))
  E=[]
  for x in S:
   if not any(x&y==y or (x&y).bit_count()==1 for y in E):
    E=[e for e in E if x&e!=x]+[x]
  d=dimension(n,E)[1]
  if d<m:
   print(n,z,d,sorted(E)[:36],flush=True);m=d
   if m==0:open('failed_harm'+str(n),'w').write(str(E));break
