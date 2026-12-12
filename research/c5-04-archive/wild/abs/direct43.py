from itertools import combinations,chain
from random import Random
from collections import Counter
import sys,os
sys.path[:0]=["k43",os.environ['f']+'/..']
import verify_43 as proof
from cut_transfer import rooted
rng=Random(430012)
alltypes=list(rooted(22))
tests=seen=0
for ty in [alltypes[0],alltypes[-1],(2,20),(3,3,3,3,3,3,4),(4,2,2,2,2,2,2,2,2,2),*rng.sample(alltypes,5)]:
 ds=[];i=0
 for k in ty:
  ds.extend([(2*(i+j)+1,2*(i+(j+1)%k)) for j in range(k)])
  i+=k
 root=next(x for x,y in ds if y==0)
 de=[(1<<x)|(1<<y) for x,y in ds if y]
 banks={2:[(sum(edges)+(1<<root),edges)for edges in combinations(de,3)],3:[(sum(edges),edges)for edges in combinations(de,5)]}
 for e,j in chain(((1,2),(1,3)),((0,j)for j in range(2,11))):
  a=3*j+e;alpha=a%2
  for _ in range(2):
   A=sum(3<<(2*i)for i in rng.sample(range(1,22),a//2))+(3 if alpha else 0)
   h=sum((A & ((1<<x)|(1<<y))).bit_count()==2 for x,y in ds)
   mate=(A>>root)&1;last=(A>>2)&1
   for r,bank in banks.items():
    raw=Counter()
    for B,edges in bank:
     I=A&B
     l,g=divmod(I.bit_count(),3)
     if g!=e or (e and l>=min(j,r))or (not e and l<2):continue
     seps=[edge for edge in edges if (edge&A).bit_count()==1]
     if not seps:continue
     xset=(I if e else B^I)&~((1<<root)|2)
     if len(seps)==1 and (l if e else r-l):xset &=~seps[0]
     count=xset.bit_count()
     if e==0 and j-l==1:count=min(3,count)
     raw[l]+=count
    target=proof.placements(e,j,r,h,mate,last)
    assert +raw==+Counter(target),(ty,A,e,j,r,h,mate,last,raw,target)
    tests+=1;seen+=len(bank)
 print(tests,seen,flush=True)
print('all direct colour-pair checks agree')

