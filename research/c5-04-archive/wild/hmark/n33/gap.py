"""Condition moments on an exact number of cuts of the complete partition."""
from frame import *
from levels import inverse_norm
from itertools import permutations
import numpy as np
from collections import defaultdict
from functools import cache
import pickle
from pathlib import Path

def comp(n,m):
 if m==1:
  yield (n,)
  return
 for i in range(n+1):
  for p in comp(n-i,m-1):yield (i,*p)
@cache
def maps(k):
 return [[sum((((z^e)>>p[i])&1)<<i for i in range(k)) for z in range(2**k)] for e in range(2**k)for p in permutations(range(k))]
def types(k,m=11):
 for z in comp(m,2**k):
  if any(sum(w for j,w in enumerate(z) if j>>i&1) in (0,m)for i in range(k)):continue
  if all(z<=tuple(z[j]for j in a)for a in maps(k)):yield z
def slot(r,i,j,l):
 if j<i:return (r,j,i,l)
 return r,i,j,l

def clouds(z,k,m=11,maximum=7):
 # r open triples included with frequencies x
 goals=defaultdict(float)
 for xs in product(*(range(v+1)for v in z)):
  r=sum(xs)
  if not 2<=r<=maximum:continue
  inc=[sum(w for j,w in enumerate(xs)if j>>i&1)for i in range(k)]
  if min(inc)==0 or max(inc)==r:continue
  prob=1.
  for v,w in zip(z,xs):prob*=comb(v,w)
  prob/=comb(m,r)
  goals[r,I,I,0]+=prob
  marks=[j for j,w in enumerate(xs)for _ in range(w)]
  u=defaultdict(Counter)
  for j in range(k):
   for f in (0,1):
    a=sum(1<<i for i,b in enumerate(marks)if ((b>>j)&1)!=f)
    s=a.bit_count()
    if 2*s>r:continue
    full=sum(w for b,w in enumerate(z) if ((b>>j)&1)!=f)
    ext=full-s
    c=u[a];c["U"]+=1;c["B"]=1;c["M"]+=1-2*ext/(m-r)
    if ext==0 and s==1:c["E"]+=1;c["D"]=1
  items=[]
  for a,v in u.items():
   s=a.bit_count()
   for y,c in v.items():
    i=(3*s,y)
    goals[slot(r,I,i,0)]+=prob*c/comb(r,s)
    items.append((a,s,i,c))
  for a,s,i,c in items:
   for b,t,j,d in items:
    if i>j:continue
    l=(a&b).bit_count()
    goals[slot(r,i,j,l)]+=prob*c*d/(comb(r,s)*comb(s,l)*comb(r-s,t-l))
 return dict(goals)
def store(k):
 p=Path(f"atlas{k}.pkl")
 if p.exists():return pickle.load(p.open("rb"))
 atlas={z:clouds(z,k)for z in types(k)}
 print('atlas',k,len(atlas),flush=True)
 pickle.dump(atlas,p.open('wb'))
 return atlas

def exact(model,kmax=2):
 atl={}
 for k in range(1,kmax+1):atl.update(store(k))
 dist={z:('variable','exact',z)for z in atl}
 V={k:Form({v:F(1)})for k,v in dist.items()}
 model.ge(*V.values(),one-sum(V.values()))
 gains=defaultdict(Form)
 for z,data in atl.items():
  for key,v in data.items():gains[key][dist[z]]=v
 prev=Form();pfirst=Form();psecond=Form()
 for r in range(2,8):
  F0=model.levels[3*r]
  @cache
  def val(i,j,l=0):
   return F0.moment(i,j,3*l)-gains[slot(r,i,j,l)]
  def raw(i,j,l):
   return val(i,j,l)
  def avg(i,j):
   return integrated(r,0,(i[0]//3,i[1]),(j[0]//3,j[1]),lambda a,b,l:val(i,j,l))
  def mat(i,j,level):
   return integrated(r,level,(i[0]//3,i[1]),(j[0]//3,j[1]),lambda a,b,l:val(i,j,l))
  keys=F0.fields
  for level in range(r//2+1):
   small=[i for i in keys if admissible(r,level,(i[0]//3,i[1]))]
   model.psd(("tail",r,level),table(small,lambda i,j:mat(i,j,level)),[inverse_norm(r,i[0]//3,level)for i in small])
  total=Form({(3*i,"U"):F(comb(r,i),1+int(2*i==r)) for i in range(1,r//2+1)})
  support=Form({(a,"B"):c for (a,_),c in total.items()})
  def mix(v,w):
   return sum((a*b*avg(i,j)for i,a in v.items()for j,b in w.items()),Form())
  def mean(v):return mix(v,field(I))
  p=val(I,I);K=mean(total);sq=mix(total,total)
  j=kmax+1
  slack=total-j*field(I)
  V0=[field(I)]
  for a in F0.sizes:
   b=field((a,'B'));u=field((a,'U'))
   z=[field(I)-b,b,u-b]
   if a==3:
    z=[field(I)-b,b-field(D),u-b-field(E)+field(D),field(E)-field(D),3*field(D)-field(E)]
   if (a,'M') in keys:
    z.extend((u-field((a,'M')),u+field((a,'M'))-(2*field(E)if a==3 else Form())))
   V0.extend(z)
   model.ge(val((a,'U'),(a,'U'),a//3)-3*mean(u)+2*mean(b))
  dp,dy,dt=p-prev,K-pfirst,sq-psecond
  model.ge(dp,dy-j*dp,mean(support)-p)
  model.psd(('gain',r),[[dp,dy],[dy,dt]],[1.,1.])
  for t in range(j,j+8):
   model.ge(sq-(2*t+1)*K+t*(t+1)*p,dt-(2*t+1)*dy+t*(t+1)*dp)
  for v in V0:
   model.ge(mean(v),mix(slack,v),mix(support-field(I),v))
  for v,w in combinations_with_replacement(V0[1:],2):
   lo=min(i[0] for i in v if i[0])//3
   hi=min(i[0] for i in w if i[0])//3
   for l in range(min(lo,hi)+1):model.ge(bilinear(val,v,w,l))
  prev,pfirst,psecond=p,K,sq
  print('r',r,len(model.upper),flush=True)
if __name__=='__main__':
 print([len(list(types(k)))for k in range(1,4)])

