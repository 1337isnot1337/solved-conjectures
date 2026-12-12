from cyclecover import *
from localcycle import costs
from collections import Counter

def fixed(z):
 d,c=D(z)
 if canon(z)==rays[13]:
  return [12*(1+int(x==0)) for x in z[1:]]
 if canon(z)==rays[14]:
  return [12*x for x in z[1:]]
 a=[[3*m+abs(g) for m,g in row] for row in c]
 m,s=hungarian(a)
 w=[0]*9
 for _ in range(9):
  for t in range(9):
   for j in range(9):w[t]=max(w[t],w[j]+a[s[j]][t]-a[s[j]][j])
 h=[a[s[j]][j]-w[j] for j in range(9)]
 r=[h[s.index(i)]+w[i] for i in range(9)]
 assert sum(r)==m and sum(r)<=6*sum(z[1:]),(z,canon(z),m,sum(r),sum(z[1:]),r)
 assert all(r[i]+r[j]>=2*a[i][j] for i,j in P)
 return [2*x for x in r]

def checklocal(L,p,limit=12,mx=3000000):
 SS,gg,sign=costs(L,np.array(p)/12)
 S=np.rint(SS*12).astype(int)
 assert np.min(S)>=0
 h=len(L)
 base=tuple([0]*h)
 cost={uv:tuple(S[Pc[tuple(sorted(uv))]]) for uv in I.product(range(9),repeat=2)}
 neg=lambda u,v:sign[Pc[tuple(sorted((u,v)))]]>0
 gaps={t:tuple(set(tuple(z) for z in G*12)) for t,G in gg.items()}
 path=Counter();tries=Counter();bad=[];hist=Counter()
 def walk(seq,arcs,acc,odd,flips):
  if len(bad)>=limit:return
  h,a=seq[:2];u,v=seq[-2:]
  path[len(seq)]+=1
  if sum(path.values())>mx:raise RuntimeError('too many paths')
  for w in range(h,9):
   if v!=w and (v,w)<(h,a):continue
   finish=(v,w)==(h,a)
   if finish and (not odd or len(arcs)<3):continue
   if not finish and (v,w) in arcs:
    if v!=w or u!=v or (v,w) in arcs[:-1]:continue
   b=acc if finish else tuple(x+y for x,y in zip(acc,cost[v,w]))
   g2=flips+gaps[u,v,w]
   if any(all(x<=y for x,y in zip(t,b)) for t in g2):continue
   if finish:
    tries[len(seq)-1]+=1
    # A pair of alternatives, or any three.
    g3=list(set(g2))
    s3=np.array(g3)
    if any(np.any(np.all(s3+a<=2*np.array(b),axis=1)) for a in g3):
     hist[2]+=1;continue
    if any(np.any(np.all(s3+a+b1<=3*np.array(b),axis=1)) for a,b1 in I.combinations_with_replacement(g3,2)):
     hist[3]+=1;continue
    z=linprog(np.ones(len(g2)),A_ub=np.array(g2).T,b_ub=b,A_eq=np.ones((1,len(g2))),b_eq=[1],options={'threads':1})
    if not z.success:bad.append(tuple(seq[:-1]))
    else:hist['lp']+=1
   else:walk(seq+[w],arcs+[(v,w)],b,odd^neg(v,w),g2)
 for u,v in I.combinations(range(9),2):
  walk([u,v],[(u,v)],cost[u,v],neg(u,v),())
 return sum(path.values()),max(path),sum(tries.values()),hist,bad
if __name__=='__main__':
 for k,L in enumerate(reduce_fan()):
  if not any(canon(z) in rays[13:15] for z in L):continue
  p=[fixed(z) for z in L]
  print(k,checklocal(L,p),flush=True)
