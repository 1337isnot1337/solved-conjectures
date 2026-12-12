from metricbound import *
def gen_cycles(lmin=2,lmax=9,allnodes=9):
 for l in range(lmin,lmax+1):
  for nodes in I.combinations(range(allnodes),l):
   for perm in I.permutations(nodes[1:]):
    if len(perm)==1 or perm[0]<perm[-1]:yield (nodes[0],)+perm
def price(cost,cycles):
 # for cycle min = sum of half edge pair costs + 0 if preferred matching per hinge consistent, else min switching penalty
 x=np.array(E)
 aa=cost[x[:,0,None],x[:,0]]+cost[x[:,1,None],x[:,1]]
 bb=cost[x[:,0,None],x[:,1]]+cost[x[:,1,None],x[:,0]]
 f=.5*np.minimum(aa,bb);g=.5*np.abs(aa-bb);h=(aa<bb).astype(int)
 out=[]
 for cyc in cycles:
  q=list(zip(cyc,cyc[1:]+cyc[:]))
  out.append(sum(f[u,v] for u,v in q)+min(g[u,v] for u,v in q)*(sum(h[u,v] for u,v in q)%2))
 return np.array(out)
def screen(cyc,count=1000):
 w=np.ones(9)
 B=vw(cyc)
 best=-10
 for k in range(count):
  l=np.random.randint(0,5,9)
  d=dist(l)
  c=price(d,cyc)
  r=linprog(-c,A_eq=B,b_eq=w)
  val=-r.fun-sum(d[a,b] for a,b in E)
  if val>best+1e-6:
   print('gap',round(val,5),l,d.tolist(),[(cyc[i],round(v,3)) for i,v in enumerate(r.x) if v>1e-6],flush=True)
   best=val
  if val>1e-6:return
if __name__=='__main__':
 screen(list(I.combinations_with_replacement(range(9),2))+list(I.combinations_with_replacement(range(9),3)),700)
