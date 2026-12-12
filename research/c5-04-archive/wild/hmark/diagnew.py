from dBon import *
@cache
def coeff(beta=0.,dmax=.12):
 c=Cases(2,2)
 V=c.view(3,0);G=c.view(3,3)
 n=39;W=741;N=9139;M=7140
 w=np.ones(11);w[0]-=beta
 K=w@get(c,False)@w
 co=np.zeros(3)
 H=dict(zip(G,K[1+len(V):]))
 for m,T in enumerate(V):
  x,_=c.blades(T)
  r=bool(x&2);d=any(((x>>j)&3)==3 for j in range(2,40,2))
  keys=[p for p in c.entries(3,3)if c.blades(p)[0]==x]
  # use canon because D can split blocks into a new orbit
  keys=[p for p in c.entries(3,3)if c.canon(c.blades(p)[0])==T]
  a=[];cols={};P=[]
  for p in keys:
   u,v=c.blades(p)
   a.append((u==v,int(c.forced(v))))
   for f in c.delete(p):
    i=cols.setdefault(f,len(cols))
    P.append((len(a)-1,i,c.depth(p)/c.depth(f)))
  B=np.zeros((len(cols),len(keys)))
  for i,j,k in P:B[j,i]+=k
  for g in range(1,4):
   nu=g if r and d else (3-g if r or d else n-6+g)
   if not nu or g==1:continue
   bounds=[(g,g)if same else (z,3.)for same,z in a]
   y=np.array([H.get(k,0.)*c.depth(k)/c.depth(T)for k in keys])
   nvar=len(keys)
   e=np.array([c.depth(k)/c.depth(T)for k in keys])
   A=np.block([[-2*np.eye(nvar),3*np.eye(nvar)],[np.zeros(nvar),e]])
   b=np.r_[np.zeros(nvar),max(2,dmax*W)]
   terms=np.r_[2*y,-y]
   res=linprog(1e7*terms,A_ub=A,b_ub=b,A_eq=np.hstack([B,B*0]),b_eq=np.full(len(B),3.),bounds=bounds+[(g-1,g-1)if same else (0.,2.)for same,z in a],method='highs-ds',options={'threads':1})
   if not res.success:raise ValueError((T,res.message))
   co[g-1]+=-W*nu*10/N*.5*9/M*(terms@res.x)*(g-1)
 return co
def dupper(delta,rho,a=1,bon=True,weights=None,dmax=None):
 w=coeff(0 if weights is None else 1-weights[0],delta if dmax==None else dmax)
 from dBon import dupper as do
 _,v=do(delta,rho,weights=weights)
 return vect(delta,rho)@(v+w),v+w
if __name__=='__main__':print(coeff())
