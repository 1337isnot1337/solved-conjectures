from exact import *
ordr=[2,3,1,0]
m1=p[ordr];m2=nu[ordr];Adj=W[ordr][:,ordr]
prob=mk(**par,f=grid(H,pure=True))
lp,(pp,nn,tt),tr,qq,pr=prob
X=np.zeros(lp.n)
X[pp]=m1;X[nn]=m2;X[tt]=[3*m2[0],1-3*m2[0]]
print(tr,qq,Adj)
for i,(m0,n0) in enumerate([(m1,m1),(m1,m2),(m2,m2)]):
 X[pr[i][1]]=np.outer(m0,n0)*Adj;X[pr[i][0]]=np.outer(m0,n0)*(1.-Adj)
idx=pr[-1].max()+1
for l,z in enumerate(tr):
 for v in range(4):
  for mask in product(range(2),repeat=3):
   term=X[tt[l]]*np.prod([Adj[v,j] if k else (1-Adj[v,j]) for k,j in zip(mask,z)])
   if any(mask[zi] and qq[v]+qq[j]>3*b-qq[0]+1e-7 for zi,j in enumerate(z)) or any(qq[v]>qq[z[zi]]+1e-7 and mask[(zi+1)%3] and mask[(zi+2)%3] for zi in range(3)) or (0 in z and mask[z.index(0)] and v==0 and T>la+1e-7):
    assert abs(term)<1.e-8;continue
   X[idx]=term*m1[v];X[idx+1]=term*m2[v];idx+=2
print(idx,lp.n)
for j,rows in enumerate([lp.eq,lp.ub]):
 for key,row in rows.items():
  res=sum(X[i]*v for i,v in row.items())-lp.rhs[key]
  if (abs(res) if j==0 else res)>1e-8:
   print(key,res)
