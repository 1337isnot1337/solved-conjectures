from problem import *
j=np.arange(N)
a=np.fromfile('graph.dual')
b=2000./np.bincount(X.ravel(),minlength=n)
a*=6/b[X].sum(axis=1);a/=a.sum()
print("adj err", np.linalg.norm(proj(adj(a))), max(abs(proj(adj(a)))))
print("mass",a@cp,np.bincount(cp,weights=a),np.bincount(cp,weights=a>0))
z=np.hstack([Z[X[:,0]],F[U[:,0]]%6]).astype(np.uint8)
T=[(i,j,k) for k in range(6)for j in range(k)for i in range(j)]
def col(i,j):return z[:,max(i,j)*(max(i,j)-1)//2+min(i,j)]
r=np.array([(1<<col(i,j))|(1<<col(i,k))|(1<<col(j,k)) for i,j,k in T])
r=np.where(np.array([i.bit_count()==3 for i in range(64)])[r],r,0)
print('rainbow count',np.bincount((r!=0).sum(axis=0),weights=a).round(5))
print('distinct colors',np.bincount(z.max(axis=1),weights=a).round(5))
p=np.bincount(X.ravel(),weights=np.repeat(a,6),minlength=n)
print('K5 parents',sum(p>0),'cp positive distinct parents',len(np.unique(X[(cp>0)&(a>0)])))
for i in (a*(cp>0)).argsort()[-12:]:
 print(i,round(a[i]*1e6,2),''.join(map(str,z[i])),(r[:,i]>0).sum(),cp[i])
