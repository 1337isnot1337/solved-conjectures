from pairs import *
data=np.loadtxt('assign.txt')
assert len(T)==len(data)
perm5=[next(i for i,p in enumerate(perms)if p[j]==5) for j in C]
b=np.zeros(len(T)+1)
b[data[:,0].astype(int)]=data[:,-1]
L=b[V]
def allow(h):
 u=A[perm5[h]]
 return L[u,:][:,u]
M=sum((1<<j)*(allow(j)>0)for j in C)
np.savez('relation.npz',M=M,R=R,A=A,L=L,perm5=perm5,live=live)
if __name__=='__main__':
 print('total',len(T),'possible',(b>0).sum(),'near identical',((b>=0)&(b<.01)).sum())
 for t,(F,m)in enumerate(orbits()):
  i=idx[F];X=M[i,live];row=R[live]
  print(t,m,'self',M[i,i],'neighbors',(X>0).sum(),(X==63).sum(), 'allowed',' '.join(str(sum((X>0)&(row==q))) for q in sorted(set(row))))
  if not M[i,i]:print('NO SELF',*map(digits,F))
 print('complementary bound')
 for h in range(11):
  z=data[data[:,5]==h,-1];print(h,len(z),(z>0).sum(),np.round(np.percentile(z[z>0],[0,25,100]),4)if np.any(z>0)else [])

