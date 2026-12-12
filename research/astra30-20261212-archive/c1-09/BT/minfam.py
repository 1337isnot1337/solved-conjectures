from k3f import *
import warnings
warnings.filterwarnings('ignore')
def suborbits():
 seen=set()
 for choices in it.product([0,1,2],repeat=10):
  F=tuple(sorted(x^(63*f) for x,f in zip(masks.values(),choices) if f<2))
  if len(F)<4 or F in seen:continue
  orb={tuple(sorted(perm(x,p)for x in F))for p in perms}
  seen.update(orb)
  yield F,orb
def dual(F):
 a,b,c=np.indices((6,6,6)).reshape(3,-1)
 j=np.flatnonzero(good(F,a,b,c)&(a<=b))
 a,b,c=a[j],b[j],c[j];n=len(a)
 P=np.stack([a*6+b,b*6+a,a*6+c+36,b*6+c+36])
 B=sp.csc_matrix((np.ones(4*n),P.T.ravel(),4*np.arange(n+1)),shape=(72,n)).toarray()
 col=np.tile(np.eye(6).ravel(),2)
 A=np.hstack((B,col[:,None]))
 rhs=np.ones(72);cost=np.zeros(n+1);cost[-1]=-1
 res=linprog(cost,A_eq=A,b_eq=rhs,method='highs-ds',options={'threads':1})
 return (-res.fun if res.success else -1)
if __name__=='__main__':
 families=[];feasible=set()
 for i,(F,orb) in enumerate(suborbits()):
  a=dual(F)
  if a>1e-7:feasible.update(orb)
  families.append((F,len(orb),a))
 with open('feasible.txt','w')as f:
  for F in sorted(feasible):print(*F,file=f)
 print('n',len(families),len(feasible))
 print(co.Counter((len(F),int(a>1e-7))for F,n,a in families))
 print(co.Counter(len(F)for F in feasible))
 for i,(F,n,a)in enumerate(families):
  if a>1e-7 and not any(tuple(v for v in F if v!=t)in feasible for t in F):
   print(i,n,*map(digits,F),'limit',round(a,6))
