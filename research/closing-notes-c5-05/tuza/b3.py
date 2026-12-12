from base import *
from seed import A as OK
V=np.array([(1,0,0),(0,1,0),(0,0,1),(1,1,0),(1,-1,0),(0,1,1),(0,1,-1),(1,0,1),(1,0,-1),(1,1,1),(1,1,-1),(1,-1,1),(-1,1,1)],int)
VV={tuple(c*v):i for i,v in enumerate(V)for c in [-1,1]}
def frames(n):
 return [tuple(VV[tuple(v)]for v in V[:n,list(p)]*q) for p in permutations(range(3))for q in product(*[[1],[-1,1],[-1,1]])]
def formtri(n):
 return sorted({tuple(sorted((i,j,k)))for i,j in combinations(range(n),2)for s in [1,-1] if (k:=VV.get(tuple(V[i]+s*V[j]),99))<n})
def conf(n):
 return {tuple((i,j,k,l))for i,j in permutations(range(n),2) if (k:=VV.get(tuple(V[i]+V[j]),99))<n and(l:=VV.get(tuple(V[i]-V[j]),99))<n}
def inp(n):
 print(n,len(frames(n)),len(formtri(n)))
 for p in frames(n):print(*p)
 for p in formtri(n):print(*p)
 for p in product(range(6),repeat=3):print(int(p in OK),end=' ')
 print()
@cache
def red(h):
 if len(h)==1:return (h[0]//3*3,)
 return min(colors(h,c) for c in C)
@cache
def fc(g):
 a,b,c,d=g
 return min(red(x) for x in [(a,b,c,d),(b,a,c,d),(a,b,d,c),(b,a,d,c)])
@cache
def triangle(g):return rooted(g,3)
def arrays(n):
 return np.array([list(x) for x in Path(f'bk{n}').read_bytes().splitlines()],np.int8)-48
def fkey(U,act=None):
 D={};T={}
 for col in product(range(6),repeat=len(U)):
  k=red(col) if act is None else act(col)
  T[col]=D.setdefault(k,len(D))
 return list(D),np.array(list(T.values()),int)
def code(X,p):
 v=X[:,p[0]].astype(np.int32)
 for i in p[1:]:v=6*v+X[:,i]
 return v
def collect(X,terms,h):
 d={};T=fkey(terms[0],h)[1]
 J=np.arange(len(X))
 r=[]
 for p in terms:
  row=T[code(X,p)]
  r.append(sp.csr_matrix((np.ones(len(X)),(row,J)),shape=(T.max()+1,len(X))))
 return sum(r)
def normrows(B):
 B=B.tocsr()
 return B[np.diff(B.indptr)>0,:]
def basic(n,X):
 # every one-colour marginal of the axial form or tilted form is uniform
 A=[]
 for p in [(0,),(3,)]+([(9,)]if n>9 else []):
  Z=collect(X,[p],red)
  A.append(Z[0]-Z[1])
 # on each representative x,y,x+y,x-y and a fifth form outside, the fifth value is independent
 classes={}
 for i,j,k,l in conf(n):
  for b in range(n):
   if b in (i,j,k,l) or abs(np.linalg.det(V[[i,j,b]]))<.5:continue
   p=(i,j,k,l,b)
   r=min(tuple(f[o] for o in p)for f in frames(n))
   classes.setdefault(r,p)
 print('class',len(classes),flush=True)
 @cache
 def Q(p):
  a,b,c,d,x=p
  return min(red(z+(x,)) for z in [(a,b,c,d),(b,a,c,d),(a,b,d,c),(b,a,d,c)])
 T=np.array([Q(q)for q in product(range(6),repeat=5)])
 U=np.array([6**i for i in [4,3,2,1,0]])
 C5=sp.csr_matrix((np.ones(len(T)),(T@U,np.arange(len(T)))),shape=(len(T),len(T)))
 J=np.arange(len(X))
 for p in classes:
  b=code(X,p)
  mat=sp.csr_matrix((np.ones(len(X)),(b,J)),shape=(6**5,len(X)))
  zz=sp.kron(sp.eye(6**4),np.ones((6,6)),format='csr')
  AA=normrows(C5@(mat*6-zz@mat));A.append(AA)
  # dependence x+y and x-y symmetric across exchange and negation provided fifth form is independent
  for r in [(1,0,2,3,4),(0,1,3,2,4)]:
   t=code(X,tuple(p[i]for i in r))
   R5=np.array([red(q)for q in product(range(6),repeat=5)])@U
   diff=sp.csr_matrix((np.r_[np.ones(len(X)),-np.ones(len(X))],(np.r_[R5[b],R5[t]],np.r_[J,J])),shape=(6**5,len(X)))
   A.append(normrows(diff))
 return A
if __name__=='__main__':
 n=int(sys.argv[1])
 if len(sys.argv)>2:inp(n);exit()
 X=arrays(n);stamp('size',X.shape)
 A=basic(n,X);B=sp.vstack(A).tocsr();B.eliminate_zeros()
 stamp('eq',B.shape,B.nnz)
 res=solve(np.zeros(len(X)),B,verbose=True,time_limit=70)
 stamp('lp',res.message)
