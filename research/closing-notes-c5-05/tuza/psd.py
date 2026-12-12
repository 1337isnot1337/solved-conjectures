from base import *
def build_mats(n,k):
 X=pats(n); roots=pats(k)
 pp=[]
 for t in combinations(range(n),k):
  rest=[i for i in range(n) if i not in t]
  pp.append((idx(t),[tuple(pos(j,i) for j in t) for i in rest]))
 @cache
 def orient(h):
  m=rooted(h,k)
  return roots.index(m),[(p,c) for p in permutations(range(k)) for c in C if colors(pts(h,idx(p)),c)==m]
 @cache
 def tp(h,a,b):
  i,q=orient(h)
  return i,Counter((colors(pts(a,p),c),colors(pts(b,p),c)) for p,c in q)
 K=[Counter() for r in roots]; L=[{} for r in roots]
 for j,g in enumerate(X):
  for s,ext in pp:
   h=pts(g,s)
   for e,f in combinations(ext,2):
    i,U=tp(h,pts(g,e),pts(g,f))
    for (a,b),m in U.items():
     u=L[i].setdefault(a,len(L[i]));v=L[i].setdefault(b,len(L[i]));K[i][u,v,j]+=m;K[i][v,u,j]+=m
 mats=[]
 for F,Q in zip(L,K):
  d=len(F)
  r,c,z=zip(*[(u*d+v,j,m) for (u,v,j),m in Q.items()])
  B=sp.csr_matrix((z,(r,c)),shape=(d*d,len(X)),dtype=float)
  mats.append((list(F),B))
 return mats
def blocks(n,k):
 f=Path('B%d%d.pkl'%(n,k))
 if f.exists():return pickle.loads(f.read_bytes())
 B=build_mats(n,k);f.write_bytes(pickle.dumps(B))
 return B
if __name__=='__main__':
 n=int(sys.argv[1]);X,A,R,M=getbase(n);stamp('base',A.shape,A.nnz)
 for k in range(2,n-1):
  B=blocks(n,k);stamp(k,[len(l) for l,b in B],sum(b.nnz for l,b in B))
 if '--sdp' in sys.argv:
  import cvxpy as cp
  x=cp.Variable(len(X),nonneg=True)
  c=cp.Parameter(len(X))
  constraints=[A@x==0,cp.sum(x)==1]
  for k in range(2,n-1):
   for f,b in blocks(n,k):
    B=cp.reshape(b@x,(len(f),len(f)),order='C')
    constraints += [B >> 0]
  p=cp.Problem(cp.Maximize(c@x),constraints)
  for i in [1,6,0,7,4]:
   c.value=M[i]
   v=p.solve(solver='CLARABEL',verbose=False)
   stamp('res',i,p.status,v,(M@x.value/comb(n,3)).round(6))
   if '--one' in sys.argv:break
