from psd import *
def commut(n=4):
 X,A,R,M=getbase(n)
 L=set()
 def normal(g):
  return min(colors(g,c) for c in C)
 @cache
 def w(g):
  r=Counter(normal(pts(g,idx(p)[:3]+(idx(p)[3],idx(p)[4]))) for p in permutations(range(4)))
  return {k:r[k]-r[normal(k[:3]+(k[4],k[3]))] for k in set(r) | {normal(w[:3]+(w[4],w[3])) for w in r}}
 T={};I=[];J=[];D=[]
 for j,x in enumerate(X):
  for P in combinations(range(n),4):
   for k,b in w(pts(x,idx(P))).items():I.append(T.setdefault(k,len(T)));J.append(j);D.append(b)
 B=sp.csr_matrix((D,(I,J)),shape=(len(T),len(X)))
 return B
if __name__=='__main__':
 X,A,R,M=getbase(4);B=commut()
 A=sp.vstack([A,B])
 stamp('new',B.shape,'rank',np.linalg.matrix_rank(A.toarray()))
 for i in [1,6,0,7,4]:
  res=solve(M[i],A)
  stamp('plain',i,res.message,res.fun)
  if res.x is None:exit()
  print(M@res.x/4)
 import cvxpy as cp
 x=cp.Variable(len(X),nonneg=True)
 t=cp.Parameter(len(X))
 constraints=[A@x==0,cp.sum(x)==1]
 for f,b in blocks(4,2):
  z=cp.reshape(b@x,(len(f),len(f)),order='C')
  constraints.append(z >> 0)
 p=cp.Problem(cp.Maximize(t@x),constraints)
 for i in [1,6,0,7,4]:
  t.value=M[i]
  v=p.solve(solver='CLARABEL')
  stamp('res',i,p.status,v)
  if x.value is None:exit()
  print((M@x.value/4).round(5))
