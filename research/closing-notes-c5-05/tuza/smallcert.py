from comm import *
from itertools import combinations_with_replacement
X,L,R,M=getbase(4)
z=np.ones(len(X))
F=pats(3)
c5=lambda a:''.join(map(str,a))
def normal(g):return min(colors(g,c) for c in C)
def matrix(positions):
 v={};rng=range(4);perms=list(permutations(rng))
 for i,g in enumerate(X):
  for p in perms:
   h=normal(pts(g,[pos(p[a],p[b]) for a,b in positions]))
   if h not in v:v[h]=np.zeros(len(X))
   v[h][i]+=1
 return v
def differences(A):
 T={}
 for h,b in A.items():
  a=h[-2:];t=h[:-2]+a[::-1];r=normal(t)
  if h<r:
   T[h]=b-A.get(r,0)
 return {k:v for k,v in T.items() if np.any(v)}
U=differences(matrix([(0,1),(0,2),(1,2),(0,3),(1,3)]))
D=differences(matrix([(0,2),(1,2),(0,3),(1,3)]))
def dual(A):
 a=sp.csr_matrix(A)
 D=sp.hstack((a.T,-a.T))
 s=opt.linprog(np.ones(2*a.shape[0]),A_ub=-D,b_ub=-z,bounds=(0,None),method='highs')
 if s.x is None:return None
 return (s.x[:a.shape[0]]-s.x[a.shape[0]:])
def test(Q,detail=False):
 A=sp.vstack((L,np.vstack(list(Q.values()))))
 u=dual(A)
 if u is None:return False
 print('cert',len(Q),'size',sum(abs(u)>1e-8),'commvals',sum(abs(u[L.shape[0]:])>1e-8),'sum',sum(abs(u)), 'min',min(A.T@u),flush=True)
 if detail:
  print([(c5(a),round(float(x),5))for a,x in zip(Q,u[L.shape[0]:]) if abs(x)>1e-8])
 return True
if __name__=='__main__':
 print('lens',len(U),len(D))
 test(U,True);test(D,True)
 for Q in (D,U):
  print('Q',len(Q))
  sections=[(0,1),(0,3),(0,4),(3,4)]
  for m in range(1,5):
   for h in combinations(sections,m):
    J={r:a for r,a in Q.items() if min(normal(r[-2:]),normal(r[-2:][::-1]))in h}
    if J and test(J):print(h)
