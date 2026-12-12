import itertools as I, numpy as np
from scipy.optimize import linprog
H=range(5)
E=list(I.combinations(H,2))[1:]
P=[(i,j) for i,j in I.combinations(range(9),2) if not set(E[i])&set(E[j])]
N=np.array([[v in e for e in E] for v in H],int)
M=np.array([[i in p for p in P] for i in range(9)],int)
R=[(k,a,b,E.index(tuple(sorted((a,b))))) for k,(i,j) in enumerate(P) for a in E[i] for b in E[j] if set((a,b))!={0,1}]
D=np.array([[k==l for k,a,b,e in R] for l in range(len(P))],int)
T=np.array([[e==i for k,a,b,e in R] for i in range(9)],int)
S=np.array([[int(P[k][0]==i and a==u)+int(P[k][1]==i and b==u) for k,a,b,e in R] for i,(u,v) in enumerate(E)])
A=np.vstack([D,T,S])
def lp(d,prt=False):
 w=M@d; rhs=np.hstack([d,w/2,w/2])
 r=linprog(rhs,A_ub=-A.T,b_ub=np.zeros(A.shape[1]),bounds=(-1,1),method='highs')
 if r.fun < -1.e-6 and prt:print('bad',d.round(3),round(r.fun,4),r.x.round(3))
 return r.fun,r.x
bases=[]
for B in I.combinations(range(12),9):
 B=list(B)
 if abs(np.linalg.det(M[:,B]))>.5:
  C=np.zeros((12,9));C[B]=np.linalg.inv(M[:,B]);bases.append(C)
bases=np.array(bases)
def test(w,prt=False):
 ds=np.unique(bases@w,axis=0);ds=ds[(ds>=-1.e-7).all(axis=1)]
 if prt:print('weights',w,'degree',N@w,'extreme pairings',len(ds))
 rec=[]
 for d in ds:
  z,y=lp(d,prt)
  if z< -1.e-6:rec.append((z,d,y))
 return sorted(rec,key=lambda q:q[0])
if __name__=='__main__':
 print(E, [(E[i],E[j]) for i,j in P],len(bases),np.linalg.matrix_rank(A),A.shape)
 for w in ([4]*6+[2]*3,[3,3,2,3,3,2,0,2,2],[1]*9,[4,4,4,4,4,4,0,0,0],[3,3,4,3,3,4,2,1,1]):
  r=test(np.array(w),True);print('fails',len(r))
