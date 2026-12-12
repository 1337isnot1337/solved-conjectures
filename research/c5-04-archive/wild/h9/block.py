from cov9 import *
from itertools import combinations
import re
def blockers():
 V=sorted(sum(1<<i for i in q) for q in combinations(range(9),3))
 I=np.array([[(x&y).bit_count()for y in V]for x in V])
 source=(f/'../BlockerCatalog.lean').read_text().split('def families : List Nat :=',1)[1].split(']',1)[0]
 u=list(map(lambda x:int(x,16),re.findall('0x[0-9a-f]+',source)))
 X=np.array([[int(z>>k&1)for k in range(84)]for z in u]).astype(float)
 E=[]
 for i in range(4):
  U=np.array([[comb(x,i)for x in row]for row in I],float)
  if i: U=U-sum(E)@U
  U=U/comb(9-2*i,3-i)
  assert np.max(abs(U@U-U))<1e-10
  E.append(U)
 E=np.array(E)
 norms=np.sum(X*(X@E),axis=2).T
 return I,X,E,norms
I,X,E,G=blockers()
def moments(n):
 types,U,C,M=cov(n);t=(n-H)//3
 A=np.array([[float(u[0,I[0]==j][0])for j in range(4)]for u in E])
 cost=84**2*M@A.T
 assert np.min(cost)>-1e-5
 v=np.zeros(len(U));v[:t+1]=1.
 return types,U,C,M,cost,v
def display(n):
 types,U,C,M,cost,v=moments(n)
 t=(n-H)//3
 print('n',n,'base',U@v,'min',cost.min(axis=0),'max',cost.max(axis=0))
 for i in {0,types.index(((n+1)//2,)),int(np.argmax(cost[:,1]))}:
  c=C[i];schur=v@c@v-(v@c)[t+1:]@np.linalg.solve(c[t+1:,t+1:],(v@c)[t+1:])
  print('typ',types[i],'var',v@c@v,'schur',schur,'cost',cost[i])
 if n!=45:return
 for b in sorted(set(X.sum(axis=1))):
  a=G[X.sum(axis=1)==b]
  print(int(b),len(a),np.round(a.min(axis=0),2),np.round(a.max(axis=0),2),np.round(a[:,1:].sum(axis=1).min(),2))
if __name__=='__main__':
 for a in sys.argv[1:]:display(int(a))

