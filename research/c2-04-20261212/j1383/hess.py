from h2 import *
import sympy as S
LT=list(links())
A=S.zeros(6,6)
for e in triples(2):
 for u,v in combinations(e,2):
  A[u,v]=A[v,u]=A[u,v]+1
B=A.pinv()
def proj(T):
 g=S.Matrix([sum(i in t for t in T) for i in range(6)])
 return B*g
H=[proj(T) for T in LT]
def pol(t,x):return sum(S.prod(x[q] for q in e) for e in t)
def cubic(i):
 x=H[i]
 return pol(LT[i],x)-pol(triples(2),x)
def term(i,j):return (H[i].T*A*H[j])[0]
if __name__=='__main__':
 print(A)
 for i,x in enumerate(H):
  print(i,' '.join(''.join(map(str,t))for t in LT[i]),tuple(x),term(i,i),cubic(i))
