#!/usr/bin/env python3
from itertools import product

def elem(a,b=0):return a%7+7*(b%7)
def add(x,y):return elem(x%7+y%7,x//7+y//7)
def neg(x):return elem(-x%7,-(x//7))
def sub(x,y):return add(x,neg(y))
def mul(x,y):return elem((x%7)*(y%7)+3*(x//7)*(y//7),(x%7)*(y//7)+(x//7)*(y%7))
def compose(*args):
 z=1
 for x in args:z=mul(z,x)
 return z
I={x:next(y for y in range(1,49) if mul(x,y)==1) for x in range(1,49)}
def div(x,y):return mul(x,I[y])
def ps(*vs):
 z=[0]*max(map(len,vs))
 for v in vs:
  for i,x in enumerate(v):z[i]=add(z[i],x)
 return z
def sc(k,v):return [mul(k,x) for x in v]
def pm(v,w):
 z=[0]*(len(v)+len(w)-1)
 for i,x in enumerate(v):
  for j,y in enumerate(w):z[i+j]=add(z[i+j],mul(x,y))
 return z
def rr(cols):
 a=[list(r) for r in zip(*cols)]
 n=len(cols); k=0; piv=[]
 for i in range(n):
  v=next((j for j in range(k,len(a)) if a[j][i]),None)
  if v is None:continue
  a[k],a[v]=a[v],a[k];a[k]=sc(I[a[k][i]],a[k])
  for j in range(len(a)):
   if j!=k and a[j][i]:a[j]=ps(a[j],sc(neg(a[j][i]),a[k]))
  k+=1;piv.append(i)
 return k,a,piv
def rankJac(s,x,L,m):
 T=ps(sc(m,s),x);ell=div(L[0],s[0])
 # Derivative w.r.t. S has T derivative m*S, denominator D=1-m,
 # and L_6 derivative -ell*S_6 at coefficient 6.
 dS=ps(sc(6,pm(s,s)),sc(neg(mul(3,m)),pm(T,T)),sc(sub(1,m),pm(L,L)))
 dX=ps(sc(neg(3),pm(T,T)),sc(neg(1),pm(L,L)))
 dL=sc(2,pm(ps(s,sc(neg(1),T)),L))
 def sh(v,j):return ([0]*j+v+[0]*19)[:19]
 cols=[sh(dS,j) for j in range(1,6)]+[sh(ps(dS,sc(neg(ell),dL)),6)]
 cols+=[sh(dX,j) for j in range(1,6)]+[sh(dL,j) for j in range(1,6)]
 return rr(cols)[0]
def quad(s,x,L,w,m):
 D=sub(1,m); ell=div(L[0],s[0]); q0=mul(ell,ell)
 q1=div(add(mul(3,mul(m,m)),q0),D);q2=div(add(mul(3,m),q1),D)
 base=ps(pm(L,L),sc(neg(q0),pm(s,s)),sc(neg(q1),pm(s,x)),sc(neg(q2),pm(x,x)))
 W=[0,0,0,w,0,0,0]
 A=[pm(W,v) for v in [s,x,L,W]]
 rk,mat,piv=rr(A+[sc(neg(1),base)])
 assert rk==4 and piv==list(range(4))
 return tuple(mat[i][4] for i in range(4))
# Exact outputs of the two exhaustive verifiers, in their deterministic order.
CASES = [[0,[[1,1,3,1,3,1,1],[0,6,1,3,1,6,0],[14,7,42,0,7,42,35]]],[0,[[1,38,8,4,43,17,1],[0,22,17,2,38,29,0],[14,4,36,6,15,4,35]]],[0,[[1,17,43,4,8,38,1],[0,29,38,2,17,22,0],[14,3,41,1,20,3,35]]],[0,[[2,2,6,2,6,2,2],[0,5,2,6,2,5,0],[28,14,35,0,14,35,21]]],[0,[[2,34,37,1,16,27,2],[0,9,27,4,34,44,0],[28,6,26,2,33,6,21]]],[0,[[2,27,16,1,37,34,2],[0,44,34,4,27,9,0],[28,1,23,5,30,1,21]]],[0,[[3,4,2,4,2,4,3],[0,3,3,5,3,3,0],[42,28,28,0,21,21,7]]],[0,[[3,12,31,2,24,47,3],[0,18,9,1,44,39,0],[42,5,11,4,46,5,7]]],[0,[[3,47,24,2,31,12,3],[0,39,44,1,9,18,0],[42,2,10,3,45,2,7]]],[0,[[8,39,15,3,36,18,43],[0,12,45,1,10,47,0],[20,47,31,0,24,12,41]]],[0,[[10,34,43,6,8,27,45],[0,39,31,2,24,18,0],[48,18,30,0,23,39,13]]],[0,[[15,47,40,5,19,12,36],[0,29,8,4,43,22,0],[19,34,46,0,11,27,40]]],[2,[[1,0,2,1,5,0,6],[0,1,1,2,6,1,0],[1,4,5,0,5,3,1],[3]]],[2,[[1,0,1,1,3,0,6],[0,2,4,2,5,4,0],[1,1,6,0,3,5,1],[3]]],[2,[[1,0,4,6,6,0,6],[0,3,2,5,3,5,0],[1,5,3,0,6,1,1],[1]]],[2,[[1,0,4,1,6,0,6],[0,4,2,2,3,2,0],[1,2,3,0,6,6,1],[3]]],[2,[[1,0,1,6,3,0,6],[0,5,4,5,5,3,0],[1,6,6,0,3,2,1],[1]]],[2,[[1,0,2,6,5,0,6],[0,6,1,5,6,6,0],[1,3,5,0,5,4,1],[1]]]]
for m,parts in CASES:
 s,x,L,*w=parts
 w=w[0][0] if w else 1
 W=[0,0,0,w,0,0,0]; T=ps(sc(m,s),x)
 assert not any(ps(sc(2,pm(s,pm(s,s))),sc(neg(1),pm(T,pm(T,T))),pm(ps(s,sc(neg(1),T)),pm(L,L)),sc(4,pm(W,pm(W,W)))))
 print(m, s[0], w, rankJac(s,x,L,m),quad(s,x,L,w,m))
