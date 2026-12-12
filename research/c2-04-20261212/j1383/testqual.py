from hess import *
G=triples(2)
L=LT
def vec(h):
 d=[sum(i in e for e in h) for i in range(6)]
 return d,[9-4*d[i]-2*d[(i+3)%6] for i in range(6)]
def r(i,j,m=0):
 g,_=vec(L[i])
 _,u=vec(L[j])
 v=sum(a*b for a,b in zip(g,u))
 assert v%2==0
 return v//2-3*m
def negs():
 for i,j,l,w in cases():
  a,b,c=r(i,i),r(j,j),r(i,j,len(l))
  if c<0 and a*b<c*c:yield i,j,l,a,b,c,w
def weights(a,b,c):
 return [(1,1),(1,2),(2,1),(1,3),(3,1)]
def score(w,x):return sum(x[a]*x[b]*x[c] for a,b,c in w)
if __name__=='__main__':
 from numer import optimize
 import numpy as np
 D=Counter()
 ctr=0
 for i,j,l,a,b,c,w in negs():
  val,x=optimize(3,w,b=4,steps=350)
  D[round(val,8)]+=1
  if val<1.0005 and ctr<15:print(i,j,l,a,b,c,val,x,flush=True);ctr+=1
 print(sum(D.values()),D)
