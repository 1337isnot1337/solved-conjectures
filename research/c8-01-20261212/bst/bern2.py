from math import comb
from kshape import *
@cache
def pol(q,n):
 sg=(-1)**(sum(q)-len(q))
 if sg>0 and sum(q)>n-2:return ()
 a=[sg*comb(n-sum(q),j)*3**j for j in range(n-sum(q)+1)]
 for i in q:
  b=[comb(i,j)*2**j for j in range(i+1)]
  if sg<0:b[-1]+=1
  elif i%2==0:b[-1]-=1
  c=[0]*(len(a)+i)
  for j,t in enumerate(a):
   for k,v in enumerate(b):c[j+k]+=t*v
  a=c
 return a
def bern(n):
 X=compute(n)
 Z=[comb(n,j)*3**j for j in range(n+1)]
 best=[[F(2) for i in Z] for k in range(6)]
 for l,C in X.items():
  k=n-max(l[0],len(l))
  if l[0]<len(l):continue
  S=[0]*(n+1)
  for q,v in C.items():
   for j,w in enumerate(pol(q,n)): S[j]+=w*v
  norm=C[()]
  for j,z in enumerate(Z):
   b=min(k,5);best[b][j]=min(best[b][j],F(S[j]*3*n,norm*z*(3*n-j)))
 print(n,'per layer',*(round(float(min(row)),5) for row in best),flush=True)
 def loss(j,cap=.5):
  x=best[-1][j]
  return x-sum(2*max(0,x-row[j])*comb(n,i)*(n-i+1)/2**(n-i) for i,row in enumerate(best[:-1]))
 print('sum',*(round(float(loss(j)),4) for j in range(n+1)),flush=True)
 print('raw',min((loss(j),j) for j in range(n+1)))
 print('independent',float(min(best[-1])-sum(2*max(0,min(best[-1])-min(row))*comb(n,i)*(n-i+1)/2**(n-i) for i,row in enumerate(best[:-1]))))
if __name__=='__main__':
 for n in [20,22,24]:bern(n)
