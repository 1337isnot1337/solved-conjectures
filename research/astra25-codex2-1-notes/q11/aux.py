from g import *
def F(i,j,k):return g(*norm(i,j,k))if i%2 else g(*norm(j,i,k))
def trace(i,k):
 r=T(i,k)
 I=list(range(1+i%2,i+2*k+3,2))
 print("T",i,k,r)
 for j in I:
  s=F(i,j,k)
  h=[p for p in range(1+(i+1)%2,i,2)if F(p,j,k)==r]
  t=[a for a in range(k)if F(i,j,a)==r]
  print(j,s,('h'+str(h[0])if h else '-'),('t'+str(t[0])if t else '-'), '*'if s<r else '.',end=' ;; ')
 print()
for x in [(23,5),(16,15),(31,8),(3,2),(1,0),(7,6),(9,8)]:trace(*x)
