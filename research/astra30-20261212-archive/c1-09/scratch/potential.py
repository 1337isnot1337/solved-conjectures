from collections import deque
from mat import masks

def pot(n,E,strict=0):
 l=1<<n
 M=(l-1); fit=[0]*l
 for e in E:
  sub=M^e
  while True:
   fit[sub|e]|=e
   if not sub:break
   sub=(sub-1)&(M^e)
 D=[0]*l;prev=[-1]*l;sc=l+1 if strict else 1
 q=deque(range(l));has=set(q)
 while q:
  x=q.popleft();has.remove(x)
  for i in range(n):
   b=1<<i;y=x^b
   h=(1 if y&b else -1)
   a=(fit[x|y]&b)!=0;c=fit[M^(x&y)]&b
   cost=h*sc if a else -h*sc if c else -sc+strict
   if D[y]<D[x]+cost:
    D[y]=D[x]+cost;prev[y]=x
    if D[y]>2*n*sc:
     seen=set()
     while x not in seen:seen.add(x);x=prev[x]
     cyc=[x];y=prev[x]
     while y!=x:
      cyc.append(y);y=prev[y]
     return cyc[::-1]
    if y not in has:
     has.add(y);q.append(y)
 return []
if __name__=='__main__':
 L=masks('abc ade afg bdf beg cdg cef')
 E=[127^l for l in L]
 for t in [E,E+L[:1]]:
  print(t,pot(7,t),pot(7,t,1))
