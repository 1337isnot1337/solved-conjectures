from itertools import product
from functools import lru_cache
from collections import Counter
def longer(h,segments,edge):
 # contact 0..h-1; endpoint x and y pairs marked as separate ports. D dummy -1
 blocks=[(v,v) for v in range(h)]+segments+[(-1,-1)]
 # recursion on next outgoing endpoint, anchored at 0
 @lru_cache(None)
 def go(u,mask):
  if not mask:return () if edge(u,0) else None
  for i,(x,y) in enumerate(blocks):
   if mask>>i&1:
    for a,b in ((x,y),(y,x)) if x!=y else [(x,y)]:
     if edge(u,a):
      t=go(b,mask^(1<<i))
      if t!=None:return ((a,b),)+t
  return None
 return go(0,(1<<len(blocks))-2)
def gaps(h):
 z=range(h);choices=[[i for i in z if i!=j] for j in range(1,h)]
 for g in range(1,h):
  # c_i sees x_i, extra one, and y_i, extra one. c_0 universal
  sols=[]
  for X in product(*choices):
   if X[g-1]!=(g+1)%h:continue
   for Y in product(*choices):
    def edge(a,b):
     a,b=sorted((a,b))
     if a==-1:return 0<=b<h
     if a==0:return True
     if a<h:
      if b<h:return False
      if b<2*h:return b-h in (a,X[a-1])
      return b-2*h in (a,Y[a-1])
     return a<2*h and b==2*h+g and a!=h+g
    parts=[(h+j,2*h+(j+1)%h) for j in z]
    out=longer(h,parts,edge)
    if out==None:sols.append((X,Y))
  print('gap',g,len(sols),'X',Counter(t[0] for t in sols),'Y',Counter(t[1] for t in sols),flush=True)
  print(sols[:4])
if __name__=='__main__':gaps(4)
