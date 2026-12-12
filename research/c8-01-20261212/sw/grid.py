from itertools import product
from math import isqrt
def parts(a,attachment='leaf',mixed=True):
 t=a-(attachment=='leaf')
 H=[1,-1]
 V=list(product(H,H,range(-t+2*mixed,t+1-2*mixed,2),H if t!=a else [0]))
 maps=[]
 for b in range(1,a+1):
  root=isqrt(b)
  for u in ([root,-root] if root*root==b else [0]):
   D={}
   for i,(c,z,y,w) in enumerate(V):
    if t==a:l,r=c,y+(b-a)*z
    else:l,r=c+(b-a)*z,y+(b+1-a)*w
    k=l*u+r if u else (l,r)
    D[k]=D.get(k,0)|(1<<i)
   maps.append((u or f'r{b}',list(D.values())))
 return V,maps
def cover(M,D):
 if not M:return []
 if sum(max((V&M).bit_count() for V in U) for _,U in D)<M.bit_count():return None
 if not D:return None
 p=M&-M
 for i,(b,U) in enumerate(D):
  v=next(V for V in U if V&p)
  c=cover(M&~v,D[:i]+D[i+1:])
  if c!=None:return [b]+c
 return None
if __name__=='__main__':
 for a in range(2,18):
  for ty in ['leaf','center']:
   V,D=parts(a,ty)
   cap=[max(v.bit_count() for v in N) for k,N in D] if V else []
   sol=cover((1<<len(V))-1,D)
   print(a,ty,len(V),sum(cap),sol,cap if sol else "")
