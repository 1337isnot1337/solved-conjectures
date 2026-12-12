from itertools import combinations
from mat import masks
def dimension(n,E,p=1000003):
 if n%2:n+=1
 good=[x for x in range(1<<n) if x.bit_count()==n//2 and all(0<x&e<e for e in E)]
 mat={}
 for s in good:
  c={s^(1<<i):1 for i in range(n) if s>>i&1}
  while c:
   i=min(c)
   if i in mat:
    a=c[i]
    for k,v in mat[i].items():
     t=(c.get(k,0)-a*v)%p
     if t:c[k]=t
     else:c.pop(k,None)
   else:
    d=pow(c[i],-1,p);mat[i]={k:v*d%p for k,v in c.items()};break
 return len(good),len(good)-len(mat)
if __name__=='__main__':
 L=masks('abc ade afg bdf beg cdg cef')
 E=[127^l for l in L]
 for t in [E,E+L[:1]]:
  print(dimension(7,t))
