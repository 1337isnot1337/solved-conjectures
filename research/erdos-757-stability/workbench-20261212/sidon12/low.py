from pot import *
def cover(E):
 if not E: return [frozenset()]
 e=max(E,key=lambda f:sum(bool(f&z) for z in E))
 opt=100;sets=set()
 for x in e:
  a=cover(frozenset(z for z in E if x not in z))
  t=1+len(a[0])
  if t<opt:opt=t;sets=set()
  if t==opt:sets.update(s|{x} for s in a)
 return list(sets)
def dif(E,*v):return frozenset(e for e in E if e.isdisjoint(v))
def sparse(E):
 if len(E)<6:return True
 v=[x for x,t in de(E).items() if t==1]
 if v:return sparse(dif(E,*v))
 if len(E)+2>len(de(E)):return False
 return all(sparse(dif(E,x)) for x in de(E))
if __name__=='__main__':
 A=Counter()
 for n,m,t,H in cases11():
  if p11(n,m,t)>1 or max(de(H).values())>3:continue
  d=de(H)
  for z,b in d.items():
   if b!=1:continue
   x,y=next(e-{z} for e in H if z in e)
   sig=[]
   for u in (x,y):
    Q=dif(H,u);dd=de(Q);sig.append((d[u],len(dd)-len(Q),min(dd.values()),len(list(co(Q)))))
   A[n,m,t,tuple(sorted(sig)),twin(H)]+=1
 print(A)
