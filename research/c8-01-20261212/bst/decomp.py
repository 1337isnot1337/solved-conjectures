from skew import *
@cache
def mat(v):
 if not v:return {():1}
 h=Counter()
 for a in parts(v[0]):
  for b,m in mat(v[1:]).items():
   h[tuple(sorted(a+b,reverse=True))]+=m
 return h
def dec(l):
 n=sum(l);b=Counter(counts(l,(0,)*len(l),n))
 c={}
 for m in parts(n):
  t=b[m]
  if not t:continue
  c[m]=t
  for a,h in mat(m).items():b[a]-=h*t
 return c
if __name__=='__main__':
 for k in range(1,7):
  for n in range(2*k+1,17):
   c=dec((n-k,)+(1,)*k)
   print(n,k,len(c),min(c.values()),[(m,t) for m,t in c.items() if t<0][:2])
   if n==2*k+1:print(c)
