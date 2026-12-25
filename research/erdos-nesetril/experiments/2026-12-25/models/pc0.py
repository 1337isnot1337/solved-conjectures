from preselect import *
def pair(x,y):return (min(x,y),max(x,y))
def loss(a,x,y):
 S=(a[x]|a[y])&~((1<<x)|(1<<y))
 return 5*(a[x]&a[y]).bit_count()+sum((S&a[z]).bit_count() for z in bits(S))//2
def attach(a,x,y):
 if a[x]>>y&1:return True
 if x==y or a[x].bit_count()==5 or a[y].bit_count()==5:return False
 a[x]|=1<<y;a[y]|=1<<x;return True
def possibles(a,r,z):
 if triangle(a,z):return False
 size=len(a)
 k=5-a[z].bit_count()
 existing=[x for x in range(size) if x!=z and a[x].bit_count()<5 and not(a[z]>>x&1)and not(a[z]&a[x])]
 for i in range(min(k,len(existing))+1):
  for opt in itertools.combinations(existing,i):
   b=a+[0]*(k-i+2)
   for t in (*opt,*range(size,size+k-i)):attach(b,z,t)
   if triangle(b,z):continue
   N=bits(b[z])
   can=[y for y in range(len(b))if y!=z and y not in N and (b[y]&~b[z]).bit_count()<=2]
   for X in itertools.combinations(N,3):
    if all(pair(z,y) in r or triangle(b,y)for y in X):continue
    U=sum(1<<x for x in X)
    for p in can:
     if (b[p]&~b[z]).bit_count()>1:continue
     for e in N:
      if e in X or (b[p]&~(U|(1<<e))).bit_count()>1:continue
      for q in can:
       if q==p or (b[q]&~U).bit_count()>2:continue
       c=b.copy()
       if not attach(c,p,e) or not all(attach(c,t,x) for t in (p,q)for x in X):continue
       if triangle(c,z):continue
       if not any(not triangle(c,y) and pair(z,y)not in r and loss(c,z,y)<=9 for y in X):continue
       if sum(3/(17+3*loss(c,x,y)) for x,y in r)<1.99999999:continue
       return True
 return False
def assess(a,r,d):
 r={pair(x,y):l for (x,y),l in r.items()}
 centers={x for x in range(len(a)) if x in d and possibles(a,r,x)}
 unsafe=set(centers)
 for x in centers:unsafe.update(bits(a[x]))
 unsafe.update(i for i,z in enumerate(a) if d[i]<5)
 if any(d[x]==d[y]==5 and cert(a,x,y) and x not in unsafe and y not in unsafe for x,y in r):return 'hit',centers,unsafe
 return sum(3/(17+3*l)*(1 if x in unsafe or y in unsafe else 40/41) for (x,y),l in r.items()),centers,unsafe
if __name__=='__main__':
 for w,a,r,d in sorted(calc(),key=lambda t:-t[0]):
  print(round(w,6),assess(a,r,d),flush=True)
