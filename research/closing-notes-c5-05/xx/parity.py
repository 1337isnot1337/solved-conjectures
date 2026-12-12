from random import Random
from fractions import Fraction as F
def put(u, v):
 b=list(u)
 for a in v:
  for x in b:
   a=min(a,x^a)
  if a==0:return
  b.append(a)
 return b

def rows(v,p):
 n=len(v)-1
 H=[[0]*(n+1) for _ in range(2)]
 def rec(b,j,k,prod):
  if j==n:
   H[0][k]+=prod
   if put(b,v[n]):H[1][k]+=prod
   return
  rec(b,j+1,k,prod)
  a=put(b,v[j])
  if a:rec(a,j+1,k+1,prod*p[j])
 rec([],0,0,1)
 return H

def test(a,h):
 n=len(a)-1
 for k in range(1,n+1):
  l=n+1-k
  margin=k*l*2*a[k]*h[k]*h[k-1]-k*(l+1)*a[k-1]*h[k]**2-(l*(k+1)*a[k+1]*h[k-1]**2 if k<n else 0)
  if margin<0:return k,margin

def run(rng,n,t,count):
 for it in range(count):
  r=rng.randint(2,n+t)
  def draw():
   if rng.random()<.3:return rng.randint(1,(1<<r)-1)
   j=rng.randrange(r)
   return (1<<j) if rng.random()<.5 else ((1<<j)|(1<<rng.randrange(r)))
  v=[]
  for j in range(t):
   x,y=draw(),draw()
   while y==x:y=draw()
   v.append((x,y))
  v += [(draw(),) for j in range(n-t+1)]
  w=[rng.choice([1,3,12,50,1000,10000])for i in range(n)]
  a,h=rows(v,w)
  for d,o in [('forward',test(a,h)),('reverse',test(h[::-1],a[::-1]))]:
   if o:
    print('FAIL',n,t,d,o,v,w,a,h,flush=True);return False
 return True

r=Random(42)
for t in range(1,6):
 if not run(r,6,t,3500):break
 print(t,'ok',flush=True)
