from math import gcd,isqrt
def scan(limit,tmax):
 cnt=0; ex=0; primes=[]
 for t in range(3,tmax+1):
  m=2**t
  for u in range(m//2+1, m*73//100+1,4):
   v=m-u;c=u-v
   if c*c>=u*v:continue
   x=1
   for R in range(1,(limit-1)//2-t+1):
    x=x*2%(u*v)
    if x%v!=1 or x%u!=u-1:continue
    cnt+=1
    if R<=55: print(t,R,u,v)
    r=t+R;n=2*r+1
    w=2**r;q=w*w*2
    alpha=2*(w*c+u*v)
    if (alpha-2)%6:continue
    ex+=1
    if all(n%d for d in range(2,isqrt(n)+1)):
     if (alpha-2)%n==0:
      primes.append((n,u,v,R,t))
 print('candidates',cnt,ex,len(primes))
 print(sorted(primes)[:21])
scan(200,15)
