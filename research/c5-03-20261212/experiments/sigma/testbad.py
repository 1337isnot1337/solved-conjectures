from testparam import *
def primes(x):return [i for i in range(2,x+1) if all(i%j for j in range(2,i))]
def bad(t,C,d,w=1):
 z=max(1,sum(t**(w*(p-1)) for p in primes(d+1)))
 mass=[max(0,z-sum(t**(w*(p-1)) for p in primes(d+1)))]
 for j in range(2,d+2):
  pmax=max(i for i in primes(j) if j%i==0)
  mass.append(t**(w*(j-1))-sum(t**(w*(p*j-1)) for p in primes((d+1)//j) if p>=pmax))
 assert min(mass)>-1e-7
 return -.5*log(t)+log(sum(k*exp(i*w*C/10) for i,k in enumerate(mass)))/(w*d)
if __name__=='__main__':
 for t in [.69,.695,.7,.705]:
  for C in (.25,.30,.34,.37):
   vals=[bad(t,C,d) for d in [1,3,5,6,7,8]]+[bad(t,C,d,w=1.24) for d in [2,4]]
   print(t,C,*[round(v,5) for v in vals])
 print('best')
 for C in [.268,.3,.33,.36]:
  data=[]
  for i in range(686,709,1):
   t=i/1000
   b=max(bad(t,C,d,w) for d,w in [(1,1),(3,1),(5,1),(6,1),(8,1),(2,1.24),(4,1.24)])
   for j in range(130,230,2):
    c=j/1000
    u,v,_,_=test(t,r=1/(1+t),c=c,C=C)
    data.append((max(b,u,v),t,c,b,u,v))
  print(C,min(data))
