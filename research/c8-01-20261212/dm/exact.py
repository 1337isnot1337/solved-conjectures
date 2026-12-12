from math import comb,factorial
from flint import fmpz,fmpz_mat
def standard(n,e):
 return [comb(n,k)**2*comb(2*k,k)*(comb(2*(n-k),n-k) if e else 1) for k in range(n+1)]
def minor(I,J,e,mom=standard):
 m=len(I);N=sum(I)+sum(J)
 # all abs coefficients sum <= m!16^N
 h=2+4*N+factorial(m).bit_length()
 U=1<<h
 vals={}
 for n in {i+j for i in I for j in J}:
  vals[n]=sum(fmpz(x)<<(h*k) for k,x in enumerate(mom(n,e)))
 t=fmpz_mat([[vals[i+j] for j in J] for i in I]).det()
 c=[]
 for i in range(N+1):
  r=int(t%(U))
  if 2*r>=U:r-=U
  c.append(r)
  t=(t-r)>>h
 assert t==0
 return c
def shift(c,u=1):
 r=[0]*len(c)
 for k in range(len(c)-1,-1,-1):
  for j in range(len(c)-k-1,0,-1):r[j]=r[j-1]+r[j]*u
  r[0]=r[0]*u+c[k]
 return r
if __name__=='__main__':
 from math import log2
 for m in range(2,13):
  for e in [0,1]:
   d=minor(range(m),range(m),e)
   neg=[i for i,k in enumerate(d) if k<0]
   y=shift(d)
   print(m,e,next(i for i,k in enumerate(d) if k),neg[:6],len(neg),max(neg,default='-'),round(sum(abs(k) for k in d)/sum(d),5),min(y),round((sum(k*cy for k,cy in enumerate(y))/sum(y)),3),flush=True)
