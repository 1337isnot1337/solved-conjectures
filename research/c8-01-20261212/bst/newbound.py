from math import *
def emp(n,m,theta=1):
 a=n/(m*theta);z=m/(n-m+1);H=1;C=[1.]+[0.]*m
 s=0;sum0=0;v=1;terms=[]
 for u in range(1,m+1):
  if u>1:
   t=a/u
   H*=1+t
   for j in range(u,m+1):
    C[j]+=C[j-u]*t
  v*= (m-u+1)/(n-m+1)
  # exponential loss
  r=min(1,(m-u)/(theta*m));B=exp(theta*m*(1-r))*(r**(m-u))
  part=v*B*H*sum(C[:u+1])
  s+=(u+1)*part;sum0+=part;terms.append(part)
 return s,sum0,terms
def Dodd(N):
 d=[1]+[0]*N
 for j in range(1,N+1,2):
  for i in range(N,j-1,-1):d[i]+=d[i-j]
 return d
def edge(n,m,D):
 q=D[:n+1];rho=0;r=1
 for i in range(1,m+1):
  cur=0;old=q[n]
  for j in range(n+1):cur,q[j]=cur+q[j],cur
  r=min(r,q[n]/comb(n,i)) if i>1 else q[n]/comb(n,i)
  rho=max(rho,old/q[n])
 err=(1-rho)**(-2)/prod(1-2*rho**(j-1)-rho**(2*j-1) for j in range(2,32))-1
 return r,rho,err
if __name__=='__main__':
 D=Dodd(3000)
 for n,m in [(70,9),(100,10),(150,11),(170,12),(200,12),(220,13),(250,14),(300,15),(400,18),(500,20),(700,24),(1000,30),(1500,36),(2000,44),(3000,54)]:
  s0,s1,terms=emp(n,m);main,rho,err=edge(n,m,D)
  print(n,m,*(f'{k:.4g}' for k in (main,rho,err,(1-err)*main,s0,s1, max(terms),terms.index(max(terms))+1)))
