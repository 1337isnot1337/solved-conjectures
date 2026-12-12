from newbound import *
def gross(n,m,cut=0,tight=False):
 h=max(m,cut*sqrt(n))
 a=n/h;C=[1.]+[0.]*m
 val=0;v=1
 for u in range(1,m+1):
  if u>1:
   t=a/u; v*=1+t
   for j in range(u,m+1):C[j]+=C[j-u]*t
  v*=m/(n-m+1.)
  f=u+2 if tight else 2.72*u
  val+=v*f*(u+1)*sum(C[:u+1])
 return val*exp(h-m)
def closed(n,m,cut=.25):
 h=max(m,cut*sqrt(n));a=n/h
 z=sqrt(a)*m/(n-m+1.)
 return 3*2.72*exp(h-m)*((a+2)*z*z+2*z*(1-z))*(1-z)**(-a-3)
if __name__=='__main__':
 D=Dodd(3600)
 for n,m in [(180,12),(190,12),(200,12),(210,13),(220,13),(250,13),(280,14),(300,15),(320,16),(360,18),(400,20),(440,22),(450,25),(500,30),(550,30),(600,32),(700,34),(800,36),(1000,47),(1200,51),(1500,58),(1800,63),(2500,75),(3600,90)]:
  main,rho,err=edge(n,m,D);s=main*(1-err)-.67
  print(n,m,*(f'{k:.4g}' for k in (main,rho,err,s,gross(n,m),gross(n,m,tight=True),closed(n,m))))
