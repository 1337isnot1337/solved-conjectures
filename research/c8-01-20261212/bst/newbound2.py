from newbound import *
from derange import counts
def combi(n,m,T,theta=1):
 a=n/(m*theta);H=1;C=[1.]+[0.]*m
 s=0;sum0=0;v=1;terms=[]
 for u in range(1,m+1):
  if u>1:
   t=a/u
   H*=1+t
   for j in range(u,m+1):
    C[j]+=C[j-u]*t
  v*= (m-u+1)/(n-m+1)
  r=min(1,(m-u)/(theta*m));B=exp(theta*m*(1-r))*(r**(m-u))
  part=v*B*H*sum(C[:u+1])
  extra=v*(u*T[u])
  s+=extra;sum0+=part;terms.append(extra)
 return s,sum0,terms
def makeT(M):
 a=counts(M*2)
 return [sum(sum(row[:u+1]) for row in a[:2*u]) for u in range(M+1)]
if __name__=='__main__':
 T=makeT(35); D=Dodd(1000)
 for n,m in [(120,11),(140,11),(150,11),(155,11),(160,12),(165,12),(170,12),(180,12),(190,12),(200,12),(220,13),(250,14),(300,15),(400,18),(500,20),(700,24),(1000,30)]:
  s0,s1,terms=combi(n,m,T);main,rho,err=edge(n,m,D)
  print(n,m,*(f'{k:.4g}' for k in (main,rho,err,(1-err)*main,s0,s1,(1-err)*main-s0-s1,min(edge(n,i,D)[0]*(1-edge(n,i,D)[2])-sum(combi(n,i,T)[:2]) for i in range(1,m+1)))))
