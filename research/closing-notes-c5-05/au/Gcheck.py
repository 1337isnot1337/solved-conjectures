import numpy as np
def mats(a,x=1,step=.16,width=30):
 z=np.arange(-width,width,step);s=np.exp(z)*np.sqrt(x)
 A=s**a;B=A[:,None];h=s[:,None];X=x**a;c=np.cos(np.pi*a);j=np.sin(np.pi*a)
 d=A-B;D=d*d+4*A*B*j*j
 mu=j/np.pi*A/((s+1)*(s+x))*s*step
 T=((A+B)*(A*B+X)-2*c*(1+X)*A*B)/D
 with np.errstate(divide='ignore',invalid='ignore'):
  ratio=(s-h)/d
 np.fill_diagonal(ratio,s/(a*A))
 G=-.5*(s+h)+ratio*(T-.5*(A+B))
 n=(x*X-1)/(x-1) if x!=1 else 1+a
 m=(X-1)/(x-1) if x!=1 else a
 U=G*np.outer(np.sqrt(mu/s),np.sqrt(mu/s))
 return s,mu,U,n,m
if __name__=='__main__':
 for a in [.001,.03,.1,.25,.4,.5,.6,.8,.999]:
  for x in [1,100]:
   s,mu,U,n,m=mats(a,x)
   e=np.linalg.eigvalsh(U)
   v=np.sqrt(mu*s)
   KK=np.outer(v,v)+n*np.eye(len(s)); K2=U-m*np.eye(len(s))
   f=np.linalg.eigvalsh(KK+np.sqrt(x)*K2)
   print(a,x,' '.join('%.4g'%k for k in [n/np.sqrt(x),m,e.min(),e.max(),abs(U).sum(axis=0).max(),np.max((abs(U)@v)/v),np.max(abs((U@v)/v)),f[0]]))
