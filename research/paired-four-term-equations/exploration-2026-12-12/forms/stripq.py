import numpy as np
from math import sqrt
def local(q,x):
 a,b,c,d,k=x
 T=np.eye(q)*(2-a+b*.5)-np.eye(q,q,1)-np.eye(q,q,-1)
 E=np.eye(q)[:,[0,-1]];two=np.eye(2)
 A=np.block([[T-c*(E@E.T),-E],[-E.T,two*((4+2*k)/d)]])
 B=np.block([[-np.eye(q)*b*.25,np.zeros((q,2))],[E.T,-two*(k/d)]])
 return A,B
def split(A,B,eps=1e-7,depth=8):
 R=L=M=A-eps*np.eye(len(A))
 C=B
 for _ in range(depth):
  z=np.linalg.inv(R+L-M)
  L,R,C=L-C@z@C.T,R-C.T@z@C,-C@z@C
 return (A+R-L)*.5
def pair(l,x,cushion=0):
 m=l+1
 a,b,c,d,k=x
 tau=4/d;nu=1/c+k/d
 delta=(sqrt(tau*tau+4*tau*nu)-tau)*.5
 def z(q):
  A,B=local(q,x)
  P=split(A,B)
  K=np.block([[P,B],[B.T,A-P]])
  val=np.linalg.eigvalsh(K)[0]
  for _ in range(cushion):
   pass
  Q=A-P
  for _ in range(cushion):
   P,Q=A-B@np.linalg.solve(P,B.T),A-B.T@np.linalg.solve(Q,B)
  return P,Q,val
 # boundary segment with extra untouched generic columns:
 # left delivers P at its last retained vertex plus full A and B for inserted
 # resulting left Schur A-B.T (P)^-1 B. Right delivers Q plus full A-B Q^-1 B.T
 def z(q):
  A,B=local(q,x)
  P=split(A,B)
  Q=A-P
  val=np.linalg.eigvalsh(np.block([[P,B],[B.T,Q]]))[0]
  for _ in range(cushion):P,Q=A-B.T@np.linalg.solve(P,B),A-B@np.linalg.solve(Q,B.T)
  return P,Q,val
 L,R,j=z(l);M,N,t=z(m)
 def seam(q,s,D,F,f):
  i=q+f;h=1-f
  B=np.zeros((q+2,s+2))
  B[max(0,q-s):q,max(0,s-q):s]=-np.eye(l)*b/4
  B[q+h,(s-1)*h]=1
  B[q+h,s+h]=-k/d
  T=np.block([[D,B],[B.T,F]])
  T[i,i]+=delta-k/d
  y=np.zeros(len(T));y[q+2+f*(s-1)]=1;y[q+2+s+f]=-k/d
  T-=np.outer(y,y)/(tau+k/d+delta)
  return np.linalg.eigvalsh(T)[0]
 return [j,t,seam(l,m,L,N,0),seam(m,l,M,R,1)]
if __name__=='__main__':
 import re
 for ln in open('cellq.log'):
  w=ln.split();l=int(w[0]);r=float(w[1])
  x=list(map(float,ln.split('[')[1].split(']')[0].split()))
  print(l,r,'0',np.round(pair(l,x),6),'4',np.round(pair(l,x,4),6),flush=True)
