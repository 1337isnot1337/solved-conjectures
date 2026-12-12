from base import *
import sys
import plainfast as u
def audit(x):
 R=lambda e:float(x[:D]@lin(e))
 p=R(E(0,1))
 A=np.array([np.sum(u.w*0)])
 v=x[D:]
 def cycle(n):
  g=np.zeros(len(u.G),np.int8)+1
  for i in range(n):g*=u.E(i,(i+1)%n)
  return u.lin(g)@v/p**n
 def walk(n):
  if n==0:return 1.
  w=2*(Z(0)==Z(n))-1
  for i in range(n):w*=E(i,i+1)
  return R(w)/p**n
 eig=np.array([0.,0.]+[cycle(k)-1 for k in range(2,9)])
 w=R((1-2*Z(1)))
 m=np.array([walk(k)-w for k in range(6)])
 print("p",p,'w',w)
 print("traces",eig.round(8));print('f',m.round(8))
 for data,d in [(eig[2:],3),(m,3),(eig[2:6]-m[2:6],2)]:
  H=np.array([[data[i+j] for i in range(d)] for j in range(d)])
  Y=np.array([[data[i+j+1] for i in range(d)] for j in range(d)])
  import scipy.linalg as la
  if np.min(la.eigvalsh(H))<=0:print('viol',la.eigvalsh(H));continue
  roots=la.eigvalsh(Y,H)
  wgt=la.solve(np.power(roots[None,:],np.arange(d)[:,None]),data[:d])
  print('roots',roots,'weights',wgt,'mult',wgt/roots**2)
 print('eig g4',np.linalg.eigvalsh([[eig[i+j+2] for i in range(4)] for j in range(4)]))
 np.savez('spec'+sys.argv[1][:3]+'.npz',t=eig,m=m,w=w)
 return eig,m
if __name__=='__main__':
 for k in sys.argv[1:]:audit(np.load(k))
