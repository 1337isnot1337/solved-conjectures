from base import *
import sys
def matrices(x):
 R=lambda e:float(x@lin(e))
 ep=R(E(0,1))
 def z(i,j):return (E(i,j)-2*M(i,j))/ep
 def mono(i,j):return np.prod([z(0,2+k) for k in range(i)]+[z(1,5-k) for k in range(j)]+[np.ones(len(G))],axis=0)
 Z=[mono(i,j) for i in range(3) for j in range(3)]
 def gram(e):return np.array([R(e*q) for q in Z]).reshape(3,3)
 H=np.array([R(mono(i,0)) for i in range(1,4)])*ep
 return gram(1.),gram(M(0,1)),gram(E(0,1)-M(0,1)),H
def trial(n=200):
 # extreme 0≤u≤1 quadratics: (x-a)^2/(1-a)^2 and complement
 x=np.linspace(0,.5,n)
 F=np.array([[0.,0.,0.],[1.,0.,0.],[0.,1.,0.],[1.,-1.,0.]])
 for z in (x,1.-x):
  p=np.array([z**2,-2*z,1.+0.*z]).T/np.maximum(z,1.-z)[:,None]**2
  F=np.vstack([F, p,F[1]-p])
 return F
def stat(x):
 Q,B,C,H=matrices(x)
 print('M',B.round(5),'C',C.round(5),'H',H.round(5))
 F=trial()
 def choose(a,b,c,d):
  z=((F@a)*F).sum(1)+F@b
  for i in np.argsort(z)[:1]:
   f=F[i];print(c,z[i],f.round(6),'mass',f@Q[:,0], 'w',f@(B+C)@f,'miss',f@B@f,'cross',f@C@f,'field',f@H)
 choose(.08*Q-C,H,'remainder',0)
 choose(B-C,H,'flip',0)
 for v in [np.array([1,-2.,1]),np.array([1,-1.,0])]:
  print('lower',v@(.08*Q-C)@v+v@H)
if __name__=='__main__':
 for t in sys.argv[1:]:print(t);stat(np.load(t)[:D])
