from math import sqrt,comb
import numpy as np, sys
X2,X3,X4,L0=map(float,sys.argv[1:5])
V2,V3=list(map(float,sys.argv[5:7])) if len(sys.argv)>=7 else (0.,0.)
X=[0,1,X2,X3,X4,1.];V=[0,0,V2,V3,float(sys.argv[7]) if len(sys.argv)>7 else 0.,0];H=[1.-x-y for x,y in zip(X,V)]
def g(a,b,d):
 z=comb(a,2)*(5-a)*comb(b,2)*(5-b)
 return d*sqrt(X[a]*X[b]/(a*b)) + (((a-d)*(b-d)*d+comb(d,2)*(5-a-b+d))*sqrt(V[a]*V[b]/z) if z else 0.)
def L(a,b,d):
 if a==2:
  return L0 if b==2 else 1-L0 if b==3 and d==1 else 1
 if a==3:return (b-d)/2
 if a==4:return b-d
 return 1
def R(a,b,d,p):
 y=g(a,b,d)
 return np.maximum(0,(p-5/14*np.minimum(2*p,1)-y*np.maximum(p,2*p-(2-sqrt(2)))))/sqrt(H[a]*H[b]*L(a,b,d)*L(b,a,d))
def A(a,b,d):return (1-g(a,b,d))/sqrt(H[a]*H[b])
def listing():
 p=np.array([.5,.55,.585787,.65,.75,.9,1])
 for a in range(2,5):
  for b in range(a,5):
   for d in range(max(1,a+b-5),min(a,b)+1):
    if a==b==d:continue
    if g(a,b,d)<.454569:
     print(a,b,d,'g',round(g(a,b,d),4),'A',round(A(a,b,d),4),'R',np.round(R(a,b,d,p),4))
    else:print(a,b,d,'g',round(g(a,b,d),4),'A',round(A(a,b,d),4))
if __name__=='__main__':listing()
