from f3 import *
def fx(X,pr=False):
 la,T,a,d,C=X
 r=.5+sig/la;b=u-la*(r-u);e=2*r-1
 M=a+1/3;P=1+d-M;L=3*b-1-d; A=a+2*C; V=T*T/la**2;k=la*la/T;z=C/T
 pA=(A+(V-1)*C)/T
 values=[T-la,d-e*T,C-d,2*M-1-d,1/3-A,L,k*r-L,1-L-k*(1-r)-(T-k)*z,(r*d-e*M-(P-L)*z),1-r-z-pA-C/k]
 if pr:print(X,r,b,M,L,P,A,V,k,z,pA,np.round(values,5))
 return -min(values)
res=differential_evolution(fx,[(1,4),(1,6),(.17,.31),(.024,.085),(.024,.085)],seed=123,popsize=8,maxiter=90);fx(res.x,True)
