from fcut import *
sig=.5-u
def dff(X,pr=False):
 a,d=X
 C=a+d
 M=a+1/3
 V=(1/3-2*sig)/a
 P=1+d-M;g=2-Y+6*sig
 F=C*(g+d-M)+2*sig*P-d*V*(g-a)
 if pr:print(a,d,C,V,P,g,F)
 return F+5*(max(0,C-1/3)+max(0,d-(2*M-1)))
if __name__=='__main__':
 res=differential_evolution(dff,[(1/6,1/3-2*sig),(2*sig,1/6)],seed=11); dff(res.x,True)
