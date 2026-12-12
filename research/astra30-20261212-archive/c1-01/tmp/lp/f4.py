from f3 import *
def test(X,lg=False,pr=False):
 a,d=X; C=a+d; M=a+1/3; P=1+d-M
 V=(1/3-2*sig)/a
 G=2-Y+3*(1+(1.2 if lg else 1))*sig
 F=C*(G+d-M)+2*sig*P-d*V*(G-a)
 if not lg:F=max(F,C*(G+2*d-M)+2*sig*(M-d/2)-d*.6*V**.5)
 if pr:print(a,d,C,V,P,G,F)
 return F+3*(max(0,C-1/3)+max(0,d-(2*M-1)))
if __name__=='__main__':
 for lg in [False,True]:
  res=differential_evolution(lambda X:test(X,lg),[(1/6,1/3-2*sig),(2*sig,1/6)],seed=11);test(res.x,lg,True)
