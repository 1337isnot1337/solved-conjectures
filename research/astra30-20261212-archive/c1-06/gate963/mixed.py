import math
def psi(t):
 if t<2:return t/2
 k=int(math.log2(t))
 return k-1+t/2**k
def val(X,b,q,cut,mode=0,mx=2000):
 g=X-b
 if g<1e-8:return 50
 s=0
 for n in range(2,mx):
   l=1/n;h=1/(n-1)
   if n>cut:
    lam=q*cut
    m=(1-2**(-lam))/(1-2**(-lam*l))
    t=(m-2*b*2**(-lam))/g; k=max(t,math.e)
    z=math.log2(k)+(t/k-1)/math.log(2)
   else:z=psi((n-2*b)/g)
   s+=(h-l)*z
 return s+.008
if __name__=='__main__':
 for X in [.6,.65,.7,.75,.8,.85,.9,.95,1.00,1.05]:
    print(X,[[round(min(val(X,b,q,h,mx=600) for h in range(2,6)),3) for b in [.0,.25,.4,.5]]for q in [1,2,3]])
