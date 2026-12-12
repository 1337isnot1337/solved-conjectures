from cs import *
import sys,random
def go(H,s,fr,alph,la=la,n=1,show=False):
 r=.5+(.5-u)/la; b=u-la*(r-u)
 f=grid(H,n=n)
 T=(3*b-(b+s*(-1-H/3))-1)/(2*r-1)*fr
 if T<la or b+s*(H-H/3)>2/3 or b+s*(-1-H/3)<0 or alph<b+s*(H-H/3)-1/3:return
 param=dict(H=H,s=s,r=r,b=b,la=la,T=T,f=f,anchor={len(f)-1:(None,alph)})
 prob=mk(**param)
 lp,(a,j,c),tr,q1,pr=prob
 X,res,res0=solve(prob,[],bounds=True)
 print('+' if res<1e-7 else '-',*[round(x,4)for x in [H,s,fr,alph,la,T]],res0.status,*[round(x,4)for x in X[[a[-1],a[0],j[0]]]],flush=True)
 if (res<1e-6 and show):
  print(np.round(np.column_stack((q1,X[a],X[j],X[j]/np.maximum(X[a],1e-9))),5))
  print([(t,round(X[v],5))for v,t in zip(c,tr) if X[v]>1e-6],flush=True)
 return X,res,res0
if __name__=='__main__':
 for i,h in enumerate([2,1,3,1.5,2.5]):
  for s1 in (.095,.115,.075,.12,.15):
   for al1 in (.30,1/3):
    go(h,s1,.87,al1)
