from cs import *
f=grid(H,n=1)
for alph in [.25,.275,.30,.32,.33,1/3]:
 param=dict(par)
 param['anchor']={len(f)-1:(None,alph)}
 prob=mk(**param,f=f)
 lp,(a,j,c),tr,q1,pr=prob
 X,res,res0=solve(prob,[(a[-1],1)])
 if res<1e-5:
  print('upper mass',round(X[a][-2:].sum(),5),round(X[j][-2:].sum(),5))
