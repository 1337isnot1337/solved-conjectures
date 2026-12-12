from simple import *
import inspect
print(inspect.getsourcefile(lower))
for m in (530,666,400,270,600,222):
 n=37
 t=universal(n,m,222,666)
 C=SQ(n,m,3)
 C.env=lambda k:max((v for _,v in t[3*k]),default=0)/1e8 if k>0 else 1.
 p,d=lower(n,m,3,0,t,verbose=True)
 ch,k,ds=C.estimate()
 print('37 budget',m,p,d,2*p-d,'price',ch,'net',2*p-d-ch,'ds',ds,k,flush=True)
