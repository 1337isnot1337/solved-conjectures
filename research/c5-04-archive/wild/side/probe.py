from lp2 import *
import math
for h,x,t in it.product(range(7),range(5),range(3)):
 s=ncol(h,x,t)
 if min(s)<0:continue
 print(h,x,t,s,math.prod(C(n+len(v)-1,len(v)-1)for n,v in zip(s,vals)))
