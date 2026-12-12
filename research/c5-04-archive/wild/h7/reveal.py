from pr37b import *
import inspect
r=inspect.getsource(dual).replace('if any(row):H.append(row);v.append(val)','''if any(row):
   print(len(H),val,[(a,b,r,vv)for (a,b,r),vv in zip(T,row)if vv][:4])
   H.append(row);v.append(val)''')
exec(r)
dual(37,615)
