from glue import *
from chains import f
lines=open('pattern.log').read().splitlines()
for a in lines:
 if 'best' not in a:
    x=tuple(map(int,a.split()))
    n=(len(x)-1).bit_length()+1
    h=f(x,n)
    print(len(x),n,len(h),h[0],flush=True)
