from mask import *
import resource
r=int(sys.argv[1])
for bits in list(map(int,sys.argv[2:])):
    I=[i for i in range(1,r) if bits&(1<<(i-1))]
    print(r,bits,I,resource.getrusage(resource.RUSAGE_SELF).ru_utime,flush=True)
    s,pts,b,H,w=setup(r,I)
    if 1 in I:
        a=b[1]
        for k in range(3,r+1):
            s.add(2*H-a-sum(b[:k])>=1)
            if k-1 not in I:break
            a=z.If(a<=b[k-1],a,b[k-1])
    report(s,pts,b,H,w)
