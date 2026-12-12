from homo import *
import resource

def extra(s,r,I,H,b):
    assert r==6
    if 3 in I and min(I)<3:
        s.add(3*H-sum(b[:4])-2*b[3]>=1)
    if 2 in I and 3 in I:
        s.add(z.Or(2*(H-b[2])>=1,2*(H-b[3])>=1))

    if 2 in I and 3 in I and 4 in I:
        P=H-b[2]-b[3]
        P=P-z.If(b[1]<=b[4],b[1],b[4])
        Q=H-b[3]-b[4]
        R=H-b[3]
        s.add(P+z.If(Q>=P,Q,P)+R>=1)

if __name__=="__main__":
    r=6
    for bits in map(int,sys.argv[1:]):
        I=[i for i in range(1,r) if bits&(1<<(i-1))]
        print(r,bits,I,resource.getrusage(resource.RUSAGE_SELF).ru_utime,flush=True)
        s,pts,b,H,w=setup(r,I)
        homo(s,r,I,H,b)
        extra(s,r,I,H,b)
        report(s,pts,b,H,w)
