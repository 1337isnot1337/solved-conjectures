from mask import *
def extra(s,r,I,b,H):
    if 1 in I and 2 in I:
        s.add(2*H-2*b[1]-b[2]>=1)
        if r>=5 and 3 in I:
            s.add(z.Or(2*H-b[1]-sum(b[:4])>=1,2*H-b[2]-sum(b[:4])>=1))
            s.add(3*H-3*sum(b[:3])-b[3]>=1)
            s.add(3*H-2*sum(b[:4])-b[2]>=1)
if __name__=="__main__":
    r=int(sys.argv[1])
    for bits in range(1,1<<(r-1)):
        if len(sys.argv)>2 and bits not in list(map(int,sys.argv[2:])):continue
        I=[i for i in range(1,r) if bits&(1<<(i-1))]
        print(r,bits,I,end=' ',flush=True)
        s,pts,b,H,w=setup(r,I)
        extra(s,r,I,b,H)
        report(s,pts,b,H,w)
