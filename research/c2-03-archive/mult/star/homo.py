from mask import *
from itertools import product as prod

def terms(r,inc):
    for p in range(2,r+1):
        tests=[]
        for j in range(p,r+1):
            options=[]
            for k in range(p):
                lo=0 if k==0 else j-p+k
                active=tuple(x for x in inc if lo<=x<j)
                if active: options.append((k,active))
            tests.append(options)
        for cover in prod(*tests):
            req=[set() for _ in range(p)]
            for k,A in cover:
                for y in req[k:]:y.add(A)
            yield p,tuple(tuple(sorted(x)) for x in req)

def homo(s,r,inc,H,b):
    vals={}
    for p,req in set(terms(r,inc)):
        left=0
        for q in req:
            if q not in vals:
                if not q:vals[q]=0
                else:
                    k=sum(b[i] for i in q[0])
                    for A in q[1:]:
                        u=sum(b[i] for i in A)
                        k=z.If(k<=u,k,u)
                    vals[q]=H-k
            left+=vals[q]
        s.add(left>=1)

if __name__=="__main__":
    r=int(sys.argv[1])
    for bits in range(1,1<<(r-1)):
        if len(sys.argv)>2 and bits not in list(map(int,sys.argv[2:])):continue
        included=[i for i in range(1,r) if bits&(1<<(i-1))]
        print(r,bits,included,end=' ',flush=True)
        s,pts,b,H,w=setup(r,included)
        homo(s,r,included,H,b)
        report(s,pts,b,H,w)
