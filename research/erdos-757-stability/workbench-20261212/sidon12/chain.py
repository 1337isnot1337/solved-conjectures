from wprobe import *
from functools import cache
def chain(k):
    H=TENS[0]
    c,d=1,2
    for j in range(k):
        A=TENS[0]
        z=max(degree(H))<<11
        x=z<<1
        y=1;a=2;b=4
        H=A+tuple(e<<10 for e in H)+(z|x|y,x|a|(c<<10),x|b|(d<<10))
        c,d=z,y
    return H
def calc(H):
    D=degree(H)
    e=tuple(tuple(bits(f)) for f in H)
    fi={p:sum(1<<j for j,f in enumerate(H) if f&p) for p in D}
    @cache
    def f(m):
        if not m:return 0
        return 1+min(f(m&~fi[p]) for p in e[m.bit_length()-1])
    m=(1<<len(H))-1
    t=f(m)
    return t,all(f(m^(1<<j))==t-1 for j in range(len(H))),f(m&~(fi[max(D)>>1]|fi[1]))+2
for i in range(6):
    H=chain(i);n=len(degree(H));m=len(H);t,C,Y=calc(H)
    print(i,n,m,t,'7 5 5',7*n+5*m+5-27*t,'5 3 2',5*n+3*m+2-18*t,'critical',C,'twin',twinF(H),'lin',allowed(H),'pair cost',Y)
