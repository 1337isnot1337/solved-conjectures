"""Rooted partial ternary DFAs. Normalize 0 and number the reachable states by BFS."""
from itertools import product
from collections import Counter
from exact_dfa import check
from functools import cache
import time,sys

def transitions(n):
    table=[0]
    def gen(pos,high):
        if pos==3*n:
            if high==n-1:yield tuple(zip(table[::3],table[1::3],table[2::3]))
            return
        if pos//3>high:return
        for d in range(-1,min(n-1,high+1)+1):
            table.append(d);yield from gen(pos+1,max(d,high));table.pop()
    yield from gen(1,0)

def minima(rows,accept):
    n=len(rows)
    cls=[int(i in accept) for i in range(n+1)]
    allrows=rows+((-1,-1,-1),)
    while True:
        v=[(cls[i],*(cls[j] for j in row)) for i,row in enumerate(allrows)]
        label={a:i for i,a in enumerate(dict.fromkeys(v))}
        final=[label[a] for a in v]
        if len(set(final))==len(set(cls)):return len(set(cls))==n+1
        cls=final

def compute(rows,accept,N):
    states=[0]*N;value=1
    for k in range(1,N):
        q=states[k//3];s=-1 if q<0 else rows[q][k%3]
        states[k]=s
        if s in accept:value|=1<<k
    return value

def certify(value,N):
    # Recover which of the first N missing integers have no ordered cover there.
    a=[i for i in range(N) if value>>i&1];covered=set()
    for x in a:
        for y in a:
            if y>x and 2*y-x<N:covered.add(2*y-x)
    return [x for x in range(N) if not value>>x&1 and x not in covered]

def screen(n):
    cnt=Counter();examples=set();ts=time.monotonic()
    for rows in transitions(n):
        bit=[0]*n;positions=[0]*170;bit[0]=1
        for i in range(1,len(positions)):
            q=positions[i//3];d=-1 if q<0 else rows[q][i%3];positions[i]=d
            if d>=0:bit[d]|=1<<i
        for bits in range(1,1<<n,2):
            accept=tuple(i for i in range(n) if bits>>i&1)
            B=sum(bit[i] for i in accept)
            if any(B&(B>>d)&(B>>(2*d)) for d in range(1,85)):
                cnt['progression in prefix']+=1;continue
            if not minima(rows,accept):continue
            oc,nodes=check(rows,accept,cap=30000);cnt[oc]+=1
            if oc=='finite omissions, three-free':
                mask=compute(rows,accept,1536);holes=tuple(certify(mask,1536))
                h=max(holes,default=-1);witness=0
                for b in range(2,384):
                    if not mask>>b&1 or 3*b<=h:continue
                    D=mask% (1<<b)
                    if mask% (1<<(4*b)) == D | (D<<b) | (D<<(3*b)):
                        witness=b;break
                print('Stanley',rows,accept,'small omissions',holes,'four-block width',witness,flush=True)
            if oc=='state limit':print('limit',rows,accept,nodes,flush=True)
    print('live states',n,'totals',cnt,'seconds',time.monotonic()-ts,flush=True)
if __name__=='__main__':
    for i in sys.argv[1:]:screen(int(i))
