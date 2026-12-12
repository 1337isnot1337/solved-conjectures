from collections import Counter
from math import factorial
from itertools import combinations
import sys

def mat(n,s):
    a=[0]*n
    for (i,j),b in zip(combinations(range(n),2),s):
        u,v=(i,j) if b=='1' else (j,i)
        a[u]|=1<<v
    return a

def dp(n,a):
    f=[1]
    for m in range(1,1<<n):
        t=m
        x=0
        while t:
            l=t&-t
            x+=f[m^l]<<((m&a[l.bit_length()-1]).bit_count()*W)
            t-=l
        f.append(x)
    return f

def valid(x,N):
    t=x&(Q-1)
    for j in range(N//2):
        x>>=W
        k=x&(Q-1)
        if k<t:return False
        t=k
    return True

def rad(x,N,n):
    for t in range(1,n+2):
        if not valid(x+(x<<(t*W)),N+t):return t-1
    return n+1

W=44
Q=1<<W
if __name__=='__main__':
 n=int(sys.argv[1])
 N=n*(n-1)//2
 notes={}
 counts=Counter()
 for l in sys.stdin:
    s=l.strip()
    a=mat(n,s)
    ds=sorted(abs(2*x.bit_count()-n+1)for x in a)
    f=dp(n,a)
    r=rad(f[-1],N,n)
    b=sum(not valid(f[-1-(1<<i)]*((1<<(W*abs(2*x.bit_count()-n+1)))+1), N-(n-1)+abs(2*x.bit_count()-n+1)) for i,x in enumerate(a))
    u=f[-1]//(1+Q)
    stats=(r,b,valid(u,N-1))
    counts[stats]+=1
    if stats not in notes:notes[stats]=s,ds
 print(n,len(notes),sum(counts.values()),flush=True)
 for t in sorted(notes):
    print(t,counts[t],*notes[t])

