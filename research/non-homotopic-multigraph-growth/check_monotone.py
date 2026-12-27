"""Exhaustive check of the three formulas in Theorem 2 for n = 2..N and 0 <= k <= n-2.

Edges are types (ends and above/below pattern), the crossing number is the number of sign
changes of the difference, and the maximum is found by a branch-and-bound clique search.
Usage: python3 check_monotone.py N   (the published run used N = 5)
"""
import itertools, sys
from math import comb
def edges(n):
    E=[]
    for x in range(n):
        for y in range(x+1,n):
            for s in itertools.product((-1,1),repeat=y-x-1):
                E.append((x,y,(0,)+s+(0,)))
    return E
def cr(e,f):
    a=max(e[0],f[0]); b=min(e[1],f[1])
    if a>=b: return 0
    last=0;c=0
    for z in range(a,b+1):
        d=e[2][z-e[0]]-f[2][z-f[0]]
        if d:
            d=1 if d>0 else -1
            if last and d!=last: c+=1
            last=d
    return c
def maxclique(adj,n):
    best=0
    def color(P):
        order=[];cols=[];c=0
        while P:
            c+=1;Q=P
            while Q:
                v=Q&-Q;i=v.bit_length()-1
                order.append(i);cols.append(c)
                P&=~v;Q&=~v;Q&=~adj[i]
        return order,cols
    def rec(P,size):
        nonlocal best
        order,cols=color(P)
        for i in range(len(order)-1,-1,-1):
            if size+cols[i]<=best: return
            v=order[i]
            NP=P&adj[v]
            if NP: rec(NP,size+1)
            elif size+1>best: best=size+1
            P&=~(1<<v)
    rec((1<<n)-1,0)
    return best
def form(n,k,t):
    if t=='a': return 4*sum(comb(n-2,l) for l in range(1,k+2))-n+3
    if t=='b': return 2*sum(comb(n-1,l) for l in range(1,k+3))-(n-1)
    return sum(comb(n,l) for l in range(2,k+4))
for n in range(2,int(sys.argv[1])+1):
    E=edges(n);N=len(E)
    for k in range(0,n-1):
        for t in 'abc':
            adj=[0]*N
            for i in range(N):
                for j in range(N):
                    if i==j: continue
                    e,f=E[i],E[j]
                    con = t=='a' or (t=='b' and (len({e[0],e[1],f[0],f[1]})<4)) or (t=='c' and e[:2]==f[:2])
                    if (not con) or cr(e,f)<=k: adj[i]|=1<<j
            m=maxclique(adj,N)
            print(n,k,t,m,form(n,k,t),"OK" if m==form(n,k,t) else "XXX",flush=True)
