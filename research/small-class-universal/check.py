"""Numerical test of two steps in PROOF.md: the switching construction of Lemma 3 and the count of ball types in Section 3.
Usage: python3 -I check.py. Standard library only. The proof does not depend on this program."""
import random,sys,time
from collections import deque
def tree(h):                                   # heap numbering: root 1, leaves 2^h .. 2^(h+1)-1
    n=2**h; adj={v:[] for v in range(1,2*n)}
    for v in range(2,2*n): adj[v].append(v//2); adj[v//2].append(v)
    return adj,list(range(n,2*n))
def near(adj,a,R):
    d={a:0}; q=deque([a])
    while q:
        v=q.popleft()
        if d[v]==R: continue
        for w in adj[v]:
            if w not in d: d[w]=d[v]+1; q.append(w)
    return d
def girth_over(adj,R):                         # True if there is no cycle of length <= R
    for e in ((v,w) for v in adj for w in adj[v] if v<w):
        v,w=e; adj[v].remove(w); adj[w].remove(v); short=w in near(adj,v,R-1); adj[v].append(w); adj[w].append(v)
        if short: return False
    return True
def good_perfect(h,rng,R=None):                # greedy phase, then switching, as in Lemma 3
    R=h//2 if R is None else R
    adj,L=tree(h); mate={}; free=set(L); sw=0
    def link(a,b): mate[a]=b; mate[b]=a; adj[a].append(b); adj[b].append(a)
    while free:
        a=min(free); no=near(adj,a,R); c=[b for b in free if b not in no]
        if c: b=rng.choice(c); link(a,b); free-={a,b}; continue
        b=max(free-{a}); no=set(no)|set(near(adj,b,R)); x=next(x for x in L if x in mate and x not in no and mate[x] not in no); y=mate[x]
        adj[x].remove(y); adj[y].remove(x); link(a,x); link(b,y); free-={a,b}; sw+=1
    return adj,sw
def canon(adj,u,r):                            # canonical form of a ball that is a tree; None if it has a cycle
    d=near(adj,u,r); E=sum(1 for v in d for w in adj[v] if w in d)//2
    if E!=len(d)-1: return None
    def f(v,p): return "("+"".join(sorted(f(w,v) for w in adj[v] if w!=p and w in d))+")"
    return f(u,None)
def main():
    rng=random.Random(20261227); t0=time.time(); tot=0
    for h in (8,10,12):
        for _ in range(3):
            adj,s=good_perfect(h,rng); tot+=s
            assert girth_over(adj,h//2) and all(len(adj[v])==(2 if v==1 or v>=2**h else 3) for v in adj)
    print("Lemma 3: 9 perfect matchings verified,",tot,"switches")
    for h,R in ((8,6),(9,7),(10,7)):           # force the switching step with a larger distance
        st=[]
        for _ in range(4): adj,s=good_perfect(h,rng,R); assert girth_over(adj,R); st.append(s)
        print("no cycles of length <=",R,"for h =",h,"switches",st)
    for r in (1,2):                            # one visible gadget (short cycles allowed), then gadgets without cycles of length <= 2r+1
        G={}; hs=[3]+[max(4*r+5,2*(2*r+1))]*(r+4)
        for i,h in enumerate(hs):
            adj,_=good_perfect(h,rng) if i else (tree(h)[0],0)
            for v in adj: G[i,v]=[(i,w) for w in adj[v]]
            G["p",i]=[(i,1)]; G[i,1].append(("p",i))
            if i: G["p",i].append(("p",i-1)); G["p",i-1].append(("p",i))
        types=set(); cnt=0; last=len(hs)-1
        for u in G:
            if u[0]==0 or u==("p",0): continue            # u in Z
            k=u[1] if u[0]=="p" else u[0]
            if k>last-r-1: continue                       # too close to the end of the finite piece
            c=canon(G,u,r); cnt+=1; assert c is not None; types.add(c)
        print("r =",r,"balls outside Z:",cnt,"types:",len(types),"bound:",(r+1)*(r+2)); assert len(types)<=(r+1)*(r+2)
    print("seconds",round(time.time()-t0,1))
main()
