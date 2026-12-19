"""Enumerate port-to-port path lengths in the nine three-edge arms."""
from itertools import product

adj = [set() for _ in range(24)]
def right_port(i, j):
    return 6 + 2*(3*i+j)
def left_port(i,j):
    return right_port(i,j)+1
for i,j in product(range(3), repeat=2):
    b,a=right_port(i,j),left_port(i,j)
    for u,v in ((i,b),(b,a),(a,j+3)):
        adj[u].add(v)
        adj[v].add(u)

def lengths(s,t):
    out=set()
    def dfs(u, mask, length):
        if u==t:
            out.add(length)
            return
        for v in adj[u]:
            bit=1<<v
            if not mask & bit:
                dfs(v,mask|bit,length+1)
    dfs(s,1<<s,0)
    return out

opp = {
    "cell": {1,11,17},
    "row-or-column": {3,9,11,13,15,17,19},
    "disjoint": {5,7,9,11,13,15,17,19},
}
same = {
    "row": {4,8,12,14,18},
    "column": {2,10,12,16,18},
    "disjoint": {6,8,10,12,14,16,18},
}
def forbidden(S,k):
    return any(d+k in (4,8,16) for d in S)

opposite_count = same_count = 0
for i,j,k,l in product(range(3), repeat=4):
    key=("cell" if (i,j)==(k,l) else
         "row-or-column" if i==k or j==l else "disjoint")
    d=lengths(left_port(i,j),right_port(k,l))
    assert d==opp[key]
    assert all(forbidden(d,w) for w in (3,5,7))
    opposite_count+=1
    if key=="cell":
        continue
    skew=("row" if i==k else "column" if j==l else "disjoint")
    for fn, flipped in ((left_port,False),(right_port,True)):
        lookup=({"row":"column","column":"row","disjoint":"disjoint"}[skew]
                if flipped else skew)
        d=lengths(fn(i,j),fn(k,l))
        assert d==same[lookup]
        assert forbidden(d,2) and forbidden(d,4)
        if lookup!="row":
            assert all(forbidden(d,w) for w in (2,6))
        same_count+=1
print("Exact core lengths and short-cycle exclusions:", opposite_count,
      "opposite-color and",same_count,"ordered same-color port pairs.")

# The layer-capacity matching number on the explicit core.
from functools import lru_cache

def layer_matching(port_fn):
    P=[port_fn(i,j) for i,j in product(range(3),repeat=2)]
    slots=[(p,d) for p in P for d in (1,2)]
    masks=[0]*len(slots)
    for i,(a,d) in enumerate(slots):
        for j,(b,e) in enumerate(slots):
            if a!=b and not forbidden(lengths(a,b),2*(d+e)-2):
                masks[i] |= 1<<j
    @lru_cache(None)
    def best(m):
        if not m:
            return 0
        bit=m&-m
        i=bit.bit_length()-1
        rest=m^bit
        ans=best(rest)
        x=rest&masks[i]
        while x:
            v=x&-x
            ans=max(ans,1+best(rest^v))
            x^=v
        return ans
    return best((1<<len(slots))-1)

assert layer_matching(left_port)==layer_matching(right_port)==3

# Independently check the binary matrix dichotomy.
rectangles=[(3*i+j,3*i+l,3*k+j,3*k+l)
            for i,k in ((0,1),(0,2),(1,2))
            for j,l in ((0,1),(0,2),(1,2))]
for vector in product((0,1),repeat=9):
    avoids=all(sum(vector[i] for i in cut)!=2 for cut in rectangles)
    assert avoids==(min(sum(vector),9-sum(vector))<=1)
print("Exact layer matching number 3 on each side; 512 binary patterns checked.")

"""Exhaust the decorated six-edge radius-three pocket on at most seven vertices."""
from itertools import combinations
import json

# Every edge of F represents a second-layer vertex; its color is the root port.
# A relabeling of colors lets the pair containing edge zero have color zero.
def colorings(edges):
    masks=[(1<<a)|(1<<b) for a,b in edges]
    for a in range(1,6):
        if masks[0]&masks[a]:
            continue
        rest=[i for i in range(1,6) if i!=a]
        for c in rest[1:]:
            e,f=[i for i in rest[1:] if i!=c]
            if masks[rest[0]]&masks[c] or masks[e]&masks[f]:
                continue
            yield ((0,a),(rest[0],c),(e,f))

def bad_pocket(n,edges,pairs):
    g=[set() for _ in range(n+9)]
    def link(a,b):
        g[a].add(b);g[b].add(a)
    for i,(u,v) in enumerate(edges):
        link(n+i,u);link(n+i,v)
    for j,pair in enumerate(pairs):
        for i in pair:
            link(n+6+j,n+i)
    # Any simple cycle in this pocket must also be an ambient simple cycle.
    def cycle(start,u,mask,length):
        for v in g[u]:
            if v==start and length+1 in (4,8):
                return True
            if v>start and not mask>>v&1 and length<7:
                if cycle(start,v,mask|1<<v,length+1):
                    return True
        return False
    # A path between two roots, plus its two attachments and a core path,
    # cannot have length six, since adding the two attachments and a
    # same-row core path of length eight would give a 16-cycle.
    def path(u,target, mask, length):
        if u==target:
            return length == 6
        return length<6 and any(not mask>>v&1 and
            path(v,target,mask|1<<v,length+1) for v in g[u])
    if any(path(a,b,1<<a,0) for a,b in combinations(range(n+6,n+9),2)):
        return True
    return any(cycle(s,s,1<<s,0) for s in range(n+9))

counts={}
for n in range(5,8):
    count=0
    for es in combinations(combinations(range(n),2),6):
        deg=[0]*n
        for u,v in es:
            deg[u]+=1;deg[v]+=1
        if min(deg)<1 or max(deg)>3:
            continue
        for pairs in colorings(es):
            count+=1
            assert bad_pocket(n,es,pairs),(n,es,pairs)
    counts[n]=count
assert counts=={5:140,6:5370,7:63000}
print("No admissible six-edge pocket on at most seven vertices:",json.dumps(counts))

# Direct verification of the selected ports in the mixed one-long-arm core.
from functools import lru_cache
from itertools import combinations, product

def mixed_core():
    adj=[set() for _ in range(26)]
    left,right={},{}
    v=6
    for i,j in product(range(3),repeat=2):
        u=i
        L=5 if (i,j)==(0,0) else 3
        for d in range(1,L+1):
            w=v if d<L else j+3
            adj[u].add(w);adj[w].add(u)
            if d<L:
                (right if d%2 else left)[i,j,d]=w
                v+=1
            u=w
    return adj,left,right

mixed,LQ,RQ=mixed_core()
@lru_cache(None)
def mixed_lengths(s,t):
    out=set()
    def walk(u,seen,n):
        if u==t:
            out.add(n)
            return
        for w in mixed[u]:
            if not seen & (1<<w):
                walk(w,seen | (1<<w),n+1)
    walk(s,1<<s,0)
    return out

def mixed_forbid(p,q,d):
    assert p!=q
    return any(z+d in (4,8,16) for z in mixed_lengths(min(p,q),max(p,q)))

S=((0,1,2),(1,0,2),(1,1,2))
T=((0,1,1),(1,0,1),(1,1,1),(1,2,1))
for A,sel in ((LQ,S),(RQ,T)):
    assert all(mixed_forbid(A[a],A[b],2) for a in sel for b in A if a!=b)
    assert all(mixed_forbid(A[a],A[b],d) for a,b in combinations(sel,2) for d in (4,6))
assert {(a,b) for a in S for b in RQ if not mixed_forbid(LQ[a],RQ[b],3)}=={((0,1,2),(0,0,1))}
assert {(a,b) for a in T for b in LQ if not mixed_forbid(RQ[a],LQ[b],3)}=={((1,0,1),(0,0,4))}
assert all(mixed_forbid(LQ[a],RQ[b],d) for a,b,d in product(S,T,(3,5,7)))
print("Mixed 5/3-arm selected neighborhoods: 13 and 18 disjoint matching blocks.")

# The fourth-layer mixed-arm refinement uses the unique compatible input pair.
assert { (a,b) for a,b in combinations(S,2) if not mixed_forbid(LQ[a],LQ[b],8) } == {((0,1,2),(1,1,2))}
print("Mixed one-long-arm fourth-layer compatibility: one input pair.")
