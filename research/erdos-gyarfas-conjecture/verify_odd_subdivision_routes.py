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
