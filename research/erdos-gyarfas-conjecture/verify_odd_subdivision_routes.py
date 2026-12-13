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
        assert forbidden(d,4)
        if lookup!="row":
            assert all(forbidden(d,w) for w in (2,6))
        same_count+=1
print("Exact core lengths and short-cycle exclusions:", opposite_count,
      "opposite-color and",same_count,"ordered same-color port pairs.")
