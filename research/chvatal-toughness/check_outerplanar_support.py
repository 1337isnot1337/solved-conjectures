"""Finite cross-checks; the proof does not depend on this replay."""
from itertools import combinations, combinations_with_replacement, product
from functools import lru_cache
from random import Random

def parts(n):
    def rec(prefix):
        if len(prefix) == n:
            yield prefix
        else:
            for i in range(max(prefix)+2):
                yield from rec(prefix+(i,))
    yield from rec((0,))

def blocks_after(d, edges):
    p = list(range(d))
    def root(i):
        while p[i] != i:
            i = p[i]
        return i
    for edge in edges:
        for j in edge[1:]:
            p[root(j)] = root(edge[0])
    return len({root(i) for i in range(d)})

def original(d, edges, m):
    colors = [i for i in range(d) for _ in range(m[i])]
    k = len(colors)
    n = k+len(edges)
    adj = [0]*n
    for i in range(n):
        for j in range(i+1,n):
            if i < k and ((j < k and colors[i] == colors[j]) or
                          (j >= k and colors[i] in edges[j-k])):
                adj[i] |= 1<<j
                adj[j] |= 1<<i
    @lru_cache(None)
    def tour(seen, v):
        if seen == (1<<n)-1:
            return bool(adj[v]&1)
        rem = adj[v]&~seen
        while rem:
            b = rem&-rem
            if tour(seen|b, b.bit_length()-1):
                return True
            rem ^= b
        return False
    return tour(1,0)

def quotient(d, edges, m):
    for choices in product(*(tuple(combinations_with_replacement(e,2)) for e in edges)):
        degrees=[0]*d
        for a,b in choices:
            degrees[a]+=1
            degrees[b]+=1
        if all(2 <= v <= 2*c and v%2==0 for v,c in zip(degrees,m)):
            if blocks_after(d,choices)==1:
                return True
    return False

def main():
    rng=Random(5687)
    cuts=quotients=positives=0
    for _ in range(850):
        d=rng.randint(2,4)
        k=rng.randint(2,7)
        edges=tuple(tuple(i for i in range(d) if mask>>i&1) for mask in
                    (rng.randrange(1,1<<d) for _ in range(k)))
        for q in (1,2,3):
            by_parts=all(sum(len({p[i] for i in e})>1 for e in edges)>=q*(max(p)+1)
                         for p in parts(d) if max(p)>0)
            by_deleted=True
            for msk in range(1<<k):
                c=blocks_after(d,[e for j,e in enumerate(edges) if not (msk>>j&1)])
                if c>1 and msk.bit_count()<q*c:
                    by_deleted=False
                    break
            assert by_parts==by_deleted,(edges,q)
            cuts+=1
        m=tuple(rng.randint(1,2) for _ in range(d))
        if k+sum(m)>12: continue
        expected=original(d,edges,m)
        assert quotient(d,edges,m)==expected,(edges,m)
        positives+=expected
        quotients+=1
    print(f"Checked {cuts} cut equivalences and {quotients} literal Hamilton vs Euler equivalences ({positives} yes).")


def outerplanar_replay():
    rng=Random(65198)
    count=positives=0
    for base,d in [(((0,1),),2),(((0,1),(1,2),(0,2)),3),
                   (((0,1),(1,2),(0,2),(2,3)),4),
                   (((0,1),(1,2),(2,3),(3,4)),5),
                   (((0,1),(1,2),(0,2),(2,3),(3,4),(2,4)),5),
                   (((0,1),(1,2),(2,3),(0,3),(0,2)),4),
                   (((0,1),(1,2),(2,3),(3,4),(0,4),(0,2),(0,3)),5)]:
        for _ in range(170):
            edges=tuple(e for e in base for j in range(rng.randint(1,3)))
            for tri in combinations(range(d),3):
                if all(e in base for e in combinations(tri,2)):
                    edges+=(tri,)*rng.randint(0,2)
            edges+=tuple((rng.randrange(d),) for j in range(rng.randint(0,2)))
            sizes=tuple(rng.randint(1,3) for j in range(d))
            colors=[i for i in range(d) for _ in range(sizes[i])]
            c=len(colors)
            n=len(edges)+c
            if n>13 or len(edges)<2: continue
            A=[0]*n
            for i in range(c):
                for j in range(i+1,n):
                    if ((j<c and colors[i]==colors[j]) or
                        (j>=c and colors[i] in edges[j-c])):
                        A[i]|=1<<j
                        A[j]|=1<<i
            allv=(1<<n)-1
            tough=True
            for removed in range(1<<n):
                rem=allv^removed
                k=0
                while rem:
                    k+=1
                    s=rem&-rem
                    while s:
                        v=s&-s
                        s^=v
                        rem^=v
                        s|=A[v.bit_length()-1]&rem
                if k>1 and k>removed.bit_count():
                    tough=False
                    break
            ham=original(d,edges,sizes)
            assert ham==tough,(base,edges,sizes,tough,ham)
            positives+=ham
            count+=1
    print(f"Checked {count} literal outerplanar-support toughness/Hamiltonicity equivalences ({positives} yes).")

if __name__ == "__main__":
    outerplanar_replay()
