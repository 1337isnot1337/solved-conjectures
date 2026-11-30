"""Verify the combinatorial part of the circular metric barrier."""
from collections import Counter
from itertools import combinations, permutations


def colors(K, m):
    sites = {}
    for k in range(1, K//2):
        unseen = set(range(K))
        while unseen:
            i = start = min(unseen)
            lane = 0
            while True:
                j = (i+k) % K
                sites[tuple(sorted((i,j)))] = (k,lane)
                unseen.remove(i)
                i = j
                lane ^= 1
                if i == start:
                    assert lane == 0
                    break
    for i in range(K//2):
        sites[(i,i+K//2)] = (K//2,0)
    c = {}
    vertices = [(i,x) for i in range(K) for x in range(m)]
    for p,q in combinations(vertices,2):
        i,x = p
        j,y = q
        k,lane = (0,i%2) if i == j else sites[(i,j)]
        c[(p,q)] = c[(q,p)] = (k,lane,(x+y)%m)
    return vertices,c


def main():
    for K,m in ((8,3),(16,5),(32,3),(16,7)):
        v,c = colors(K,m)
        n = len(v)
        rows = {p:{c[p,q]:q for q in v if q != p} for p in v}
        assert len(set(c.values())) == n+m
        assert all(len(d)==n-1 for d in rows.values())
        cycle_count = 0
        for p in v:
            for a,b in permutations(rows[p],2):
                q,w = rows[p][a],rows[p][b]
                t = rows[q].get(b)
                if t is not None and t != p and rows[w].get(a)==t:
                    cycle_count += 1
                    assert p[1]==t[1] and q[1]==w[1]
        assert cycle_count <= 16*K*(K//2+1)**2*m*m
        count = Counter((c[p,q],c[p,t],c[q,t]) for p,q,t in permutations(v,3))
        assert max(count.values()) <= 4*K
        assert sum(x*x for x in count.values()) <= 4*K*n**3
        print(f"K={K:2}, m={m}: {n+m} colors, {cycle_count} ordered four-cycles.")


if __name__ == "__main__":
    main()
