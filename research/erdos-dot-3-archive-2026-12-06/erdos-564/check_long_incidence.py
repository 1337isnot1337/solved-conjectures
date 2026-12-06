"""Verify why every proper subset of face clusters is repairable."""
from collections import Counter, deque
from itertools import combinations


def edge(a,b):
    return (a,b) if a < b else (b,a)


def direction(a,b,c):
    return tuple(sorted((a^b,a^c,b^c)))


def run(k):
    # Sphere: two cones over a k-cycle. Each face receives a fresh marker.
    faces = [(pole,i,(i+1)%k) for pole in (k,k+1) for i in range(k)]
    L = len(faces)
    A = [tuple(sorted(1<<i for i in face)) for face in faces]
    G = [tuple((1<<(k+2+j)) ^ a for a in B) for j,B in enumerate(A)]
    adj = {i:{} for i in range(L)}
    incidence = {}
    p = lambda x,y: int(edge(x,y) in p1)
    # One odd internal face and other internal edges zero.
    p1 = {edge(*G[0][:2])}
    for i,j in combinations(range(L),2):
        common = set(A[i]) & set(A[j])
        if len(common) == 2:
            a,b = sorted(common)
            d = a^b
            xi = {u:x for u,x in zip(A[i],G[i])}
            xj = {u:x for u,x in zip(A[j],G[j])}
            adj[i][j] = adj[j][i] = d
            incidence[d] = 2
            if p(xi[a],xi[b]) ^ p(xj[a],xj[b]):
                p1.update((edge(xi[a],xj[a]), edge(xi[a],xj[b])))

    S = sorted(x for B in G for x in B)
    color = {}
    for x,y,z in combinations(S,3):
        D = direction(x,y,z)
        v = p(x,y) ^ p(x,z) ^ p(y,z)
        assert v == color.setdefault(D,v)

    pure = [direction(*B) for B in G]
    assert len(set(pure)) == L
    assert Counter(d for D in pure for d in D) == incidence
    assert sum(color[D] for D in pure)%2 == 1

    pred = {0: None}
    Q = deque([0])
    while Q:
        i = Q.popleft()
        for j in adj[i]:
            if j not in pred:
                pred[j] = i
                Q.append(j)
    assert len(pred) == L

    for omit in range(L):
        repair = {}
        endpoint = omit
        while endpoint:
            j = pred[endpoint]
            repair[adj[j][endpoint]] = 1
            endpoint = j
        switch = {}
        for i,(x,y,z) in enumerate(G):
            if i == omit:
                continue
            switch[x] = 0
            switch[y] = p(x,y) ^ repair.get(x^y,0)
            switch[z] = p(x,z) ^ repair.get(x^z,0)
            assert (p(y,z) ^ switch[y] ^ switch[z]) == repair.get(y^z,0)
        # Build the remaining repair bits by requiring every pair of a
        # given difference to share the same switched graph color.
        for x,y in combinations(sorted(switch),2):
            v = p(x,y) ^ switch[x] ^ switch[y]
            assert v == repair.setdefault(x^y,v)
    print(f"{L} faces; {len(S)} vertices; {len(color)} directions; "
          f"all {L} one-cluster deletions repaired; global parity obstruction")


if __name__ == '__main__':
    for k in (4,5,6,8,12,16):
        run(k)
