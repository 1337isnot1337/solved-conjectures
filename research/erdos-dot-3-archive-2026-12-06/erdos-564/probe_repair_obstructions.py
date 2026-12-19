from itertools import combinations

def gauss(rows):
    B = {}
    for v in rows:
        while v:
            h = v.bit_length()
            if h not in B:
                B[h] = v
                break
            v ^= B[h]
    return B


def shape(S):
    D = {}
    T = {}
    for x,y,z in combinations(S,3):
        u = frozenset((x^y,x^z,y^z))
        T[x,y,z] = D.setdefault(u,len(D))

    def boundary(q):
        w = 0
        for t in combinations(q,3):
            w ^= 1 << T[t]
        return w

    rows = gauss(boundary(q) for q in combinations(S,4))
    columns = gauss(sum(1<<v for v in d) for d in D)
    return len(D)-len(rows)-len(columns), D, rows


def probe():
    count = 0
    for n in range(3,11):
        first = None
        for r in range(2,n):
            base = (0,)+tuple(1<<i for i in range(r))
            for other in combinations([x for x in range(1<<r) if x not in base],n-len(base)):
                S = tuple(sorted(base+other))
                k,D,G = shape(S)
                count += 1
                if k:
                    first=(S,r,k,len(D),len(G))
                    break
            if first:
                break
        print(n,first or ('all tested repaired',count),flush=True)
        if first:
            return first
if __name__ == '__main__':
    probe()


def verify_witness():
    S = (0,1,2,3,4,8,12,16,21,26)
    _,D,_ = shape(S)
    support, colors = {(3,12),(3,21),(3,26)}, {}
    for x,y,z in combinations(S,3):
        P = tuple(sorted((x^y,x^z,y^z)))
        c = sum(e in support for e in ((x,y),(x,z),(y,z))) % 2
        assert c == colors.setdefault(P,c)
    assert len(colors) == len(D) == 105
    assert sum(colors.values()) == 18
    for Q in combinations(S,4):
        assert not sum(colors[tuple(sorted((x^y,x^z,y^z)))]
                       for x,y,z in combinations(Q,3)) % 2
    cycle = [(2,16,18),(4,16,20),(2,20,22),(4,18,22)]
    for P in cycle:
        x,y,z = next((x,y,z) for x,y,z in combinations(S,3)
                     if P == tuple(sorted((x^y,x^z,y^z))))
        print(P,(x,y,z),colors[P])
    mult = dict.fromkeys((2,4,16,18,20,22),0)
    for P in cycle:
        for x in P:
            mult[x] += 1
    assert all(v == 2 for v in mult.values())
    assert sum(colors[P] for P in cycle) % 2 == 1
    # Four f values have odd parity whereas a constant colour gives even.
    # Every repair contributes each nonzero difference twice here.

    sidon = (0,1,2,4,8,16,31)  # a rank-5 example, not affine-independent
    assert len({a^b for a,b in combinations(sidon,2)}) == 21
    for h in range(3):
        small_sidon = sidon if h < 2 else sidon[:5]
        U = sorted((a<<h)^u for a in small_sidon for u in range(1<<h))
        assert shape(U)[0] == 0
        # Pullback of the witness along projection to S.
        lifted = sorted((a<<h)^u for a in S for u in range(1<<h))
        assert shape(lifted)[0] >= 1
        print("h=",h,"Sidon-coset size",len(U),"witness size",len(lifted))


if __name__ == '__main__':
    verify_witness()
