"""Check all full list colorings up to private-pair symmetry on small bases.

The tested bases illustrate the construction. Their independence ratios do not
meet the asymptotic hypothesis used in the proof.
"""
from collections import Counter
from itertools import product

def verify(order,edges,b):
    centers=set(range(order*2*b))
    Q=[(x+i*order,y+i*order) for i in range(2*b) for x,y in edges]
    connect=[(x+i*order,x+j*order) for x in range(order)
             for i in range(b) for j in range(b,2*b)]
    incident={x:[e for e in Q if x in e] for x in centers}
    assert all(incident.values())
    lists={x:set() for x in centers}
    leaf=[]
    for e in Q+connect:
        for x in e:
            lists[x].update({(0,e),(1,e)})
    for x in centers:
        at=incident[x]
        for e,f in zip(at,at[1:]):
            z=len(lists)
            lists[z]={(0,e),(0,f)}
            leaf.append((x,z))
    H=connect+leaf+Q
    neighbors={x:set() for x in lists}
    for x,y in H:
        assert x<y
        neighbors[x].add(y)
        neighbors[y].add(x)
    assert all(not neighbors[x]&neighbors[y] for x,y in H)
    options={e:lists[e[0]]&lists[e[1]] for e in H}
    assert all(len(opt)==2 for opt in options.values())
    # A maximum packing colors all edges because the explicit assignment
    # using the first leaf color and second Q color is feasible.
    j={e:(0,e) for e in connect}
    for e in Q:
        j[e]=(1,e)
    for x,z in leaf:
        j[x,z]=min(lists[z],key=lambda c:incident[x].index(c[1]))
    assert all(j[e] in options[e] for e in H)
    assert all(len({j[e] for e in H if x in e})==len(neighbors[x]) for x in lists)
    for e in leaf+Q:
        del j[e]
    # Swapping the two colors private to a connecting edge is an automorphism.
    used={x:{j[e] for e in connect if x in e} for x in lists}
    count=0
    subsets=0

    def inspect():
        nonlocal count,subsets
        count+=1
        U={x:lists[x]-used[x] for x in lists}
        D={e for e in H if U[e[0]]&U[e[1]]}
        d=Counter(x for e in D for x in e)
        R={x:U[x].copy() for x in lists}
        while True:
            changes=0
            for e in H:
                for x,y in (e,e[::-1]):
                    if j[e] not in R[x] and R[x]&U[y]:
                        R[x].add(j[e])
                        changes+=1
            if not changes:
                break
        B={e for e in H for x,y in [e] if d[x] and d[y] and
           R[x]&R[y] and j[e] not in R[x]|R[y]}
        assert set(connect)<=D
        assert B<=set(Q)
        designated=set()
        for x in centers:
            assert b<=d[x]<=b+3
            assert all((0,e) in R[x] for e in incident[x])
            choices=[e for e in incident[x] if all(j[f]!=(0,e) for f in leaf if x in f)]
            assert len(choices)==1
            designated.add(choices[0])
        assert set(Q)-designated<=B
        # Enumerate center subsets directly on the smallest bases. All
        # eligible leaves can be included at once since no conflict edge meets a leaf.
        if len(centers)<=6:
            for bits in product((0,1),repeat=len(centers)):
                w=sum(bits)
                lhs=sum(d[x] for x in centers if bits[x])-sum(bits[x]*bits[y] for x,y in B)
                rhs=(b+4)*w-sum(bits[x]*bits[y] for x,y in Q)
                assert lhs<=rhs
                subsets+=1

    def extend(k):
        if k==len(leaf)+len(Q):
            inspect()
            return
        e=H[len(connect)+k]
        x,y=e
        for color in options[e]-used[x]-used[y]:
            j[e]=color
            used[x].add(color)
            used[y].add(color)
            extend(k+1)
            used[x].remove(color)
            used[y].remove(color)
            del j[e]
    extend(0)
    assert count>0
    print(f"base order {order}, b={b}, {len(H)} base edges, {count} full colorings modulo private connection swaps, {subsets} subset tests")

if __name__ in ("__main__","<run_path>"):
    verify(2,[(0,1)],1)
    verify(3,[(0,1),(1,2)],1)
    verify(3,[(0,1),(1,2)],2)
    verify(5,[(0,1),(1,2),(2,3),(3,4),(0,4)],1)
