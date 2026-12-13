"""Replay short-ear block arc restrictions and finite gap charges."""
from itertools import product


def candidates():
    kept = []
    for parity, d, direction in product(range(2),range(2,80),range(2)):
        if d == 3:
            continue
        i, j = parity, parity+d
        a = [i+3 if i%2 else i,j+3 if j%2 else j]
        b = [i if i%2 else i+3,j if j%2 else j+3]
        x, y = direction,1-direction
        span = abs(a[x]-b[y])
        lengths = (span+5,abs(b[x]-a[y])+3,abs(a[x]-a[y])+4,abs(b[x]-b[y])+4)
        if span <= 5 and all(length not in (4,8,16) for length in lengths):
            kept.append((parity,d,direction))
    assert kept == [(0,8,1),(1,8,0)],kept
    return len(kept)


def witness(i, j):
    def ear(x):
        return [x,("L",x),("R",x),x+3]
    assert j==i+8
    lo = list(range(i,i+4))+ear(i+4)+ear(i+6)+[j]
    hi = [i+3]+ear(i+2)+ear(i+4)+list(range(i+8,j+4))
    # Starts are right-colored. Exterior order avoids the intermediate ears.
    routes = [[i,("L",i),("R",j),("L",j),j],
              [i+3,("R",i),("L",i),("R",j),j+3]]
    E = {frozenset((x,x+1)) for x in range(i,j+3)}
    for s in range(i,j+1,2):
        p=ear(s)
        E.update(frozenset((a,b)) for a,b in zip(p,p[1:]))
    E.add(frozenset((("L",i),("R",j))))
    for p,q in zip([lo,hi],routes):
        assert len(p)==13 and len(q)==5
        cycle=p+list(reversed(q[1:-1]))
        assert len(cycle)==len(set(cycle))==16
        assert all(frozenset((a,b)) in E for a,b in zip(cycle,cycle[1:]+cycle[:1]))


def start_sets(last, at=1, a=()):
    yield a
    for i in range(at,last+1):
        if a and i-a[-1]==3:
            continue
        yield from start_sets(last,i+2,(*a,i))


def gap_audit():
    n=0
    for k in range(1,14):
        for a in start_sets(2*k-1):
            have=set(a)
            arcs=[s for s in a if s+8 in have
                  and (s+4 not in have or (s+2 not in have and s+6 not in have))]
            gaps=[y-x for x,y in zip(a,a[1:])]
            bound=2*gaps.count(4)+2*gaps.count(6)+gaps.count(8)
            assert len(arcs)<=bound<=2*(k-len(a))
            n+=1
    return n


if __name__=="__main__":
    assert candidates()==2
    witness(1,9)
    print(f"Checked both explicit sixteen-cycle closures and {gap_audit()} start sets.")
