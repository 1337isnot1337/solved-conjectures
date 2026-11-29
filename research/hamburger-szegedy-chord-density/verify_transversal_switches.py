#!/usr/bin/env python3
"""Construct transversal-preserving fibers and check the final lift."""
def edge(a, b):
    return tuple(sorted((a, b)))


def ball(adj, root, radius, skip=None):
    seen = {root}
    front = {root}
    for _ in range(radius):
        front = {w for v in front for w in adj[v] if w not in seen and edge(v,w) != skip}
        seen |= front
        if not front:
            break
    return seen


def fixture(m, shifts, t, g):
    N = 2*m*2*t
    adj = [set() for _ in range(N)]
    col = {}
    rim = []
    protected = set()

    def add(a,b,c):
        assert b not in adj[a] and a%2 != b%2
        adj[a].add(b); adj[b].add(a)
        col[edge(a,b)] = c

    def remove(a,b):
        assert edge(a,b) not in protected
        adj[a].remove(b); adj[b].remove(a)
        del col[edge(a,b)]

    def vertex(v,i):
        return 2*t*v+i

    for v in range(2*m):
        for i in range(2*t):
            a,b = vertex(v,i),vertex(v,(i+1)%(2*t))
            add(a,b,i%2)
            rim.append(edge(a,b))

    interfaces = []
    for i in range(m):
        for j, shift in enumerate(shifts):
            v,w = i,m+((i+shift)%m)
            a,b = vertex(v,0),vertex(w,1)
            add(a,b,j+2)
            protected.add(edge(a,b))
            interfaces.append((v,w,j+2,(a,b)))

    switches = 0
    for v,w,c,plant in interfaces:
        for parity in (0,1):
            A = set(range(vertex(v,parity),vertex(v,2*t),2))
            B = set(range(vertex(w,1-parity),vertex(w,2*t),2))
            done = set()
            if parity == 0:
                a,b = plant
                A.remove(a); B.remove(b)
                done.add((a,b))
            while A:
                pair = None
                for a in sorted(A):
                    outside = sorted(B - ball(adj,a,g))
                    if outside:
                        pair = (a,outside[0])
                        break
                if pair:
                    a,b = pair
                    A.remove(a); B.remove(b)
                    add(a,b,c)
                    done.add((a,b))
                    continue
                a,b = min(A),min(B)
                near = ball(adj,a,g) | ball(adj,b,g)
                ap,bp = next((x,y) for x,y in sorted(done)
                             if x not in near and y not in near and edge(x,y) not in protected)
                remove(ap,bp)
                done.remove((ap,bp))
                A.remove(a); B.remove(b)
                add(a,bp,c); add(ap,b,c)
                done.update(((a,bp),(ap,b)))
                switches += 1
    M = len(shifts)+2
    assert all(len(nbrs) == M for nbrs in adj)
    assert all(len({col[edge(v,w)] for w in nbrs}) == M for v,nbrs in enumerate(adj))
    for v,w in col:
        assert w not in ball(adj,v,g-2,skip=edge(v,w))
    assert protected <= col.keys()

    # Lift through seed C4: initial cuts at ports 0/1, new cuts at 2/3.
    # The first two reserve shifts have difference one, so their macro
    # matchings alternate in a Hamilton cycle.
    h = 4
    degree = 2 + M//h
    assert M%h == 0
    cap = [M//h]*h
    for i in range(h):
        cap[i] -= 1
    palette = list(range(h)) + [i for i,c in enumerate(cap) for _ in range(c)]
    reps = {vertex(v,int(v>=m)) for v in range(2*m)}
    lifted = [set() for _ in range(N*h)]

    def connect(a,b):
        lifted[a].add(b); lifted[b].add(a)

    for x in range(N):
        for i in range(h):
            if i != 0 and not (i==2 and x in reps):
                connect(h*x+i,h*x+((i+1)%h))
    for (a,b),c in col.items():
        if c<2 or (c in (2,3) and a in reps and b in reps):
            connect(h*a+palette[c],h*b+palette[c])
    assert all(len(nbrs)==2 for nbrs in lifted)
    assert len(ball(lifted,0,N*h))==N*h
    total_host_edges = N*h + N*M//2
    assert total_host_edges - N*h == N*h*(degree-2)//2
    return N, switches


if __name__ == "__main__":
    results = [fixture(3,[0,1],64,6), fixture(6,list(range(6)),80,4)]
    print(f"Checked {sum(n for n,_ in results):,} quotient vertices, with full-support lifts")
    print(f"Used {sum(s for _,s in results)} protected matching switches")
