#!/usr/bin/env python3
"""Direct audit of length transfer at canonical three-edge routing shores."""
from collections import Counter
from itertools import combinations, product


def edge(a,b):
    return tuple(sorted((a,b)))


def graph(E):
    ans = {}
    for a,b in E:
        ans.setdefault(a,set()).add(b)
        ans.setdefault(b,set()).add(a)
    return ans


def between(adj,a,b):
    def rec(path):
        if path[-1] == b:
            yield path
        else:
            for v in adj.get(path[-1],()):
                if v not in path:
                    yield from rec((*path,v))
    return list(rec((a,)))


def cycles(adj):
    for a in sorted(adj):
        def rec(path):
            for v in adj[path[-1]]:
                if v == a and len(path) > 2 and path[1] < path[-1]:
                    yield path
                if v > a and v not in path:
                    yield from rec((*path,v))
        yield from rec((a,))


def match(L,R,E):
    adj = graph(E)
    def rec(todo,available):
        if not todo:
            return set() if not available else None
        a,*rest = todo
        for b in sorted(adj[a] & available):
            tail = rec(rest,available-{b})
            if tail is not None:
                return {edge(a,b)} | tail
        return None
    ans = rec(sorted(L),R)
    assert ans is not None
    return ans


def piece(tag, kind, shape):
    # kind is A (right-boundary), B (left-boundary), or C (two-ended).
    if shape == 0:
        assert kind != "C"
        v = tag+("r0" if kind=="A" else "l0")
        return {}, set(), (v,v,v), {v:kind=="B"}
    n = 3 if shape == 1 else 4
    L = [tag+"l"+str(i) for i in range(n)]
    R = [tag+"r"+str(i) for i in range(n)]
    E = {edge(a,b) for i,a in enumerate(L) for j,b in enumerate(R) if shape==1 or i!=j}
    if kind == "A":
        ports = tuple(sorted(graph(E)[L[0]]))
        E = {e for e in E if L[0] not in e}
        L = L[1:]
        freeL,freeR = set(L),set(R)-{ports[2]}
    elif kind == "B":
        ports = tuple(sorted(graph(E)[R[0]]))
        E = {e for e in E if R[0] not in e}
        R = R[1:]
        freeL,freeR = set(L)-{ports[2]},set(R)
    else:
        j = 0 if shape==1 else 1
        ports = (L[0],R[j])
        E.remove(edge(*ports))
        freeL,freeR = set(L)-{ports[0]},set(R)-{ports[1]}
    return graph(E), match(freeL,freeR,E), ports, {v:v in L for v in L+R}


def folded_cycle(cy):
    i = cy.index(min(cy))
    cy = cy[i:]+cy[:i]
    return min(cy,(cy[0],*cy[:0:-1]))


def all_packs(P,Q,adj):
    opts = []
    for p in sorted(P):
        paths = [pa for q in sorted(Q) for pa in between(adj,p,q)]
        opts.append([()] + paths)
    for pack in product(*opts):
        used = set()
        live = []
        for pa in pack:
            if not pa:
                continue
            if used.intersection(pa):
                break
            used.update(pa)
            live.append(pa)
        else:
            yield tuple(live)


def directed(E,M,L):
    ans = {}
    for a,b in E:
        if a not in L:
            a,b = b,a
        if edge(a,b) in M:
            a,b = b,a
        ans.setdefault(a,set()).add(b)
    return ans


def validate(shapes):
    k=len(shapes)
    P,Q = [[f"{c}{i:02}" for i in range(2*k)] for c in ("p","q")]
    H = {edge(p,Q[(i-j)%(2*k)]) for i,p in enumerate(P) for j in (0,1)}
    E, F, M, N = set(H),set(H),set(),set()
    L = set(P)
    FL = set(P)
    transfers, route_extras = {}, {}
    terminal_shore = []
    node_to_base = {v:v for v in P+Q}
    piece_cycles = Counter()
    for i, (a,b,c) in enumerate(shapes):
        pair = f"S{i}",f"T{i}"
        av,bv,cv = (piece(f"{i}{kind}",kind,sh) if sh or kind!="C" else ({},set(),(),{})
                    for kind,sh in zip("ABC",(a,b,c)))
        A,AM,ap,ac = av
        B,BM,bp,bc = bv
        C,CM,cp,cc = cv
        for Z,ZM,col,name in [(A,AM,ac,pair[0]),(B,BM,bc,pair[1]),(C,CM,cc,None)]:
            E |= {edge(u,v) for u,V in Z.items() for v in V}
            M |= ZM
            L |= {v for v,left in col.items() if left}
            node_to_base.update({v:name for v in col})
            piece_cycles.update(map(len,cycles(Z)))
        F.add(edge(*pair)); N.add(edge(*pair)); FL.add(pair[1])
        p,q = P[2*i:2*i+2],Q[2*i:2*i+2]
        E |= {edge(u,v) for u,v in zip(p+q,ap[:2]+bp[:2])}
        F |= {edge(u,v) for u,v in zip(p+q,(pair[0],)*2+(pair[1],)*2)}
        links = ([edge(ap[2],cp[0]),edge(cp[1],bp[2])] if c else [edge(ap[2],bp[2])])
        E.update(links); M.update(links)
        terminal_shore.append((set(ac),set(bc),set(cc),set(p),set(q)))
        portsA,portsB = dict(zip([*p,pair[1]],ap)),dict(zip([*q,pair[0]],bp))
        DA = directed({edge(u,v) for u,V in A.items() for v in V},AM,L)
        DB = directed({edge(u,v) for u,V in B.items() for v in V},BM,L)
        if c:
            DC = directed({edge(u,v) for u,V in C.items() for v in V},CM,L)
            ctr = [len(t) for t in between(C,*cp)]
            ctr_alt = [len(t) for t in between(DC,*cp)]
        else:
            ctr = ctr_alt = [0]
        for shadow,Z,selection in [(pair[0],A,portsA),(pair[1],B,portsB)]:
            for u,v in combinations(selection,2):
                vals = [len(pa)-1 for pa in between(Z,selection[u],selection[v])]
                transfers[shadow,edge(u,v)] = vals
        for p0 in p:
            for q0 in q:
                a_vals = [len(t)-1 for t in between(DA,portsA[p0],ap[2])]
                b_vals = [len(t)-1 for t in between(DB,bp[2],portsB[q0])]
                route_extras[p0,q0] = [x+y+z for x,y,z in product(a_vals,ctr_alt,b_vals)]
                assert route_extras[p0,q0]
        transfers[edge(*pair)] = ctr

    G,Fadj = graph(E),graph(F)
    assert all(len(v)==3 for v in G.values()) and all(len(v)==3 for v in Fadj.values())
    assert all((a in L)!=(b in L) for a,b in E)
    assert all((a in FL)!=(b in FL) for a,b in F)
    assert len({v for e in M for v in e})==2*len(M)==len(G)-len(P)-len(Q)

    # Exhaust all possible connected exterior shores within each exterior factor.
    shore_count=0
    for A,B,C,p,q in terminal_shore:
        V = sorted(A|B|C)
        for side,labels,largest in [(False,p,A|C),(True,q,B|C)]:
            family=[]
            for mask in range(1,1<<len(V)):
                S={v for i,v in enumerate(V) if mask>>i&1}
                bd=[(u,v) for u in S for v in G[u]-S]
                if len(bd)==3 and all((u in L)==side for u,v in bd) and labels <= {v for _,v in bd}:
                    family.append(S)
            assert family and set.union(*family)==largest and largest in family
            assert set.intersection(*family) in family
            for S,T in combinations(family,2):
                assert S|T in family and S&T in family
            shore_count += len(family)

    direct,expected = Counter(),Counter()
    local = Counter()
    for cy in cycles(G):
        proj = []
        for v in cy:
            w = node_to_base[v]
            if w is not None and (not proj or w != proj[-1]):
                proj.append(w)
        if len(proj)>1 and proj[0]==proj[-1]:
            proj.pop()
        if len(proj)<3:
            local[len(cy)] += 1
        else:
            assert len(set(proj))==len(proj)
            direct[folded_cycle(tuple(proj)),len(cy)] += 1
    assert local == piece_cycles
    for cy in cycles(Fadj):
        terms=[]
        for i,v in enumerate(cy):
            prev,nxt = cy[i-1],cy[(i+1)%len(cy)]
            terms.append(transfers.get((v,edge(prev,nxt)),[0]))
            terms.append(transfers.get(edge(v,nxt),[0]))
        for shifts in product(*terms):
            expected[folded_cycle(cy),len(cy)+sum(shifts)] += 1
    assert direct==expected
    if shapes==((0,0,1),(0,0,0)):
        cy=folded_cycle(("p00","S0","T0","q01","p02","q02","p03","q03"))
        assert {length for (proj,length) in direct if proj==cy}=={12,14}

    direct,expected=Counter(),Counter()
    for pack in all_packs(P,Q,directed(E-H,M,L)):
        pair=tuple((path[0],path[-1]) for path in pack)
        direct[pair,sum(len(path)-1 for path in pack)] += 1
    for pack in all_packs(P,Q,directed(F-H,N,FL)):
        pair=tuple((path[0],path[-1]) for path in pack)
        for bumps in product(*(route_extras[p] for p in pair)):
            expected[pair,sum(len(path)-1 for path in pack)+sum(bumps)] += 1
    assert direct==expected
    return shore_count,sum(local.values()),sum(expected.values()),len(direct)


def main():
    cases=[((0,0,0),),((1,0,0),),((1,1,0),),((0,0,1),),
           ((1,0,1),),((0,2,2),),((0,0,1),(0,1,0)),
           ((0,0,0),(1,1,0)),((0,0,1),(0,0,0)),((1,0,0),(0,2,0),(0,0,1))]
    rows=[validate(k) for k in cases]
    print(f"{len(cases)} fixtures; totals {tuple(map(sum,zip(*rows)))} "
          "(witness shores, internal cycles, ear packs, pair/length signatures)")
    print("ordinary cycle multiplicities also matched separately for every projected cycle")


if __name__ == "__main__":
    main()
