#!/usr/bin/env python3
"""Replay token routing saturation and the complete-join compression."""
from itertools import combinations, permutations, product
from random import Random

from verify_conformal_core_transfer import make_packet


def reverse_a_move(m, state, edge):
    # edge i denotes i->i+1. First perform the chosen legal forward move.
    u,v=edge,(edge+1)%m
    assert state[u] is not None and state[v] is None
    original=list(state)
    state=list(state)
    state[u],state[v]=None,state[u]
    tail=[(v+j)%m for j in range(m-1)]  # v through the predecessor of u
    before=[set() for _ in tail]
    for i in range(1,len(tail)):
        vertex=tail[i]
        if state[vertex] is None:
            before[i].add(i-1)
        else:
            before[i-1].add(i)
    visited=set()
    while len(visited)<len(tail):
        i=next(i for i in range(len(tail)) if i not in visited and before[i]<=visited)
        a,b=tail[i],(tail[i]+1)%m
        assert state[a] is not None and state[b] is None
        state[a],state[b]=None,state[a]
        visited.add(i)
    assert [x is None for x in state]==[x is None for x in original]
    if sum(x is not None for x in state)==2:
        assert [x for x in state if x is not None]==list(reversed([x for x in original if x is not None]))


def slides():
    cnt=swaps=0
    for m in range(3,11):
        for mask in range(1<<m):
            row=[i if mask>>i&1 else None for i in range(m)]
            for a in range(m):
                if row[a] is not None and row[(a+1)%m] is None:
                    reverse_a_move(m,row,a)
                    cnt+=1
                    swaps+=mask.bit_count()==2
    return cnt,swaps


def parity(seq):
    return sum(a>b for a,b in combinations(seq,2))%2


def infos(a,b,c):
    states=list(combinations(range(len(a)),c))
    ix={st:i for i,st in enumerate(states)}
    edges=[[] for _ in states]
    for i,st in enumerate(states):
        for image in product(*[(a[v],b[v]) for v in st]):
            if len(set(image))!=c:
                continue
            edges[i].append((ix[tuple(sorted(image))],parity(image)))
    return states,edges


def saturation(a,b,c):
    states,E=infos(a,b,c)
    max_n=0
    signs_at_two=False
    for root in range(len(states)):
        count=[int(root==i) for i in range(len(states))]
        sp=[{0} if root==i else set() for i in range(len(states))]
        for n in range(1,120):
            after=[0]*len(states)
            sq=[set() for _ in states]
            for v,nv in enumerate(count):
                if not nv:
                    continue
                for u,s in E[v]:
                    after[u]=min(2,after[u]+nv)
                    sq[u]|={x^s for x in sp[v]}
            count,sp=after,sq
            fixed = all(x==(2 if c else 1) for x in count)
            if fixed and (c!=2 or all(len(z)==2 for z in sp)):
                max_n=max(max_n,n)
                signs_at_two |= c==2
                break
        else:
            raise AssertionError((a,b,c,root,count,sp))
    return len(states),max_n,signs_at_two


def mul(x,y):
    return tuple(x[y[i]] for i in range(len(x)))


def inv(x):
    return tuple(x.index(i) for i in range(len(x)))


def permutation_template(a,b):
    w0=len(a)
    unit=tuple(range(w0))
    g=mul(b,inv(a))
    conj=set()
    q=g
    while q not in conj:
        conj.add(q)
        q=mul(mul(a,q),inv(a))
    seen={unit}
    todo=[unit]
    for x in todo:
        for m in conj:
            y=mul(x,m)
            if y not in seen:
                seen.add(y)
                todo.append(y)
    ix={x:i for i,x in enumerate(todo)}
    A=[ix[mul(mul(inv(a),x),a)] for x in todo]
    B=[ix[mul(mul(inv(a),x),b)] for x in todo]
    return A,B


def find_matching(adj, L, R, forbid=None):
    if len(L)!=len(R):
        return None
    owners={}
    def visit(u,seen):
        for v in adj[u] & R:
            if v in seen or (u,v)==forbid:
                continue
            seen.add(v)
            if v not in owners or visit(owners[v],seen):
                owners[v]=u
                return True
        return False
    for u in sorted(L,key=lambda q:len(adj[q]&R)):
        if not visit(u,set()):
            return None
    return {u:v for v,u in owners.items()}


def capped_matching(adj,L,R):
    N=find_matching(adj,L,R)
    if N is None:
        return 0
    return 2 if any(find_matching(adj,L,R,(u,v)) is not None for u,v in N.items()) else 1


def compression(a,b,limit,rng,forced_zero=False):
    w=len(a)
    E=[{x,y} for x,y in zip(a,b)]
    # Keep two ordinary outside layers and the fixed H proxy, collapse
    # all the layers strictly between the two outside layers.
    n=limit+3
    g=make_packet(w,n,E,rng)
    # Physical per-layer ids in make_packet use 2*(layer*w+label)+color,
    # with color 0 left, 1 right, and H at level n.
    front=list(range(0,2*w,2))
    rear=list(range(2*w*(n-1)+1,2*w*n,2))
    keep={v for v in range(len(g)) if v//(2*w) in (0,n-1,n)}
    removed=({v for v in keep if v//(2*w)==n} if forced_zero
             else set(rng.sample(sorted(keep),rng.randrange(9))))
    alive=set(range(len(g)))-removed
    L={v for v in alive if v%2==0}
    R=alive-L
    want=capped_matching(g,L,R)
    outside=keep&alive
    l=L&outside
    r=R&outside
    plain=[s&outside for s in g]
    z=capped_matching(plain,l,r)
    virtual=[(u,v) for u in front if u in l for v in rear if v in r]
    joint=[s.copy() for s in plain]
    for u,v in virtual:
        assert v not in joint[u]
        joint[u].add(v)
        joint[v].add(u)
    positive=any(find_matching(joint,l-{u},r-{v}) is not None for u,v in virtual)
    assert want==(2 if positive else z)
    if forced_zero:
        assert want==1 and not positive
    return want,positive


def phase_test():
    trials=0
    for a,g,orbits in [
        ([2,3,4,5,0,1],[1,0,3,2,5,4],[(0,1),(2,3),(4,5)]),
        ([1,0,3,4,2],[1,0,3,4,2],[(0,1),(2,3,4)]),
    ]:
        b=[a[i] for i in g]
        orb={i:k for k,o in enumerate(orbits) for i in o}
        perm=[orb[a[o[0]]] for o in orbits]
        assert all(orb[a[x]]==perm[k] and orb[g[x]]==k for k,o in enumerate(orbits) for x in o)
        for c in range(len(a)+1):
            states,E=infos(a,b,c)
            for s,S in enumerate(states):
                count=[int(s==i) for i in range(len(states))]
                typ=tuple(sum(v in o for v in S) for o in orbits)
                for n in range(1,17):
                    moved=[0]*len(typ)
                    for k,v in enumerate(typ):
                        moved[perm[k]]=v
                    typ=tuple(moved)
                    nxt=[0]*len(states)
                    for u,cu in enumerate(count):
                        for v,sgn in E[u]:
                            nxt[v]=min(2,nxt[v]+cu)
                    count=nxt
                    for t,T in enumerate(states):
                        compatible=typ==tuple(sum(v in o for v in T) for o in orbits)
                        assert compatible or not count[t]
                        if n>=12:
                            assert count[t]==((2 if c else 1) if compatible else 0)
                        trials+=1
    return trials


def main():
    moves,swaps=slides()
    templates=[
        ([0,1,2,3,4],[1,2,3,4,0]),
        ([0,1,2,3,4,5,6],[2,3,4,5,6,0,1]),
        permutation_template((1,0,2),(0,2,1)),
        permutation_template((1,2,3,0),(1,0,2,3)),
    ]
    rng=Random(64)
    states=two=joins=positive=0
    invs={}
    for a,b in templates:
        w=len(a)
        assert all(x!=y for x,y in zip(a,b))
        caps=[]
        for c in range(w+1) if w<=7 else (0,1,2,3,w-1,w):
            n,k,s=saturation(a,b,c)
            states+=n
            caps.append(k)
            two+=s
        if w<=7:
            for j in range(25):
                want,pos=compression(a,b,max(caps),rng,forced_zero=(j==0))
                joins+=1
                positive+=pos
                invs[want]=invs.get(want,0)+1
    assert moves and swaps and states and two and joins and positive and set(invs)=={0,1,2}
    print(f"{moves} reversal schedules ({swaps} swaps), {states} starts, "
          f"{two} two-thread parity-saturated templates, {joins} virtual joins "
          f"({positive} positive), caps {sorted(invs.items())}; {phase_test()} orbit-phase comparisons")


if __name__=="__main__":
    main()
