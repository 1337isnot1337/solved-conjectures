#!/usr/bin/env python3
"""Exact Heawood replay for one suppression and four disjoint short stars."""
from collections import Counter, deque
from itertools import combinations, product

# Fano plane via the cyclic difference set {0,1,3}.
V = range(14)
E = tuple((p, 7+l) for p in range(7) for l in range(7)
          if (p-l) % 7 in (0,1,3))
inc = {v: tuple(k for k, e in enumerate(E) if v in e) for v in V}

def is_cut(neg):
    color={0:0}
    q=deque([0])
    while q:
        v=q.popleft()
        for k in inc[v]:
            a,b=E[k]
            w=b if v==a else a
            c=color[v] ^ (k in neg)
            if w not in color:
                color[w]=c; q.append(w)
            elif color[w]!=c:
                return False
    assert len(color)==14
    return True

def physical(seams, signed_leaf, same, marked):
    """The marked tag is the second copy if marked is a seam."""
    roots={v:k for k in seams for v in E[k]}
    assert len(roots)==4
    ports={}
    for v,k in roots.items():
        other=[j for j in inc[v] if j!=k]
        assert len(other)==2
        ports[v,k]=signed_leaf[v]
        if v==same:
            assert k==marked and signed_leaf[v]==0
            ports[v,other[0]]=ports[v,other[1]]=1
        else:
            ports[v,other[0]]=0
            ports[v,other[1]]=1
    def site(v,k):
        return 3*v + ports[v,k] if v in roots else 3*v
    neg={k for k,(a,b) in enumerate(E)
         if ports.get((a,k),0) ^ ports.get((b,k),0) ^
            int(k==marked and marked not in seams)}
    if not is_cut(neg):
        return None
    edges=[]
    for k,(a,b) in enumerate(E):
        x,y=site(a,k),site(b,k)
        if k==marked and k not in seams:
            edges.extend(((x,42),(42,43),(43,y)))
        else:
            edges.append((x,y))
        if k in seams:
            z=x if a==same else 3*a+(1-ports[a,k])
            w=y if b==same else 3*b+(1-ports[b,k])
            if k==marked:
                edges.extend(((z,42),(42,43),(43,w)))
            else:
                edges.append((z,w))
    for v in roots:
        edges.extend(((3*v,3*v+2),(3*v+2,3*v+1)))
    adj={}
    for a,b in edges:
        assert a!=b and b not in adj.get(a,())
        adj.setdefault(a,set()).add(b)
        adj.setdefault(b,set()).add(a)
    assert len(adj)==24 and sorted(map(len,adj.values()))==[2]*6+[3]*18
    return adj

def has_cycle(adj,n):
    def path(v,visited):
        if len(visited)==n:
            return start in adj[v]
        return any(path(w,visited|{w}) for w in adj[v]
                   if w>start and w not in visited)
    return any(path(start,{start}) for start in adj)

def main():
    tested=Counter()
    survivors=Counter()
    dyadic=Counter()
    for i,j in combinations(range(len(E)),2):
        roots=E[i]+E[j]
        if len(set(roots))!=4: continue
        seams=(i,j)
        for marks in range(len(E)):
            for same in E[marks] if marks in seams else (None,):
                kind='hidden' if same is not None else 'visible'
                free=[v for v in roots if v!=same]
                for flags in product((0,1), repeat=len(free)):
                    flags=dict(zip(free,flags))
                    if same is not None: flags[same]=0
                    tested[kind]+=1
                    adj=physical(seams,flags,same,marks)
                    if adj is None: continue
                    survivors[kind]+=1
                    for n in (4,8,16):
                        if has_cycle(adj,n):
                            dyadic[kind,n]+=1
                            break
                    else:
                        raise AssertionError((seams,flags,same,marks))
    print('templates tested:', sorted(tested.items()))
    print('passing the cut sign test:', sorted(survivors.items()))
    print('first physical dyadic cycle:', sorted(dyadic.items()))
    assert tested=={'hidden':5376,'visible':51072}
    assert sum(survivors.values())==sum(dyadic.values())

if __name__=='__main__':
    main()
