# Exhaust the final order-26 four-port core branch, not Erdős–Gyárfás in general.
# Usage: python3 verify_order26_core.py --cross-check
from itertools import combinations, permutations
from collections import Counter
import sys

# Core rails P=0..8, Q=9..17, bilateral=18..21, singles=22..25.
P=lambda i:i
Q=lambda i:9+i
rail=[(f(i),f(i+1)) for f in (P,Q) for i in range(8)]
rungs=[(i,j) for i in range(9) for j in range(9) if abs(i-j) in (0,2) and i+j in (0,6,12,14)]
bilat=[(i,j) for i in range(9) for j in range(9) if abs(i-j) in (1,3) and i+j in (5,7,13,15)]
single_pairings=[((0,1),(2,3)),((0,2),(1,3)),((0,3),(1,2))]
outer=[(26+i,26+(i+1)%12) for i in range(12)]+[(P(0),28),(Q(0),37),(P(8),36),(Q(8),29)]
def separate(pairs):
    return all(len(set(c))==len(c) for c in zip(*pairs))
def has_cycle(edges, n, length):
    adj=[[] for _ in range(n)]
    for a,b in edges:
        adj[a].append(b); adj[b].append(a)
    def extend(u,depth,seen):
        if depth==length:
            return root in adj[u]
        return any(v>root and not (seen>>v)&1 and extend(v,depth+1,seen|1<<v) for v in adj[u])
    for root in range(n):
        if extend(root,1,1<<root): return True
    return False


def has_cycle_by_halves(edges, n, length):
    adj=[set() for _ in range(n)]
    for a,b in edges:
        adj[a].add(b); adj[b].add(a)
    half=length//2
    for src in range(n):
        paths=[(src,0)]
        for _ in range(half):
            paths=[(v,mask|1<<u) for u,mask in paths for v in adj[u] if not (mask>>v)&1]
        by_end={}
        for dst,mask in paths:
            if dst<=src: continue
            interior=mask^(1<<src)
            masks=by_end.setdefault(dst,set())
            if any(interior & other==0 for other in masks):return True
            masks.add(interior)
    return False

counts=Counter()
for rs in combinations(rungs,3):
    if not separate(rs) or any(abs(i-k)+abs(j-l) in (2,6) for (i,j),(k,l) in combinations(rs,2)): continue
    counts['rung triples']+=1
    for bs in combinations([b for b in bilat if separate([b,*rs])],4):
        if not separate(bs): continue
        counts['bilateral allocations']+=1
        slots=sorted(set(range(18))-{f(i) for (i,j) in (*rs,*bs) for f,i in ((P,i),(Q,j))})
        assert len(slots)==4
        edges=rail+outer+[(P(i),Q(j)) for i,j in rs]+[(f(i),18+k) for k,(i,j) in enumerate(bs) for f,i in ((P,i),(Q,j))]+[(site,22+k) for k,site in enumerate(slots)]
        # A bilateral 18+k is opposite in color to its P attachment.
        colors=[((i if i<9 else (i-9)+1)%2) for i in range(18)]
        for perm in permutations(range(4)):
            if any(colors[i]==colors[slots[perm[k]]] for k,(i,j) in enumerate(bs)): continue
            me=edges+[(18+k,22+perm[k]) for k in range(4)]
            for pairing in single_pairings:
                if any(colors[slots[a]]==colors[slots[b]] for a,b in pairing):continue
                graph=me+[(22+a,22+b) for a,b in pairing]
                counts['bipartite completions']+=1
                for length in (4,8):
                    hit=has_cycle(graph,38,length)
                    if '--cross-check' in sys.argv:
                        assert hit==has_cycle_by_halves(graph,38,length)
                    if hit:
                        counts[f'hit {length}']+=1
                        break
                else:
                    counts['survivors']+=1
                    print('survivor',rs,bs,slots,perm,pairing)
print(sorted(counts.items()))
assert counts == Counter({'rung triples':10,'bilateral allocations':43,
                          'bipartite completions':280,'hit 4':250,'hit 8':30})


def bridge_hits(rs,bs,slots,perm):
    # A bridge is (P index, Q index, length, internal component).
    # Rungs have no internal vertices, hence component None.
    bridges=[(i,j,1,None) for i,j in rs]
    for k,(i,j) in enumerate(bs):
        bridges.append((i,j,2,k))
        x=slots[perm[k]]
        bridges.append((x,j,3,k) if x<9 else (i,x-9,3,k))
    hits=set()
    for (i,j,a,k),(u,v,b,h) in combinations(bridges,2):
        if i==u or j==v or (k is not None and k==h):
            continue
        d=max(abs((i+j)-(u+v)),abs((i-j)-(u-v)))
        if a+b+d in (4,8):
            hits.add(tuple(sorted((a,b))))
    return hits

bridge_counts=Counter()
bridge_assignments=0
for rs in combinations(rungs,3):
    if not separate(rs) or any(abs(i-k)+abs(j-l) in (2,6) for (i,j),(k,l) in combinations(rs,2)):
        continue
    for bs in combinations([b for b in bilat if separate([b,*rs])],4):
        if not separate(bs):
            continue
        slots=sorted(set(range(18))-{f(i) for (i,j) in (*rs,*bs) for f,i in ((P,i),(Q,j))})
        colors=[((i if i<9 else (i-9)+1)%2) for i in range(18)]
        for perm in permutations(range(4)):
            if any(colors[i]==colors[slots[perm[k]]] for k,(i,j) in enumerate(bs)):
                continue
            bridge_assignments+=1
            hits=bridge_hits(rs,bs,slots,perm)
            assert hits, (rs,bs,slots,perm)
            bridge_counts.update(hits)
assert bridge_assignments==140
print("Two-bridge certificate:", bridge_assignments, sorted(bridge_counts.items()))


def bad(a,b):
    i,j,l=a;u,v,m=b
    return i!=u and j!=v and abs(i-u)+abs(j-v)+l+m in (4,8)
tally=Counter()
for rs in combinations(rungs,3):
    if not separate(rs) or any(abs(i-k)+abs(j-l) in (2,6) for (i,j),(k,l) in combinations(rs,2)):
        continue
    for bs in combinations([b for b in bilat if separate([b,*rs])],4):
        if not separate(bs):
            continue
        tally["allocations"]+=1
        f=[(i,j,1) for i,j in rs]+[(i,j,2) for i,j in bs]
        if any(bad(a,b) for a,b in combinations(f,2)):
            tally["fixed bridge conflict"]+=1
            continue
        ss=sorted(set(range(18))-{g(v) for i,j in (*rs,*bs) for g,v in ((P,i),(Q,j))})
        def color(x):return (x if x<9 else x-8)%2
        rows=[]
        for i,j in bs:
            rows.append({x for x in ss if color(x)!=color(i) and not any(
                (u,v,m)!=(i,j,2) and bad(((x,j,3) if x<9 else (i,x-9,3)),(u,v,m)) for u,v,m in f)})
        def witness():
            for k in range(1,len(rows)+1):
                for group in combinations(rows,k):
                    if len(set().union(*group))<k:return k
        w=witness()
        tally["Hall "+str(w)]+=1
        if not w:print(rs,bs,rows)
assert tally == Counter({'allocations': 43, 'fixed bridge conflict': 42, 'Hall 1': 1})
print('Fixed-bridge and Hall checks:', sorted(tally.items()))

