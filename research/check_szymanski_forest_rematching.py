from random import Random
from itertools import combinations
rng = Random(7192)
count = 0
pairs = 0
repeated = 0
geodesics = 0
for n in range(2, 8):
    for trial in range(70):
        traces = [[('s',i), 0, *[rng.randrange(5) for _ in range(3)], ('t',i)] for i in range(n)]
        ends = {}
        nxt0 = {}
        for i,t in enumerate(traces):
            for j in range(len(t)-1):
                ends[i,j] = t[j],t[j+1]
                if j+2 < len(t):
                    nxt0[i,j] = i,j+1
        forest=[]
        for i in range(1,n):
            h=rng.randrange(i)
            opts=[((h,j-1),(i,k-1)) for j in range(1,5) for k in range(1,5) if traces[h][j]==traces[i][k]]
            a,b=rng.choice(opts)
            forest.append((h,i,a,b))
        rng.shuffle(forest)
        repeated += len({q for _,_,a,b in forest for q in (a,b)}) < 2*len(forest)
        solutions=[]
        for mask in range(1 << (n-1)):
            nxt=nxt0.copy()
            labels=list(range(n))
            for bit,(h,i,a,b) in enumerate(forest):
                if mask>>bit&1:
                    nxt[a],nxt[b]=nxt[b],nxt[a]
                    old,new=labels[i],labels[h]
                    assert old!=new
                    labels=[new if a==old else a for a in labels]
            perm=[]
            used=set()
            for i in range(n):
                arc=(i,0)
                while True:
                    assert arc not in used
                    used.add(arc)
                    if arc not in nxt:
                        break
                    assert ends[arc][1]==ends[nxt[arc]][0]
                    arc=nxt[arc]
                perm.append(arc[0])
            assert len(used)==len(ends)
            for i in range(n):
                cycle={i}
                j=perm[i]
                while j not in cycle:
                    cycle.add(j)
                    j=perm[j]
                assert j==i and cycle=={j for j in range(n) if labels[i]==labels[j]}
            solutions.append(tuple(perm))
        assert len(set(solutions))==len(solutions)
        count+=len(solutions)
        for im,jm in combinations(range(len(solutions)),2):
            a,b=solutions[im],solutions[jm]
            inv={v:i for i,v in enumerate(a)}
            p=[inv[v] for v in b]
            seen=set()
            cycles=0
            for v in range(n):
                if v in seen: continue
                cycles+=1
                while v not in seen:
                    seen.add(v)
                    v=p[v]
            assert n-cycles==(im^jm).bit_count()
            geodesics+=1
        for mask,a in enumerate(solutions):
            for bit in range(n-1):
                if mask>>bit&1==0:
                    b=solutions[mask | (1<<bit)]
                    assert sum(x!=y for x,y in zip(a,b))==2
                    pairs+=1
print(f'PASS {count} switch settings, {pairs} adjacent pairs, {repeated} systems with shared input transitions, {geodesics} transposition distances')
