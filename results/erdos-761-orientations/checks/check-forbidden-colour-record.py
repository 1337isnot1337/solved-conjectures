from itertools import combinations, product

vertices=range(4)
possible=list(combinations(vertices,2))
records=0
for mask in range(1<<len(possible)):
    edges=[edge for j,edge in enumerate(possible) if mask>>j&1]
    neighbours=[{b if a==v else a for a,b in edges if a==v or b==v} for v in vertices]
    for colours in product(range(3),repeat=4):
        mono=sum(colours[a]==colours[b] for a,b in edges)
        total=0
        for sample_mask in range(16):
            sample={v for v in vertices if sample_mask>>v&1}
            exceptions=set()
            groups=[[],[],[]]
            for v in vertices:
                seen=neighbours[v]&sample
                if not seen or any(colours[u]==colours[v] for u in seen):
                    exceptions.add(v)
                else:
                    groups[colours[min(seen)]].append(v)
            assert all(colours[v]!=j for j,group in enumerate(groups) for v in group)
            assert set.union(exceptions,*map(set, groups))==set(vertices)
            total+=len(sample)+len(exceptions)
            records+=1
        bound=2+mono+sum(2**(-len(a)) for a in neighbours)
        assert total<=16*bound
print(f'{records} records verified across every 4-vertex graph, 3-colouring and sampled set.')
