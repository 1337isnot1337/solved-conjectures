"""Check cyclic hub splices with disjoint and overlapping candidate sets."""
from collections import defaultdict
from random import Random

from verify_alternating_spokes import edges_of
from verify_matched_breakpoints import circulant
from verify_pseudoforests import arcs, forest_paths, verify


def allocate(groups):
    slots = [p[1:] for group in groups for p in group for _ in range(2)]
    owner = {}
    def aug(i, seen):
        for x in slots[i]:
            if x in seen:
                continue
            seen.add(x)
            if x not in owner or aug(owner[x], seen):
                owner[x] = i
                return True
        return False
    for i in range(len(slots)):
        assert aug(i, set())
    by_slot = {i:x for x,i in owner.items()}
    j = 0
    for group in groups:
        pairs = [(by_slot[i],by_slot[i+1])
                 for i in range(j,j+2*len(group),2)]
        j += 2*len(group)
        yield pairs


def join(petals, pairs, types):
    hub = petals[0][0]
    selected = [min(p,key=lambda x:types[x]=="U") for p in pairs]
    ids = list(range(len(petals)))
    separate = []
    if all(types[x] != "U" for x in selected) and not any(
            types[x]=="U" for p in pairs for x in p):
        if sum(types[x]=="E" for x in selected)%2:
            flips = [i for i,(a,b) in enumerate(pairs) if types[a]!=types[b]]
            if flips:
                i = flips[0]
                a,b = pairs[i]
                selected[i] = b if selected[i]==a else a
            else:
                i = next(i for i,x in enumerate(selected) if types[x]=="E")
                separate.append(i)
                ids.remove(i)
                if len(ids)==1:
                    separate.append(ids.pop())
    paths = []
    for i in separate:
        paths.extend(arcs(petals[i],*pairs[i]))
    arms = [arcs(petals[i],hub,selected[i]) for i in ids]
    for i,(_,right) in enumerate(arms):
        left,_ = arms[(i+1)%len(arms)]
        paths.append(right[::-1]+left[1:])
    assert all(hub not in (p[0],p[-1]) for p in paths)
    return paths


def run(types, forest, groups, reserves):
    paths, degree = forest_paths(len(types),forest)
    used = set()
    all_edges = [frozenset(e) for e in forest]
    for group,pairs in zip(groups,reserves):
        for petal,pair in zip(group,pairs):
            assert all(x in petal[1:] and degree[x]%2==0 and x not in used for x in pair)
            used.update(pair)
            all_edges.extend(edges_of(petal+[petal[0]]))
        paths.extend(join(group,pairs,types))
    assert len(all_edges)==len(set(all_edges))
    verify(types,all_edges,paths)
    return len(paths)


def main():
    rng=Random(583)
    total=0
    for trial in range(5000):
        n=1
        petals=[]
        reserves=[]
        for _ in range(rng.randint(2,12)):
            length=rng.randint(2,5)
            petals.append([0,*range(n,n+length)])
            reserves.append((n,n+1))
            n+=length
        forest=[]
        for x in rng.sample(range(n),rng.randrange(min(n,7)+1)):
            forest.extend([(x,n),(x,n+1)])
            n+=2
        weights = "UOE" if trial%3==0 else "OE"
        types=[rng.choice(weights) for _ in range(n)]
        total+=run(types,forest,[petals],[reserves])

    for _ in range(900):
        n=2*rng.randint(4,15)
        inc=defaultdict(list)
        for i,(a,b) in enumerate(sorted(circulant(n,2,0))):
            inc[a].append(i)
            inc[b].append(i)
        count=2*n
        groups=[]
        for a in range(n//2):
            b=a+n//2
            hub=count+a
            rng.shuffle(inc[a])
            rng.shuffle(inc[b])
            groups.append([[hub,*inc[a]],[hub,*inc[b]]])
        types=[rng.choice("UOE") for _ in range(count+n//2)]
        total+=run(types,[],groups,list(allocate(groups)))
    print(f"5,000 separate-hub and 900 all-overlap checks; {total:,} output paths")


if __name__=="__main__":
    main()
